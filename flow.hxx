#include "z80op.hxx"

// Optimize whole routines instead of fixed instruction windows.
//
// The listing is cut into ranges. A range starts at an address that must
// stay where it is: a CALL target, a constant or data word that points to
// code, a branch target of another range, or code after data. Between two
// such addresses the pass may move code, since every branch into the range
// is known, so a byte saved in one place can pay for a rewrite in another
// and padding goes behind an unconditional jump, where it never runs.
//
// Each block is run through a symbolic model of its registers and memory.
// Runs of instructions are replaced when a cheaper sequence gives the same
// values in every register that is read later. All rewritten blocks are
// then executed on random machine states next to the original, and any
// difference in live registers, flags or memory rejects the rewrite.
struct FlowPass {
    using Op = z80::Op;
    using Arg = z80::Arg;
    using Ops = vector<Op>;
    enum Term { Fall, Jump, Cond, Djnz, Ret, CondRet, Stop };

    struct Block {
        Ops ops;
        Op end;                       // the branch or return, if any
        Term term = Fall;
        int target = -1, next = -1;   // block numbers, or -1 if unknown
        int pc = 0, size = 0;
        size_t line = 0, last = 0;    // source lines, labels included
        vector<string> labels;
        bool pinned = false, frozen = false, open = false;
        int depth = 0;                // loop nesting
        bool dataNext = false;        // falls into data
        double runs = 0, p = -1;      // from the profile; p < 0 if unknown
    };

    Lines &src;
    vector<Block> blocks;
    map<string,int> stats;
    int changed = 0, savedCalls = 0;

    // What ntvcm -g recorded for each address. A profile only affects which
    // rewrites are chosen, so a wrong one costs speed and nothing else.
    struct Count { double runs = 0, taken = 0; string text; };
    map<int,Count> profile;

    explicit FlowPass(Lines &lines) : src(lines) {}

    void load(istream &in) {
        string line;
        getline(in,line);
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line != "pc,count,runs,taken,asm")
            throw runtime_error("the profile has no run counts: write it with a current ntvcm -g:<file>");
        while (getline(in,line)) {
            Count c;
            int pc = 0;
            double cycles = 0;
            char a = 0, b = 0, d = 0, e = 0;
            istringstream f(line);
            if (!(f >> pc >> a >> cycles >> b >> c.runs >> d >> c.taken >> e) || a != ',' || b != ',' || d != ',' ||
                e != ',' || pc < 0 || pc > 65535 || c.runs < 0 || c.taken < 0 || c.taken > c.runs)
                throw runtime_error("bad profile line: "+line);
            getline(f,c.text);
            if (!c.text.empty() && c.text.back() == '\r') c.text.pop_back();
            profile[pc] = c;
        }
        if (profile.empty()) throw runtime_error("the profile is empty");
    }

    // A 16-bit value is a base plus an offset; base 0 is the constant zero.
    // A byte value is a number that stands for one expression, so equal
    // numbers always mean equal bytes.
    struct Word {
        int base, offset;
        bool operator==(const Word &o) const { return base == o.base && offset == o.offset; }
        bool operator<(const Word &o) const { return base < o.base || (base == o.base && offset < o.offset); }
    };
    enum { LoOf=1, HiOf, Expr, Pairs, Sum };
    struct Values {
        map<array<int,4>,int> ids;
        vector<array<int,4>> bytes;             // definition of each byte value
        vector<array<int,3>> bases;             // kind and operands of each base
        Values() { bytes.resize(256); bases.push_back({0,0,0}); }
        int fresh() { bytes.push_back({0,0,0,0}); return int(bytes.size())-1; }
        int intern(int k, int a, int b, int c) {
            auto r = ids.insert({{k,a,b,c},0});
            if (r.second) { r.first->second = fresh(); bytes.back() = {k,a,b,c}; }
            return r.first->second;
        }
        int base(int k, int a, int b) {
            auto r = ids.insert({{k,a,b,-1},0});
            if (r.second) { bases.push_back({k,a,b}); r.first->second = int(bases.size())-1; }
            return r.first->second;
        }
        Word unknown() { bases.push_back({0,0,0}); return {int(bases.size())-1,0}; }
        int lo(Word w) {
            if (!w.base) return w.offset & 255;
            if (!w.offset && bases[w.base][0] == Pairs) return bases[w.base][2];
            return intern(LoOf,w.base,w.offset,0);
        }
        int hi(Word w) {
            if (!w.base) return w.offset >> 8;
            if (!w.offset && bases[w.base][0] == Pairs) return bases[w.base][1];
            return intern(HiOf,w.base,w.offset,0);
        }
        Word pair(int h, int l) {
            if (h < 256 && l < 256) return {0,h*256+l};
            const auto &a = bytes[h], &b = bytes[l];
            if (h > 255 && l > 255 && a[0] == HiOf && b[0] == LoOf && a[1] == b[1] && a[2] == b[2]) return {a[1],a[2]};
            return {base(Pairs,h,l),0};
        }
        Word add(Word a, Word b) {
            int o = (a.offset+b.offset) & 65535;
            if (!a.base || !b.base) return {a.base+b.base,o};
            return {base(Sum,min(a.base,b.base),max(a.base,b.base)),o};
        }
    };

    struct State {
        int r[8] = {};
        Word ix{0,0}, iy{0,0}, sp{0,0};
        int cf = 2;                             // 0, 1, or an unknown value
        map<Word,int> mem;                      // bytes known to be in memory
    };
    Values val;
    // While looking for the way out of a routine, assume that only code
    // that computes an address from SP changes a saved return address.
    bool trustStack = false;
    int raBase = -1;                            // the return address looked for
    bool returnByte(int v) const {
        const auto &b = val.bytes[v];
        return (b[0] == LoOf || b[0] == HiOf) && b[1] == raBase;
    }

    State unknownState() {
        State s;
        for (int &r : s.r) r = val.fresh();
        s.ix = val.unknown(); s.iy = val.unknown(); s.sp = val.unknown();
        s.cf = val.fresh();
        return s;
    }

    // ---- Reading the listing ------------------------------------------

    struct Item { Op op; int pc; size_t line; bool split = false, pin = false, freeze = false, open = false, solid = false, tight = false; bool afterData = false; double runs = -1, taken = 0; };
    vector<Item> items;
    map<int,int> at;                  // address to item
    map<string,int> labelPC;

    static string strip(const string &s) {
        auto p = s.find("\t;");
        return p == string::npos ? s : s.substr(0,p);
    }

    // Split embedded line breaks and drop empty lines.
    static void normalize(Lines &lines) {
        Lines out;
        for (const auto &s : lines) {
            size_t p = 0;
            while (p <= s.size()) {
                size_t q = s.find("\r\n",p);
                if (q == string::npos) q = s.size();
                if (q > p) out.push_back(s.substr(p,q-p));
                p = q+2;
            }
        }
        lines.swap(out);
    }

    // The bytes of an instruction, from a table built with the decoder.
    static bool encode(const Op &o, int pc, Bytes &out) {
        struct Code { Bytes b; int at; bool wide; };       // operand position and size
        static map<string,Code> table;
        if (table.empty()) {
            auto add = [&](Bytes head, bool shifted) {
                Bytes b = head;
                int at = int(b.size());
                if (shifted) b.insert(b.end()-1,0x34), --at;
                b.insert(b.end(),{0x34,0x12,0,0});
                Ins ins = decode(b,0);
                if (ins.text.empty()) return;
                b.resize(ins.size);
                string t = ins.text;
                bool wide = t.find("01234h") != string::npos || ins.target >= 0;
                if (ins.relative) wide = false;
                table.insert({t,{b,at,wide}});
            };
            for (int op = 0; op < 256; ++op) {
                if (op != 0xcb && op != 0xed && op != 0xdd && op != 0xfd) add({uint8_t(op)},false);
                add({0xcb,uint8_t(op)},false);
                add({0xed,uint8_t(op)},false);
                for (int x : {0xdd,0xfd}) {
                    if (op != 0xcb) add({uint8_t(x),uint8_t(op)},false);
                    add({uint8_t(x),0xcb,uint8_t(op)},true);
                }
            }
        }
        string t = o.text;
        int v = 0, imm = -1;
        if (!o.target.empty()) {
            t = t.substr(0,t.size()-o.target.size());
            v = o.name == "jp" || o.name == "call" ? o.y.v : o.y.v-(pc+2);
        } else for (const Arg *g : {&o.x,&o.y}) {
            if (o.name == "bit" || o.name == "set" || o.name == "res") {
                if (g == &o.x) continue;
            }
            if (g->k == Arg::Imm || g->k == Arg::Abs) {
                bool wide = o.name != "in" && o.name != "out" && (g->k == Arg::Abs || o.x.k == Arg::Pair);
                string was = wide ? wordVal(g->v) : byteVal(g->v);
                auto p = t.rfind(was);
                if (p == string::npos) return false;
                bool second = o.x.k == Arg::Idx;            // ld (ix+d),n
                t.replace(p,was.size(),wide ? "01234h" : second ? "012h" : "034h");
                (second ? imm : v) = g->v;
            }
            if (g->k == Arg::Idx) {
                auto p = t.find('('), q = t.find(')');
                t.replace(p+3,q-p-3,"+52");
                v = g->v;
            }
        }
        auto it = table.find(t);
        if (it == table.end()) return false;
        out = it->second.b;
        int at = it->second.at;
        if (at < int(out.size())) out[at] = uint8_t(v);
        if (it->second.wide && at+1 < int(out.size())) out[at+1] = uint8_t(v>>8);
        if (imm >= 0) out[at+1] = uint8_t(imm);
        return int(out.size()) == o.size;
    }

    // How a routine leaves: the distances from its return address at which
    // it may resume, found by running it symbolically. Not ok if any path
    // could go elsewhere. A routine that jumps to a computed address with
    // the return address back on top of the stack is an indirect call.
    struct Leave {
        bool ok = true, indirect = false, plain = true;
        set<int> offsets;
        int popped = 0;            // argument bytes removed, if plain
        bool above = false;        // rewrites its caller's stack
        int writes = 0;            // registers it may change
        bool reads = false;        // looks at the bytes after the CALL
        bool blind = false;        // skips bytes after the CALL without reading them
    };
    map<int,Leave> leaves;            // by item

    const Leave &leave(int f, int nested = 0) {
        auto known = leaves.find(f);
        if (known != leaves.end()) {
            if (inProgress.count(f)) recursed.insert(f);
            return known->second;
        }
        // Assume a recursive call returns normally, and start over without
        // that assumption if it turns out wrong.
        leaves[f] = assume(f) ? Leave{true,false,true,{0},0,false,z80::ALL} : Leave{false,false,false,{},0,false,z80::ALL};
        size_t mark = leafOrder.size();
        leafOrder.push_back(f);
        Leave out;
        struct Path { int i; State s; int branches; };
        State s = unknownState();
        Word ra = val.unknown(), sp0 = s.sp;
        struct Restore { int &v; bool &r; int old; bool was; ~Restore() { v = old; r = was; } } restore{raBase,readReturn,raBase,readReturn};
        readReturn = false;
        raBase = ra.base;
        s.mem[s.sp] = val.lo(ra);
        s.mem[plus(s.sp,1)] = val.hi(ra);
        vector<Path> work{{f,s,0}};
        map<int,int> visits;
        int budget = 3000;
        bool lost = false, exited = false;
        // Bytes removed from the stack must agree on every normal return.
        auto leaving = [&](const State &t) {
            int d = t.sp.base == sp0.base ? int16_t(t.sp.offset-sp0.offset)-2 : -1;
            if (d < 0 || (exited && d != out.popped)) out.plain = false;
            out.popped = d;
            exited = true;
        };
        // Leaving for an unknown address is accepted while the return
        // address is still on the stack: a switch, or a call through a
        // pointer. The routine must return normally on some other path.
        // A stack that was thrown away means the program restarts or ends.
        auto depart = [&](State &t, Word to) {
            if (to.base == ra.base) { leaving(t); out.offsets.insert(int16_t(to.offset)); return; }
            out.indirect = true;
            if (t.sp.base != sp0.base) return;
            if (int16_t(t.sp.offset-sp0.offset) <= 0 && loadByte(t,sp0) == val.lo(ra)) {
                if (t.sp == sp0) out.offsets.insert(0);      // an indirect call
                else lost = true;
                return;
            }
            out.ok = false;
        };
        // A path that cannot be followed further. If it has not used its
        // return address so far, the routine is taken to return normally
        // like almost all routines do, but its effects are unknown.
        bool unsure = false;
        auto vague = [&](State &t) {
            unsure = out.indirect = true;
            if (t.sp.base == sp0.base && !(int16_t(t.sp.offset-sp0.offset) <= 0 && loadByte(t,sp0) == val.lo(ra)))
                out.ok = false;
        };
        while (!work.empty() && out.ok) {
            Path p = move(work.back());
            work.pop_back();
            for (;;) {
                if (--budget < 0 || p.i < 0 || p.i >= int(items.size())) { vague(p.s); break; }
                const Item &x = items[p.i];
                const Op &o = x.op;
                bool joined = p.i+1 < int(items.size()) && items[p.i+1].pc == x.pc+o.size;
                int follow = joined ? p.i+1 : -1, target = -1;
                if (!o.target.empty()) { auto it = at.find(o.y.v); if (it != at.end()) target = it->second; }
                if (o.name == "rst") { vague(p.s); break; }
                if (o.name == "call") {
                    Op c = o;
                    c.mw = z80::ALL; c.callee = -1;
                    int changes = z80::ALL;
                    State before = p.s;
                    vector<int> also;
                    if (o.y.v == 5 && p.s.r[z80::rC] == 0) break;      // BDOS 0 ends the program
                    if (target >= 0 || !outside(o.y.v)) {
                        if (target < 0 || nested > 60) { vague(p.s); break; }
                        const Leave l = leave(target,nested+1);
                        changes = l.writes;
                        if (!l.ok && l.reads && covered[(x.pc+3)&65535]) {
                            // The decoder found where this call resumes.
                            auto it = at.upper_bound(x.pc);
                            if (it != at.end()) {
                                step(p.s,c);
                                p.s.sp = before.sp;
                                for (const auto &m : before.mem) p.s.mem.insert(m);
                                out.writes = z80::ALL;
                                out.indirect = true;
                                if (++visits[it->second] < 8) work.push_back({it->second,p.s,0});
                                break;
                            }
                        }
                        if (!l.ok) { vague(p.s); break; }
                        if (l.offsets.empty() && !l.indirect) { if (o.cond.empty()) break; }
                        if (!l.offsets.empty() && (l.offsets.size() > 1 || *l.offsets.begin())) {
                            if (o.cond.empty() && !l.offsets.count(0)) follow = -1;
                            for (int k : l.offsets) {
                                auto it = at.find(x.pc+3+k);
                                if (k && it != at.end()) { if (follow < 0) follow = it->second; else also.push_back(it->second); }
                            }
                        }
                        if (l.above && l.ok && o.cond.empty() && ++visits[target] < 8) {
                            // Follow it here, with the real stack.
                            int back = (x.pc+3)&65535;
                            p.s.sp = plus(p.s.sp,-2);
                            storeByte(p.s,p.s.sp,back&255,true);
                            storeByte(p.s,plus(p.s.sp,1),back>>8,true);
                            p.i = target;
                            continue;
                        }
                    }
                    c.mw = changes;
                    out.writes |= changes;
                    step(p.s,c);
                    // The stack is where it was, and the routine did not
                    // touch the words its caller keeps there.
                    if (follow < 0) break;      // the decoder found nothing after it
                    if (target < 0 || leaves[target].plain) {
                        p.s.sp = plus(before.sp,target < 0 ? 0 : leaves[target].popped);
                        for (const auto &m : before.mem)
                            if (m.first.base == p.s.sp.base && int16_t(m.first.offset-p.s.sp.offset) >= 0) p.s.mem.insert(m);
                    }
                    for (int k : also) if (++visits[k] < 4) work.push_back({k,p.s,p.branches+1});
                    p.i = follow;
                    continue;
                }
                out.writes |= o.mw;
                if (!o.control) {
                    int high = p.s.sp.base == sp0.base ? int16_t(p.s.sp.offset-sp0.offset) : 0;
                    if ((o.name == "push" && high > 3) || (o.name == "ex" && o.x.k == Arg::Ind && high > 1)) out.above = true;
                    if (o.name == "ld" && o.x.k == Arg::Pair && o.x.r == z80::pSP) {
                        // Dropping or making a frame. Assume the saved words
                        // are intact, as every compiled return does.
                        Word to = o.y.k == Arg::Pair ? get(p.s,o.y.r) : Word{0,o.y.v};
                        auto keep = p.s.mem;
                        step(p.s,o);
                        if (to.base == sp0.base) p.s.mem = keep;
                        else { p.s.mem = keep;
                               if (o.y.k != Arg::Imm) lostFrame(p.s,sp0,ra); }
                    } else step(p.s,o);
                    p.i = follow;
                    continue;
                }
                if (o.name == "ret") {
                    State t = p.s;
                    Word to = val.pair(loadByte(t,plus(t.sp,1)),loadByte(t,t.sp));
                    t.sp = plus(t.sp,2);
                    if (!to.base && at.count(to.offset)) {          // a known address
                        int k = at[to.offset];
                        if (o.cond.empty()) {
                            if (++visits[k] >= 8) break;
                            p.s = t; p.i = k;
                            continue;
                        }
                        if (++visits[k] < 8) work.push_back({k,t,p.branches+1});
                        p.i = follow;
                        continue;
                    }
                    depart(t,to);
                    if (o.cond.empty()) break;
                    p.i = follow;
                    continue;
                }
                if (o.target.empty()) {
                    if (o.name != "jp") { vague(p.s); break; }
                    Word to = get(p.s,o.text == "jp (ix)" ? z80::pIX : o.text == "jp (iy)" ? z80::pIY : z80::pHL);
                    if (!to.base && at.count(to.offset) && ++visits[at[to.offset]] < 8) { p.i = at[to.offset]; continue; }
                    depart(p.s,to);
                    break;
                }
                if (target < 0 && o.name == "jp" && outside(o.y.v)) {
                    if (o.y.v != 0 && (o.y.v != 5 || p.s.r[z80::rC] != 0)) {
                        State t = p.s;
                        Word to = val.pair(loadByte(t,plus(t.sp,1)),loadByte(t,t.sp));
                        t.sp = plus(t.sp,2);
                        depart(t,to);
                    }
                    if (o.cond.empty()) break;
                    p.i = follow;
                    continue;
                }
                if (target < 0) { vague(p.s); break; }
                if (o.name == "djnz") p.s.r[z80::rB] = val.fresh();
                bool both = o.name == "djnz" || !o.cond.empty();
                if (++visits[target] < 4) {
                    if (both) work.push_back({target,p.s,p.branches+1});
                    else { p.i = target; continue; }
                }
                if (!both) break;
                p.i = follow;
            }
        }
        // A way out through a switch counts only next to a normal return.
        if (unsure && out.ok) {
            if (readReturn) out.ok = false;
            out.offsets.insert(0);
        }
        if (lost && out.offsets.empty()) { out.ok = false; }
        out.reads = readReturn;
        if (out.indirect || !out.ok) out.writes = z80::ALL;
        out.blind = out.ok && out.offsets.size() == 1 && *out.offsets.begin() && !readReturn;
        const Leave guess = leaves[f];
        if (recursed.count(f) && guess.ok && !(out.ok && !out.indirect && out.plain && out.offsets == guess.offsets)) {
            for (size_t k = mark; k < leafOrder.size(); ++k) leaves.erase(leafOrder[k]);
            leafOrder.resize(mark);
            distrust.insert(f);
            return leave(f,nested);
        }
        inProgress.erase(f);
        return leaves[f] = out;
    }
    vector<int> leafOrder;
    set<int> inProgress, recursed, distrust;
    bool assume(int f) { inProgress.insert(f); return !distrust.count(f); }
    // A stack pointer reloaded from a frame pointer: the words above it are
    // unknown, but the first POPs restore registers and the next word is
    // the return address. Treat whatever RET finds as the return address.
    void lostFrame(State &s, Word sp0, Word ra) {
        for (int k = -32; k <= 0; k += 2) {
            s.mem[plus(sp0,k)] = val.lo(ra);
            s.mem[plus(sp0,k+1)] = val.hi(ra);
        }
        s.sp = plus(sp0,-16);
    }

    // Mark the instructions that are certainly code: those reached from the
    // start of the program through branches and calls whose return is known.
    // A path that runs into text shows that a CALL on the way never returns.
    // Stop at that CALL and start over.
    void prove() {
        noReturn.clear();
        while (!tryProve()) for (auto &x : items) x.solid = x.tight = false;
    }
    set<int> noReturn;                          // CALL items
    bool tryProve() {
        val = Values();
        leaves.clear(); leafOrder.clear(); inProgress.clear(); recursed.clear(); distrust.clear();
        trustStack = true;
        vector<int> work;
        map<int,int> parent;
        int from = -1;
        bool failed = false;
        auto visit = [&](int i) {
            if (i < 0 || i >= int(items.size()) || items[i].solid) return;
            if (text(items[i].pc)) {
                for (int k = from; k >= 0 && !failed; k = parent[k])
                    if (items[k].op.name == "call") failed = noReturn.insert(k).second;
                return;
            }
            items[i].solid = true;
            parent[i] = from;
            work.push_back(i);
        };
        auto find = [&](int pc) { auto it = at.find(pc); return it == at.end() ? -1 : it->second; };
        // A program may overwrite its first jump, which is then listed as data.
        if (items[0].pc == origin) visit(0);
        else if (startJump >= 0) visit(find(startJump));
        while (!work.empty() && !failed) {
            int i = from = work.back();
            work.pop_back();
            const Item &x = items[i];
            const Op &o = x.op;
            int follow = o.name == "call" ? find(x.pc+o.size) : resume(x.pc+o.size);
            if (o.name == "call") {
                int f = find(o.y.v);
                visit(f);
                if (endsProgram(i,f)) continue;
                items[i].tight = true;
                if (noReturn.count(i)) continue;
                if (f < 0) { if (outside(o.y.v)) { items[i].tight = false; visit(follow); } continue; }
                const Leave &l = leave(f);
                if (!l.ok && l.reads && covered[(x.pc+3)&65535]) {
                    auto it = at.upper_bound(x.pc);
                    if (it != at.end()) visit(it->second);
                }
                if (!l.ok) continue;
                if (l.blind) hidden = true;
                if (l.indirect || l.offsets.count(0) || !o.cond.empty()) { items[i].tight = false; visit(follow); }
                for (int k : l.offsets) if (k) visit(find(x.pc+3+k));
                continue;
            }
            if (!o.target.empty()) visit(resume(o.y.v));
            if (!o.control || o.name == "djnz" || !o.cond.empty()) if (o.name != "rst") visit(follow);
        }
        trustStack = false;
        return !failed;
    }
    // BDOS function 0, called directly or through a short wrapper.
    bool endsProgram(int i, int f) const {
        const Op *c = i ? &items[i-1].op : nullptr;
        if (!c || items[i-1].pc+c->size != items[i].pc || (c->text != "ld c,000h" && c->text != "ld bc,00000h")) return false;
        if (items[i].op.y.v == 5) return true;
        for (int k = f; k >= 0 && k < f+8 && k < int(items.size()); ++k) {
            const Op &o = items[k].op;
            if ((o.name == "call" || o.name == "jp") && o.cond.empty() && o.y.v == 5) return true;
            if (o.control || o.opaque || (o.mw & z80::RC)) break;
        }
        return false;
    }
    // Six letters or spaces in a row are taken for text. Real code that
    // looks like that is only left alone.
    bool text(int pc) const {
        auto letter = [&](int a) {
            if (a < origin || a >= limit || a >= int(image.size())) return false;
            int b = image[a] & 0xdf;
            return image[a] == ' ' || (b >= 'A' && b <= 'Z');
        };
        if (!letter(pc)) return false;
        int a = pc, b = pc+1;
        while (letter(a-1)) --a;
        while (letter(b)) ++b;
        return b-a >= 6;
    }

    // The BDOS, the BIOS or code copied elsewhere, called like any routine.
    bool outside(int a) const { return a < origin || a >= limit; }
    int limit = 65536;
    bool hidden = false;                        // the program hides its code
    int startJump = -1;
    Bytes image;
    vector<bool> covered;                       // listed as data
    // An instruction whose operand the program patches is listed as data.
    // Step over it to the code that follows.
    int resume(int pc) {
        for (int n = 0; n < 4 && pc < limit; ++n) {
            auto it = at.find(pc);
            if (it != at.end()) return it->second;
            if (!covered[pc]) return -1;
            Ins ins = decode(image,pc);
            if (ins.text.empty() || ins.stop || ins.target >= 0 || ins.size < 2) return -1;
            pc += ins.size;
        }
        return -1;
    }
    bool read(bool fresh) {
        items.clear(); at.clear(); labelPC.clear(); blocks.clear();
        vector<pair<int,int>> data;   // address and byte
        vector<pair<int,int>> labelLines;
        map<string,int> refs;
        int pc = origin;
        bool afterData = true;
        for (size_t i = 0; i < src.size(); ++i) {
            const string &s = src[i];
            if (s.empty() || s[0] == ';') continue;
            if (s[0] != '\t') {
                string name = s.substr(0,s.find(':'));
                if (fresh && name.size() == 5 && name[0] == 'L' &&
                    name.find_first_not_of("0123456789ABCDEF",1) == string::npos &&
                    stoi(name.substr(1),nullptr,16) != pc) return false;
                labelPC[name] = pc;
                labelLines.push_back({pc,int(i)});
                continue;
            }
            auto p = s.find("\t;");
            if (fresh && p != string::npos && s.size() == p+6 && stoi(s.substr(p+2),nullptr,16) != pc)
                return false;
            string t = strip(s).substr(1);
            if (t == ".z80" || t == "aseg" || t.rfind("org",0) == 0 || t == "end") { afterData = true; continue; }
            if (t.rfind("db ",0) == 0) {
                for (size_t q = 3; q < t.size(); q += 5) data.push_back({pc++,stoi(t.substr(q,4),nullptr,16)});
                afterData = true;
                continue;
            }
            Item it;
            if (!z80::parse(t,it.op)) return false;
            it.pc = pc;
            it.line = i;
            auto ran = s.find("\t;ran ");      // counts this pass left on lines it moved
            if (ran != string::npos) {
                char *end;
                it.runs = strtod(s.c_str()+ran+6,&end);
                if (string(end).rfind(" took ",0) == 0) it.taken = strtod(end+6,nullptr);
            }
            if (afterData) it.split = it.pin = it.open = it.afterData = true;
            afterData = false;
            at[pc] = int(items.size());
            items.push_back(it);
            pc += it.op.size;
        }
        int n = int(items.size());
        if (!n) return false;
        auto mark = [&](int addr, bool pin, bool open) {
            auto it = at.find(addr);
            if (it == at.end()) return -1;
            Item &x = items[it->second];
            x.split = true;
            x.pin |= pin;
            x.open |= open;
            return it->second;
        };
        // Branches. Rules of the other passes may use a numeric address.
        for (auto &x : items) {
            Op &o = x.op;
            if (o.target.empty()) continue;
            int addr;
            if (o.target[0] == '0') addr = stoi(o.target,nullptr,16);
            else {
                auto l = labelPC.find(o.target);
                if (l == labelPC.end()) return false;
                addr = l->second;
            }
            o.y.v = addr;             // unused by branches: the target address
            ++refs[hex4(addr)];
            mark(addr,o.name == "call",false);
        }
        // Constants that may be entry points, and code read as data.
        for (auto &x : items) {
            const Op &o = x.op;
            if (o.name == "ld" && o.x.k == Arg::Pair && o.y.k == Arg::Imm) mark(o.y.v,true,true);
            for (const Arg *g : {&o.x,&o.y})
                if (g->k == Arg::Abs) for (int k : {0,1}) {
                    auto it = at.upper_bound(g->v+k);
                    if (it == at.begin()) continue;
                    --it;
                    Item &y = items[it->second];
                    if (g->v+k < y.pc+y.op.size) { y.freeze = true; mark(y.pc,true,true); }
                }
        }
        startJump = data.size() > 2 && data[0].first == origin && data[0].second == 0xc3 ? data[1].second+256*data[2].second : -1;
        limit = pc;
        image.assign(65536+4,0);
        covered.assign(65536+4,false);
        for (const auto &d : data) { image[d.first&65535] = uint8_t(d.second); covered[d.first&65535] = true; }
        for (const auto &x : items) {
            Bytes b;
            if (!encode(x.op,x.pc,b)) return false;
            copy(b.begin(),b.end(),image.begin()+x.pc);
        }
        prove();
        if (hidden) return false;
        // Any word in data, or in code that was not proven to be code, may
        // be the address of an entry.
        for (const auto &x : items) {
            if (x.solid) continue;
            Bytes b;
            if (!encode(x.op,x.pc,b)) return false;
            for (size_t k = 0; k < b.size(); ++k) data.push_back({x.pc+int(k),b[k]});
        }
        sort(data.begin(),data.end());
        for (size_t i = 0; i+1 < data.size(); ++i)
            if (data[i+1].first == data[i].first+1) mark(data[i].second+256*data[i+1].second,true,true);
        // Relative jumps from unproven bytes.
        for (size_t i = 0; i+1 < data.size(); ++i) {
            int op = data[i].second;
            if ((op == 0x10 || op == 0x18 || (op & 0xe7) == 0x20) && data[i+1].first == data[i].first+1)
                mark(data[i].first+2+int8_t(data[i+1].second),true,true);
        }
        for (auto &x : items) if (!x.solid) x.freeze = true;
        // The bytes after a CALL that isn't known to return there may be
        // its arguments, even if they are listed as instructions.
        for (int i = 0; i+1 < n; ++i) if (items[i].tight) items[i+1].split = items[i+1].pin = items[i+1].open = true;
        // A label without a direct branch was found indirectly, for instance
        // as the place where a helper returns after skipping some bytes.
        // Keep the distance to a CALL just before it.
        for (auto &l : labelLines) {
            if (refs.count(hex4(l.first))) continue;
            int k = mark(l.first,true,true);
            if (k < 0) continue;
            for (int j = k-1; j >= 0 && items[j].pc+items[j].op.size == items[j+1].pc && l.first-items[j].pc <= 12; --j) {
                if (items[j].op.name != "call") continue;
                items[j+1].split = items[j+1].pin = true;
                for (int m = j+1; m < k; ++m) items[m].freeze = true;
                break;
            }
        }
        // Code that a block move copies elsewhere keeps its bytes.
        for (int i = 0; i < n; ++i) {
            const string &m = items[i].op.text;
            if (m != "ldir" && m != "lddr") continue;
            int from = -1, count = -1;
            for (int j = i-1; j >= 0 && j >= i-10 && !items[j].op.control; --j) {
                const Op &o = items[j].op;
                if (o.name != "ld" || o.x.k != Arg::Pair || o.y.k != Arg::Imm) continue;
                if (o.x.r != z80::pBC && from < 0 && at.count(o.y.v)) from = o.y.v;
                if (o.x.r == z80::pBC && count < 0) count = o.y.v;
            }
            if (from < 0) continue;
            int lo = m == "ldir" ? from : count < 0 ? 0 : from-count, hi = m == "ldir" ? (count < 0 ? 65536 : from+count) : from+1;
            for (auto it = at.lower_bound(lo); it != at.end() && it->first < hi; ++it) items[it->second].freeze = true;
        }
        for (int i = 0; i < n; ++i) {
            const Op &o = items[i].op;
            if (i+1 < n && o.control) items[i+1].split = true;
            // A table of jumps may be indexed by address.
            if (i && o.name == "jp" && o.cond.empty() && items[i-1].op.name == "jp" && items[i-1].op.cond.empty())
                items[i].freeze = items[i-1].freeze = items[i].split = items[i].pin = true;
        }

        // Blocks.
        map<int,int> blockAt;
        for (int i = 0; i < n; ++i) {
            Item &x = items[i];
            bool joined = i && !items[i-1].tight && items[i-1].pc+items[i-1].op.size == x.pc && !(x.pin && x.open && gap(items[i-1].line,x.line));
            if (!i || x.split || !joined) {
                if (!blocks.empty()) {
                    Block &p = blocks.back();
                    if (!joined) p.dataNext = p.term != Jump && p.term != Ret && p.term != Stop;
                    else if (p.term != Jump && p.term != Ret && p.term != Stop) p.next = int(blocks.size());
                }
                Block b;
                b.pc = x.pc;
                b.line = x.line;
                while (b.line > 0 && !src[b.line-1].empty() && src[b.line-1][0] != '\t') --b.line;
                for (size_t k = b.line; k < x.line; ++k)
                    if (src[k][0] != ';') b.labels.push_back(src[k].substr(0,src[k].find(':')));
                b.pinned = x.pin;
                b.open = x.open;
                blockAt[x.pc] = int(blocks.size());
                blocks.push_back(b);
            }
            Block &b = blocks.back();
            b.frozen |= x.freeze;
            if (b.size == 0) b.runs = x.runs;
            b.size += x.op.size;
            b.last = x.line;
            const Op &o = x.op;
            if (!o.control) { b.ops.push_back(o); continue; }
            b.end = o;
            if (x.runs > 0) b.p = x.taken/x.runs;
            if (o.name == "djnz") b.term = Djnz;
            else if (o.text == "ret") b.term = Ret;
            else if (o.name == "ret") b.term = CondRet;
            else if (o.target.empty()) b.term = Stop;
            else b.term = o.cond.empty() ? Jump : Cond;
        }
        if (!blocks.empty()) {
            Block &p = blocks.back();
            p.dataNext = p.term != Jump && p.term != Ret && p.term != Stop;
        }
        auto find = [&](const Op &o) {
            auto it = blockAt.find(o.y.v);
            return it == blockAt.end() ? -1 : it->second;
        };
        vector<int> preds(blocks.size());
        for (auto &b : blocks) {
            if (b.term == Jump || b.term == Cond || b.term == Djnz) b.target = find(b.end);
            if (b.target >= 0) ++preds[b.target];
            if (b.next >= 0) ++preds[b.next];
            for (auto &o : b.ops) if (o.name == "call") o.callee = find(o);
        }
        if (!profile.empty()) {
            double all = 0, odd = 0;
            for (auto &b : blocks) if (b.runs < 0) {
                bool exact = count(b);
                all += b.runs*b.size;
                if (!exact) odd += b.runs*b.size;
            }
            if (fresh && (all <= 0 || odd > 0.02*all))
                cerr << "warning: " << int(all > 0 ? 100*odd/all : 100) << "% of the profile does not match."
                        " Profile the -O2 build of this program.\n";
        }
        // Charge a call for the whole trip, so inlining shows its gain.
        for (auto &b : blocks) for (auto &o : b.ops)
            if (const Ops *l = leaf(o)) o.cycles = 27+cost(*l);
        for (size_t i = 0; i < blocks.size(); ++i) {
            if (!preds[i] && !blocks[i].pinned) blocks[i].pinned = blocks[i].open = true;
            if (!i) blocks[i].pinned = blocks[i].open = true;
        }
        // A branch from another range also fixes its target. That splits
        // the target's range, so repeat until nothing changes.
        for (bool again = true; again;) {
            again = false;
            vector<int> range(blocks.size());
            for (size_t i = 1; i < blocks.size(); ++i) range[i] = blocks[i].pinned ? int(i) : range[i-1];
            for (size_t i = 0; i < blocks.size(); ++i) {
                int t = blocks[i].target;
                if (t >= 0 && !blocks[t].pinned && range[t] != range[i]) blocks[t].pinned = again = true;
            }
        }
        loops();
        return true;
    }

    // True if data or a directive lies between two instruction lines.
    bool gap(size_t a, size_t b) const {
        for (size_t i = a+1; i < b; ++i) if (!src[i].empty() && src[i][0] == '\t') return true;
        return false;
    }

    // Nesting depth, from the branches and not from the order of the code. A
    // loop is a set of blocks that can all reach each other. Without the
    // branches back to where it is entered, what is left are inner loops.
    // A jump back into the middle of a loop doesn't make another one.
    void loops() {
        int n = int(blocks.size());
        vector<vector<int>> succ(n), pred(n);
        vector<char> entry(n), head(n);
        for (int i = 0; i < n; ++i) {
            const Block &b = blocks[i];
            if (b.open) entry[i] = 1;
            for (const auto &o : b.ops) if (o.name == "call" && o.callee >= 0) entry[o.callee] = 1;
            for (int j : {b.next,b.target}) if (j >= 0) { succ[i].push_back(j); pred[j].push_back(i); }
        }
        vector<int> part(n), group(n,-1);       // set being divided, and the loop found in it
        vector<vector<int>> work(1);
        for (int i = 0; i < n; ++i) work[0].push_back(i);
        int parts = 0, groups = 0;
        while (!work.empty()) {
            vector<int> nodes = move(work.back());
            work.pop_back();
            ++parts;
            for (int i : nodes) { part[i] = parts; group[i] = -1; }
            // Order the blocks by when a depth-first walk leaves them, then
            // walk backwards from the last one left.
            vector<int> order;
            vector<char> seen(n);
            for (int root : nodes) {
                if (seen[root]) continue;
                vector<pair<int,size_t>> stack{{root,0}};
                seen[root] = 1;
                while (!stack.empty()) {
                    int i = stack.back().first;
                    if (stack.back().second == succ[i].size()) { order.push_back(i); stack.pop_back(); continue; }
                    int j = succ[i][stack.back().second++];
                    if (part[j] != parts || head[j] || seen[j]) continue;
                    seen[j] = 1;
                    stack.push_back({j,0});
                }
            }
            for (size_t k = order.size(); k--;) {
                if (group[order[k]] >= 0) continue;
                vector<int> found{order[k]};
                group[order[k]] = ++groups;
                bool self = false;
                for (size_t q = 0; q < found.size(); ++q) {
                    int i = found[q];
                    if (head[i]) continue;
                    for (int j : pred[i]) {
                        if (part[j] != parts) continue;
                        self |= j == i;
                        if (group[j] < 0) { group[j] = groups; found.push_back(j); }
                    }
                }
                if (found.size() == 1 && !self) continue;
                if (found.size() < 200) for (int i : found) ++blocks[i].depth;
                bool any = false;
                for (int i : found) {
                    bool in = entry[i];
                    for (int j : pred[i]) in |= part[j] != parts || group[j] != groups;
                    if (in) head[i] = any = true;
                }
                if (!any) head[*min_element(found.begin(),found.end())] = true;
                sort(found.begin(),found.end());
                work.push_back(found);
            }
        }
    }

    // Look up a block. An earlier pass may have rewritten it since the
    // profile was taken. Then the counts give its rough weight, and its
    // branch stays unknown.
    bool count(Block &b) const {
        b.runs = 0;
        b.p = -1;
        int pc = b.pc;
        bool exact = true;
        const Count *last = nullptr;
        auto see = [&](const Op &o) {
            auto it = profile.find(pc);
            last = it == profile.end() ? nullptr : &it->second;
            exact = exact && last && last->text.substr(0,last->text.find(' ')) == o.name;
            pc += o.size;
        };
        for (const auto &o : b.ops) see(o);
        if (b.term != Fall) see(b.end);
        int n = 0;
        for (auto it = profile.lower_bound(b.pc); it != profile.end() && it->first < b.pc+b.size; ++it, ++n)
            b.runs = max(b.runs,it->second.runs);
        exact = exact && n == int(b.ops.size())+(b.term != Fall);
        if (!exact || !last || last->runs <= 0) return exact || !n;
        if (b.term == Djnz) b.p = last->taken/last->runs;
        if (b.term != Cond && b.term != CondRet) return true;
        // The same condition, or the opposite one after a branch inversion.
        string t = last->text.substr(b.end.name.size());
        t = t.substr(0,t.find(','));
        t.erase(remove(t.begin(),t.end(),' '),t.end());
        double p = last->taken/last->runs;
        if (t == b.end.cond) b.p = p;
        else if (z80::isCond(t) && inverse(t) == b.end.cond) b.p = 1-p;
        return true;
    }
    // How often a block runs. Without a profile, or for code it did not
    // reach, estimate from the loop nesting.
    double weight(int i) const {
        static const double w[] = {1,8,64,512,4096};
        double guess = w[min(blocks[i].depth,4)];
        return profile.empty() ? guess : blocks[i].runs+0.02*guess;
    }
    bool known(int i) const { return blocks[i].runs > 0 && blocks[i].p >= 0; }
    double taken(int i) const {
        const Block &b = blocks[i];
        if (known(i)) return b.p;
        if (b.term == Djnz) return 0.9;
        int t = b.target, f = b.next;
        if (b.term == CondRet) return b.depth ? 0.1 : 0.4;
        if (t < 0 || f < 0) return 0.5;
        if (t <= i && f > i && blocks[f].depth < b.depth) return 0.9;
        int dt = blocks[t].depth, df = blocks[f].depth;
        if (dt < b.depth && df >= b.depth) return 0.1;
        if (df < b.depth && dt >= b.depth) return 0.9;
        return 0.5;
    }

    // ---- Liveness ------------------------------------------------------

    // For each block, use = registers read before they are written, whatever
    // the caller does; pass = registers that reach a return unwritten, so
    // they are live here if they are live after the call.
    vector<int> use, pass, exits, writes;
    vector<char> stores, unclean, balanced, ret, opaqueCall;

    void callEffects(Op &o, int next) const {
        if (o.name != "call") return;
        int a = o.y.v, f = o.callee;
        if (f < 0 || opaqueCall[f]) {
            // The BDOS and BIOS take registers but no flags.
            bool bdos = a == 5;
            o.rd = bdos ? z80::REGS : z80::ALL;
            o.wr = 0;
            o.mw = z80::ALL;
            o.store = true;
            return;
        }
        o.rd = use[f] | z80::condMask(o.cond);
        o.wr = o.cond.empty() ? z80::ALL & ~pass[f] : 0;
        o.mw = writes[f];
        o.store = stores[f];
        if (next) return;
    }

    int transfer(const Ops &ops, int live) const {
        for (size_t i = ops.size(); i-- > 0;) live = ops[i].rd | (live & ~ops[i].wr);
        return live;
    }

    void summaries() {
        size_t n = blocks.size();
        use.assign(n,0); pass.assign(n,0); writes.assign(n,0); exits.assign(n,0);
        stores.assign(n,0); unclean.assign(n,0); balanced.assign(n,1); ret.assign(n,0);
        // A routine that may continue anywhere has unknown effects.
        opaqueCall.assign(n,0);
        for (const auto &b : blocks) for (const auto &o : b.ops) if (o.name == "call" && o.callee >= 0) {
            const Leave &l = leave(at[blocks[o.callee].pc]);
            opaqueCall[o.callee] = !l.ok || l.indirect;
        }
        // What each routine may write, and whether it looks at its caller's
        // stack. Both only grow.
        for (bool again = true; again;) {
            again = false;
            for (size_t i = n; i-- > 0;) {
                const Block &b = blocks[i];
                int w = 0;
                bool s = false, u = false;
                auto from = [&](int j) {
                    if (j < 0) { w = z80::ALL; s = u = true; return; }
                    w |= writes[j]; s = s || stores[j]; u = u || unclean[j];
                };
                for (const auto &o : b.ops) {
                    if (o.name == "call") {
                        if (o.callee < 0 && o.y.v == 5) { w = z80::ALL; s = true; }
                        else from(o.callee >= 0 && opaqueCall[o.callee] ? -1 : o.callee);
                        continue;
                    }
                    w |= o.mw;
                    s |= o.store && o.name != "push";
                    if (o.name == "rst") { w = z80::ALL; s = u = true; }
                    // Any other use of SP may reach the caller's frame.
                    u |= (o.x.k == Arg::Pair && o.x.r == z80::pSP) || (o.y.k == Arg::Pair && o.y.r == z80::pSP) ||
                         (o.x.k == Arg::Ind && o.x.r == z80::pSP);
                }
                if (b.term == Stop || b.dataNext) from(-1);
                if (b.term == Djnz) w |= z80::RB;
                if (b.term == Jump || b.term == Cond || b.term == Djnz) from(b.target);
                if (b.next >= 0) from(b.next);
                if (w != writes[i] || s != bool(stores[i]) || u != bool(unclean[i])) {
                    writes[i] = w; stores[i] = s; unclean[i] = u;
                    again = true;
                }
            }
        }
        // Stack depth at each return, from every entry. A routine that pops
        // or pushes its return address does not simply return to its caller.
        for (bool again = true; again;) {
            again = false;
            for (size_t f = 0; f < n; ++f) {
                if (!blocks[f].pinned) continue;
                int worst = walkStack(int(f));
                if (worst && balanced[f]) { balanced[f] = 0; again = true; }
            }
        }
        for (auto &b : blocks) for (auto &o : b.ops) callEffects(o,0);
        for (bool again = true; again;) {
            again = false;
            for (size_t i = n; i-- > 0;) {
                Block &b = blocks[i];
                for (auto &o : b.ops) callEffects(o,0);
                int g = 0, p = 0;
                auto edge = [&](int j) {
                    if (j < 0) { g = z80::ALL; return; }
                    g |= use[j]; p |= pass[j];
                };
                if (b.term == Stop || b.dataNext) edge(-1);
                if (b.term == Ret || b.term == CondRet) {
                    g |= ret[i] == 2 ? z80::ALL : ret[i] == 1 ? z80::REGS : 0;
                    p |= z80::ALL;
                }
                if (b.term == Jump || b.term == Cond || b.term == Djnz) edge(b.target);
                if (b.next >= 0) edge(b.next);
                if (b.term == Djnz) { g = z80::RB | g; }
                else if (b.term != Fall && b.term != Jump) g |= z80::condMask(b.end.cond);
                for (size_t k = b.ops.size(); k-- > 0;) {
                    const Op &o = b.ops[k];
                    g = o.rd | (g & ~o.wr);
                    p &= ~o.wr;
                }
                if (g != use[i] || p != pass[i]) { use[i] = g; pass[i] = p; again = true; }
            }
        }
        // What callers may read after each return. Registers always count;
        // flags only if some known caller uses them, or a caller may be hidden.
        for (size_t i = 0; i < n; ++i) if (blocks[i].open) exits[i] = z80::ALL;
        for (bool again = true; again;) {
            again = false;
            auto grow = [&](int j, int m) {
                if (j >= 0 && (m & ~exits[j])) { exits[j] |= m; again = true; }
            };
            for (size_t i = 0; i < n; ++i) {
                const Block &b = blocks[i];
                grow(b.next,exits[i]);
                if (b.term == Jump || b.term == Cond || b.term == Djnz) grow(b.target,exits[i]);
                int live = liveEnd(int(i));
                for (size_t k = b.ops.size(); k-- > 0;) {
                    const Op &o = b.ops[k];
                    if (o.name == "call") grow(o.callee,(k+1 == b.ops.size() && b.dataNext) || opaqueCall[max(o.callee,0)] ? z80::ALL : live);
                    live = o.rd | (live & ~o.wr);
                }
            }
        }
    }

    // 0: every return finds the entry depth. 1: SP was reloaded, as when a
    // frame is dropped. 2: a return may go somewhere other than the caller.
    int walkStack(int f) {
        struct At { int depth, low; bool lost; };
        map<int,At> seen;
        vector<int> work{f};
        seen[f] = {0,0,false};
        int worst = 0;
        while (!work.empty()) {
            int i = work.back();
            work.pop_back();
            At a = seen[i];
            const Block &b = blocks[i];
            for (const auto &o : b.ops) {
                if (o.name == "push") a.depth += 2;
                else if (o.name == "pop") a.depth -= 2;
                else if (o.name == "ld" && o.x.k == Arg::Pair && o.x.r == z80::pSP) { a.depth = 0; a.lost = true; }
                else if (o.stack && o.x.k == Arg::Pair && o.x.r == z80::pSP) a.depth += o.name == "inc" ? -1 : 1;
                else if (o.name == "ex" && o.x.k == Arg::Ind && !a.lost && a.depth < 2) a.low = -2;
                else if (o.name == "call" && (o.callee < 0 ? o.y.v != 5 : !balanced[o.callee])) { a.depth = 0; a.lost = true; }
                if (!a.lost) a.low = min(a.low,a.depth);
            }
            if (b.term == Ret || b.term == CondRet) {
                int k = a.low < 0 || a.depth > 0 ? 2 : a.lost ? 1 : a.depth ? 2 : 0;
                ret[i] = char(max<int>(ret[i],k));
                worst = max(worst,k);
            }
            if (b.term == Stop || b.dataNext) worst = 2;
            for (int j : {b.next,b.target}) {
                if (j < 0) continue;
                auto s = seen.find(j);
                if (s == seen.end()) { seen[j] = a; work.push_back(j); continue; }
                At &t = s->second, m{t.depth,min(t.low,a.low),t.lost || a.lost};
                if (t.depth != a.depth && !m.lost) { m.lost = true; m.depth = max(t.depth,a.depth); }
                else m.depth = max(t.depth,a.depth);
                if (m.depth > 64) return 2;
                if (m.depth != t.depth || m.low != t.low || m.lost != t.lost) { t = m; work.push_back(j); }
            }
        }
        return worst;
    }

    int liveIn(int j) const { return j < 0 ? z80::ALL : use[j] | (pass[j] & exits[j]); }

    int liveEnd(int i) const {
        const Block &b = blocks[i];
        int live = 0;
        if (b.term == Stop || b.dataNext) live = z80::ALL;
        if (b.term == Ret || b.term == CondRet)
            live |= z80::REGS | (ret[i] == 2 ? z80::ALL : exits[i]);
        if (b.term == Jump || b.term == Cond || b.term == Djnz) live |= liveIn(b.target);
        if (b.next >= 0) live |= liveIn(b.next);
        if (b.term == Djnz) live |= z80::RB;
        if (b.term == Cond || b.term == CondRet) live |= z80::condMask(b.end.cond);
        return live;
    }

    // ---- Symbolic values -------------------------------------------------

    static constexpr int bits[8] = {1,2,4,8,16,32,0,128};

    Word get(const State &s, int p) {
        using namespace z80;
        return p == pSP ? s.sp : p == pIX ? s.ix : p == pIY ? s.iy : val.pair(s.r[2*p],s.r[2*p+1]);
    }
    void put(State &s, int p, Word w) {
        using namespace z80;
        if (p == pSP) s.sp = w;
        else if (p == pIX) s.ix = w;
        else if (p == pIY) s.iy = w;
        else { s.r[2*p] = val.hi(w); s.r[2*p+1] = val.lo(w); }
    }
    static Word plus(Word w, int d) { return {w.base,(w.offset+d)&65535}; }
    Word address(const State &s, const Arg &a) {
        return a.k == Arg::Abs ? Word{0,a.v} : plus(get(s,a.r),a.k == Arg::Idx ? a.v : 0);
    }
    bool readReturn = false;                    // read through the return address
    int loadByte(State &s, Word a) {
        if (trustStack && a.base == raBase) readReturn = true;
        auto it = s.mem.find(a);
        if (it != s.mem.end()) return it->second;
        return s.mem[a] = val.fresh();
    }
    // Pushes only touch the area below SP, where nothing else is kept.
    // Fixed addresses are never in the stack. Anything else may overlap.
    void storeByte(State &s, Word a, int v, bool push = false) {
        for (auto it = s.mem.begin(); it != s.mem.end();) {
            Word k = it->first;
            bool apart = k.base == a.base ? k.offset != a.offset : (trustStack && a.base && (k.base == s.sp.base || returnByte(it->second))) ||
                         push || (!a.base && k.base == s.sp.base) || (!k.base && a.base == s.sp.base);
            it = apart ? next(it) : s.mem.erase(it);
        }
        s.mem[a] = v;
    }

    void step(State &s, const Op &o) {
        using namespace z80;
        const string &n = o.name;
        if (n == "nop") return;
        if (o.opaque) {
            for (int i = 0; i < 8; ++i) if (o.mw & bits[i]) s.r[i] = val.fresh();
            if (o.mw & IX) s.ix = val.unknown();
            if (o.mw & IY) s.iy = val.unknown();
            if (o.mw & CF) s.cf = val.fresh();
            bool call = n == "call" || n == "rst";
            if (o.store) for (auto it = s.mem.begin(); it != s.mem.end();)
                it = trustStack && (it->first.base == s.sp.base || returnByte(it->second)) ? next(it) : s.mem.erase(it);
            if (call && !(o.callee >= 0 && balanced[o.callee])) { s.sp = val.unknown(); if (!trustStack) s.mem.clear(); }
            else if (call) for (auto it = s.mem.begin(); it != s.mem.end();)
                it = it->first.base == s.sp.base && int16_t(it->first.offset-s.sp.offset) < 0 ? s.mem.erase(it) : next(it);
            return;
        }
        auto byte = [&](const Arg &a) {
            return a.k == Arg::Reg ? s.r[a.r] : a.k == Arg::Imm ? a.v & 255 : loadByte(s,address(s,a));
        };
        auto set = [&](const Arg &a, int v) {
            if (a.k == Arg::Reg) s.r[a.r] = v;
            else storeByte(s,address(s,a),v);
        };
        const Arg &x = o.x, &y = o.y;
        if (n == "ld") {
            if (x.k == Arg::Pair) {
                Word w = y.k == Arg::Imm ? Word{0,y.v} : y.k == Arg::Pair ? get(s,y.r) :
                         val.pair(loadByte(s,{0,(y.v+1)&65535}),loadByte(s,{0,y.v}));
                put(s,x.r,w);
                if (x.r == pSP) s.mem.clear();
            } else if (y.k == Arg::Pair) {
                Word w = get(s,y.r);
                storeByte(s,{0,x.v},val.lo(w));
                storeByte(s,{0,(x.v+1)&65535},val.hi(w));
            } else set(x,byte(y));
            return;
        }
        if (n == "push") {
            s.sp = plus(s.sp,-2);
            Word w = x.r == pAF ? Word{0,0} : get(s,x.r);
            storeByte(s,s.sp,x.r == pAF ? val.fresh() : val.lo(w),true);
            storeByte(s,plus(s.sp,1),x.r == pAF ? s.r[rA] : val.hi(w),true);
            return;
        }
        if (n == "pop") {
            int l = loadByte(s,s.sp), h = loadByte(s,plus(s.sp,1));
            s.mem.erase(s.sp); s.mem.erase(plus(s.sp,1));
            s.sp = plus(s.sp,2);
            if (x.r == pAF) { s.r[rA] = h; s.cf = val.fresh(); }
            else put(s,x.r,val.pair(h,l));
            return;
        }
        if (n == "ex") {
            if (x.k == Arg::Pair) { swap(s.r[rD],s.r[rH]); swap(s.r[rE],s.r[rL]); return; }
            Word w = get(s,y.r);
            int l = loadByte(s,s.sp), h = loadByte(s,plus(s.sp,1));
            storeByte(s,s.sp,val.lo(w),true); storeByte(s,plus(s.sp,1),val.hi(w),true);
            put(s,y.r,val.pair(h,l));
            return;
        }
        if (x.k == Arg::Pair) {
            if (n == "inc" || n == "dec") { put(s,x.r,plus(get(s,x.r),n == "inc" ? 1 : -1)); return; }
            Word a = get(s,x.r), b = get(s,y.r);
            if (n == "add") {
                put(s,x.r,val.add(a,b));
                s.cf = !a.base && !b.base ? (a.offset+b.offset)>>16 : val.fresh();
            } else { put(s,x.r,val.unknown()); s.cf = val.fresh(); }
            return;
        }
        static const map<string,int> code = {{"inc",10},{"dec",11},{"add",12},{"adc",13},{"sub",14},{"sbc",15},
            {"and",16},{"or",17},{"xor",18},{"cp",19},{"neg",20},{"cpl",21},{"rla",22},{"rra",23},{"rlca",24},
            {"rrca",25},{"rl",26},{"rr",27},{"rlc",28},{"rrc",29},{"sla",30},{"sra",31},{"srl",32},{"set",33},{"res",34}};
        if (n == "scf") { s.cf = 1; return; }
        if (n == "ccf") { s.cf = s.cf < 2 ? 1-s.cf : val.fresh(); return; }
        if (n == "bit") { byte(y); return; }
        int c = code.at(n);
        if (n == "inc" || n == "dec") {
            int v = byte(x);
            set(x,v < 256 ? (v+(n == "inc" ? 1 : 255))&255 : val.intern(Expr,c,v,0));
            return;
        }
        if (c >= 12 && c <= 19) {
            int a = s.r[rA], b = byte(y), k = n == "adc" || n == "sbc" ? s.cf : 0;
            if (n == "cp") c = 14;
            bool same = a == b && a > 255;
            int v, cf;
            if (a < 256 && b < 256 && k < 2) {
                int t = c == 12 || c == 13 ? a+b+k : c == 14 || c == 15 ? a-b-k : c == 16 ? a&b : c == 17 ? a|b : a^b;
                v = t&255; cf = c < 16 && (t < 0 || t > 255);
            } else if (b == 0 && k == 0 && c != 16) { v = a; cf = 0; }
            else if (same && (c == 16 || c == 17)) { v = a; cf = 0; }
            else if (same && (c == 18 || c == 14)) { v = 0; cf = 0; }
            else if (b == 0 && c == 16) { v = 0; cf = 0; }
            else {
                v = k < 2 ? val.intern(Expr,(k ? 100 : 0)+(c == 13 ? 12 : c == 15 ? 14 : c),a,b) : val.fresh();
                cf = c >= 16 ? 0 : val.fresh();
            }
            if (n != "cp") s.r[rA] = v;
            s.cf = cf;
            return;
        }
        if (n == "set" || n == "res") { set(y,val.intern(Expr,c+10*x.v+100,byte(y),0)); return; }
        Arg acc;
        acc.k = Arg::Reg; acc.r = rA;
        const Arg &d = c < 26 ? acc : x;
        int v = byte(d);
        bool carry = n == "rla" || n == "rra" || n == "rl" || n == "rr";
        if (carry && s.cf == 0) { c = n[1] == 'l' ? 30 : 32; carry = false; }
        set(d,carry ? val.fresh() : val.intern(Expr,c,v,0));
        if (n != "cpl") s.cf = val.fresh();
    }

    // ---- Block rewriting ---------------------------------------------------

    static Op make(const string &text) {
        Op o;
        if (!z80::parse(text,o)) throw runtime_error("internal: "+text);
        return o;
    }
    static const string &reg(int r) {
        static const string n[] = {"b","c","d","e","h","l","(hl)","a"};
        return n[r];
    }
    static const string &pairName(int p) {
        static const string n[] = {"bc","de","hl","sp","af","ix","iy"};
        return n[p];
    }
    static string indexed(int p, int d) { return "("+pairName(p)+(d < 0 ? "" : "+")+to_string(d)+")"; }

    // Find a cheaper way to reach the values that a run of instructions
    // leaves in live registers. Work from the wanted values: copy them from
    // another register, step a nearby address, reload them from memory whose
    // address is at hand, or redo the last addition.
    struct Search {
        FlowPass &p;
        int want[8];                    // wanted byte value, or -1
        int liveFlags;
        int limit, bytes;               // cost to beat
        bool found = false;
        Ops best, now;
        int nodes = 0;
        void run(const State &s, int cycles, int size, int depth) {
            if (++nodes > 400) return;
            int miss = -1;
            for (int r : {z80::rH,z80::rL,z80::rD,z80::rE,z80::rB,z80::rC,z80::rA})
                if (want[r] >= 0 && s.r[r] != want[r]) { miss = r; break; }
            if (miss < 0) {
                if (cycles < limit || (cycles == limit && size < bytes)) {
                    found = true; best = now; limit = cycles; bytes = size;
                }
                return;
            }
            if (!depth) return;
            // Try every register that is wrong, since the order matters.
            for (int q = 0; q < 3; ++q) {
                int h = want[2*q], l = want[2*q+1];
                bool bh = h >= 0 && s.r[2*q] != h, bl = l >= 0 && s.r[2*q+1] != l;
                if (bh && bl) p.wordWays(*this,s,q,p.val.pair(h,l),cycles,size,depth);
                else if (bh || bl) {
                    int r = 2*q+(bl ? 1 : 0);
                    p.byteWays(*this,s,r,want[r],cycles,size,depth);
                    if (h >= 0 && l >= 0) p.wordWays(*this,s,q,p.val.pair(h,l),cycles,size,depth);
                }
            }
            if (want[z80::rA] >= 0 && s.r[z80::rA] != want[z80::rA])
                p.byteWays(*this,s,z80::rA,want[z80::rA],cycles,size,depth);
        }
        void go(const State &s, const Lines &text, int cycles, int size, int depth) {
            Ops ops;
            for (const auto &t : text) {
                const Op &o = p.cached(t);
                if (o.wr & liveFlags) return;
                cycles += o.cycles; size += o.size;
                ops.push_back(o);
            }
            if (cycles > limit || (cycles == limit && size >= bytes) || size > bytes) return;
            State t = s;
            for (const auto &o : ops) p.step(t,o);
            size_t n = now.size();
            now.insert(now.end(),ops.begin(),ops.end());
            run(t,cycles,size,depth-1);
            now.resize(n);
        }
    };
    map<string,Op> cache;
    const Op &cached(const string &t) {
        auto it = cache.find(t);
        return it != cache.end() ? it->second : cache[t] = make(t);
    }

    void byteWays(Search &q, const State &s, int r, int v, int cycles, int size, int depth) {
        using namespace z80;
        const string to = "ld "+reg(r)+",";
        for (int i = 0; i < 8; ++i)
            if (i != rM && i != r && s.r[i] == v) { q.go(s,{to+reg(i)},cycles,size,depth); break; }
        if (v < 256) {
            if (r == rA && !v) q.go(s,{"xor a"},cycles,size,depth);
            q.go(s,{to+byteVal(v)},cycles,size,depth);
            return;
        }
        for (const auto &m : s.mem) {
            if (m.second != v) continue;
            Word a = m.first, hl = get(s,pHL);
            if (hl == a) q.go(s,{to+"(hl)"},cycles,size,depth);
            else if (a.base == hl.base && a.offset == ((hl.offset+1)&65535)) q.go(s,{"inc hl",to+"(hl)"},cycles,size,depth);
            else if (a.base == hl.base && a.offset == ((hl.offset-1)&65535)) q.go(s,{"dec hl",to+"(hl)"},cycles,size,depth);
            else if (!a.base) {
                if (r == rA) q.go(s,{to+"("+wordVal(a.offset)+")"},cycles,size,depth);
                else q.go(s,{"ld hl,"+wordVal(a.offset),to+"(hl)"},cycles,size,depth);
            }
            if (r == rA) for (int p : {pBC,pDE}) if (get(s,p) == a) q.go(s,{to+"("+pairName(p)+")"},cycles,size,depth);
            for (int p : {pIX,pIY}) {
                Word i = get(s,p);
                int d = int16_t(a.offset-i.offset);
                if (i.base == a.base && d >= -128 && d < 128) q.go(s,{to+indexed(p,d)},cycles,size,depth);
            }
        }
    }

    void wordWays(Search &q, const State &s, int p, Word v, int cycles, int size, int depth) {
        using namespace z80;
        const string name = pairName(p), h = reg(2*p), l = reg(2*p+1);
        Word cur = get(s,p);
        int d = int16_t(v.offset-cur.offset);
        if (cur.base == v.base && d && abs(d) <= 4 && v.base)
            q.go(s,Lines(abs(d),(d > 0 ? "inc " : "dec ")+name),cycles,size,depth);
        else if (cur.base == v.base && d && abs(d) == 1)
            q.go(s,{(d > 0 ? "inc " : "dec ")+name},cycles,size,depth);
        for (int o : {pBC,pDE,pHL}) {
            Word w = get(s,o);
            if (o == p || w.base != v.base) continue;
            int e = int16_t(v.offset-w.offset);
            if (!e) q.go(s,{"ld "+h+","+reg(2*o),"ld "+l+","+reg(2*o+1)},cycles,size,depth);
            if (o != pBC && p != pBC && abs(e) <= 4) q.go(s,{"ex de,hl"},cycles,size,depth);
        }
        if (!v.base) {
            int a = v.offset;
            q.go(s,{"ld "+name+","+wordVal(a)},cycles,size,depth);
            if (s.r[2*p] == a>>8) q.go(s,{"ld "+l+","+byteVal(a&255)},cycles,size,depth);
            if (s.r[2*p+1] == (a&255)) q.go(s,{"ld "+h+","+byteVal(a>>8)},cycles,size,depth);
            return;
        }
        if (p == pHL) for (int o : {pBC,pDE,pSP}) {
            Word w = get(s,o);
            if (w.base != v.base) continue;
            q.go(s,{"ld hl,"+wordVal(v.offset-w.offset),"add hl,"+pairName(o)},cycles,size,depth);
        }
        if (p == pHL && cur.base == v.base && abs(d) > 4)
            for (int o : {pDE,pBC}) q.go(s,{"ld "+pairName(o)+","+wordVal(d),"add hl,"+pairName(o)},cycles,size,depth);
        if (p == pHL && val.bases[v.base][0] == Sum) {
            const auto b = val.bases[v.base];
            if (cur.base == b[1] || cur.base == b[2]) {
                int other = cur.base == b[1] ? b[2] : b[1];
                for (int o : {pBC,pDE,pHL}) {
                    Word w = get(s,o);
                    if (w.base == other && ((w.offset+cur.offset)&65535) == v.offset)
                        q.go(s,{"add hl,"+pairName(o)},cycles,size,depth);
                }
            }
        }
        if (p == pDE && val.bases[v.base][0] == Sum) {
            // The sum has to be formed in HL first.
            Word hl = get(s,pHL), de = get(s,pDE), bc = get(s,pBC);
            if (val.add(hl,de) == v) q.go(s,{"add hl,de","ex de,hl"},cycles,size,depth);
            else if (val.add(hl,bc) == v) q.go(s,{"add hl,bc","ex de,hl"},cycles,size,depth);
        }
        // Reload from memory.
        int lo = val.lo(v), hi = val.hi(v);
        for (const auto &m : s.mem) {
            if (m.second != lo) continue;
            Word a = m.first, a1 = plus(a,1);
            auto up = s.mem.find(a1);
            if (up == s.mem.end() || up->second != hi) continue;
            if (!a.base) { q.go(s,{"ld "+name+",("+wordVal(a.offset)+")"},cycles,size,depth); continue; }
            for (int i : {pIX,pIY}) {
                Word w = get(s,i);
                int e = int16_t(a.offset-w.offset);
                if (w.base == a.base && e >= -128 && e < 127)
                    q.go(s,{"ld "+l+","+indexed(i,e),"ld "+h+","+indexed(i,e+1)},cycles,size,depth);
            }
            Word hl = get(s,pHL);
            if (hl == a && p != pHL) q.go(s,{"ld "+l+",(hl)","inc hl","ld "+h+",(hl)"},cycles,size,depth);
            else if (hl == a) q.go(s,{"ld a,(hl)","inc hl","ld h,(hl)","ld l,a"},cycles,size,depth);
            else if (hl == a1 && p != pHL) q.go(s,{"ld "+h+",(hl)","dec hl","ld "+l+",(hl)"},cycles,size,depth);
            else if (hl == a1) q.go(s,{"ld a,(hl)","dec hl","ld l,(hl)","ld h,a"},cycles,size,depth);
            else if (depth > 1) wordWays(q,s,pHL,a,cycles,size,depth-1);
        }
    }

    // Per-instruction state before each instruction and live set after it.
    struct Trace { vector<State> s; vector<int> live; };

    void trace(const Ops &ops, const State &in, int out, Trace &t) {
        t.s.assign(1,in);
        for (const auto &o : ops) { t.s.push_back(t.s.back()); step(t.s.back(),o); }
        t.live.assign(ops.size()+1,out);
        for (size_t i = ops.size(); i-- > 0;) t.live[i] = ops[i].rd | (t.live[i+1] & ~ops[i].wr);
    }

    static void splice(Ops &ops, size_t i, size_t n, const Ops &with) {
        ops.erase(ops.begin()+i,ops.begin()+i+n);
        ops.insert(ops.begin()+i,with.begin(),with.end());
    }

    bool resynthesize(Ops &ops, const Trace &t, size_t i) {
        int gain = 0, small = 0;
        size_t count = 0;
        Ops with;
        int cycles = 0, bytes = 0, written = 0, sp = 0;
        for (size_t j = i; j < ops.size() && j < i+14; ++j) {
            const Op &o = ops[j];
            if (o.opaque || (o.store && o.name != "push") || (o.stack && o.name != "push" && o.name != "pop") ||
                o.text == "push af" || o.text == "pop af") break;
            if (o.name == "push") sp -= 2;
            if (o.name == "pop") sp += 2;
            if (sp > 0) break;
            cycles += o.cycles; bytes += o.size; written |= o.mw;
            int live = t.live[j+1];
            if (sp || (written & live & (z80::FLAGS|z80::IX|z80::IY)) || cycles < 5) continue;
            Search q{*this,{},live & z80::FLAGS,cycles,bytes,false,{},{}};
            for (int r = 0; r < 8; ++r) q.want[r] = r != z80::rM && (live & bits[r]) ? t.s[j+1].r[r] : -1;
            State s = t.s[i];
            for (const auto &m : t.s[j+1].mem)      // memory did not change
                if (!(m.first.base == s.sp.base && int16_t(m.first.offset-s.sp.offset) < 0)) s.mem.insert(m);
            q.run(s,0,0,5);
            if (!q.found) continue;
            int g = cycles-q.limit, b = bytes-q.bytes;
            if (g > gain || (g == gain && b > small)) { gain = g; small = b; count = j-i+1; with = q.best; }
        }
        if (!count) return false;
        splice(ops,i,count,with);
        ++stats["value reuse"];
        return true;
    }

    bool simplify(Ops &ops, const Trace &t, size_t i) {
        using namespace z80;
        const Op &o = ops[i];
        int live = t.live[i+1];
        auto is = [&](size_t k, const string &s) { return i+k < ops.size() && ops[i+k].text == s; };
        auto swapIn = [&](size_t n, const Lines &with, const char *rule) {
            Ops w;
            for (const auto &s : with) w.push_back(cached(s));
            splice(ops,i,n,w);
            ++stats[rule];
            return true;
        };
        if (o.name == "nop") return swapIn(1,{},"padding removed");
        if (o.opaque || o.stack) return false;
        // Nothing reads the result, or it changes nothing.
        if (!o.store) {
            bool same = !(o.mw & live & (FLAGS&~CF)) && !((o.mw & live & CF) && t.s[i].cf != t.s[i+1].cf);
            for (int r = 0; r < 8; ++r)
                if ((o.mw & live & bits[r]) && t.s[i].r[r] != t.s[i+1].r[r]) same = false;
            if ((o.mw & live & IX) && !(t.s[i].ix == t.s[i+1].ix)) same = false;
            if ((o.mw & live & IY) && !(t.s[i].iy == t.s[i+1].iy)) same = false;
            if (same) return swapIn(1,{},"dead instruction");
        }
        if (o.text == "ld a,000h" && !(live & FLAGS)) return swapIn(1,{"xor a"},"clear A");
        if ((o.text == "cp 000h" || o.text == "sub 000h") && !(live & (PF|HN))) return swapIn(1,{"or a"},"compare with zero");
        if (!(live & CF)) {
            if (o.text == "add a,001h" || o.text == "sub 0FFh") return swapIn(1,{"inc a"},"step A");
            if (o.text == "sub 001h" || o.text == "add a,0FFh") return swapIn(1,{"dec a"},"step A");
        }
        auto after = [&](size_t n) { return i+n < t.live.size() ? t.live[i+n] : ALL; };
        // Rotate a register in place instead of through A.
        if (o.name == "ld" && o.x.k == Arg::Reg && o.x.r == rA && o.y.k == Arg::Reg && o.y.r != rA && i+2 < ops.size()) {
            const string r = reg(o.y.r), &m = ops[i+1].name;
            if (is(2,"ld "+r+",a") && !(after(3) & RA)) {
                bool shift = is(1,"add a,a");
                if (m == "rla" || m == "rra" || shift) {
                    if (!(after(3) & (shift ? PF|HN : ZF|SF|PF)))
                        return swapIn(3,{(shift ? "sla " : t.s[i+1].cf == 0 ? (m == "rla" ? "sla " : "srl ") : m == "rla" ? "rl " : "rr ")+r},"rotate in place");
                }
                if (is(1,"adc a,a") && !(after(3) & (PF|HN))) return swapIn(3,{"rl "+r},"rotate in place");
            }
        }
        // Byte-wise 16-bit arithmetic: ld a,l / sub e / ld l,a / ld a,h / sbc a,d / ld h,a
        for (int p : {pBC,pDE}) {
            const string h = reg(2*p), l = reg(2*p+1);
            if (is(0,"ld a,l") && is(2,"ld l,a") && is(3,"ld a,h") && is(5,"ld h,a") && !(after(6) & RA)) {
                if (is(1,"sub "+l) && is(4,"sbc a,"+h) && !(after(6) & ZF))
                    return swapIn(6,{"or a","sbc hl,"+pairName(p)},"word subtraction");
                if (is(1,"add a,"+l) && is(4,"adc a,"+h) && !(after(6) & (ZF|SF|PF|HN)))
                    return swapIn(6,{"add hl,"+pairName(p)},"word addition");
            }
        }
        if (is(0,"ld a,e") && is(1,"sub l") && is(2,"ld l,a") && is(3,"ld a,d") && is(4,"sbc a,h") && is(5,"ld h,a") &&
            !(after(6) & (RA|DE|ZF)))
            return swapIn(6,{"ex de,hl","or a","sbc hl,de"},"word subtraction");
        // Zero test of a word in memory.
        for (int p : {pBC,pDE}) {
            const string h = reg(2*p), l = reg(2*p+1);
            if (is(0,"ld "+l+",(hl)") && is(1,"inc hl") && is(2,"ld "+h+",(hl)") &&
                ((is(3,"ld a,"+h) && is(4,"or "+l)) || (is(3,"ld a,"+l) && is(4,"or "+h))) && !(after(5) & pairMask(p)))
                return swapIn(5,{"ld a,(hl)","inc hl","or (hl)"},"zero test in memory");
        }
        if (is(0,"ld a,(hl)") && is(1,"inc hl") && is(2,"ld h,(hl)") && is(3,"ld l,a") && !(after(6) & HL) &&
            ((is(4,"ld a,h") && is(5,"or l")) || (is(4,"ld a,l") && is(5,"or h"))))
            return swapIn(6,{"ld a,(hl)","inc hl","or (hl)"},"zero test in memory");
        if (is(0,"ld a,(hl)") && is(1,"inc hl") && is(2,"ld h,(hl)") && is(3,"or h") && !(after(4) & HL))
            return swapIn(4,{"ld a,(hl)","inc hl","or (hl)"},"zero test in memory");
        // A byte variable stepped through A.
        if (o.name == "ld" && o.x.k == Arg::Reg && o.x.r == rA && o.y.k == Arg::Abs && i+2 < ops.size() &&
            (is(1,"inc a") || is(1,"dec a")) && is(2,"ld ("+wordVal(o.y.v)+"),a") && !(after(3) & (RA|HL)))
            return swapIn(3,{"ld hl,"+wordVal(o.y.v),is(1,"inc a") ? "inc (hl)" : "dec (hl)"},"step in memory");
        // Stores through a constant pointer.
        if (o.name == "ld" && o.x.k == Arg::Pair && o.x.r == pHL && o.y.k == Arg::Imm) {
            if (is(1,"ld (hl),a") && !(after(2) & HL)) return swapIn(2,{"ld ("+wordVal(o.y.v)+"),a"},"direct store");
            for (int p : {pBC,pDE})
                if (is(1,"ld (hl),"+reg(2*p+1)) && is(2,"inc hl") && is(3,"ld (hl),"+reg(2*p)) && !(after(4) & HL))
                    return swapIn(4,{"ld ("+wordVal(o.y.v)+"),"+pairName(p)},"direct store");
        }
        // Use an operand where it is instead of loading it first.
        if (o.name == "ld" && o.x.k == Arg::Reg && o.x.r != rA && i+1 < ops.size() && !(after(2) & bits[o.x.r])) {
            const Op &u = ops[i+1];
            string r = reg(o.x.r);
            bool memory = o.y.k == Arg::Ind && o.y.r == pHL;
            if (u.x.k == Arg::Reg && u.x.r == rA && u.y.k == Arg::Reg && u.y.r == o.x.r && u.name != "ld" &&
                (memory || o.y.k == Arg::Imm || o.y.k == Arg::Idx)) {
                string s = u.text.substr(0,u.text.size()-1)+o.text.substr(o.text.find(',')+1);
                return swapIn(2,{s},"direct operand");
            }
        }
        // Read the source of a copy and drop the copy.
        if (o.name == "ld" && o.x.k == Arg::Reg && o.y.k == Arg::Reg && o.x.r != rA) {
            int r = o.x.r, from = o.y.r;
            Ops w = ops;
            bool any = false;
            for (size_t j = i+1; j < ops.size(); ++j) {
                const Op &u = ops[j];
                if (u.rd & bits[r]) {
                    if (u.opaque || u.y.k != Arg::Reg || u.y.r != r || (u.x.k == Arg::Ind && (pairMask(u.x.r) & bits[r])) ||
                        u.text.back() != reg(r)[0]) break;
                    Op v;
                    if (!z80::parse(u.text.substr(0,u.text.size()-1)+reg(from),v) || (v.rd & bits[r])) break;
                    w[j] = v;
                    any = true;
                }
                if ((u.wr & bits[r]) || !(t.live[j+1] & bits[r])) {
                    if (!any) break;
                    w.erase(w.begin()+i);
                    ops = w;
                    ++stats["copy removed"];
                    return true;
                }
                if (u.mw & (bits[from] | bits[r])) break;
            }
        }
        return false;
    }

    // Run old and new code on random states and compare what is live.
    bool same(const Ops &prefix, const Ops &a, const Ops &b, int out) const {
        using namespace z80;
        vector<int> fixed;
        for (const Ops *v : {&prefix,&a}) for (const auto &o : *v) for (const Arg *g : {&o.x,&o.y})
            if (g->k == Arg::Abs || (g->k == Arg::Imm && g->v > 255)) fixed.push_back(g->v);
        for (unsigned trial = 0; trial < 48; ++trial) {
            unsigned n = trial*977+13;
            auto rnd = [&] { return Machine::hash(n++,trial); };
            Machine m;
            m.seed = rnd();
            m.sp = 0xC000 + (rnd() & 0xFFE);
            auto word = [&] {
                unsigned k = rnd();
                switch (k & 7) {
                case 0: return int((m.sp + (k>>8 & 15)) & 65535);
                case 1: case 2: if (!fixed.empty()) return (fixed[(k>>8)%fixed.size()] + int(k>>20 & 3)-1) & 65535; // fall through
                case 3: return int(k>>8 & 3);
                case 4: return int(0x6000 + (k>>8 & 7));
                default: return int(k>>8 & 0x7fff);
                }
            };
            for (int p = 0; p < 3; ++p) m.setPair(p,word());
            m.ix = word(); m.iy = word();
            m.r[rA] = rnd() & 255;
            unsigned f = rnd();
            m.cf = f&1; m.zf = f>>1&1; m.sf = f>>2&1; m.pf = f>>3&1; m.hn = f>>4&9;
            for (const auto &o : prefix) advance(m,o);
            Machine x = m, y = m;
            size_t i = 0, j = 0;
            for (;;) {
                while (i < a.size() && !a[i].opaque) x.step(a[i++]);
                while (j < b.size() && !b[j].opaque) y.step(b[j++]);
                bool ea = i == a.size(), eb = j == b.size();
                if (ea != eb) return false;
                int need = ea ? out : a[i].rd | (transfer(Ops(a.begin()+i+1,a.end()),out) & ~a[i].wr);
                if (!ea && a[i].text != b[j].text) return false;
                if (!equal(x,y,need)) return false;
                if (ea) break;
                advance(x,a[i++]);
                y.seed = x.seed;
                advance(y,b[j++]);
                if (a[i-1].store) { y.mem = x.mem; }
            }
        }
        return true;
    }
    // An unmodelled instruction gives the same arbitrary results both times.
    static void advance(z80::Machine &m, const Op &o) {
        using namespace z80;
        if (!o.opaque) { m.step(o); return; }
        unsigned h = Machine::hash(m.seed,Machine::hash(unsigned(o.size+o.text.size()),o.text.back()));
        for (int i = 0; i < 8; ++i) if (o.mw & bits[i]) m.r[i] = Machine::hash(h,i) & 255;
        if (o.mw & IX) m.ix = Machine::hash(h,8) & 0x7fff;
        if (o.mw & IY) m.iy = Machine::hash(h,9) & 0x7fff;
        unsigned f = Machine::hash(h,10);
        if (o.mw & CF) m.cf = f&1;
        if (o.mw & ZF) m.zf = f>>1&1;
        if (o.mw & SF) m.sf = f>>2&1;
        if (o.mw & PF) m.pf = f>>3&1;
        if (o.mw & HN) m.hn = f>>4&9;
        if (o.store) { m.seed = h; m.mem.clear(); }
    }
    static bool equal(const z80::Machine &x, const z80::Machine &y, int need) {
        using namespace z80;
        for (int i = 0; i < 8; ++i) if ((need & bits[i]) && x.r[i] != y.r[i]) return false;
        if (x.sp != y.sp || ((need & IX) && x.ix != y.ix) || ((need & IY) && x.iy != y.iy)) return false;
        if (((need & CF) && x.cf != y.cf) || ((need & ZF) && x.zf != y.zf) || ((need & SF) && x.sf != y.sf) ||
            ((need & PF) && x.pf != y.pf) || ((need & HN) && x.hn != y.hn)) return false;
        // Memory below the stack pointer is free.
        auto covers = [&](const Machine &p, const Machine &q) {
            for (const auto &e : p.mem) {
                int below = (x.sp-e.first) & 65535;
                if (below > 0 && below <= 64) continue;
                if (q.peek(e.first) != e.second) return false;
            }
            return true;
        };
        return covers(x,y) && covers(y,x);
    }

    // Improve one block. prefix holds the code already run on the only path
    // into it, whose final state is `in`.
    Ops improve(const Ops &old, const State &in, const Ops &prefix, int out) {
        Ops ops = old;
        Trace t;
        trace(ops,in,out,t);
        auto saved = stats;
        for (int n = 0; n < 200; ++n) {
            bool any = false;
            for (size_t i = 0; i < ops.size(); ++i) {
                while (i < ops.size() && simplify(ops,t,i)) { any = true; trace(ops,in,out,t); }
                if (i < ops.size() && resynthesize(ops,t,i)) { any = true; trace(ops,in,out,t); }
            }
            if (!any) break;
        }
        if (cost(ops) < cost(old) || bytes(ops) < bytes(old)) {
            if (same(prefix,old,ops,out)) return ops;
            ++rejected;
        }
        stats = saved;
        return old;
    }
    int rejected = 0;
    static int cost(const Ops &ops) { int n = 0; for (const auto &o : ops) n += o.cycles; return n; }
    static int bytes(const Ops &ops) { int n = 0; for (const auto &o : ops) n += o.size; return n; }

    // ---- Laying out a range --------------------------------------------------

    struct Piece {                  // a block of the range being rebuilt
        int block;
        Ops ops;
        Term term;
        string cond;
        int target, next;           // block numbers, as in Block
        bool relative;              // the original branch was relative
        double w, p;                // weight and probability of the branch
        bool known;                 // the probability was measured
    };
    struct Layout {
        bool fits = false;
        double cost = 0, padding = 0;
        map<int,pair<double,double>> branches;   // cost of each block if its branch is never / always taken
        Lines text;
    };

    static string inverse(const string &c) {
        static const map<string,string> m = {{"nz","z"},{"z","nz"},{"nc","c"},{"c","nc"},{"po","pe"},{"pe","po"},{"p","m"},{"m","p"}};
        return m.at(c);
    }
    // Blocks without a label get a new one if they are inside the range.
    // Others keep their address, so it can be used directly.
    string nameOf(int b, bool inside) const {
        if (!blocks[b].labels.empty()) return blocks[b].labels[0];
        if (!inside) return wordVal(blocks[b].pc);
        return unique('Q',blocks[b].pc);
    }
    string unique(char c, int pc) const {
        string s = string(1,c)+hex4(pc);
        while (labelPC.count(s)) s[0] = s[0] == 'Z' ? 'A' : char(s[0]+1);
        return s;
    }

    // Emit pieces in the given order into exactly `room` bytes at address
    // `base`. The code after the range is block `after`, if it falls through.
    Layout place(const vector<Piece> &pieces, const vector<int> &order, int base, int room, int after, bool relocatable) const {
        struct Branch { string op, cond; int target; bool shortForm, mustShort, canShort; double w, p; bool second; };
        struct Slot { const Piece *piece; vector<Branch> tail; bool open; };
        vector<Slot> slots;
        set<int> inside;
        for (const auto &x : pieces) inside.insert(x.block);
        for (size_t k = 0; k < order.size(); ++k) {
            const Piece &x = pieces[order[k]];
            int follow = k+1 < order.size() ? pieces[order[k+1]].block : after;
            Slot s{&x,{},true};
            auto branch = [&](const string &cond, int to, double w, double p, bool rel) {
                bool can = (cond.empty() || cond == "z" || cond == "nz" || cond == "c" || cond == "nc") &&
                           (inside.count(to) || !blocks[to].labels.empty());
                s.tail.push_back({"jp",cond,to,false,rel,can,w,p,!s.tail.empty()});
            };
            switch (x.term) {
            case Fall: if (x.next != follow) { branch("",x.next,x.w,1,!relocatable); s.open = false; } break;
            case Jump: if (x.target != follow) { branch("",x.target,x.w,1,x.relative); s.open = false; } break;
            case Cond:
                if (x.target == x.next) { if (x.next != follow) { branch("",x.next,x.w,1,x.relative); s.open = false; } }
                else if (x.next == follow) branch(x.cond,x.target,x.w,x.p,x.relative);
                else if (x.target == follow) branch(inverse(x.cond),x.next,x.w,1-x.p,x.relative);
                else {
                    if (x.p >= 0.5) { branch(x.cond,x.target,x.w,x.p,x.relative); branch("",x.next,x.w*(1-x.p),1,x.relative); }
                    else { branch(inverse(x.cond),x.next,x.w,1-x.p,x.relative); branch("",x.target,x.w*x.p,1,x.relative); }
                    s.open = false;
                }
                break;
            case Djnz:
                s.tail.push_back({"djnz","",x.target,true,true,true,x.w,x.p,false});
                if (x.next != follow) { branch("",x.next,x.w*(1-x.p),1,!relocatable); s.open = false; }
                break;
            case CondRet:
                s.tail.push_back({"ret",x.cond,-1,false,false,false,x.w,x.p,false});
                if (x.next != follow) { branch("",x.next,x.w*(1-x.p),1,!relocatable); s.open = false; }
                break;
            case Ret: case Stop:
                s.tail.push_back({x.term == Ret ? "ret" : "stop","",-1,false,false,false,x.w,1,false});
                s.open = false;
                break;
            }
            slots.push_back(s);
        }
        auto sizeOf = [](const Branch &b, const Piece &x) {
            return b.op == "ret" ? 1 : b.op == "stop" ? x.relative ? 2 : 1 : b.shortForm ? 2 : 3;
        };
        map<int,int> where;
        vector<int> starts(slots.size());
        int total = 0;
        auto measure = [&] {
            int pc = base;
            for (size_t k = 0; k < slots.size(); ++k) {
                where[slots[k].piece->block] = pc;
                starts[k] = pc;
                pc += bytes(slots[k].piece->ops);
                for (const auto &b : slots[k].tail) pc += sizeOf(b,*slots[k].piece);
            }
            total = pc-base;
        };
        auto reach = [&](size_t k, size_t j, int slack) {
            int pc = starts[k]+bytes(slots[k].piece->ops);
            for (size_t i = 0; i < j; ++i) pc += sizeOf(slots[k].tail[i],*slots[k].piece);
            const Branch &b = slots[k].tail[j];
            if (b.target < 0) return false;
            auto it = where.find(b.target);
            int to = it == where.end() ? blocks[b.target].pc : it->second, d = to-(pc+2);
            return d >= -128+slack && d <= 127-slack;
        };
        // Relative form where it is required or no slower, then anywhere
        // else while the range is too long. Shrinking brings targets nearer,
        // except those outside the range, so check everything at the end.
        auto shrink = [&](size_t k, size_t j) { slots[k].tail[j].shortForm = true; measure(); };
        measure();
        for (size_t k = 0; k < slots.size(); ++k) for (size_t j = 0; j < slots[k].tail.size(); ++j) {
            Branch &b = slots[k].tail[j];
            if (b.op == "jp" && b.mustShort) b.shortForm = true;
        }
        measure();
        for (int round = 0; round < 2; ++round)
            for (size_t k = 0; k < slots.size(); ++k) for (size_t j = 0; j < slots[k].tail.size(); ++j) {
                Branch &b = slots[k].tail[j];
                if (b.op == "jp" && b.canShort && !b.shortForm && !b.cond.empty() && b.p < (slots[k].piece->known ? 0.6 : 0.45) && reach(k,j,0)) shrink(k,j);
            }
        while (total > room) {
            double least = 1e30;
            size_t bk = 0, bj = 0;
            for (size_t k = 0; k < slots.size(); ++k) for (size_t j = 0; j < slots[k].tail.size(); ++j) {
                Branch &b = slots[k].tail[j];
                double loss = b.w*(5*b.p-3);
                if (b.op == "jp" && b.canShort && !b.shortForm && loss < least && reach(k,j,0)) { least = loss; bk = k; bj = j; }
            }
            if (least > 1e29) return {};
            shrink(bk,bj);
        }
        // Put the padding where it is never executed, as late as possible.
        int pad = room-total;
        int hole = -1;
        for (size_t k = 0; k < slots.size(); ++k) if (!slots[k].open) hole = int(k);
        if (pad && hole >= 0) for (size_t k = hole+1; k < slots.size(); ++k) {
            starts[k] += pad;
            where[slots[k].piece->block] += pad;
        }
        Layout out;
        for (size_t k = 0; k < slots.size(); ++k) {
            const Piece &x = *slots[k].piece;
            out.cost += x.w*cost(x.ops);
            out.branches[x.block] = {cost(x.ops),cost(x.ops)};
            for (size_t j = 0; j < slots[k].tail.size(); ++j) {
                const Branch &b = slots[k].tail[j];
                if (b.shortForm && !reach(k,j,0)) return {};
                if (b.op == "stop") continue;
                double no = b.op == "ret" ? (b.cond.empty() ? 10 : 5) : b.op == "djnz" ? 8 : b.shortForm ? 7 : 10;
                double yes = b.op == "ret" ? (b.cond.empty() ? 10 : 11) : b.op == "djnz" ? 13 : b.shortForm ? 12 : 10;
                out.cost += b.w*(no+(yes-no)*b.p);
                // Restate the cost for the branch as it was originally.
                auto &e = out.branches[x.block];
                if (b.cond.empty() && b.op != "djnz") {
                    // Either the only exit, or the second jump on one side.
                    double c = b.op == "ret" ? 10 : b.shortForm ? 12 : 10;
                    if (!b.second) { e.first += c; e.second += c; }
                    else (b.target == x.target ? e.second : e.first) += c;
                } else {
                    bool flipped = x.term == Cond && b.target != x.target;
                    e.first += flipped ? yes : no;
                    e.second += flipped ? no : yes;
                }
            }
        }
        if (pad && hole < 0) out.padding = slots.back().piece->w*(pad > 2 ? 10 : 4*pad);
        out.cost += out.padding;
        set<int> used;
        for (const auto &s : slots) for (const auto &b : s.tail) if (b.target >= 0) used.insert(b.target);
        const string nop = profile.empty() ? "\tnop" : "\tnop\t;ran 0";
        auto padding = [&](bool executed) {
            if (!pad) return;
            int n = pad;
            if (executed && n > 2) {
                string skip = unique('X',base);
                out.text.push_back("\tjp "+skip);       // may be too far for JR, and is faster
                for (n -= 3; n; --n) out.text.push_back(nop);
                out.text.push_back(skip+":");
            } else while (n--) out.text.push_back(nop);
        };
        for (size_t k = 0; k < slots.size(); ++k) {
            const Piece &x = *slots[k].piece;
            const Block &b = blocks[x.block];
            if (!b.labels.empty() && (b.pinned || used.count(x.block))) for (const auto &l : b.labels) out.text.push_back(l+":");
            else if (used.count(x.block)) out.text.push_back(nameOf(x.block,true)+":");
            auto note = [&](double runs, double p) {
                if (profile.empty()) return;
                char c[80];
                snprintf(c,sizeof c,"\t;ran %.0f",runs);
                out.text.back() += c;
                if (p < 0) return;
                snprintf(c,sizeof c," took %.0f",runs*p);
                out.text.back() += c;
            };
            for (const auto &o : x.ops) { out.text.push_back("\t"+o.text); note(b.runs,-1); }
            for (const auto &t : slots[k].tail) {
                if (t.op == "stop") out.text.push_back("\t"+b.end.text);
                else if (t.op == "ret") out.text.push_back(t.cond.empty() ? "\tret" : "\tret "+t.cond);
                else out.text.push_back("\t"+string(t.op == "djnz" ? "djnz" : t.shortForm ? "jr" : "jp")+" "+
                                        (t.cond.empty() ? "" : t.cond+",")+nameOf(t.target,where.count(t.target)));
                double runs = b.runs*(t.second ? t.w/max(x.w,1e-9) : 1);
                note(runs,x.known && (!t.cond.empty() || t.op == "djnz") ? t.p : -1);
            }
            if (int(k) == hole) padding(false);
        }
        if (hole < 0) padding(true);
        out.fits = true;
        return out;
    }

    // Join blocks along their most frequent edges so that these fall through.
    vector<int> chain(const vector<Piece> &pieces, int after, double either) const {
        struct Edge { double w; int from, to; bool natural; };
        vector<Edge> edges;
        map<int,int> index;
        int n = int(pieces.size());
        for (int i = 0; i < n; ++i) index[pieces[i].block] = i;
        if (after >= 0) index[after] = n;
        auto add = [&](int from, int block, double w) {
            auto it = index.find(block);
            if (it == index.end() || it->second == 0) return;    // the entry stays first
            edges.push_back({w,from,it->second,it->second == from+1});
        };
        for (int i = 0; i < n; ++i) {
            const Piece &x = pieces[i];
            if (x.term == Fall) add(i,x.next,x.w);
            if (x.term == Jump) add(i,x.target,x.w);
            if (x.term == Cond) { add(i,x.target,either*x.w*x.p); add(i,x.next,either*x.w*(1-x.p)); }
            if (x.term == Djnz || x.term == CondRet) add(i,x.next,x.w*(1-x.p)*1.01);
        }
        stable_sort(edges.begin(),edges.end(),[](const Edge &a, const Edge &b) {
            return a.w > b.w*1.0001 || (a.w*1.0001 >= b.w && a.natural > b.natural);
        });
        vector<int> succ(n+1,-1), pred(n+1,-1);
        for (const auto &e : edges) {
            if (succ[e.from] >= 0 || pred[e.to] >= 0) continue;
            int h = e.to;
            while (succ[h] >= 0) h = succ[h];
            if (h == e.from || (after >= 0 && e.to == n && headOf(pred,e.from) == 0 && n > chainLength(pred,e.from))) continue;
            succ[e.from] = e.to;
            pred[e.to] = e.from;
        }
        vector<int> order;
        vector<char> done(n+1);
        auto emit = [&](int h) { for (; h >= 0 && h < n && !done[h]; h = succ[h]) { done[h] = 1; order.push_back(h); } };
        emit(0);
        int tail = n;
        while (tail >= 0 && pred[tail] >= 0) tail = pred[tail];
        for (int i = 1; i < n; ++i) if (!done[i] && pred[i] < 0 && i != tail) emit(i);
        if (tail < n) emit(tail);
        for (int i = 0; i < n; ++i) if (!done[i]) emit(i);
        return order;
    }
    static int headOf(const vector<int> &pred, int i) { while (pred[i] >= 0) i = pred[i]; return i; }
    static int chainLength(const vector<int> &pred, int i) { int n = 1; while (pred[i] >= 0) { i = pred[i]; ++n; } return n; }

    // A routine short enough to copy in place of a CALL: one block with no
    // use of the stack that ends in RET.
    const Ops *leaf(const Op &o) const {
        if (o.name != "call" || !o.cond.empty() || o.callee < 0) return nullptr;
        const Block &b = blocks[o.callee];
        if (b.term != Ret || bytes(b.ops) > 14) return nullptr;
        // SP is two lower inside the routine, so it must not be read either.
        for (const auto &x : b.ops) {
            if (x.opaque || x.stack) return nullptr;
            for (const Arg *g : {&x.x,&x.y}) if (g->k == Arg::Pair && g->r == z80::pSP) return nullptr;
        }
        return &b.ops;
    }

    Layout build(const Layout &was, int first, int count, int room, int after, const set<pair<int,int>> &inlined, bool tune) {
        vector<Piece> pieces;
        map<int,pair<State,Ops>> done;          // final state and code path of each block
        vector<int> preds(blocks.size());
        val = Values();
        bool relocatable = false, relative = false;
        for (int i = first; i < first+count; ++i) {
            const Block &b = blocks[i];
            if (b.target >= 0) ++preds[b.target];
            if (b.next >= 0) ++preds[b.next];
            if (b.end.name == "jr" || b.end.name == "djnz") relative = true;
            if (b.end.name == "jp") relocatable = true;
        }
        if (!relative) relocatable = true;
        for (int i = first; i < first+count; ++i) {
            const Block &b = blocks[i];
            Piece x{i,{},b.term,b.end.cond,b.target,b.next,b.end.name == "jr" || (b.term == Stop && b.end.size == 2),
                    weight(i),taken(i),known(i)};
            for (size_t k = 0; k < b.ops.size(); ++k) {
                const Ops *l = inlined.count({i,int(k)}) ? leaf(b.ops[k]) : nullptr;
                if (l) x.ops.insert(x.ops.end(),l->begin(),l->end());
                else x.ops.push_back(b.ops[k]);
            }
            if (tune && !b.frozen) {
                // Facts carry over from the only predecessor.
                State in;
                Ops prefix;
                int from = -1;
                if (i > first && !b.pinned && preds[i] == 1)
                    for (const auto &y : pieces) if (y.target == i || y.next == i) from = y.block;
                auto d = done.find(from);
                if (d != done.end() && d->second.second.size() < 80) { in = d->second.first; prefix = d->second.second; }
                else in = unknownState();
                x.ops = improve(x.ops,in,prefix,liveEnd(i));
                finish(x,i);
                State s = in;
                for (const auto &o : x.ops) step(s,o);
                prefix.insert(prefix.end(),x.ops.begin(),x.ops.end());
                if (x.term == Djnz) { s.r[z80::rB] = val.fresh(); prefix.clear(); s = unknownState(); }
                done[i] = {s,prefix};
            }
            pieces.push_back(x);
        }
        if (tune) thread(pieces);
        vector<int> order(pieces.size());
        for (size_t i = 0; i < order.size(); ++i) order[i] = int(i);
        int base = blocks[first].pc;
        Layout a = place(pieces,order,base,room,after,relocatable);
        if (!tune || order.size() == 1) return a;
        for (const auto &p : pieces) if (blocks[p.block].frozen) return a;
        auto consider = [&](const vector<int> &next) {
            Layout b = place(pieces,next,base,room,after,relocatable);
            if (!b.fits || (a.fits && (b.cost >= a.cost || risk(was,b) > 0))) return false;
            a = b;
            return true;
        };
        // Separating a block from its only successor adds a jump. A branch
        // can fall through to either side, so try its edges at less weight.
        for (double either : {1.0,0.5}) {
            auto next = chain(pieces,after,either);
            if (consider(next)) order = next;
        }
        // A loop that tests at the top and jumps back from the bottom: move
        // the test below the body, and leave everything else in place.
        for (size_t k = 1; k < order.size() && order.size() <= 100; ++k) {
            const Piece &x = pieces[order[k]];
            if (x.term != Jump) continue;
            size_t h = 1, m;
            while (h < k && pieces[order[h]].block != x.target) ++h;    // the entry stays first
            for (m = h; m < k && pieces[order[m]].term != Cond; ++m) {}
            if (m >= k) continue;
            auto next = order;
            rotate(next.begin()+h,next.begin()+m+1,next.begin()+k+1);
            if (consider(next)) order = next;
        }
        return a;
    }

    // The end of a block: count with DJNZ, and jump to a routine whose
    // return would lead straight to our own.
    void finish(Piece &x, int i) {
        using namespace z80;
        if (x.term == Cond && x.cond == "nz" && !x.ops.empty() && x.ops.back().text == "dec b" && x.target >= 0 &&
            !((liveIn(x.target) | liveIn(x.next)) & (ZF|SF|PF|HN)) && abs(blocks[x.target].pc-blocks[i].pc) < 100) {
            x.ops.pop_back();
            x.term = Djnz;
            x.cond.clear();
            x.relative = false;
            ++stats["counted loop"];
        }
        if (x.term == Ret && !x.ops.empty() && x.ops.back().name == "call" && x.ops.back().cond.empty() &&
            x.ops.back().callee >= 0 && !unclean[x.ops.back().callee] && balanced[x.ops.back().callee]) {
            x.target = x.ops.back().callee;
            x.ops.pop_back();
            x.term = Jump;
            x.relative = false;
            ++stats["tail call"];
        }
    }

    void thread(vector<Piece> &pieces) {
        set<int> inside;
        for (const auto &x : pieces) inside.insert(x.block);
        auto final = [&](int t) {
            int best = t;
            for (int n = 0; n < 8 && t >= 0; ++n) {
                const Block &b = blocks[t];
                if (!b.ops.empty() || b.term != Jump || b.target < 0 || b.target == t) break;
                t = b.target;
                if (blocks[t].pinned || inside.count(t)) best = t;
            }
            return best;
        };
        for (auto &x : pieces) {
            if (blocks[x.block].frozen) continue;
            if (x.relative || x.target < 0) continue;
            if (x.term != Jump && x.term != Cond) continue;
            x.target = final(x.target);
            const Block &t = blocks[x.target];
            if (!t.ops.empty() || t.term != Ret) continue;
            x.term = x.term == Jump ? Ret : CondRet;
            x.target = -1;
            ++stats["branch to return"];
        }
        // Drop blocks that are no longer reached. The entry and any block
        // other ranges refer to are pinned, so they start a range.
        set<int> seen;
        vector<int> work{pieces[0].block};
        map<int,const Piece*> by;
        for (const auto &x : pieces) by[x.block] = &x;
        while (!work.empty()) {
            int i = work.back();
            work.pop_back();
            auto it = by.find(i);
            if (it == by.end() || !seen.insert(i).second) continue;
            const Piece &x = *it->second;
            if (x.term == Jump || x.term == Cond || x.term == Djnz) work.push_back(x.target);
            if (x.term != Jump && x.term != Ret && x.term != Stop) work.push_back(x.next);
        }
        pieces.erase(remove_if(pieces.begin(),pieces.end(),[&](const Piece &x) { return !seen.count(x.block); }),pieces.end());
    }

    // The cost of a range as it stands.
    Layout current(int first, int count) const {
        Layout l;
        l.fits = true;
        for (int i = first; i < first+count; ++i) {
            const Block &b = blocks[i];
            double w = weight(i), p = taken(i), no = 0, yes = 0;
            bool rel = b.end.name == "jr";
            switch (b.term) {
            case Jump: no = yes = rel ? 12 : 10; break;
            case Cond: no = rel ? 7 : 10; yes = rel ? 12 : 10; break;
            case Djnz: no = 8; yes = 13; break;
            case Ret: no = yes = 10; break;
            case CondRet: no = 5; yes = 11; break;
            default: break;
            }
            l.cost += w*(cost(b.ops)+no+(yes-no)*p);
            l.branches[i] = {cost(b.ops)+no,cost(b.ops)+yes};
        }
        return l;
    }

    // Which blocks of a range may be skipped on a pass through the range,
    // or through the innermost loop around them.
    vector<char> skipped;
    void findSkipped(int first, int count) {
        int last = first+count;
        for (int i = first; i < last; ++i) {
            const Block &b = blocks[i];
            int head = first;
            bool loop = false;
            for (int j = i; j < last; ++j) {
                int t = blocks[j].target;
                if (t >= first && t <= i && blocks[j].term != Fall && (!loop || t > head)) { head = t; loop = true; }
            }
            skipped[i] = 0;
            if (i == head) continue;
            // Can the walk get from the head back to it, or out, around i?
            set<int> seen{head};
            vector<int> work{head};
            while (!work.empty() && !skipped[i]) {
                const Block &x = blocks[work.back()];
                work.pop_back();
                if (!loop && (x.term == Ret || x.term == CondRet || x.term == Stop)) skipped[i] = 1;
                for (int j : {x.next,x.target}) {
                    if (j < 0 || j == i) continue;
                    if (loop ? j == head : j < first || j >= last) { skipped[i] = 1; break; }
                    if (j < first || j >= last || blocks[j].depth < b.depth) continue;
                    if (seen.insert(j).second) work.push_back(j);
                }
            }
        }
    }

    // Static branch probabilities are guesses. How much slower could the new
    // layout be if they are wrong in the least favourable way? Count savings
    // in blocks that may be skipped at a fraction of their value.
    double risk(const Layout &was, const Layout &now) const {
        double d = now.padding;
        for (const auto &e : was.branches) {
            int i = e.first;
            auto a = e.second;
            auto it = now.branches.find(i);
            pair<double,double> b = it == now.branches.end() ? make_pair(0.0,0.0) : it->second;
            double p = taken(i), no = b.first-a.first, yes = b.second-a.second;
            double lo = p > 0.8 ? 0.7 : 0.05, hi = p < 0.2 ? 0.3 : 0.95;
            double worst = max(no+(yes-no)*lo,no+(yes-no)*hi);
            if (known(i)) worst = no+(yes-no)*p;
            d += weight(i)*(worst < 0 && skipped[i] && !known(i) ? 0.25*worst : worst);
        }
        return d;
    }

    bool round(bool fresh) {
        if (!read(fresh)) return false;
        summaries();
        int n = int(blocks.size());
        skipped.assign(n,0);
        bool any = false;
        map<size_t,pair<size_t,Lines>> edits;
        for (int i = 0; i < n;) {
            int j = i+1;
            while (j < n && !blocks[j].pinned && blocks[j].pc == blocks[j-1].pc+blocks[j-1].size) ++j;
            int first = i, count = j-i, room = 0;
            i = j;
            bool ok = count <= 400;
            for (int k = first; k < j; ++k) {
                room += blocks[k].size;
                const Block &b = blocks[k];
                if (b.frozen) ok = false;
                if ((b.term == Jump || b.term == Cond || b.term == Djnz) && b.target < 0) ok = false;
                if (b.dataNext && k != j-1) ok = false;
            }
            if (!ok) continue;
            // Code that falls into data or an unknown place must end there.
            const Block &tail = blocks[j-1];
            if (tail.dataNext) continue;
            int after = tail.next;
            for (int k = first; k < j-1 && after < 0; ++k) if (blocks[k].next >= j) after = blocks[k].next;
            const Layout was = current(first,count);
            findSkipped(first,count);
            set<pair<int,int>> inlined;
            Layout best = build(was,first,count,room,after,inlined,true);
            vector<pair<double,pair<int,int>>> sites;
            for (int k = first; k < j; ++k) for (size_t m = 0; m < blocks[k].ops.size(); ++m)
                if (leaf(blocks[k].ops[m])) sites.push_back({-weight(k),{k,int(m)}});
            sort(sites.begin(),sites.end());
            if (sites.size() > 40) sites.resize(40);
            for (const auto &s : sites) {
                auto more = inlined;
                more.insert(s.second);
                Layout l = build(was,first,count,room,after,more,true);
                if (l.fits && (!best.fits || l.cost < best.cost) && risk(was,l) <= 0) { best = l; inlined = more; }
            }
            if (!best.fits || best.cost >= was.cost-0.01 || risk(was,best) > 0) continue;
            Lines text{"; "+hex4(blocks[first].pc)+" flow"};
            text.insert(text.end(),best.text.begin(),best.text.end());
            edits[blocks[first].line] = {tail.last,text};
            savedCalls += int(inlined.size());
            ++changed;
            any = true;
        }
        for (const auto &e : edits) {
            for (size_t k = e.first; k <= e.second.first; ++k) src[k].clear();
            string t;
            for (const auto &s : e.second.second) t += (t.empty() ? "" : "\r\n")+s;
            src[e.first] = t;
        }
        normalize(src);
        return any;
    }

    void run() {
        normalize(src);
        for (int n = 0; n < 3 && round(n == 0); ++n) {}
        if (changed) cerr << "flow: " << changed << " ranges, " << savedCalls << " calls inlined, " << rejected << " rejected\n";
    }
};
