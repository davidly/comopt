// Find code reached only through register-indirect jumps and returns,
// and the return points of CALL targets.
//
// Each walk executes code symbolically. Registers, the stack and 16-bit
// memory cells written on the walk hold known or unknown values. CALL
// pushes its return address and RET pops it, so walks follow callees.
// An address becomes code only when a walk jumps to it with JP (HL),
// JP (IX), JP (IY) or RET, or when it is stored in a cell that some walk
// loads into HL, IX or IY and jumps through. Both sides of every condition
// are followed, so each walk has a step budget and stops at RST, HALT and
// unknown encodings. LD SP starts a new, empty stack. Bytes read through
// a register are unknown, even inside the image, except in exact walks.
// Walks step over a CALL to a helper that reads inline bytes, to the one
// place it is known to return.
//
// A return summary walks a CALL target with a marker return address on
// the stack. It records each offset from the marker that a path returns
// to, so a helper that reads inline bytes after its CALL is recognized.
// An exact walk repeats this for one call site, reading the bytes after
// the CALL and constant tables from the image, so a helper whose return
// depends on its inline bytes is resolved.
struct CodePointers {
    enum { A, B, C, D, E, H, L, B2, C2, D2, E2, H2, L2, A2, XH, XL, YH, YL, NREG };
    enum { NONE = -0x100000, DESLOT = 3 };
    struct State {
        int pc;
        array<int,NREG> r;
        vector<int> stack;       // bytes, back() is at SP
        array<int,3> cell;       // HL, IX, IY loaded from (nn), or -1
        map<int,int> mem;        // 16-bit cells stored on this walk
        bool touched = false;    // the starting stack was popped or exchanged
        bool lost = false;       // SP was reloaded
        bool read = false;       // read memory through the return address
        int zf = -1, sf = -1, cf = -1; // flags, tracked only in exact walks
        bool left = false;       // jumped into the caller's code, as for a switch
        bool moved = false;      // ran a block move, which may relocate code
        // Stack index addressed by HL, IX, IY and DE when each was formed
        // from SP, as by LD HL,n / ADD HL,SP, or NONE.
        array<int,4> sp{NONE,NONE,NONE,NONE};
        // An unknown HL or DE formed by adding an unknown index to a
        // constant table address, or -1. A byte loaded through such a
        // pair remembers that table; both bytes of HL from one table at
        // JP (HL) make the table a list of code addresses.
        array<int,2> table{-1,-1};
        array<int,NREG> from;
        // An unknown byte read through HL while H held a known page and L
        // was unknown remembers that page. L and H from two pages at
        // JP (HL) make a split table of low and high address bytes.
        array<int,NREG> page;
        State() { from.fill(-1); page.fill(-1); }
    };

    const Bytes &b;
    int limit;
    const map<int,Ins> &code;
    set<int> found;
    map<int,set<int>> stores;    // cell -> constants stored there
    set<int> jumpCells;          // cells loaded and jumped through
    set<int> tables;             // address tables indexed and jumped through
    set<pair<int,int>> splitTables; // pages of low and high address bytes
    set<int> entries;            // decoded entries named by constants, walked
    struct Returns {
        set<int> offsets;        // bytes skipped after the CALL
        bool unknown = false;    // took its return address, then jumped
                                 // through an unknown one
        bool consumed = false;   // some path popped or exchanged the return address
        bool reads = false;      // some path read memory through it
        bool exact = false;      // from a walk of one call site
        set<int> targets;        // code the exact walk jumped to
    };
    map<int,Returns> summaries;
    map<pair<int,int>,Returns> sites;
    set<int> written;            // bytes that decoded code stores to
    size_t writtenFor = 0;

    int page = -1;               // return marker page, or -1 for none

    CodePointers(const Bytes &image, int end, const map<int,Ins> &decoded)
        : b(image), limit(end), code(decoded) {
        // A marker return address must not equal a constant the code can
        // load, such as -1 pushed as a stack sentinel. Exclude the high
        // byte of every possible 16-bit immediate, every 8-bit immediate,
        // and the pages near zero and FFFFh that arithmetic often reaches.
        array<bool,256> used{};
        for (int p = origin; p < limit; ++p) {
            int op = b[p];
            if ((op & 0xcf) == 1 || op == 0x22 || op == 0x2a || op == 0x32 || op == 0x3a ||
                (op & 0xc7) == 0xc2 || op == 0xc3 || (op & 0xc7) == 0xc4 || op == 0xcd)
                used[b[p+2]] = true;
            if ((op & 0xc7) == 6 || (op & 0xc7) == 0xc6) used[b[p+1]] = true;
        }
        for (int h = 0xfd; h > (limit+255) >> 8; --h)
            if (!used[h]) { page = h << 8; break; }
    }

    bool executable(int p) const { return p >= origin && p < limit; }

    static int pairOf(const State &s, int hi, int lo) {
        return s.r[hi] >= 0 && s.r[lo] >= 0 ? s.r[hi] << 8 | s.r[lo] : -1;
    }
    static void untable(State &s, int i) {
        s.from[i] = -1;
        s.page[i] = -1;
        if (i == H || i == L) s.table[0] = -1;
        if (i == D || i == E) s.table[1] = -1;
    }
    static void setPair(State &s, int hi, int lo, int v) {
        s.r[hi] = v < 0 ? -1 : (v >> 8) & 255;
        s.r[lo] = v < 0 ? -1 : v & 255;
        untable(s,hi);
        untable(s,lo);
        unstack(s,hi);
        if (hi == H) s.cell[0] = -1;     // no longer the value loaded from a cell
        if (hi == XH) s.cell[1] = -1;
        if (hi == YH) s.cell[2] = -1;
    }
    // The register no longer holds a stack pointer.
    static void unstack(State &s, int i) {
        if (i == H || i == L) s.sp[0] = NONE;
        if (i == XH || i == XL) s.sp[1] = NONE;
        if (i == YH || i == YL) s.sp[2] = NONE;
        if (i == D || i == E) s.sp[DESLOT] = NONE;
    }
    // The stack byte that slot addresses with displacement d, or -1.
    static int slot(const State &s, int k, int d) {
        int i = s.sp[k] - d;
        return s.sp[k] != NONE && i >= 0 && i < int(s.stack.size()) ? i : -1;
    }
    // HL, IX or IY as register indexes and cell slot.
    static array<int,3> wide(int ixr) {
        return ixr == 0 ? array<int,3>{XH,XL,1} : ixr == 1 ? array<int,3>{YH,YL,2}
                        : array<int,3>{H,L,0};
    }
    static void setReg(State &s, int i, int v) {
        s.r[i] = v;
        untable(s,i);
        unstack(s,i);
        if (i == H || i == L) s.cell[0] = -1;
        if (i == XH || i == XL) s.cell[1] = -1;
        if (i == YH || i == YL) s.cell[2] = -1;
    }
    static void clobber(State &s) {
        s.r.fill(-1);
        s.cell.fill(-1);
        s.sp.fill(NONE);
        s.from.fill(-1);
        s.page.fill(-1);
        s.table.fill(-1);
        unflag(s);
    }
    static void unflag(State &s) { s.zf = s.sf = s.cf = -1; }
    static void flag(State &s, int v, int carry) {
        s.zf = (v & 255) == 0;
        s.sf = (v & 128) != 0;
        s.cf = carry;
    }
    // Whether condition y holds: 1, 0 or -1 when unknown.
    static int holds(const State &s, int y) {
        int f = y < 2 ? s.zf : y < 4 ? s.cf : y >= 6 ? s.sf : -1;
        return f < 0 ? -1 : (f ^ !(y & 1));
    }

    // Collect the bytes that absolute stores in decoded code write.
    void noteWrites() {
        if (writtenFor == code.size()) return;
        writtenFor = code.size();
        written.clear();
        for (const auto &[pc,ins] : code) {
            int p = pc + (b[pc] == 0xdd || b[pc] == 0xfd);
            if (b[p] == 0x32) written.insert(word(b,p+1));
            else if (b[p] == 0x22 || (b[p] == 0xed && (b[p+1] & 0xcf) == 0x43)) {
                int a = word(b,p + (b[p] == 0xed ? 2 : 1));
                written.insert(a);
                written.insert((a+1) & 65535);
            }
        }
    }

    // Run one walk and return the addresses it jumped to indirectly.
    // With a marker, the walk starts in a callee that returns to it.
    //
    // An exact walk starts at one call site, whose return address is ret.
    // Bytes read through registers come from the image unless decoded
    // code stores to them, reads through the marker's page come from the
    // bytes after the CALL, and flags decide conditions when known.
    set<int> walk(int start, int marker = -1, Returns *returns = nullptr, int ret = -1) {
        const bool exact = ret >= 0;
        set<int> sinks;
        set<vector<int>> seen;
        map<int,int> visits;     // exact walks merge states after a few visits
        set<int> callRets;       // return addresses of CALLs on this walk
        vector<State> work;
        State s0;
        s0.pc = start;
        s0.r.fill(-1);
        s0.cell.fill(-1);
        // An exact walk has unknown caller slots below the return address,
        // since helpers pop the arguments pushed before the CALL.
        const size_t slots = exact ? 16 : 0;
        s0.stack.assign(slots,-1);
        if (marker >= 0) s0.stack.insert(s0.stack.end(),{marker >> 8, marker & 255});
        work.push_back(s0);
        int steps = 0;
        auto sink = [&](State &s, int v) {
            if (marker >= 0 && v >= marker && v < marker+256) {
                returns->offsets.insert(v-marker);
                return false;
            }
            if (!executable(v)) return false;
            // A jump nearer the call site than the helper enters the
            // caller's code, as a switch helper does.
            if (exact && s.stack.size() <= slots && abs(v-ret) < abs(v-start)) s.left = true;
            // Returning after a CALL is direct flow, traced with the CALL.
            // After a block move the image at v may not be what runs.
            if (!code.count(v) && !callRets.count(v) && !s.moved) sinks.insert(v);
            s.pc = v;
            return true;
        };
        const size_t base = (marker >= 0 ? 2 : 0) + slots;
        auto pop = [&](State &s) {
            if (s.stack.size() <= base) {
                s.touched = true;
                if (returns) returns->consumed = true;
            }
            if (s.stack.empty()) return -1;
            int v = s.stack.back();
            s.stack.pop_back();
            return v;
        };
        // A helper that reads inline bytes takes its return address
        // before jumping through a computed one.
        auto unknownExit = [&](const State &s) {
            if (returns && s.touched && !s.lost && s.read && !s.left) returns->unknown = true;
        };
        // Note a memory read through a pointer into the marker's page.
        auto readVia = [&](State &s, int hi) {
            if (marker >= 0 && s.r[hi] == (marker >> 8)) {
                s.read = true;
                if (returns) returns->reads = true;
            }
        };
        // A byte at a known address, in an exact walk.
        auto peek = [&](const State &s, int a) {
            if (!exact || a < 0 || s.moved) return -1;
            if (a >= marker && a < marker+256) a = ret + (a-marker);
            auto it = s.mem.find(a);
            if (it != s.mem.end()) return it->second < 0 ? -1 : it->second & 255;
            it = s.mem.find((a-1) & 65535);
            if (it != s.mem.end()) return it->second < 0 ? -1 : it->second >> 8;
            if (!executable(a) || written.count(a)) return -1;
            return int(b[a]);
        };
        // A write through an unknown pointer. An exact walk keeps cells
        // that hold a pointer into the bytes after the CALL.
        auto forget = [&](State &s) {
            if (!exact) { s.mem.clear(); return; }
            for (auto it = s.mem.begin(); it != s.mem.end(); )
                if (it->second >= 0 && (it->second >> 8) == (marker >> 8)) ++it;
                else it = s.mem.erase(it);
        };
        auto push = [&](State &s, int hi, int lo) {
            s.stack.push_back(hi);
            s.stack.push_back(lo);
        };
        while (!work.empty() && steps < 4000) {
            State s = move(work.back());
            work.pop_back();
            for (;;) {
                if (++steps >= 4000) {
                    if (exact && !s.left) returns->unknown = true;
                    break;
                }
                vector<int> key{s.pc,int(s.stack.size())};
                if (exact && ++visits[s.pc] <= 16) {
                    key.insert(key.end(),s.r.begin(),s.r.end());
                    key.insert(key.end(),s.stack.begin(),s.stack.end());
                    key.insert(key.end(),{s.zf,s.sf,s.cf});
                }
                if (!executable(s.pc) || !seen.insert(key).second) break;
                int pc = s.pc, p = pc, ixr = -1;
                Ins ins = decode(b,pc);
                if (ins.text.empty() || pc+ins.size > limit) break;
                if (b[p] == 0xdd || b[p] == 0xfd) ixr = b[p++] == 0xdd ? 0 : 1;
                int op = b[p], next = pc+ins.size, nn = word(b,p+1);
                int x = op >> 6, y = (op >> 3) & 7, z = op & 7;
                auto [wh, wl, wc] = wide(ixr);
                static const int r8[] = {B,C,D,E,H,L,-1,A};
                const int pairHi[] = {B,D,wh}, pairLo[] = {C,E,wl};
                // (HL) or (IX+d) as a stack byte, or -1.
                const int disp = ixr < 0 ? 0 : int8_t(b[p+1]);
                auto mslot = [&]() { return slot(s,wc,disp); };
                auto mread = [&]() {
                    int i = mslot();
                    return i >= 0 ? s.stack[i] : ixr < 0 ? peek(s,pairOf(s,H,L)) : -1;
                };
                // A write through (HL) or (IX+d) changes a stack byte or memory.
                auto mwrite = [&](int v) {
                    int i = mslot();
                    if (i >= 0) s.stack[i] = v; else forget(s);
                };
                s.pc = next;
                if (op == 0xed) {
                    int sub = b[p+1], k = (sub >> 4) & 3;
                    int addr = word(b,p+2);
                    unflag(s);
                    if (sub == 0xb1 && exact) {            // CPIR over known bytes
                        int a = s.r[A], h = pairOf(s,H,L), n = pairOf(s,B,C), hit = -1;
                        for (int i = 0; a >= 0 && h >= 0 && n >= 0 && i < 1024; ++i) {
                            int v = peek(s,h);
                            if (v < 0) break;
                            h = (h+1) & 65535;
                            n = (n-1) & 65535;
                            if (v == a || n == 0) { hit = v == a; break; }
                        }
                        if (hit >= 0) {
                            setPair(s,H,L,h);
                            setPair(s,B,C,n);
                            s.zf = hit;
                        } else {
                            setPair(s,B,C,-1);
                            setPair(s,H,L,-1);
                        }
                        continue;
                    }
                    if ((sub & 0xcf) == 0x4b) {            // LD rr,(nn)
                        if (k == 3) { s.stack.clear(); s.lost = true; continue; }
                        auto it = s.mem.find(addr);
                        setPair(s,pairHi[k],pairLo[k],it == s.mem.end() ? -1 : it->second);
                    } else if ((sub & 0xcf) == 0x43) {     // LD (nn),rr
                        int v = k == 3 ? -1 : pairOf(s,pairHi[k],pairLo[k]);
                        s.mem[addr] = v;
                        if (v >= 0 && !s.moved) stores[addr].insert(v);
                    } else if (sub == 0x45 || sub == 0x4d) { // RETN, RETI
                        int lo = pop(s), hi = pop(s);
                        if (lo < 0 || hi < 0 || !sink(s,hi << 8 | lo)) break;
                    } else if ((sub & 0xc7) == 0x40) {     // IN r,(C)
                        if (r8[(sub >> 3) & 7] >= 0) setReg(s,r8[(sub >> 3) & 7],-1);
                    } else if ((sub & 0xc7) == 0x42) {     // ADC/SBC HL,rr
                        setPair(s,H,L,-1);
                    } else if (sub >= 0xa0) {              // block transfers
                        readVia(s,H);
                        if ((sub & 7) == 0) s.moved = true;  // LDI, LDD, LDIR, LDDR
                        setPair(s,B,C,-1);
                        setPair(s,D,E,-1);
                        setPair(s,H,L,-1);
                        forget(s);
                    } else if (sub == 0x44 || sub == 0x57 || sub == 0x5f) {
                        setReg(s,A,-1);
                    } else if (sub == 0x67 || sub == 0x6f) {
                        setReg(s,A,-1);
                        forget(s);
                    }
                    continue;
                }
                if (op == 0xcb) {
                    int sub = b[p + (ixr < 0 ? 1 : 2)];
                    int target = r8[sub & 7];
                    if (target < 0 || ixr >= 0) readVia(s,wh);
                    unflag(s);
                    if ((sub >> 6) == 1) continue;         // BIT
                    if (ixr >= 0 || target < 0) mwrite(-1);
                    if (target >= 0) setReg(s,target,-1);
                    continue;
                }
                if (x == 1) {                              // LD r,r'
                    if (op == 0x76) break;                 // HALT
                    int dst = r8[y], src = r8[z];
                    if (src < 0) readVia(s,wh);
                    if (dst < 0) { mwrite(s.r[src]); continue; }
                    // Without a prefix the H and L forms name H and L.
                    int v = src >= 0 ? s.r[src] : mread();
                    int from = ixr >= 0 ? -1 : src >= 0 ? s.from[src] :
                               pairOf(s,H,L) < 0 ? s.table[0] : -1;
                    int pg = ixr >= 0 ? -1 : src >= 0 ? s.page[src] :
                             s.r[H] >= 0 && s.r[L] < 0 ? s.r[H] : -1;
                    setReg(s,dst,v);
                    if (v < 0) { s.from[dst] = from; s.page[dst] = pg; }
                    continue;
                }
                if (x == 2) {                              // ALU A,r
                    if (z == 6) readVia(s,wh);
                    alu(s,y,z == 7, r8[z] >= 0 ? s.r[r8[z]] : mread(),exact);
                    continue;
                }
                if (x == 0) {
                    switch (z) {
                    case 0:
                        if (y == 0) continue;              // NOP
                        if (y == 1) {
                            swap(s.r[A],s.r[A2]);
                            swap(s.from[A],s.from[A2]);
                            swap(s.page[A],s.page[A2]);
                            unflag(s);
                            continue;
                        }
                        if (y == 2) {                      // DJNZ
                            int v = s.r[B] < 0 ? -1 : (s.r[B]-1) & 255;
                            setReg(s,B,exact ? v : -1);
                            if (exact && v >= 0) { if (v) s.pc = ins.target; continue; }
                        }
                        if (y == 3) { s.pc = ins.target; continue; }
                        if (y >= 4 && exact) {             // JR cc
                            int h = holds(s,y-4);
                            if (h == 1) { s.pc = ins.target; continue; }
                            if (h == 0) continue;
                        }
                        work.push_back(s);
                        work.back().pc = ins.target;
                        continue;
                    case 1: {
                        int k = y >> 1;
                        if (!(y & 1)) {                    // LD rr,nn
                            if (k == 3) { s.stack.clear(); s.lost = true; continue; }
                            setPair(s,pairHi[k],pairLo[k],nn);
                        } else {                           // ADD HL,rr
                            unflag(s);
                            int lhs = pairOf(s,wh,wl);
                            int rhs = k == 3 ? -1 : pairOf(s,pairHi[k],pairLo[k]);
                            // A constant table address plus an unknown index.
                            auto tableAt = [&](int v) {
                                return (executable(v) && !code.count(v)) || copiedFrom(v) >= 0;
                            };
                            int table = ixr >= 0 || k >= 2 ? -1 :
                                        lhs >= 0 && rhs < 0 && tableAt(lhs) ? lhs :
                                        rhs >= 0 && lhs < 0 && tableAt(rhs) ? rhs :
                                        lhs < 0 && rhs < 0 ? s.table[0] : -1;
                            setPair(s,wh,wl,lhs >= 0 && rhs >= 0 ? (lhs+rhs) & 65535 : -1);
                            if (ixr < 0 && pairOf(s,H,L) < 0) s.table[0] = table;
                            if (k == 3 && lhs >= 0)        // SP+n is a stack byte
                                s.sp[wc] = int(s.stack.size()) - 1 - (lhs >= 0x8000 ? lhs - 65536 : lhs);
                        }
                        continue;
                    }
                    case 2:
                        if (op == 0x2a) {                  // LD HL,(nn)
                            auto it = s.mem.find(nn);
                            setPair(s,wh,wl,it == s.mem.end() ? -1 : it->second);
                            s.cell[wc] = nn;
                            // A cell no decoded code stores to that holds the
                            // address of a table in the image, as for a
                            // pointer to a global vector of procedures.
                            int t = executable(nn) && executable(nn+1) && !written.count(nn) &&
                                    !written.count(nn+1) ? word(b,nn) : -1;
                            if (ixr < 0 && it == s.mem.end() && executable(t) && !code.count(t) &&
                                !inside(t))
                                s.table[0] = t;
                        } else if (op == 0x22) {           // LD (nn),HL
                            int v = pairOf(s,wh,wl);
                            s.mem[nn] = v;
                            if (v >= 0 && !s.moved) stores[nn].insert(v);
                        } else if (op == 0x0a || op == 0x1a || op == 0x3a) {
                            if (op != 0x3a) readVia(s,op == 0x0a ? B : D);
                            int i = op == 0x1a ? slot(s,DESLOT,0) : -1;
                            setReg(s,A,op == 0x3a ? -1 : i >= 0 ? s.stack[i] :
                                       peek(s,op == 0x0a ? pairOf(s,B,C) : pairOf(s,D,E)));
                        } else if (op == 0x32) {
                            s.mem.erase(nn);
                            s.mem.erase(nn-1);
                        } else if (op == 0x12 && slot(s,DESLOT,0) >= 0) {
                            s.stack[slot(s,DESLOT,0)] = s.r[A];   // LD (DE),A on the stack
                        } else forget(s);              // LD (BC),A / LD (DE),A
                        continue;
                    case 3: {
                        int k = y >> 1;
                        if (k == 3) {                      // INC SP, DEC SP
                            if (y & 1) s.stack.push_back(-1);
                            else pop(s);
                            continue;
                        }
                        int v = pairOf(s,pairHi[k],pairLo[k]);
                        int sl = k == 2 ? wc : k == 1 ? int(DESLOT) : -1;
                        int at = sl >= 0 ? s.sp[sl] : NONE;
                        // INC HL keeps pointing into the same table.
                        int t = k == 2 && ixr < 0 ? s.table[0] : k == 1 ? s.table[1] : -1;
                        setPair(s,pairHi[k],pairLo[k],v < 0 ? -1 : (v + (y & 1 ? -1 : 1)) & 65535);
                        if (v < 0 && t >= 0) s.table[k == 2 ? 0 : 1] = t;
                        if (at != NONE) s.sp[sl] = at + (y & 1 ? 1 : -1);  // higher address, lower index
                        continue;
                    }
                    case 4: case 5:                        // INC r, DEC r
                        if (r8[y] < 0) readVia(s,wh);
                        if (r8[y] < 0 || ixr >= 0) { mwrite(-1); s.zf = s.sf = -1; }
                        // INC H or DEC H with L unknown steps between the
                        // pages of a split table.
                        else if ((exact || (r8[y] == H && s.r[L] < 0)) && s.r[r8[y]] >= 0) {
                            int v = (s.r[r8[y]] + (z == 4 ? 1 : -1)) & 255;
                            setReg(s,r8[y],v);
                            flag(s,v,s.cf);
                        } else { setReg(s,r8[y],-1); s.zf = s.sf = -1; }
                        continue;
                    case 6:                                // LD r,n
                        if (r8[y] < 0) mwrite(b[p + (ixr < 0 ? 1 : 2)]);
                        else if (ixr >= 0) forget(s);
                        else setReg(s,r8[y],b[p+1]);
                        continue;
                    case 7:
                        if (y < 6) setReg(s,A,-1);         // rotates, DAA, CPL
                        unflag(s);
                        continue;
                    }
                }
                // x == 3
                switch (z) {
                case 0:                                    // RET cc
                    if (exact && holds(s,y) == 0) continue;
                    if (exact && holds(s,y) == 1) {
                        bool empty = s.stack.size() < slots+2;
                        int lo = pop(s), hi = pop(s);
                        if ((lo < 0 || hi < 0) && !empty) unknownExit(s);
                        if (lo < 0 || hi < 0 || !sink(s,hi << 8 | lo)) goto stop;
                        continue;
                    }
                    work.push_back(s);
                    { State &t = work.back();
                      bool empty = t.stack.size() < slots+2;
                      int lo = pop(t), hi = pop(t);
                      if ((lo < 0 || hi < 0) && !(exact && empty)) unknownExit(t);
                      if (lo < 0 || hi < 0 || !sink(t,hi << 8 | lo)) work.pop_back(); }
                    continue;
                case 1:
                    if (!(y & 1)) {                        // POP
                        int k = y >> 1, lo = pop(s), hi = pop(s);
                        if (k == 3) { setReg(s,A,hi); unflag(s); }
                        else { setReg(s,pairHi[k],hi); setReg(s,pairLo[k],lo); }
                        continue;
                    }
                    if (y == 1) {                          // RET
                        bool empty = s.stack.size() < slots+2;
                        int lo = pop(s), hi = pop(s);
                        if ((lo < 0 || hi < 0) && !(exact && empty)) unknownExit(s);
                        if (lo < 0 || hi < 0 || !sink(s,hi << 8 | lo)) goto stop;
                        continue;
                    }
                    if (y == 3) {                          // EXX
                        for (int i = 0; i < 6; ++i) swap(s.r[B+i],s.r[B2+i]);
                        for (int i = 0; i < 6; ++i) swap(s.from[B+i],s.from[B2+i]);
                        for (int i = 0; i < 6; ++i) swap(s.page[B+i],s.page[B2+i]);
                        s.table.fill(-1);
                        s.cell[0] = -1;
                        s.sp[0] = s.sp[DESLOT] = NONE;
                        continue;
                    }
                    if (y == 5) {                          // JP (HL)
                        int v = pairOf(s,wh,wl);
                        if (v < 0 && ixr < 0 && s.from[H] >= 0 && s.from[H] == s.from[L])
                            tables.insert(s.from[H]);
                        if (v < 0 && ixr < 0 && s.page[H] >= 0 && s.page[L] >= 0 &&
                            s.page[H] != s.page[L])
                            splitTables.insert({s.page[L] << 8,s.page[H] << 8});
                        if (v < 0) {
                            // The address after the jump on top of the stack
                            // is the return of a call made through HL, as by
                            // PUSH of the return then the target loaded from
                            // the stack, or EX (SP),HL.
                            int n = int(s.stack.size());
                            if (n >= 2 && s.stack[n-1] >= 0 && s.stack[n-2] >= 0 &&
                                (s.stack[n-2] << 8 | s.stack[n-1]) == next &&
                                executable(next) && !code.count(next) && !s.moved)
                                sinks.insert(next);
                            unknownExit(s);
                            if (s.cell[wc] >= 0) jumpCells.insert(s.cell[wc]);
                            goto stop;
                        }
                        if (!sink(s,v)) goto stop;
                        continue;
                    }
                    s.stack.clear();                       // LD SP,HL: a new stack
                    s.lost = true;
                    continue;
                case 2:                                    // JP cc,nn
                    if (exact && holds(s,y) >= 0) {
                        if (holds(s,y)) s.pc = nn;
                        continue;
                    }
                    work.push_back(s);
                    work.back().pc = nn;
                    continue;
                case 3:
                    if (y == 0) { s.pc = nn; continue; }   // JP nn
                    if (y == 3) { setReg(s,A,-1); continue; } // IN A,(n)
                    if (y == 4) {                          // EX (SP),HL
                        int n = int(s.stack.size());
                        if (n <= int(base)) {
                            s.touched = true;
                            if (returns) returns->consumed = true;
                        }
                        int lo = n >= 1 ? s.stack[n-1] : -1, hi = n >= 2 ? s.stack[n-2] : -1;
                        if (n >= 1) s.stack[n-1] = s.r[wl];
                        if (n >= 2) s.stack[n-2] = s.r[wh];
                        setReg(s,wh,hi);
                        setReg(s,wl,lo);
                        continue;
                    }
                    if (y == 5) {                          // EX DE,HL
                        swap(s.r[D],s.r[H]);
                        swap(s.r[E],s.r[L]);
                        swap(s.from[D],s.from[H]);
                        swap(s.from[E],s.from[L]);
                        swap(s.page[D],s.page[H]);
                        swap(s.page[E],s.page[L]);
                        swap(s.table[0],s.table[1]);
                        s.cell[0] = -1;
                        swap(s.sp[0],s.sp[DESLOT]);
                        continue;
                    }
                    continue;                              // OUT, DI, EI
                case 4: case 5:
                    if (z == 5 && !(y & 1)) {              // PUSH
                        int k = y >> 1;
                        if (k == 3) push(s,s.r[A],-1);
                        else push(s,s.r[pairHi[k]],s.r[pairLo[k]]);
                        continue;
                    }
                    if (z == 4 || y == 1) {                // CALL cc,nn / CALL nn
                        if (z == 4 && exact && holds(s,y) == 0) continue;
                        if (z == 4 && exact && holds(s,y) == 1) z = 5;
                        State t = s;
                        // Pointer walks step over helpers that read inline
                        // bytes, to the one place they are known to return.
                        if (!exact && executable(nn) && returnsOf(nn).reads) {
                            const Returns &r = returnsOf(nn);
                            if (r.unknown || r.offsets.size() != 1) {
                                if (z == 4) continue;
                                goto stop;
                            }
                            clobber(t);
                            t.mem.clear();
                            t.pc = next + *r.offsets.begin();
                        } else if (executable(nn)) {
                            callRets.insert(next);
                            push(t,next >> 8,next & 255);
                            t.pc = nn;
                        } else {                           // BDOS and other system calls
                            clobber(t);
                            t.mem.clear();
                        }
                        if (z == 4) work.push_back(move(t));
                        else s = move(t);
                        continue;
                    }
                    break;
                case 6:                                    // ALU A,n
                    alu(s,y,false,b[p+1],exact);
                    continue;
                case 7: {                                  // RST
                    // A vector that startup code fills from the image runs
                    // the copy's source, as a CALL would.
                    int t = copiedFrom(y*8);
                    if (t < 0) goto stop;
                    callRets.insert(next);
                    push(s,next >> 8,next & 255);
                    s.pc = t;
                    continue;
                }
                }
                break;
            }
            stop:;
        }
        return sinks;
    }

    // ALU operation y on A and v (-1 if unknown); self names A as v.
    static void alu(State &s, int y, bool self, int v, bool exact) {
        int a = s.r[A];
        if (!exact) { if (y != 7) setReg(s,A,-1); return; }
        if (self && (y == 2 || y == 5)) { setReg(s,A,0); flag(s,0,0); return; } // SUB A, XOR A
        bool carryIn = y == 1 || y == 3;
        if (a < 0 || v < 0 || (carryIn && s.cf < 0)) {
            if (y != 7) setReg(s,A,-1);
            unflag(s);
            return;
        }
        int c = carryIn ? s.cf : 0, r;
        switch (y) {
        case 0: case 1: r = a + v + c; break;
        case 2: case 3: case 7: r = a - v - c; break;
        case 4: r = a & v; break;
        case 5: r = a ^ v; break;
        default: r = a | v; break;
        }
        flag(s,r,y < 4 || y == 7 ? (r < 0 || r > 255) : 0);
        if (y != 7) setReg(s,A,r & 255);
    }

    // Where the CALL at one site returns, from an exact walk.
    const Returns &returnsAt(int target, int ret) {
        auto it = sites.find({target,ret});
        if (it != sites.end()) return it->second;
        noteWrites();
        Returns &r = sites[{target,ret}];
        r.exact = true;
        if (page >= 0) r.targets = walk(target,page,&r,ret);
        return r;
    }

    // Where a CALL to target returns, relative to its return address.
    // Nothing is known when no marker page is free.
    const Returns &returnsOf(int target) {
        auto it = summaries.find(target);
        if (it != summaries.end()) return it->second;
        Returns &r = summaries[target];
        if (page >= 0) walk(target,page,&r);
        return r;
    }

    // Image bytes that startup code copies with LDIR to RAM outside the
    // image, such as the RST vectors, as destination -> {source, length}.
    // HL, DE and BC come from constant loads just before the LDIR, or from
    // a list of {length, destination, bytes} records walked by the copy
    // loop that initialized-data startup code uses.
    map<int,pair<int,int>> copies;
    size_t copiesFor = 0;

    void noteCopies() {
        if (copiesFor == code.size()) return;
        copiesFor = code.size();
        copies.clear();
        auto add = [&](int dst, int src, int len) {
            if (len > 0 && src >= origin && src+len <= limit &&
                ((dst >= limit && dst+len <= 65536) || (dst >= 0 && dst+len <= origin)))
                copies[dst] = {src,len};
        };
        static const Bytes records = {0xed,0xb0,0x4e,0x23,0x46,0x23,0x5e,0x23,0x56,0x23,
                                      0x78,0xb1,0x20,0xf2};
        for (auto it = code.begin(); it != code.end(); ++it) {
            int pc = it->first;
            if (b[pc] != 0xed || b[pc+1] != 0xb0) continue;
            // LD HL,T / JR +2 / LDIR / record loop.
            if (pc >= origin+5 && pc+int(records.size()) <= limit && b[pc-5] == 0x21 &&
                b[pc-2] == 0x18 && b[pc-1] == 2 && code.count(pc-5) &&
                equal(records.begin(),records.end(),b.begin()+pc)) {
                for (int t = word(b,pc-4), n = 0; t+4 <= limit && n < 64; ++n) {
                    int len = word(b,t);
                    if (!len) break;
                    add(word(b,t+2),t+4,len);
                    t += 4+len;
                }
                continue;
            }
            // Up to three contiguous constant loads of BC, DE and HL.
            array<int,3> v{-1,-1,-1};
            auto p = it;
            for (int n = 0; n < 3 && p != code.begin(); ++n) {
                auto q = prev(p);
                int op = b[q->first];
                if (q->first + q->second.size != p->first || (op & 0xcf) != 1 || op == 0x31) break;
                if (v[op >> 4] < 0) v[op >> 4] = word(b,q->first+1);
                p = q;
            }
            if (v[0] >= 0 && v[1] >= 0 && v[2] >= 0) add(v[1],v[2],v[0]);
        }
    }

    // The image address a copied RAM address holds, or -1.
    int copiedFrom(int a) const {
        auto it = copies.upper_bound(a);
        if (it == copies.begin()) return -1;
        --it;
        int off = a - it->first;
        return off < it->second.second ? it->second.first + off : -1;
    }

    // Whether v lies between the bytes of a decoded instruction.
    bool inside(int v) const {
        auto it = code.upper_bound(v);
        return it != code.begin() && prev(it)->first < v &&
               v < prev(it)->first + prev(it)->second.size;
    }

    // Whether RST n runs a routine that startup code copied from the image
    // and that returns to the instruction after the RST, as a CALL does,
    // without reading inline bytes there or taking its return address.
    bool rstReturns(int n) {
        noteCopies();
        int t = copiedFrom(n);
        if (t < 0) return false;
        const Returns &r = returnsOf(t);
        if (r.reads || r.unknown) return false;
        return r.offsets.empty() ? !r.consumed : r.offsets.size() == 1 && r.offsets.count(0);
    }

    // Walk from constant loads and cell loads in decoded code.
    set<int> run() {
        found.clear();
        noteCopies();
        noteWrites();
        for (const auto &[pc,ins] : code) {
            int p = pc, ixr = b[p] == 0xdd || b[p] == 0xfd;
            int op = b[p+ixr];
            int k = word(b,p+ixr+1);
            bool constant = (op & 0xcf) == 1 && (op != 0x31) &&
                            ((executable(k) && !code.count(k)) || copiedFrom(k) >= 0);
            bool cellLoad = op == 0x2a || (op == 0xed && (b[p+1] & 0xcf) == 0x4b);
            // Decoded code a constant names, such as a dispatcher whose
            // address handlers keep in IY, is walked from its entry once.
            if ((op & 0xcf) == 1 && op != 0x31 && code.count(k) && entries.insert(k).second)
                for (int v : walk(k)) found.insert(v);
            if (!constant && !cellLoad) continue;
            for (int v : walk(pc)) found.insert(v);
        }
        // A jumped-through cell holds what walks stored there or, when no
        // decoded code stores to it, its initial value in the image, as
        // for a function held in a global.
        for (int c : jumpCells) {
            auto it = stores.find(c);
            if (it != stores.end()) {
                for (int v : it->second)
                    if (executable(v) && !code.count(v)) found.insert(v);
                continue;
            }
            if (!executable(c) || !executable(c+1) || written.count(c) || written.count(c+1))
                continue;
            int v = word(b,c);
            if (executable(v) && !code.count(v) && !inside(v)) found.insert(v);
        }
        for (int t : tables)
            for (int v : tableEntries(t))
                if (!code.count(v)) found.insert(v);
        // Each index of a split table whose two bytes form an address in
        // the image. Bytes that decoded code stores to are not known.
        for (auto [lo,hi] : splitTables)
            for (int i = 0; i < 256; ++i) {
                int a = lo+i, c = hi+i;
                if (!executable(a) || !executable(c) || written.count(a) || written.count(c))
                    continue;
                int v = b[a] | b[c] << 8;
                if (executable(v) && !code.count(v) && !inside(v)) found.insert(v);
            }
        return found;
    }

    // The words of a table that code indexes and jumps through. A word is
    // the image's own, or the constants walks stored there when the
    // program fills the table at startup. The table ends before the next
    // other address decoded code names as data, at a word that is not an
    // address in the image or that points inside a decoded instruction, or
    // at code one of its own entries names, so data after the table is not
    // taken for code. A table in RAM that
    // startup code copies from the image is read from its source bytes,
    // up to the end of the copy.
    vector<int> tableEntries(int t) const {
        auto codeAddresses = [&](int a) {
            auto it = stores.find(a);
            if (it == stores.end() || it->second.empty()) return false;
            for (int v : it->second) if (!executable(v)) return false;
            return true;
        };
        int src = t, end = limit;
        if (!executable(t)) {
            src = copiedFrom(t);
            if (src < 0) return {};
            auto it = prev(copies.upper_bound(t));
            end = it->first + it->second.second;
        }
        for (const auto &[pc,ins] : code) {
            int p = pc + (b[pc] == 0xdd || b[pc] == 0xfd), op = b[p];
            int a = -1;
            if ((op & 0xcf) == 1 || op == 0x22 || op == 0x2a || op == 0x32 || op == 0x3a)
                a = word(b,p+1);
            else if (op == 0xed && (b[p+1] & 0xc7) == 0x43) a = word(b,p+2);
            if (a > t && a < end && !codeAddresses(a)) end = a;
            if (pc > t && pc < end) end = pc;   // decoded code after the table
        }
        // Bytes of instructions reachable from the entries accepted so far,
        // decoded ahead of the disassembler, which has not seen them yet.
        // The table ends at a word one of those instructions overlaps.
        set<int> covered, seen;
        int budget = 4000;
        auto cover = [&](int v) {
            vector<int> work{v};
            while (!work.empty() && budget > 0) {
                int pc = work.back();
                work.pop_back();
                if (!executable(pc) || code.count(pc) || !seen.insert(pc).second) continue;
                --budget;
                Ins ins = decode(b,pc);
                for (int k = 0; k < ins.size; ++k) covered.insert(pc+k);
                if (ins.target >= 0) work.push_back(ins.target);
                if (!ins.stop) work.push_back(pc+ins.size);
            }
        };
        vector<int> out;
        for (int a = t; a+1 < end && out.size() < 256; a += 2) {
            if (src == t && (covered.count(a) || covered.count(a+1))) break;
            vector<int> words;
            if (codeAddresses(a)) words.assign(stores.at(a).begin(),stores.at(a).end());
            else words.push_back(word(b,src+(a-t)));
            bool ok = true;
            for (int v : words) ok = ok && executable(v) && !inside(v);
            if (!ok) break;
            if (src == t) for (int v : words) cover(v);
            out.insert(out.end(),words.begin(),words.end());
            // The table cannot run into code that one of its entries names,
            // as for handlers placed right after it.
            for (int v : words)
                if (src == t && v > a && v < end) end = v;
        }
        return out;
    }
};
