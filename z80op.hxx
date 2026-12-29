// One parsed Z80 instruction: size, timing, register effects and an exact
// model of what it computes. The flow pass uses the model twice, once with
// symbolic values to find rewrites and once with numbers to check them.
namespace z80 {

// Register bits follow the Z80 encoding: B C D E H L - A. Flags are tracked
// separately; HN stands for H and N. The undocumented bits are ignored.
enum { RB=1, RC=2, RD=4, RE=8, RH=16, RL=32, RA=128, IX=256, IY=512,
       CF=1024, ZF=2048, SF=4096, PF=8192, HN=16384,
       BC=RB|RC, DE=RD|RE, HL=RH|RL, REGS=BC|DE|HL|RA|IX|IY,
       FLAGS=CF|ZF|SF|PF|HN, ALL=REGS|FLAGS };
enum { rB, rC, rD, rE, rH, rL, rM, rA };
enum { pBC, pDE, pHL, pSP, pAF, pIX, pIY };

inline int pairMask(int p) {
    static const int m[] = {BC,DE,HL,0,RA|FLAGS,IX,IY};
    return m[p];
}

struct Arg {
    enum Kind { None, Reg, Pair, Ind, Abs, Idx, Imm } k = None;
    int r = 0, v = 0;      // register or pair; address, displacement or value
    bool operator==(const Arg &o) const { return k==o.k && r==o.r && v==o.v; }
};

struct Op {
    string text, name;
    Arg x, y;
    string cond, target;   // branches: condition and destination label
    int size = 0, cycles = 0;
    int rd = 0, wr = 0;    // registers read, and certainly overwritten
    int mw = 0;            // registers possibly overwritten
    bool load = false, store = false, stack = false;
    bool opaque = false;   // not modelled: a call, block move, I/O, ...
    bool control = false;  // ends a block
    int callee = -1;       // block index of a CALL target
};

inline int condMask(const string &c) {
    if (c == "z" || c == "nz") return ZF;
    if (c == "c" || c == "nc") return CF;
    if (c == "pe" || c == "po") return PF;
    return c.empty() ? 0 : SF;
}

inline bool isCond(const string &s) {
    static const set<string> cc = {"nz","z","nc","c","po","pe","p","m"};
    return cc.count(s) != 0;
}

inline Arg parseArg(const string &s) {
    static const map<string,int> regs = {{"b",rB},{"c",rC},{"d",rD},{"e",rE},{"h",rH},{"l",rL},{"a",rA}};
    static const map<string,int> pairs = {{"bc",pBC},{"de",pDE},{"hl",pHL},{"sp",pSP},{"af",pAF},{"ix",pIX},{"iy",pIY}};
    Arg a;
    if (s.empty()) return a;
    auto number = [](const string &t) { return t.size() > 2 && t[0] == '0' && t.back() == 'h'; };
    auto r = regs.find(s);
    if (r != regs.end()) { a.k = Arg::Reg; a.r = r->second; return a; }
    auto p = pairs.find(s);
    if (p != pairs.end()) { a.k = Arg::Pair; a.r = p->second; return a; }
    if (number(s)) { a.k = Arg::Imm; a.v = stoi(s,nullptr,16); return a; }
    if (s.front() == '(' && s.back() == ')') {
        string t = s.substr(1,s.size()-2);
        if (number(t)) { a.k = Arg::Abs; a.v = stoi(t,nullptr,16); return a; }
        p = pairs.find(t);
        if (p != pairs.end()) { a.k = Arg::Ind; a.r = p->second; return a; }
        if (t.size() > 3 && (t[2] == '+' || t[2] == '-') && t[0] == 'i') {
            a.k = Arg::Idx; a.r = t[1] == 'x' ? pIX : pIY; a.v = stoi(t.substr(2));
            return a;
        }
    }
    return a;
}

// False if the text is not an instruction the listing can contain.
inline bool parse(const string &text, Op &o) {
    o = Op();
    o.text = text;
    auto sp = text.find(' ');
    o.name = text.substr(0,sp);
    string args = sp == string::npos ? "" : text.substr(sp+1);
    auto comma = args.find(',');
    string a = args.substr(0,comma), b = comma == string::npos ? "" : args.substr(comma+1);
    const string &n = o.name;
    auto done = [&](int size, int cycles, int rd, int wr) {
        o.size = size; o.cycles = cycles; o.rd = rd; o.wr = o.mw = wr;
        return true;
    };
    auto opaque = [&](int size, int cycles, int rd, int wr) {
        o.opaque = true;
        return done(size,cycles,rd,wr);
    };

    if (n == "jp" || n == "jr" || n == "djnz" || n == "call" || n == "ret" || n == "rst") {
        o.control = n != "call" && n != "rst";
        if (n == "rst") return opaque(1,11,ALL,ALL);
        if (n == "ret") { o.cond = a; return done(1,a.empty() ? 10 : 11,condMask(a),0); }
        if (n == "jp" && !a.empty() && a[0] == '(')
            return done(a == "(hl)" ? 1 : 2,a == "(hl)" ? 4 : 8,ALL,0);
        if (!b.empty()) { o.cond = a; o.target = b; } else o.target = a;
        if (o.target.empty()) return false;
        if (n == "djnz") return done(2,13,RB,RB);
        if (n == "call") { o.opaque = o.stack = o.load = o.store = true; return done(3,17,ALL,0); }
        return done(n == "jp" ? 3 : 2,n == "jp" ? 10 : 12,condMask(o.cond),0);
    }

    Arg &x = o.x, &y = o.y;
    x = parseArg(a);
    y = parseArg(b);
    if ((!a.empty() && x.k == Arg::None && a != "af'" && a != "i" && a != "r" && a != "(c)" &&
         n != "bit" && n != "set" && n != "res" && n != "im" && n != "ex")) return false;
    auto use = [](const Arg &g) {
        return g.k == Arg::Reg ? 1 << g.r : g.k == Arg::Pair || g.k == Arg::Ind || g.k == Arg::Idx ? pairMask(g.r) : 0;
    };
    auto isMem = [](const Arg &g) { return g.k == Arg::Ind || g.k == Arg::Abs || g.k == Arg::Idx; };
    bool xy = (x.k == Arg::Pair || x.k == Arg::Ind) && x.r >= pIX;

    if (n == "ld") {
        if (b.empty() || a == "i" || a == "r" || b == "i" || b == "r")
            return !b.empty() && opaque(2,9,ALL,ALL);
        if (x.k == Arg::None || y.k == Arg::None) return false;
        o.load = isMem(y); o.store = isMem(x);
        int rd = use(y) | (o.store ? use(x) : 0), wr = o.store ? 0 : use(x);
        if (x.k == Arg::Reg) {
            if (y.k == Arg::Reg) return done(1,4,rd,wr);
            if (y.k == Arg::Imm) return done(2,7,rd,wr);
            if (y.k == Arg::Ind) return done(1,7,rd,wr);
            if (y.k == Arg::Abs) return done(3,13,rd,wr);
            return y.k == Arg::Idx && done(3,19,rd,wr);
        }
        if (x.k == Arg::Pair) {
            if (x.r == pSP) o.stack = true;
            if (y.k == Arg::Imm) return done(xy ? 4 : 3,xy ? 14 : 10,rd,wr);
            if (y.k == Arg::Abs) return done(x.r == pHL ? 3 : 4,x.r == pHL ? 16 : 20,rd,wr);
            return y.k == Arg::Pair && x.r == pSP && done(y.r == pHL ? 1 : 2,y.r == pHL ? 6 : 10,rd,wr);
        }
        if (y.k == Arg::Reg) {
            if (x.k == Arg::Ind) return done(1,7,rd,wr);
            if (x.k == Arg::Abs) return done(3,13,rd,wr);
            return done(3,19,rd,wr);
        }
        if (y.k == Arg::Imm) return done(x.k == Arg::Idx ? 4 : 2,x.k == Arg::Idx ? 19 : 10,rd,wr);
        return x.k == Arg::Abs && y.k == Arg::Pair && done(y.r == pHL ? 3 : 4,y.r == pHL ? 16 : 20,rd,wr);
    }
    if (n == "push" || n == "pop") {
        if (x.k != Arg::Pair) return false;
        bool push = n == "push";
        o.stack = true;
        (push ? o.store : o.load) = true;
        return done(xy ? 2 : 1,(push ? 11 : 10)+(xy ? 4 : 0),push ? use(x) : 0,push ? 0 : use(x));
    }
    if (n == "ex") {
        if (text == "ex de,hl") return done(1,4,DE|HL,DE|HL);
        if (text == "ex af,af'") return opaque(1,4,RA|FLAGS,RA|FLAGS);
        if (y.k != Arg::Pair) return false;
        o.stack = o.load = o.store = true;
        return done(y.r >= pIX ? 2 : 1,y.r >= pIX ? 23 : 19,use(y),use(y));
    }
    if (text == "exx") return opaque(1,4,BC|DE|HL,BC|DE|HL);
    const int INC = ZF|SF|PF|HN;
    if (n == "inc" || n == "dec") {
        if (x.k == Arg::Pair) {
            if (x.r == pSP) o.stack = true;
            return done(xy ? 2 : 1,xy ? 10 : 6,use(x),use(x));
        }
        if (x.k == Arg::Reg) return done(1,4,use(x),use(x)|INC);
        o.load = o.store = true;
        return done(x.k == Arg::Idx ? 3 : 1,x.k == Arg::Idx ? 23 : 11,use(x),INC);
    }
    if (x.k == Arg::Pair && (n == "add" || n == "adc" || n == "sbc")) {
        if (y.k != Arg::Pair) return false;
        if (n == "add") return done(xy ? 2 : 1,xy ? 15 : 11,use(x)|use(y),use(x)|CF|HN);
        return done(2,15,use(x)|use(y)|CF,use(x)|FLAGS);
    }
    static const set<string> alu = {"add","adc","sub","sbc","and","or","xor","cp"};
    if (alu.count(n)) {
        if (b.empty()) y = x;          // the operand is always in y
        x = parseArg("a");
        if (y.k == Arg::Pair || y.k == Arg::None) return false;
        o.load = isMem(y);
        bool carry = n == "adc" || n == "sbc";
        bool self = y.k == Arg::Reg && y.r == rA && (n == "xor" || n == "sub");
        int size = y.k == Arg::Imm ? 2 : y.k == Arg::Idx ? 3 : 1;
        int cycles = y.k == Arg::Reg ? 4 : y.k == Arg::Idx ? 19 : 7;
        return done(size,cycles,self ? 0 : RA|use(y)|(carry ? CF : 0),(n == "cp" ? 0 : RA)|FLAGS);
    }
    if (text == "rla" || text == "rra") return done(1,4,RA|CF,RA|CF|HN);
    if (text == "rlca" || text == "rrca") return done(1,4,RA,RA|CF|HN);
    if (text == "cpl") return done(1,4,RA,RA|HN);
    if (text == "scf") return done(1,4,0,CF|HN);
    if (text == "ccf") return done(1,4,CF,CF|HN);
    if (text == "neg") return done(2,8,RA,RA|FLAGS);
    if (text == "nop") return done(1,4,0,0);
    static const set<string> rot = {"rl","rr","rlc","rrc","sla","sra","srl"};
    if (rot.count(n)) {
        o.load = o.store = isMem(x);
        int size = x.k == Arg::Idx ? 4 : 2, cycles = x.k == Arg::Reg ? 8 : x.k == Arg::Idx ? 23 : 15;
        return done(size,cycles,use(x)|(n == "rl" || n == "rr" ? CF : 0),(o.load ? 0 : use(x))|FLAGS);
    }
    if (n == "bit" || n == "set" || n == "res") {
        if (a.size() != 1 || y.k == Arg::None) return false;
        x.k = Arg::Imm;
        x.v = a[0]-'0';
        o.load = isMem(y);
        o.store = o.load && n != "bit";
        int size = y.k == Arg::Idx ? 4 : 2;
        int cycles = y.k == Arg::Reg ? 8 : n == "bit" ? (y.k == Arg::Idx ? 20 : 12) : (y.k == Arg::Idx ? 23 : 15);
        return done(size,cycles,use(y),n == "bit" ? INC : o.load ? 0 : use(y));
    }
    // The rest are kept as they are. Give exact register effects where useful.
    if (text == "daa") return opaque(1,4,RA|CF|HN,RA|FLAGS);
    if (text == "di" || text == "ei") return opaque(1,4,0,0);
    if (text == "ldir" || text == "lddr" || text == "ldi" || text == "ldd") {
        o.load = o.store = true;
        return opaque(2,21,BC|DE|HL,BC|DE|HL|PF|HN);
    }
    if (text == "halt") { o.control = true; return done(1,4,ALL,0); }
    if (text == "reti" || text == "retn") { o.control = true; return done(2,14,ALL,0); }
    // Assume they read everything, and list all they may change.
    static const map<string,int> misc = {{"im",0},{"rrd",RA|FLAGS},{"rld",RA|FLAGS},
        {"cpi",BC|HL|FLAGS},{"cpir",BC|HL|FLAGS},{"cpd",BC|HL|FLAGS},{"cpdr",BC|HL|FLAGS},
        {"ini",BC|HL|FLAGS},{"inir",BC|HL|FLAGS},{"ind",BC|HL|FLAGS},{"indr",BC|HL|FLAGS},
        {"outi",BC|HL|FLAGS},{"otir",BC|HL|FLAGS},{"outd",BC|HL|FLAGS},{"otdr",BC|HL|FLAGS},
        {"in",REGS|FLAGS},{"out",0}};
    auto other = misc.find(n);
    if (other != misc.end()) {
        o.load = o.store = true;
        opaque(2,21,ALL,0);
        o.mw = other->second;
        return true;
    }
    return false;
}

// Numeric execution of a modelled instruction. Memory defaults to a hash of
// its address, so a load from anywhere gives a repeatable value.
struct Machine {
    int r[8] = {}, ix = 0, iy = 0, sp = 0;
    int cf = 0, zf = 0, sf = 0, pf = 0, hn = 0;
    unsigned seed = 0;
    map<int,int> mem;

    static unsigned hash(unsigned a, unsigned b) {
        unsigned h = (a^0x9e3779b9u)*0x85ebca6bu + b*0xc2b2ae35u;
        h ^= h >> 15; h *= 0x2c1b3c6du; h ^= h >> 13;
        return h;
    }
    int peek(int a) const {
        a &= 65535;
        auto it = mem.find(a);
        return it != mem.end() ? it->second : hash(seed,a) & 255;
    }
    void poke(int a, int v) { mem[a & 65535] = v & 255; }
    int pair(int p) const {
        return p == pSP ? sp : p == pIX ? ix : p == pIY ? iy :
               p == pAF ? r[rA]*256 + (sf<<7|zf<<6|hn<<1|pf<<2|cf) : r[2*p]*256+r[2*p+1];
    }
    void setPair(int p, int v) {
        v &= 65535;
        if (p == pSP) sp = v;
        else if (p == pIX) ix = v;
        else if (p == pIY) iy = v;
        else if (p == pAF) {
            r[rA] = v >> 8; sf = v>>7&1; zf = v>>6&1; pf = v>>2&1; hn = v>>1&9; cf = v&1;
        } else { r[2*p] = v >> 8; r[2*p+1] = v & 255; }
    }
    int address(const Arg &a) const {
        return a.k == Arg::Abs ? a.v : (pair(a.r) + (a.k == Arg::Idx ? a.v : 0)) & 65535;
    }
    int get(const Arg &a) const {
        return a.k == Arg::Reg ? r[a.r] : a.k == Arg::Imm ? a.v & 255 : peek(address(a));
    }
    void put(const Arg &a, int v) {
        if (a.k == Arg::Reg) r[a.r] = v & 255;
        else poke(address(a),v);
    }
    static int parity(int v) { v ^= v>>4; v ^= v>>2; v ^= v>>1; return ~v & 1; }
    void szp(int v) { sf = v>>7&1; zf = !(v&255); pf = parity(v&255); }
    void logic(int v, int h) { r[rA] = v; szp(v); cf = 0; hn = h ? 8 : 0; }
    int sum(int a, int b, int c, bool sub) {     // hn: bit 3 is H, bit 0 is N
        int v = sub ? a-b-c : a+b+c, w = v & 255;
        cf = v < 0 || v > 255;
        hn = (((a^b^w)&16) ? 8 : 0) | (sub ? 1 : 0);
        pf = (sub ? ((a^b)&(a^w)) : (~(a^b)&(a^w)))>>7&1;
        sf = w>>7; zf = !w;
        return w;
    }
    void step(const Op &o) {
        const string &n = o.name;
        const Arg &x = o.x, &y = o.y;
        if (n == "nop") return;
        if (n == "ld") {
            if (x.k == Arg::Pair)
                setPair(x.r,y.k == Arg::Imm ? y.v : y.k == Arg::Pair ? pair(y.r) : peek(y.v)+256*peek(y.v+1));
            else if (y.k == Arg::Pair) { int v = pair(y.r); poke(x.v,v); poke(x.v+1,v>>8); }
            else put(x,get(y));
        } else if (n == "push") { int v = pair(x.r); sp = (sp-2)&65535; poke(sp,v); poke(sp+1,v>>8); }
        else if (n == "pop") { setPair(x.r,peek(sp)+256*peek(sp+1)); sp = (sp+2)&65535; }
        else if (n == "ex") {
            if (x.k == Arg::Pair) { int t = pair(pDE); setPair(pDE,pair(pHL)); setPair(pHL,t); }
            else { int t = peek(sp)+256*peek(sp+1), v = pair(y.r); poke(sp,v); poke(sp+1,v>>8); setPair(y.r,t); }
        } else if (n == "inc" || n == "dec") {
            int d = n == "inc" ? 1 : -1;
            if (x.k == Arg::Pair) setPair(x.r,pair(x.r)+d);
            else { int c = cf; put(x,sum(get(x),1,0,d < 0)); cf = c; }
        } else if (x.k == Arg::Pair) {
            int a = pair(x.r), b = pair(y.r);
            if (n == "add") {
                int v = a+b;
                cf = v>>16; hn = ((a^b^v)&0x1000) ? 8 : 0;
                setPair(x.r,v);
            } else {
                bool sub = n == "sbc";
                int lo = sum(a&255,b&255,cf,sub), z = zf, hi = sum(a>>8,b>>8,cf,sub);
                zf &= z;
                setPair(x.r,hi*256+lo);
            }
        } else if (n == "add") r[rA] = sum(r[rA],get(y),0,false);
        else if (n == "adc") r[rA] = sum(r[rA],get(y),cf,false);
        else if (n == "sub") r[rA] = sum(r[rA],get(y),0,true);
        else if (n == "sbc") r[rA] = sum(r[rA],get(y),cf,true);
        else if (n == "cp") sum(r[rA],get(y),0,true);
        else if (n == "and") logic(r[rA]&get(y),1);
        else if (n == "or") logic(r[rA]|get(y),0);
        else if (n == "xor") logic(r[rA]^get(y),0);
        else if (n == "neg") r[rA] = sum(0,r[rA],0,true);
        else if (n == "cpl") { r[rA] ^= 255; hn = 9; }
        else if (n == "scf") { cf = 1; hn = 0; }
        else if (n == "ccf") { hn = cf ? 8 : 0; cf ^= 1; }
        else if (n == "rla" || n == "rra" || n == "rlca" || n == "rrca") {
            int a = r[rA], left = n[1] == 'l', out = left ? a>>7 : a&1;
            int in = n.size() == 3 ? cf : out;
            r[rA] = left ? (a<<1|in)&255 : a>>1|in<<7;
            cf = out; hn = 0;
        } else if (n == "bit") {
            int v = get(y)>>x.v&1;
            zf = pf = !v; sf = x.v == 7 && v; hn = 8;
        } else if (n == "set") put(y,get(y)|1<<x.v);
        else if (n == "res") put(y,get(y)&~(1<<x.v));
        else {
            int a = get(x), left = n[1] == 'l' && n != "srl", out = left ? a>>7 : a&1, in = 0;
            if (n == "rl" || n == "rr") in = cf;
            else if (n == "rlc" || n == "rrc") in = out;
            else if (n == "sra") in = a>>7;
            int v = left ? (a<<1|in)&255 : a>>1|in<<7;
            put(x,v); szp(v); cf = out; hn = 0;
        }
    }
};

} // namespace z80
