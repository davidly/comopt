// comopt: CP/M .COM to Microsoft M80 Z80 source and a layout-preserving peephole pass.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Bytes = vector<uint8_t>;
constexpr int origin = 0x100;

string hex4(int n) {
    char buf[8];
    snprintf(buf, sizeof buf, "%04X", n & 65535);
    return buf;
}

string byteVal(int n) { return "0" + hex4(n).substr(2) + "h"; }
string wordVal(int n) { return "0" + hex4(n) + "h"; }
string label(int n) { return "L" + hex4(n); }
int word(const Bytes &b, int p) { return b[p] + 256 * b[p+1]; }

struct Ins {
    string text;
    int size = 1;
    int target = -1;
    bool stop = false;
    bool relative = false;
};

// Empty text means the encoding must be emitted literally. In particular, M80
// selects the shorter encoding for the ED forms of LD HL,(nn) and LD (nn),HL.
Ins decode(const Bytes &b, int pc) {
    static const string reg[] = {"b","c","d","e","h","l","(hl)","a"};
    static const string pair[] = {"bc","de","hl","sp"};
    static const string cc[] = {"nz","z","nc","c","po","pe","p","m"};
    static const string alu[] = {"add a,","adc a,","sub ","sbc a,","and ","xor ","or ","cp "};
    static const string rot[] = {"rlc ","rrc ","rl ","rr ","sla ","sra ","","srl "};
    static const string misc[] = {"rlca","rrca","rla","rra","daa","cpl","scf","ccf"};
    int p = pc;
    string ix;
    if (b[p] == 0xdd || b[p] == 0xfd)
        ix = b[p++] == 0xdd ? "ix" : "iy";
    int op = b[p], x = op >> 6, y = (op >> 3) & 7, z = op & 7, k = y >> 1;
    int nn = word(b,p+1);
    string imm = wordVal(nn), n = byteVal(b[p+1]);
    auto indexed = [&] {
        int d = int8_t(b[p+1]);
        return "(" + ix + (d < 0 ? "" : "+") + to_string(d) + ")";
    };

    if (op == 0xcb) {
        int sub = b[p + (ix.empty() ? 1 : 2)];
        int a = sub >> 6, bit = (sub >> 3) & 7, r = sub & 7;
        int len = ix.empty() ? 2 : 4;
        if ((!ix.empty() && r != 6) || (!a && bit == 6)) return {"",len};
        static const string prefix[] = {"","bit ","res ","set "};
        string cmd = a ? prefix[a] + to_string(bit) + "," : rot[bit];
        return {cmd + (ix.empty() ? reg[r] : indexed()),len};
    }
    if (!ix.empty()) {
        switch (op) {
            case 0x21: return {"ld "+ix+","+imm,4};
            case 0x22: return {"ld ("+imm+"),"+ix,4};
            case 0x2a: return {"ld "+ix+",("+imm+")",4};
            case 0x23: return {"inc "+ix,2};
            case 0x2b: return {"dec "+ix,2};
            case 0x34: return {"inc "+indexed(),3};
            case 0x35: return {"dec "+indexed(),3};
            case 0x36: return {"ld "+indexed()+","+byteVal(b[p+2]),4};
            case 0xe1: return {"pop "+ix,2};
            case 0xe3: return {"ex (sp),"+ix,2};
            case 0xe5: return {"push "+ix,2};
            case 0xe9: return {"jp ("+ix+")",2,-1,true};
            case 0xf9: return {"ld sp,"+ix,2};
        }
        if ((op & 0xcf) == 9) return {"add "+ix+","+(k == 2 ? ix : pair[k]),2};
        if (x == 1 && y != z && (y == 6 || z == 6))
            return {"ld "+(y == 6 ? indexed() : reg[y])+","+(z == 6 ? indexed() : reg[z]),3};
        if (x == 2 && z == 6) return {alu[y]+indexed(),3};
        return {"",1,-1,true};
    }
    if (op == 0xed) {
        int sub = b[p+1], r = (sub >> 3) & 7;
        string rr = pair[r >> 1];
        if ((sub & 0xc7) == 0x43) {
            string addr = "("+wordVal(word(b,p+2))+")";
            if (rr == "hl") return {"",4};
            return {"ld "+(r & 1 ? rr+","+addr : addr+","+rr),4};
        }
        if ((sub & 0xc7) == 0x42) return {(r & 1 ? "adc hl," : "sbc hl,")+rr,2};
        if ((sub & 0xc7) == 0x40 && r != 6) return {"in "+reg[r]+",(c)",2};
        if ((sub & 0xc7) == 0x41 && r != 6) return {"out (c),"+reg[r],2};
        static const map<int,string> ed = {
            {0x44,"neg"},{0x45,"retn"},{0x4d,"reti"},{0x46,"im 0"},{0x56,"im 1"},
            {0x5e,"im 2"},{0x47,"ld i,a"},{0x4f,"ld r,a"},{0x57,"ld a,i"},
            {0x5f,"ld a,r"},{0x67,"rrd"},{0x6f,"rld"},{0xa0,"ldi"},{0xa1,"cpi"},
            {0xa2,"ini"},{0xa3,"outi"},{0xa8,"ldd"},{0xa9,"cpd"},{0xaa,"ind"},
            {0xab,"outd"},{0xb0,"ldir"},{0xb1,"cpir"},{0xb2,"inir"},{0xb3,"otir"},
            {0xb8,"lddr"},{0xb9,"cpdr"},{0xba,"indr"},{0xbb,"otdr"}
        };
        auto it = ed.find(sub);
        return {it == ed.end() ? "" : it->second,2,-1,(sub & 0xc7) == 0x45};
    }

    if (x == 0) {
        switch (z) {
            case 0: {
                if (y == 0) return {"nop"};
                if (y == 1) return {"ex af,af'"};
                int dest = (pc + 2 + int8_t(b[p+1])) & 65535;
                string cmd = y == 2 ? "djnz " : y == 3 ? "jr " : "jr "+cc[y-4]+",";
                return {cmd,2,dest,y == 3,true};
            }
            case 1:
                if (y & 1) return {"add hl,"+pair[k]};
                return {"ld "+pair[k]+","+imm,3};
            case 2: {
                string addr = "("+(k < 2 ? pair[k] : imm)+")";
                string r = k == 2 ? "hl" : "a";
                return {"ld "+(y & 1 ? r+","+addr : addr+","+r),k < 2 ? 1 : 3};
            }
            case 3: return {(y & 1 ? "dec " : "inc ")+pair[k]};
            case 4: return {"inc "+reg[y]};
            case 5: return {"dec "+reg[y]};
            case 6: return {"ld "+reg[y]+","+n,2};
            case 7: return {misc[y]};
        }
    }
    if (x == 1) {
        if (op == 0x76) return {"halt",1,-1,true};
        return {"ld "+reg[y]+","+reg[z]};
    }
    if (x == 2) return {alu[y]+reg[z]};
    string stack = k == 3 ? "af" : pair[k];
    switch (z) {
        case 0: return {"ret "+cc[y]};
        case 1:
            if (!(y & 1)) return {"pop "+stack};
            if (k == 0) return {"ret",1,-1,true};
            if (k == 1) return {"exx"};
            if (k == 2) return {"jp (hl)",1,-1,true};
            return {"ld sp,hl"};
        case 2: return {"jp "+cc[y]+",",3,nn};
        case 3:
            switch (y) {
                case 0: return {"jp ",3,nn,true};
                case 2: return {"out ("+n+"),a",2};
                case 3: return {"in a,("+n+")",2};
                case 4: return {"ex (sp),hl"};
                case 5: return {"ex de,hl"};
                case 6: return {"di"};
                case 7: return {"ei"};
            }
            break;
        case 4: return {"call "+cc[y]+",",3,nn};
        case 5:
            if (!(y & 1)) return {"push "+stack};
            return {"call ",3,nn};
        case 6: return {alu[y]+n,2};
        case 7: return {"rst "+byteVal(y*8)};
    }
    return {"",1,-1,true};
}

using Lines = vector<string>;
struct Pascal {
    int version, entry, limitOffset, init, writeString;
    int mul, divCore, realLoop;
    string name() const { return "Turbo Pascal "+to_string(version); }
    string runtimeHeader(bool fast = false) const {
        return "; "+name()+(fast ? " runtime with -O2 helpers" : " runtime (no optimization)");
    }
    string appHeader() const { return "; "+name()+" application"; }
};

// Addresses from the CP/M TurboCL distributions. The first two versions
// initialize DE before loading BC and pass no file mode byte to init.
constexpr Pascal versions[] = {
    {1,0x1d76,16,0x0485,0x1940,0x0687,0x06ae,0x0a46},
    {2,0x1fc9,16,0x04b2,0x1981,0x06c4,0x06eb,0x0a83},
    {3,0x20e3,13,0x04d5,0x17bb,0x06f6,0x0722,0x0abb}
};

// Pascal/MT dispatches an inline byte through a 256-word jump table.
// The last three groups contain 64 copies of one address each. Only
// promote those three handlers to code when the whole layout matches.
bool mtDispatch(const Bytes &b,int p,int limit) {
    static const Bytes fetch={0xe1,0x7e,0x23,0x22};
    static const Bytes index={0x4f,0x06,0,0x21};
    static const Bytes jump={0x09,0x09,0x7e,0x23,0x66,0x6f,0xe5,0x2a};
    if (limit-p<27 || !equal(fetch.begin(),fetch.end(),b.begin()+p) ||
        !equal(index.begin(),index.end(),b.begin()+p+6) ||
        !equal(jump.begin(),jump.end(),b.begin()+p+12) ||
        b[p+22]!=0xc9 || b[p+23]!=0x2a || b[p+26]!=0xe9 ||
        word(b,p+20)!=word(b,p+4) || word(b,p+24)!=word(b,p+4)) return false;
    int table=p+27;
    if (word(b,p+10)!=table || limit-table<559+51) return false;
    for (int j=64; j<256; ++j)
        if (word(b,table+2*j)!=table+559+17*(j/64-1)) return false;
    for (int k=0;k<3;++k) {
        int h=table+559+17*k;
        if (b[h]!=0x79 || b[h+3]!=0x4f || b[h+4]!=0x06 || b[h+5]!=0 ||
            b[h+6]!=0x2a || b[h+9]!=0x09 || b[h+14]!=0xc3 || word(b,h+15)!=p+23)
            return false;
    }
    return true;
}

// Janus helpers read a fixed number of inline bytes through the return
// PC and store the advanced pointer back with EX (SP),HL before doing
// anything else. Tracing resumes after those bytes, which remain data.
int inlineBytes(const Bytes &b, int t, int end) {
    static const Bytes word={0xe3,0x4e,0x23,0x46,0x23,0xe3};
    static const Bytes frame={0xe3,0x4e,0x23,0x46,0x23,0x5e,0x23,0xe3};
    auto at=[&](const Bytes &pattern) {
        return t>=origin && t+int(pattern.size())<=end &&
               equal(pattern.begin(),pattern.end(),b.begin()+t);
    };
    return at(frame) ? 3 : at(word) ? 2 : 0;
}

// A runtime can enter a procedure whose address the caller passes in DE.
// Follow straight-line code and direct jumps from the CALL target, tracking
// which register pair or stack slot holds the incoming DE. A nested CALL
// may change any register but is assumed to return with SP balanced.
// The final JP (HL) must use the incoming value, which proves it is code.
bool jumpsThroughDE(const Bytes &b, int t, int end) {
    bool hl=false, de=true; // which pair holds the incoming DE value
    vector<bool> stack;
    auto pop=[&](bool &r) {
        if (stack.empty()) return false;
        r=stack.back();
        stack.pop_back();
        return true;
    };
    for (int steps=0, jumps=0; steps<32; ++steps) {
        if (t<origin || t>=end) return false;
        // Operands must also lie inside the image.
        int op=b[t];
        int size=(op==0xc3 || op==0xcd || op==0x21 || op==0x2a || op==0x22 ||
                  op==0x32 || op==0x3a || op==0x01) ? 3 :
                 (op==0x06 || op==0x0e || op==0x3e) ? 2 : 1;
        if (t+size>end) return false;
        bool scratch;
        switch (op) {
        case 0xc3: // JP nn
            if (++jumps>2) return false;
            t=word(b,t+1);
            continue;
        case 0xe9: return hl; // JP (HL)
        case 0xeb: swap(hl,de); t+=1; continue; // EX DE,HL
        case 0xe3: // EX (SP),HL
            if (stack.empty()) return false;
            swap(hl,stack.back()); t+=1; continue;
        case 0xcd: // CALL nn
            if (word(b,t+1)<origin || word(b,t+1)>=end) return false;
            hl=de=false; t+=3; continue;
        case 0x21: case 0x2a: hl=false; t+=3; continue; // LD HL,nn / LD HL,(nn)
        case 0x22: case 0x32: case 0x3a: case 0x01: t+=3; continue; // stores, LD A,(nn), LD BC,nn
        case 0x06: case 0x0e: case 0x3e: t+=2; continue; // LD B/C/A,n
        case 0x09: case 0x19: case 0x29: case 0x39: hl=false; t+=1; continue; // ADD HL,rr
        case 0xe5: stack.push_back(hl); t+=1; continue;
        case 0xd5: stack.push_back(de); t+=1; continue;
        case 0xc5: case 0xf5: stack.push_back(false); t+=1; continue;
        case 0xe1: if (!pop(hl)) return false; t+=1; continue;
        case 0xd1: if (!pop(de)) return false; t+=1; continue;
        case 0xc1: case 0xf1: if (!pop(scratch)) return false; t+=1; continue;
        case 0x00: t+=1; continue;
        default: return false;
        }
    }
    return false;
}

// A CALL may treat the return PC as an argument pointer. Stop tracing
// that path when its continuation is uncertain. Independently reachable
// targets will still be visited. Match machine code, never tool names.
bool consumesPC(const Bytes &b, int t, int end) {
    auto at = [&](int p, initializer_list<int> pattern) {
        if (p < origin || p > end-int(pattern.size())) return false;
        for (int op : pattern) {
            if (op >= 0 && b[p] != op) return false;
            ++p;
        }
        return true;
    };
    if (at(t,{0xeb,0xe1,0x4e,0x23,0x46,0x23,0x78,0xb1}) || // Small-C switch
        at(t,{0x29,0x4d,0x44,0xed,0x52,0xda,-1,-1,0xe1,0x19,0xe5}) || // Modula-2
        at(t,{0xe1,0x22,-1,-1,0x4e,0x23,0x46,0x23,0x5e,0x23,0x56}) || // Draco
        at(t,{0x2a,-1,-1,0x2b,0x70,0x2b,0x71,0x22,-1,-1,0xc1,0xc3}) || // threaded Forth
        at(t,{0xe3,0x7e,0x23,0xe3}) || // Nevada inline byte
        at(t,{0xe1,0x5e,0x23,0x56,0x23,0x7e,0x23}) ||
        at(t,{0x21,-1,-1,0x22,-1,-1,0xe1,0xd5,0x5e,0x23,0x56,0x23,0xe3}))
        return true;
    // Some helpers consume their caller's return PC as well as their
    // own. The first CALL can be a wrapper around such a helper.
    if (!at(t,{0xcd,-1,-1})) return false;
    int u=word(b,t+1);
    return at(u,{0xe1,0x22,-1,-1,0xd1,0x1a,0xb7}) || // Pascal/MT strings
           at(u,{0xe1,0x22,-1,-1,0xe1,0x7e,0x23,0xe5}); // C/80 offsets
}

Lines disassemble(const string &image) {
    if (image.empty() || image.size() > 65536-origin)
        throw runtime_error("invalid CP/M image size");
    int end = origin + image.size();
    Bytes b(65536+4); // lookahead for decoding truncated instructions
    copy(image.begin(),image.end(),b.begin()+origin);
    int start = word(b,origin+1);
    const Pascal *turbo = nullptr;
    int limit = end;
    for (const Pascal &v : versions) {
        if (start != v.entry || b[origin] != 0xc3 ||
            image.find("Copyright (C) "+to_string(1982+v.version)+" BORLAND",5) != 5)
            continue;
        int call = start + (v.version == 3 ? 23 : 24);
        if (end < call+3 || b[start] != 0x31 || b[start+v.limitOffset-1] != 0x21 ||
            b[call] != 0xcd || word(b,call+1) != v.init)
            throw runtime_error("unrecognized Turbo Pascal startup");
        turbo = &v;
        limit = word(b,start+v.limitOffset);
        if (limit < call+3 || limit > end)
            throw runtime_error("invalid Turbo Pascal code limit");
        break;
    }

    // Nevada FORTRAN 3.0 places a runtime below 4000h. Its second entry
    // leads to a stream of calls with variable-length inline arguments
    // (procedure names, addresses, etc.). Preserve that stream as data.
    if (!turbo && end>0x4000 && b[origin]==0xc3 && start==0x3a57 &&
        b[0x103]==0xc3 && word(b,0x104)==0x4000 && b[0x10f]==0xc3 &&
        b[0x11f]==0xc3 && b[0x122]==0xc3 && b[0x4000]==0xcd &&
        word(b,0x4001)==0x1df)
        limit=0x4000;

    // Follow both sides of conditional branches, including calls into the
    // runtime. Preserve inline data, unreachable bytes and record padding.
    auto executable = [&](int p) { return p >= origin && p < limit; };
    set<int> handlers, labels{origin};
    // A direct store into a jump operand can retarget it at runtime.
    // Collect stores during decoding and apply them after all paths are known.
    // Also protect indirect entries in address tables and overlapping
    // LD HL,nn / LD A,n sequences even when the caller isn't reachable.
    vector<bool> protectedByte(end);
    // A linker may copy and relocate a second startup stub. Draco's
    // linker patches this template after copying it into the output.
    static const Bytes startup={0x2a,6,0,0xf9,0x21,0,0,0x23,0x23,0x22};
    if (!turbo) for (int i=origin; i+2<limit; ++i) {
        int addr=word(b,i+1);
        if (b[i]==0x3e && b[i+2]==0x21 && i+3<limit && b[i+3]==0x3e)
            labels.insert(i+3);
        if (i+int(startup.size())<=limit && b[i]==0x2a &&
            equal(startup.begin(),startup.end(),b.begin()+i))
            fill(protectedByte.begin()+i,protectedByte.begin()+i+int(startup.size()),true);
        if (!executable(addr)) continue;
        // Repeated pointers in a dispatch table may name a default
        // handler replaced at load time (e.g. RML Algol).
        if (i+4<limit && word(b,i+3)==addr && b[addr]==0x3e)
            protectedByte[addr]=true;
        if (b[addr]==0x3e && b[addr-1]==0x21)
            labels.insert(addr);
    }
    vector<int> todo{origin};
    // The 8080 divider has two overlapping instructions. LD A,E1h
    // skips POP HL on a successful trial. Some runtimes call this
    // helper indirectly, so require its full signature and all targets.
    static const Bytes divider={
        0x7c,0x2f,0x47,0x7d,0x2f,0x4f,0x03,0x21,0,0,0x3e,0x11,0xf5,0xb7,0xc3,0,0,
        0xf5,0xe5,0x09,0xd2,0,0,0xf1,0x37,0x3e,0xe1,0x7b,0x17,0x5f,0x7a,0x17,
        0x57,0x7d,0x17,0x6f,0x7c,0x17,0x67,0xf1,0x3d,0xc2,0,0,0x7c,0xb7,0x1f,
        0x67,0x7d,0x1f,0x6f,0xc9};
    if (!turbo) for (int p=origin; p+int(divider.size())<=limit; ++p) {
        if (b[p]!=0x7c || word(b,p+15)!=p+27 || word(b,p+21)!=p+26 ||
            word(b,p+42)!=p+17) continue;
        Bytes pattern=divider;
        for (int j : {15,16,21,22,42,43}) pattern[j]=b[p+j];
        if (equal(pattern.begin(),pattern.end(),b.begin()+p))
            todo.push_back(p);
    }
    // Some threaded Pascal runtimes reach adjacent integer divide and
    // multiply helpers indirectly. Verify the sign checks, both loops
    // and their shared arithmetic error destination before tracing them.
    static const Bytes arithmetic={
        0x21,0,0,0x3e,0x10,0xf5,0xb7,0x79,0x17,0x4f,0x78,0x17,0x47,
        0x7d,0x17,0x6f,0x7c,0x17,0x67,0xb7,0xfa,0,0,0xe5,0x7d,0x93,0x6f,
        0x7c,0x9a,0x67,0xfa,0,0,0x79,0xf6,1,0x4f,0xe3,0xe1,0xf1,0x3d,0xc2,0,0,
        0xf1,0xf0,0xcd,0,0,0xc3,0,0,0x0e,3,0xc3,0,0,
        0x21,0,0,0x3e,0x10,0xf5,0x78,0x1f,0x47,0x79,0x1f,0x4f,0xd2,0,0,0x19,
        0xda,0,0,0xeb,0x29,0xeb,0xf1,0x3d,0xc2,0,0,0xc9};
    for (int p=origin; !turbo && p+int(arithmetic.size())<=limit; ++p) {
        if (b[p]!=0x21 || word(b,p+21)!=p+52 || word(b,p+31)!=p+38 ||
            word(b,p+42)!=p+5 || word(b,p+70)!=p+76 || word(b,p+74)!=p+52 ||
            word(b,p+82)!=p+62) continue;
        Bytes pattern=arithmetic;
        for (int j : {21,31,42,47,50,55,70,74,82}) {
            pattern[j]=b[p+j];
            pattern[j+1]=b[p+j+1];
        }
        if (equal(pattern.begin(),pattern.end(),b.begin()+p)) {
            todo.push_back(p);
            todo.push_back(p+57);
        }
    }
    // Threaded runtimes can call these helpers through tables rather
    // than native CALLs. Require both halves of the shift routine or
    // the complete restoring loop and check every internal destination.
    static const Bytes trial={
        1,0,0,0x21,0,0,0x7b,0x17,0x5f,0x7a,0x17,0x57,0x35,0xca,0,0,
        0x79,0x17,0x4f,0x78,0x17,0x47,0x2b,0x2b,0x79,0x96,0x4f,0x23,
        0x78,0x9e,0x47,0xd2,0,0,0x2b,0x79,0x86,0x4f,0x23,0x78,0x8e,
        0x47,0x3f,0xc3,0,0,0x3a,0,0,0xb7,0xfc,0,0,0xc9};
    static const Bytes shift={
        0x47,0xaf,0x56,0x77,0x7a,0x23,0x0d,0xc2,0,0,0x0e,5,0x21,0,0,0x78,
        0xd6,8,0xd2,0,0,5,0xf8,0xb7,0x7e,0x1f,0x77,0x23,0x0d,0xc2,0,0,0xc3,0,0};
    for (int p=origin; !turbo && p+54<=limit; ++p) {
        if (b[p]==1 && word(b,p+14)==p+46 && word(b,p+32)==p+42 &&
            word(b,p+44)==p+3 && word(b,p+4)==word(b,p+47)+3 &&
            word(b,p+47)>=origin && word(b,p+4)<p) {
            Bytes pattern=trial;
            for (int k : {4,14,32,44,47,51}) copy_n(b.begin()+p+k,2,pattern.begin()+k);
            if (equal(pattern.begin(),pattern.end(),b.begin()+p)) todo.push_back(p);
        }
        if (b[p]!=0x47 || p+70>limit || word(b,p+48)!=word(b,p+13)+4) continue;
        auto matchesShift=[&](int q,bool left) {
            if (word(b,q+8)!=q+2 || word(b,q+19)!=q ||
                word(b,q+30)!=q+24 || word(b,q+33)!=q+10) return false;
            Bytes pattern=shift;
            if (left) {
                pattern[5]=pattern[27]=0x2b;
                pattern[25]=0x17;
            }
            for (int k : {8,13,19,30,33}) copy_n(b.begin()+q+k,2,pattern.begin()+k);
            return equal(pattern.begin(),pattern.end(),b.begin()+q);
        };
        if (matchesShift(p,false) && matchesShift(p+35,true)) {
            todo.push_back(p+10);
            todo.push_back(p+45);
        }
    }
    // Indirect arithmetic entries. Only trace complete known sequences.
    // Check absolute branches relative to the candidate, including the
    // decimal routine's call to the preceding addition helper.
    if (!turbo) {
        auto seed = [&](const Bytes &pattern, initializer_list<pair<int,int>> fixups) {
            auto pos=b.begin()+origin;
            while ((pos=find(pos,b.begin()+limit,pattern.front()))!=b.begin()+limit) {
                int p=int(pos-b.begin());
                if (p+int(pattern.size())>limit) break;
                ++pos;
                if (b[p+1]!=pattern[1]) continue;
                Bytes relocated=pattern;
                bool valid=true;
                for (auto [k,offset] : fixups) {
                    if (!executable(p+offset)) { valid=false; break; }
                    relocated[k]=uint8_t(p+offset);
                    relocated[k+1]=uint8_t((p+offset)>>8);
                }
                if (valid && equal(relocated.begin(),relocated.end(),b.begin()+p))
                    todo.push_back(p);
            }
        };
        seed({0xe1,0xd1,0xe3,0xc5,0x44,0x4d,0x21,0,0,0x79,0xb0,0xca,0,0,
              0x0b,0x19,0xc3,0,0,0xc1,0xe3,0xe9},{{12,19},{17,9}});
        seed({0xc5,0x32,0,0,0x7c,0xb5,0xca,0,0,0xeb,0x7c,0xb5,0xca,0,0,
              0x44,0x4d,0x21,0,0,0x3e,0x10,0x29,0xeb,0x29,0xeb,0xd2,0,0,
              0x09,0xda,0,0,0x3d,0xc2,0,0,0x3a,0,0,0xc1,0xc9},
             {{2,42},{7,37},{13,37},{27,33},{31,37},{35,22},{38,42}});
        seed({0x3e,0x10,0xcb,0x21,0xcb,0x10,0xcb,0x15,0xcb,0x14,0xa7,0xed,0x52,0x38,
              0x03,0x03,0x18,0x01,0x19,0x3d,0x20,0xec,0x50,0x59,0xeb,0xf1,0xa7,0xc8,
              0x7c,0xee,0xff,0x67,0x7d,0xee,0xff,0x6f,0x23,0xc9},{});
        seed({0x4c,0x7d,0x21,0x00,0x00,0x06,0x10,0xcb,0x27,0xcb,0x11,0xed,0x6a,0xed,
              0x52,0xf2,0x00,0x00,0x19,0x10,0xf2,0x18,0x04,0xf6,0x01,0x10,0xec,0x51,
              0x5f,0xf1,0x38,0x01,0xeb,0xf0},{{16,23}});
        seed({0x3e,0x10,0x08,0x7c,0xa8,0x2f,0x07,0xcb,0x13,0xcb,0x12,0xcb,0x15,0xcb,
              0x14,0xcb,0x43,0x28,0x05,0xb7,0xed,0x42,0x18,0x01,0x09,0x08,0x3d,0x20,
              0xe5,0x7c,0xa8,0x2f,0x07,0xcb,0x13,0xcb,0x12,0xcb,0x43,0xc0,0x08,0x09,
              0x08,0xc9},{});
        // Only recognize the Pro Pascal application header. The compiler
        // stages contain the same helper but check their own image.
        if (limit>=origin+24 && b[origin]==0xc3 && executable(start) &&
            all_of(b.begin()+origin+3,b.begin()+origin+24,[](int x){return x==0;}))
            seed({0x79,0x4b,0xcb,0x3f,0x30,0x01,0x19,0xcb,0x23,0xcb,0x12,0xb7,0x20,0xf4,
              0x78,0xb7,0xc8,0x51,0x1e,0x00,0xcb,0x3f,0x30,0x01,0x19,0xcb,0x22,0xb7,
              0x20,0xf6,0xc9},{});
        seed({0x0c,0xc5,0xd5,0xe5,0x37,0x0e,0x99,0x3e,0x00,0x89,0x96,0xeb,0x86,0xeb,
              0x27,0x12,0x1b,0x2b,0x05,0xc2,0x00,0x00,0xe1,0xd1,0xc1,0xda,0x00,0x00,
              0xeb,0xcd,0x00,0x00,0x79,0xc9},{{20,7},{26,0},{30,-22}});
    }
    map<int,Ins> code;
    vector<bool> used(end);
    while (!todo.empty()) {
        int pc = todo.back(), loadedDE = -1;
        todo.pop_back();
        while (executable(pc) && !used[pc]) {
            // The precompiled runtime cannot branch directly into the later
            // user image. Inline diagnostic strings can look like such jumps.
            auto targetOK = [&](int dest) {
                return executable(dest) && (!turbo || pc == origin || pc >= start || dest < start);
            };
            if (!turbo && b[pc]==0xe1 && mtDispatch(b,pc,limit)) {
                for (int j : {64,128,192}) {
                    int h=word(b,pc+27+2*j);
                    handlers.insert(h);
                    labels.insert(h);
                    todo.push_back(h);
                }
            }
            // Don't fall through an uninitialized buffer or overlay.
            if (!turbo && pc+32<=limit && !b[pc] &&
                all_of(b.begin()+pc,b.begin()+pc+32,[](int x){return !x;})) break;
            Ins ins = decode(b,pc);
            int next = pc+ins.size;
            if (next > limit || find(used.begin()+pc,used.begin()+next,true) != used.begin()+next)
                break;
            fill(used.begin()+pc,used.begin()+next,true);
            if (ins.target >= 0) {
                if (targetOK(ins.target)) {
                    labels.insert(ins.target);
                    todo.push_back(ins.target);
                    ins.text += label(ins.target);
                } else if (ins.relative)
                    ins.text.clear();
                else
                    ins.text += wordVal(ins.target);
            }
            // Also protect potential indirect entries loaded as 16-bit constants.
            if ((b[pc] & 0xcf) == 1 && targetOK(word(b,pc+1)))
                labels.insert(word(b,pc+1));
            if (!turbo && (b[pc]==0x22 || b[pc]==0x32)) {
                int addr=word(b,pc+1);
                if (executable(addr)) protectedByte[addr]=true;
                if (b[pc]==0x22 && executable(addr+1)) protectedByte[addr+1]=true;
            }
            code.emplace(pc,ins);
            // LD DE,nn may be followed by byte loads before the CALL.
            if (!turbo && b[pc]==0xcd && loadedDE>=0 &&
                jumpsThroughDE(b,ins.target,limit) && executable(loadedDE)) {
                labels.insert(loadedDE);
                todo.push_back(loadedDE);
            }
            if (b[pc]==0x11) loadedDE=word(b,pc+1);
            else if (b[pc]!=0x06 && b[pc]!=0x0e && b[pc]!=0x3e) loadedDE=-1;
            if (!turbo && b[pc]==0xcd && executable(ins.target))
                if (int n=inlineBytes(b,ins.target,limit)) next+=n;
            if (!turbo && b[pc]==0xcd && consumesPC(b,ins.target,limit)) break;
            if (ins.stop || (turbo && pc < start && next >= start)) break;
            // RST may dispatch inline bytecode (e.g. Pascal/MT).
            if (!turbo && (b[pc]&0xc7)==0xc7) break;
            // HI-TECH consumes one token. Resume at the following JR,
            // which can branch into the sequence before this CALL.
            if (!turbo && b[pc]==0xcd && executable(ins.target) && limit-ins.target>=5 &&
                b[ins.target]==0xe1 && b[ins.target+1]==0x5e && b[ins.target+2]==0x23 &&
                b[ins.target+3]==0xe5 && b[ins.target+4]==0xcd)
                ++next;
            // Turbo Write(string literal) consumes a Pascal string at the return PC.
            if (turbo && b[pc] == 0xcd && ins.target == turbo->writeString && next < limit)
                next += 1+b[next];
            // HI-TECH's frame helper pops the return PC into HL, reads a
            // signed word through HL, adjusts SP and jumps past that word.
            // Decoding the word can swallow the next instruction's IX prefix.
            static const Bytes frame = {
                0xe1,0xfd,0xe5,0xdd,0xe5,0xdd,0x21,0,0,0xdd,0x39,
                0x5e,0x23,0x56,0x23,0xeb,0x39,0xf9,0xeb,0xe9
            };
            if (!turbo && b[pc] == 0xcd && executable(ins.target) &&
                limit-ins.target >= int(frame.size()) &&
                equal(frame.begin(),frame.end(),b.begin()+ins.target))
                next += 2;
            // A Manx bytecode interpreter takes the CALL return address
            // as its instruction stream. Follow the interpreter itself, but
            // never decode the frame size and following bytecodes as Z80.
            static const Bytes dispatch = {
                0xe5,0xe5,0xeb,0x5e,0x23,0x56,0x44,0x4d,0x21,0,0,0x39,0x22
            };
            int t = ins.target;
            if (!turbo && b[pc]==0xcd && executable(t) && limit-t>=26 &&
                b[t]==0xd1 && b[t+1]==0xc5 && b[t+2]==0x2a &&
                equal(dispatch.begin(),dispatch.end(),b.begin()+t+5) &&
                word(b,t+3)==word(b,t+18) && b[t+20]==0x19 && b[t+21]==0xf9 &&
                b[t+22]==0xeb && b[t+23]==0x03 && b[t+24]==0x0a && b[t+25]==0x6f)
                break;
            // SuperSoft FORTRAN's emulator pops the PC pointing to its
            // bytecode. Only the interpreter target is native code.
            static const Bytes emulator = {
                0xe1,0x7e,0xb7,0x28,0x35,0x1a,0x96,0x1a,0x38,0x01,0x7e,0x23,0x46,0x23,0xe5
            };
            if (!turbo && b[pc]==0xcd && executable(t) && limit-t>=int(emulator.size()) &&
                equal(emulator.begin(),emulator.end(),b.begin()+t))
                break;
            // S-BASIC's line tracker consumes two inline bytes. Match the
            // return-address manipulation and both stores, ignoring relocation.
            if (!turbo && b[pc]==0xcd && executable(t) && limit-t>=18 &&
                b[t]==0x32 && b[t+3]==0xe1 && b[t+4]==0x7e && b[t+5]==0x32 &&
                b[t+8]==0x23 && b[t+9]==0x7e && b[t+10]==0x32 &&
                word(b,t+11)==word(b,t+6)+1 && b[t+13]==0x23 && b[t+14]==0xe5 &&
                b[t+15]==0x3a && word(b,t+16)==word(b,t+1))
                next += 2;
            pc = next;
        }
    }

    Lines out = {"; comopt Z80 listing v1", "\t.z80","\taseg","\torg 0100h"};
    if (turbo) out.push_back(turbo->runtimeHeader());
    for (int p = origin; p < end;) {
        if (turbo && p == start) out.push_back(turbo->appHeader());
        if (handlers.count(p)) out.push_back("; Pascal/MT table handler");
        if (labels.count(p)) out.push_back(label(p)+":");
        auto it = code.find(p);
        auto target = labels.upper_bound(p);
        int boundary = target == labels.end() ? end : *target;
        string text;
        int len = 0;
        if (it != code.end() && !it->second.text.empty() && p+it->second.size <= boundary &&
            find(protectedByte.begin()+p,protectedByte.begin()+p+it->second.size,true)==protectedByte.begin()+p+it->second.size) {
            text = it->second.text;
            len = it->second.size;
        } else {
            // Split data at every known entry, including jumps into operands.
            text = "db ";
            do {
                if (len) text += ",";
                text += byteVal(b[p+len++]);
            } while (len < 12 && p+len < boundary && !code.count(p+len));
        }
        out.push_back("\t"+text+"\t;"+hex4(p));
        p += len;
    }
    out.push_back("\tend");
    cerr << (turbo ? turbo->name() : "CP/M") << ": " << code.size()
         << " instruction starts, " << image.size() << " bytes\n";
    return out;
}

// -O2 leaves the application at its original addresses but adds helpers
// after the last disk record. Match the runtime instructions as well as
// the version: a changed routine must not acquire a jump into unrelated code.
struct RuntimePass {
    Lines &src;
    const Pascal &v;
    map<int,size_t> at;
    Lines extra;

    RuntimePass(Lines &lines, const Pascal &version) : src(lines), v(version) {
        for (size_t i = 0; i < src.size(); ++i) {
            size_t p = src[i].find("\t;");
            if (p != string::npos && src[i].size() == p+6)
                at.emplace(stoi(src[i].substr(p+2),nullptr,16),i);
        }
    }

    string op(int pc) const {
        auto it = at.find(pc);
        if (it == at.end() || src[it->second].empty()) return "";
        const string &s = src[it->second];
        return s.substr(1,s.find("\t;")-1);
    }

    bool matches(int pc, const Lines &ops) const {
        auto it = at.find(pc);
        for (const string &s : ops) {
            if (it == at.end() || op(it->first) != s) return false;
            ++it;
        }
        return true;
    }

    void emit(const Lines &ops) {
        for (const string &s : ops) extra.push_back(s.back() == ':' ? s : "\t"+s);
    }

    // Replace exactly three bytes, never a label inside a multi-opcode span.
    bool redirect(int pc, const string &dest) {
        auto a = at.find(pc), b = at.find(pc+3);
        if (a == at.end() || b == at.end()) return false;
        for (size_t i = a->second+1; i < b->second; ++i)
            if (src[i].empty() || src[i][0] != '\t') return false;
        src[a->second] = "\tjp "+dest+"\t;"+hex4(pc);
        for (size_t i = a->second+1; i < b->second; ++i) src[i].clear();
        return true;
    }

    void multiply() {
        int m = v.mul;
        if (!matches(m,{"ld c,e","ld b,d","ex de,hl","ld hl,00000h","ld a,d","or a",
                        "ld a,010h","jr nz,"+label(m+15),"ld d,e","ld a,008h",
                        "add hl,hl","ex de,hl","add hl,hl","ex de,hl",
                        "jr nc,"+label(m+22),"add hl,bc","dec a","jr nz,"+label(m+15),"ret"})
            || !redirect(m+3,"XMUL")) return;

        // Multiply BC by DE modulo 65536. Shift the multiplier in A so
        // the accumulator stays in HL. Match DE and the final DEC flags
        // on both the original eight-bit and sixteen-bit paths.
        emit({"XMUL:","ld hl,00000h","ld a,d","or a","jr z,XSHORT"});
        for (int i = 0; i < 16; ++i) {
            if (i == 8)
                emit({"ld a,e","ld de,00000h","jr XLOW","XSHORT:","ld a,e","ld d,e",
                      "ld e,000h","XLOW:"});
            string skip = "XM"+to_string(i);
            emit({"add hl,hl","add a,a","jr nc,"+skip,"add hl,bc",skip+":"});
        }
        emit({"ld a,001h","dec a","ret"});
    }

    void divide() {
        int p = v.divCore;
        if (!matches(p-2,{"ld b,h","ld c,l","xor a","ld h,a","ld l,a","ld a,011h",
                          "adc hl,hl","sbc hl,bc","jr nc,"+label(p+13),"add hl,bc",
                          "scf","ccf","rl e","rl d","dec a","jr nz,"+label(p+5),
                          "ex de,hl","pop af","ret p"})
            || !redirect(p,"XDIV")) return;

        // Sign handling and divide-by-zero policy remain in Turbo's code.
        // BC = |divisor|, DE = |dividend|. If B=0 and D<C, the high
        // quotient byte is zero and D is already the initial remainder.
        emit({"XDIV:","ld a,b","or a","jr nz,XWIDE","ld a,d","cp c","jr c,XBYTE",
              "ld a,c","or a","jr nz,XWIDE","xor a","ld h,a","ld l,a","jp "+wordVal(p+3),
              "XBYTE:","ld h,e","ld l,b"});
        for (int i = 0; i < 8; ++i) {
            string n = to_string(i);
            // A ninth remainder bit forces subtraction even if A alone is < C.
            emit({"add hl,hl","rla","jr c,XS"+n,"cp c","jr c,XD"+n,
                  "XS"+n+":","sub c","inc l","XD"+n+":"});
        }
        emit({"ld d,b","ld e,a","jp "+wordVal(p+22)});

        // Otherwise consume four dividend bits per iteration. HL carries the
        // dividend and quotient, DE the remainder. The carry after CCF is
        // the next quotient bit: restoring a borrowed subtraction always
        // carries. Absolute signed divisors are at most 8000h, so doubling
        // a reduced remainder cannot overflow the 16-bit accumulator.
        emit({"XWIDE:","ex de,hl","ld de,00000h","or a","ld a,004h","XFOUR:"});
        for (int i = 0; i < 4; ++i) {
            string skip = "XW"+to_string(i);
            emit({"adc hl,hl","ex de,hl","adc hl,hl","sbc hl,bc","jr nc,"+skip,
                  "add hl,bc",skip+":","ccf","ex de,hl"});
        }
        emit({"dec a","jr nz,XFOUR","adc hl,hl","jp "+wordVal(p+22)});
    }

    void realMultiply() {
        int p = v.realLoop;
        int shift = p+0xc1;
        int add = shift+23;
        if (!matches(p-7,{"ld a,008h","inc ix","ld l,(ix+0)","ex af,af'","rr l",
                          "jr nc,"+label(p+8),"call "+label(add),"call "+label(shift),
                          "ex af,af'","dec a","jr nz,"+label(p),"exx"})
            || !matches(shift,{"rr b","rr c","rr d","rr e","rr h","ret"})
            || !matches(add,{"ld a,h","exx","add a,h","exx","ld h,a","ld a,e","exx",
                             "adc a,e","exx","ld e,a","ld a,d","exx","adc a,d","exx",
                             "ld d,a","ld a,c","exx","adc a,c","exx","ld c,a","ld a,b",
                             "exx","adc a,b","exx","ld b,a","ret"})
            || !redirect(p,"XREAL")) return;

        // Keep the loop counter in AF' for the whole byte. The original
        // mantissa addition uses EXX, leaving the alternate AF untouched.
        emit({"XREAL:","ex af,af'"});
        for (int i = 0; i < 8; ++i) {
            string skip = "XR"+to_string(i);
            emit({"rr l","jr nc,"+skip,"call "+label(add),skip+":",
                  "rr b","rr c","rr d","rr e","rr h"});
        }
        emit({"ex af,af'","ld a,001h","dec a","jp "+wordVal(p+15)});
    }

    void comparisons() {
        // Inline the signed compare inside each used Boolean wrapper. Preserve
        // DE, A and flags even on the opposite-sign path (RLA keeps Z clear).
        int cmp = v.divCore + 0x51;
        if (!matches(cmp,{"ex de,hl","ld a,h","xor d","ld a,h","jp m,"+label(cmp+12),
                          "cp d","ret nz","ld a,l","cp e","ret","rla","ret"})) return;
        for (int offset : {80,61,41,21}) {
            int wrapper = v.mul-offset;
            string n = to_string(offset);
            Lines tail;
            switch (offset) {
                case 80: tail = {"ld hl,00001h","ret nc","dec hl","ret"}; break;
                case 61: tail = {"ld hl,00001h","ret z","ret c","dec hl","ret"}; break;
                case 41: tail = {"ld hl,00000h","ret z","ret c","inc hl","ret"}; break;
                case 21: tail = {"ld hl,00001h","ret c","dec hl","ret"}; break;
            }
            if (op(wrapper) != "call "+label(cmp) || !matches(wrapper+3,tail)) continue;
            bool used = false;
            for (auto it = at.lower_bound(v.entry); it != at.end(); ++it) {
                if (op(it->first) != "call "+label(wrapper)) continue;
                src[it->second] = "\tcall XC"+n+"\t;"+hex4(it->first);
                used = true;
            }
            if (!used) continue;
            emit({"XC"+n+":","ex de,hl","ld a,h","xor d","ld a,h","jp m,XN"+n,
                  "cp d","jp nz,XB"+n,"ld a,l","cp e","XB"+n+":"});
            emit(tail);
            emit({"XN"+n+":","rla","jr XB"+n});
        }
    }

    // Keep absolute addresses and reject any secondary entry into a match.
    bool block(int pc, int bytes, const Lines &ops) const {
        auto a = at.find(pc), b = at.find(pc+bytes);
        return a != at.end() && b != at.end() &&
               prev(b)->second == a->second+ops.size()-1 && matches(pc,ops);
    }

    void patch(int pc, size_t count, const string &name, const Lines &body) {
        auto line = at.at(pc);
        string text = "; "+hex4(pc)+" "+name;
        for (const string &s : body) text += "\r\n"+string(s.back()==':' ? "" : "\t")+s;
        src[line] = text;
        for (size_t k = 1; k < count; ++k) src[line+k].clear();
    }

    void arrayTests(int pc) {
        int eq = v.mul-0x76;
        string base = op(pc), index = op(pc+4);
        if (base.rfind("ld hl,0",0) != 0 ||
            !matches(eq,{"or a","sbc hl,de","ld hl,00001h","ret z","dec hl","ret"})) return;
        Lines load = {base,"push hl",index,"add hl,hl","pop de","add hl,de",
                      "ld e,(hl)","inc hl","ld d,(hl)","ex de,hl"};
        string compare = "call "+label(eq);
        if (index.rfind("ld hl,0",0)==0) {
            // A constant word subscript followed by a comparison with a
            // stacked operand. SBC replaces all flags from address arithmetic.
            load.insert(load.end(),{"pop de",compare});
            if (!block(pc,18,load)) return;
            int addr = (stoi(base.substr(6,5),nullptr,16)+2*stoi(index.substr(6,5),nullptr,16)) & 65535;
            if (addr == 65535) return;
            string done = "Q"+hex4(pc);
            patch(pc,load.size(),"constant word comparison",{
                "ld hl,("+wordVal(addr)+")","pop de","or a","sbc hl,de","ld hl,00001h",
                "jr z,"+done,"dec hl",done+":","jp "+wordVal(pc+18),"nop","nop"});
        } else if (index.rfind("ld hl,(0",0)==0) {
            load.insert(load.end(),{"push hl","ld hl,00000h","pop de",compare,"bit 0,l"});
            if (!block(pc,24,load)) return;
            // 0 - DE borrows exactly when DE is nonzero. Convert carry
            // to 0 or -1, then increment. BIT preserves the same carry.
            patch(pc,load.size(),"indexed zero test",{index,"add hl,hl","ld de,"+base.substr(6),
                  "add hl,de","ld e,(hl)","inc hl","ld d,(hl)","ld hl,00000h","or a",
                  "sbc hl,de","sbc hl,hl","inc hl","bit 0,l","nop","nop"});
        }
    }

    void countedLoop(int pc) {
        string load = op(pc), limit = op(pc+16), branch = op(pc+25);
        if (load.rfind("ld hl,(0",0)!=0 || limit.rfind("ld hl,000",0)!=0 ||
            branch.rfind("jp z,L",0)!=0) return;
        string store = "ld "+load.substr(6)+",hl";
        Lines ops = {load,"push hl","ld hl,00001h","pop de","add hl,de",store,load,
                     "push hl",limit,"pop de","call XC41","bit 0,l",branch};
        if (!block(pc,28,ops)) return;
        // XC41 was emitted only for a verified signed greater-than helper.
        // If both high bytes are zero and counter < bound, CP produces
        // exactly its A and carry. Recreate the Boolean and final BIT.
        // Equality, negative values and larger counters take the full path.
        string slow = "U"+hex4(pc);
        patch(pc,ops.size(),"increment and compare",{load,"inc hl",store,"ld a,h","or a",
              "jp nz,"+slow,"ld a,l","cp "+byteVal(stoi(limit.substr(6,5),nullptr,16)),
              "jp nc,"+slow,"ld l,h","ld de,"+limit.substr(6),"bit 0,l",
              "jp "+branch.substr(5),"nop"});
        emit({slow+":","ex de,hl",limit,"call XC41","bit 0,l",branch,"jp "+wordVal(pc+28)});
    }

    // Specialize the runtime's save/restore copies at calls with a known
    // frame size. Keep the heap check, EXX convention and error path intact.
    void frames() {
        int save = v.version == 1 ? 0x49b : v.version == 2 ? 0x4d8 : 0x509;
        int restore = save+26;
        string top = v.version == 3 ? "(000C6h)" : "(000CFh)";
        string bottom = v.version == 3 ? "(000C4h)" : "(000CDh)";
        string error = op(save+20);
        Lines pre = {"push hl","ld hl,"+top,"or a","sbc hl,bc","ld "+top+",hl",
                     "ld de,"+bottom,"or a","sbc hl,de","add hl,de","ex de,hl","pop hl",error};
        if (error.rfind("jp c,L",0)!=0 || !matches(save,pre) ||
            !matches(save+23,{"ldir","ret"}) ||
            !matches(restore,{"ld hl,"+top,"ldir","ld "+top+",hl","exx","ret"})) return;

        set<string> emitted;
        for (auto it = at.lower_bound(v.entry); it != at.end(); ++it) {
            int pc = it->first;
            string count = op(pc);
            if (count.rfind("ld bc,000",0)!=0) continue;
            int n = stoi(count.substr(6,5),nullptr,16);
            if (n < 8 || n > 64) continue;
            string addr = op(pc+3), transfer = op(pc+6);
            bool saving = transfer == "call "+label(save);
            if ((!saving && transfer != "jp "+label(restore)) ||
                addr.rfind(saving ? "ld hl,0" : "ld de,0",0)!=0 ||
                !block(pc,9,{count,addr,transfer})) continue;
            string dest = (saving ? "FS" : "FR")+to_string(n);
            src[at.at(pc+6)] = string(saving ? "\tcall " : "\tjp ")+dest+"\t;"+hex4(pc+6);
            if (!emitted.insert(dest).second) continue;
            emit({dest+":"});
            if (saving) emit(pre);
            else emit({"ld hl,"+top});
            emit(Lines(n,"ldi"));
            if (!saving) emit({"ld "+top+",hl","exx"});
            emit({"ret"});
        }
    }

    void run() {
        int heap = v.entry + v.limitOffset - 1;
        if (op(heap).rfind("ld hl,0",0) != 0 || op(heap+3).rfind("ld de,0",0) != 0)
            throw runtime_error("cannot locate Pascal heap and stack bounds");
        int stack = stoi(op(heap+3).substr(6,5),nullptr,16);
        multiply();
        divide();
        realMultiply();
        frames();
        comparisons();
        for (auto it = at.lower_bound(v.entry); it != at.end(); ++it) {
            if (op(it->first).rfind("ld hl,0",0)==0) arrayTests(it->first);
            else if (op(it->first).rfind("ld hl,(0",0)==0) countedLoop(it->first);
        }
        if (extra.empty()) return;
        // Reserve 1 KiB for the stack and bound helper size conservatively.
        // A listing data line holds at most 12 bytes. The generated helpers
        // use only one-, two- and three-byte instructions.
        int upper = at.rbegin()->first + 12;
        for (const auto &line : extra)
            if (line[0] == '\t') upper += 3;
        if (upper + 1024 >= stack || upper >= 65536)
            throw runtime_error("insufficient space for -O2 helpers");
        src[4] = v.runtimeHeader(true);
        src[at.at(heap)] = "\tld hl,XEND\t;first free byte after optimized routines";
        if (src.back() != "\tend") throw runtime_error("missing END directive");
        src.pop_back();
        src.push_back("; Extra Turbo Pascal routines");
        src.insert(src.end(),extra.begin(),extra.end());
        src.push_back("XEND:");
        src.push_back("\tend");
    }
};

// The optimizer consumes the generated M80 source. A label, data directive,
// or comment breaks the window. Keep the byte count unchanged so that absolute
// pointers, jump tables and return addresses outside the window remain valid.
Lines optimize(const Lines &lines) {
    if (lines.empty() || lines.front() != "; comopt Z80 listing v1")
        throw runtime_error("expected a comopt .MAC listing");
    Lines out;
    bool runtime = false;
    int changes = 0;
    for (size_t i = 0; i < lines.size();) {
        if (!lines[i].empty() && lines[i][0] == ';') {
            for (const Pascal &v : versions) {
                if (lines[i] == v.runtimeHeader() || lines[i] == v.runtimeHeader(true)) runtime = true;
                if (lines[i] == v.appHeader()) runtime = false;
            }
        }
        if (runtime) {
            out.push_back(lines[i++]);
            continue;
        }
        auto op = [&](size_t j) -> string {
            if (i+j >= lines.size()) return "";
            const string &s = lines[i+j];
            size_t pos = s.find("\t;");
            if (s.empty() || s[0] != '\t' || pos == string::npos) return "";
            return s.substr(1,pos-1);
        };
        auto rewrite = [&](size_t count, const Lines &replacement) {
            string comment = "; "+lines[i].substr(lines[i].find(';')+1)+" was";
            for (size_t n = 0; n < count; ++n) comment += " / "+op(n);
            out.push_back(comment);
            for (const string &s : replacement) out.push_back("\t"+s);
            i += count;
            ++changes;
        };
        if (op(0) == "push hl") {
            auto loadHL = [](const string &s) {
                return s.rfind("ld hl,0",0) == 0 || s.rfind("ld hl,(0",0) == 0;
            };
            string load = op(1);
            if (loadHL(load) && op(2) == "ex de,hl" && op(3) == "pop hl") {
                // HL survives. LD DE,(nn) needs one more byte than LD HL,(nn).
                Lines replacement = {"ld de,"+load.substr(6),"nop","nop"};
                if (load[6] != '(') replacement.push_back("nop");
                rewrite(4,replacement);
                continue;
            }
            // Turbo Pascal often saves an array base or a partial product
            // while computing the next subscript. These operations neither
            // read nor write BC, DE or SP. Copy HL before the calculation.
            size_t j = 1;
            for (; j <= 8; ++j) {
                string s = op(j);
                if (!loadHL(s) && s != "ld h,000h" && s != "inc hl" &&
                    s != "dec hl" && s != "add hl,hl" && s != "ld l,(hl)")
                    break;
            }
            if (op(j) == "pop de" || op(j) == "pop bc") {
                // Two moves cost 8 T-states vs 21 for PUSH and POP.
                Lines replacement = op(j) == "pop de" ? Lines{"ld d,h","ld e,l"}
                                                       : Lines{"ld b,h","ld c,l"};
                for (size_t n = 1; n < j; ++n) replacement.push_back(op(n));
                rewrite(j+1,replacement);
                continue;
            }
        }
        out.push_back(lines[i++]);
    }
    cerr << changes << " peephole replacements\n";
    return out;
}

#include "generic.hxx"
#include "block.hxx"

int main(int argc,char **argv) {
    bool aggressive = argc == 4 && string(argv[1]) == "-O2";
    bool opt = aggressive || (argc == 4 && string(argv[1]) == "-O");
    bool help = argc >= 2 && (string(argv[1]) == "-h" || string(argv[1]) == "--help");
    if (help || (!opt && (argc != 3 || string(argv[1]) == "-O" || string(argv[1]) == "-O2"))) {
        cerr << "usage: comopt input.com output.mac\n"
                "       comopt -O|-O2 input.mac optimized.mac\n";
        return help ? 0 : 1;
    }
    try {
        string src = argv[argc-2], dst = argv[argc-1];
        ifstream in(src,ios::binary);
        if (!in) throw runtime_error("cannot open "+src);
        Lines lines;
        if (opt) {
            string line;
            while (getline(in,line)) {
                if (!line.empty() && line.back() == '\r') line.pop_back();
                lines.push_back(line);
            }
            if (aggressive) {
                const Pascal *tp = nullptr;
                for (const Pascal &v : versions)
                    if (lines.size() > 4 && lines[4] == v.runtimeHeader()) tp = &v;
                if (tp) RuntimePass(lines,*tp).run();
                else {
                    if (lines.size() < 5 || lines[4] != "L0100:")
                        throw runtime_error("expected a fresh comopt listing");
                    GenericPass(lines).run();
                }
            }
            lines = optimize(lines);
            if (aggressive) BlockPass().run(lines);
        } else {
            string image((istreambuf_iterator<char>(in)),{});
            lines = disassemble(image);
        }
        if (in.bad()) throw runtime_error("read failed: "+src);
        if (filesystem::exists(dst) && filesystem::equivalent(src,dst)) throw runtime_error("choose a separate output file");
        ofstream out(dst,ios::binary);
        for (const string &s : lines) out << s << "\r\n";
        out.close();
        if (!out) throw runtime_error("cannot write "+dst);
    } catch (const exception &e) {
        cerr << "comopt: " << e.what() << "\n";
        return 1;
    }
}
