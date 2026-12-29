// A CP/M image has no standard description of its heap or free space.
// For non-Pascal programs keep each rewrite inside its original byte range.
// All matches use the listing, including branch targets, not compiler IDs.
struct GenericPass {
    struct Entry {
        int pc;
        size_t line;
        string op;
    };
    Lines &src;
    vector<Entry> code;
    map<string,size_t> targets;
    map<string,int> refs;
    map<string,int> stats;
    set<int> loaded;
    set<size_t> edited;   // code entries already replaced by this pass

    explicit GenericPass(Lines &lines) : src(lines) {
        for (size_t i = 0; i < src.size(); ++i) {
            const string &s = src[i];
            if (s.size() == 6 && s.front() == 'L' && s.back() == ':')
                targets[s.substr(0,5)] = code.size();
            auto p = s.find("\t;");
            if (p == string::npos || s.size() != p+6) continue;
            int pc = stoi(s.substr(p+2),nullptr,16);
            string op = s.substr(1,p-1);
            if (op.size() > 5 && op[op.size()-5] == 'L')
                ++refs[op.substr(op.size()-5)];
            // A register pair may carry an indirect entry point, even at a
            // label also referenced by ordinary internal branches.
            if (op.size() == 12 && op.compare(0,3,"ld ") == 0 && op[5] == ',' &&
                op[6] == '0' && op.back() == 'h')
                loaded.insert(stoi(op.substr(6,5),nullptr,16));
            code.push_back({pc,i,op});
        }
    }

    string op(size_t i) const { return i < code.size() ? code[i].op : ""; }

    // Only internal branches may enter a rewritten window. Even a label
    // with no direct references can be an address loaded by the program.
    bool window(size_t i, size_t n, int bytes, bool loops = false) const {
        if (i+n >= code.size() || code[i+n].pc-code[i].pc != bytes) return false;
        for (size_t j = i+1; j < i+n; ++j) {
            if (loaded.count(code[j].pc)) return false;
            if (code[j].line == code[j-1].line+1) continue;
            if (!loops) return false;
            string dest = label(code[j].pc);
            auto r = refs.find(dest);
            if (r == refs.end()) return false;
            int count = 0;
            for (size_t k = i; k < i+n; ++k) {
                const auto &s = code[k].op;
                if (s.size() >= 5 && s.compare(s.size()-5,5,dest) == 0) ++count;
            }
            if (count != r->second) return false;
        }
        return true;
    }

    bool match(size_t i, const Lines &ops) const {
        for (const auto &s : ops)
            if (op(i++) != s) return false;
        return true;
    }

    void replace(size_t i, size_t n, const string &rule, const Lines &ops) {
        for (size_t k = i; k < i+n; ++k) edited.insert(k);
        ++stats[rule];
        string text = "; "+hex4(code[i].pc)+" "+rule;
        for (const auto &s : ops) text += "\r\n"+string(s.back()==':' ? "" : "\t")+s;
        src[code[i].line] = text;
        for (size_t k = code[i].line+1; k <= code[i+n-1].line; ++k) src[k].clear();
    }

    // Inline a tiny leaf only if every instruction is independent of the
    // stack, the PC, and memory. A call that reads its return PC is unsafe.
    bool inlineLeaf(size_t i, size_t dest) {
        Lines body;
        for (size_t j = dest; j < code.size(); ++j) {
            const auto &s = code[j].op;
            int bytes = code[j].pc-code[dest].pc;
            if (bytes > 3) return false;
            if (s == "ret") {
                body.insert(body.end(),3-bytes,"nop");
                replace(i,1,"inline leaf",body);
                return true;
            }
            if (s.find('(') != string::npos || s.find("sp") != string::npos ||
                !(s.rfind("ld ",0)==0 || s.rfind("or ",0)==0 || s.rfind("xor ",0)==0 ||
                  s.rfind("and ",0)==0 || s.rfind("cp ",0)==0 || s.rfind("inc ",0)==0 ||
                  s.rfind("dec ",0)==0 || s=="ex de,hl" || s=="add hl,hl")) return false;
            body.push_back(s);
        }
        return false;
    }

    bool branch(size_t i) {
        string s = op(i);
        if (s.rfind("call ",0) != 0 && s.rfind("jp ",0) != 0) return false;
        auto t = targets.find(s.substr(s.size()-5));
        if (t == targets.end()) return false;
        string dest = op(t->second);
        if (dest.rfind("jp L",0) == 0 && dest.substr(3) != t->first) {
            replace(i,1,"thread jump",{s.substr(0,s.size()-5)+dest.substr(3)});
            return true;
        }
        if (s.rfind("jp L",0)==0 && dest=="ret") {
            replace(i,1,"jump to return",{"ret","nop","nop"});
            return true;
        }
        return s.rfind("call L",0)==0 && inlineLeaf(i,t->second);
    }

    // Recognize an 8080 restoring division loop. The high bit of DE is
    // shifted into the low bit of HL. On a failed trial, adding BC did
    // not carry, so SBC can undo it without saving/restoring AF.
    size_t divide(size_t i) {
        int p = code[i].pc;
        if (!match(i,{"ld a,010h","add hl,hl","ex de,hl","add hl,hl","ex de,hl",
                      "jp nc,"+label(p+10),"inc l","add hl,bc","jp c,"+label(p+27),
                      "push af","ld a,l","sub c","ld l,a","ld a,h","sbc a,b","ld h,a",
                      "pop af","dec a","jp nz,"+label(p+2),"ret","inc e","dec a",
                      "jp nz,"+label(p+2),"ret"}) || !window(i,24,33,true)) return 0;
        string loop = "D"+hex4(p), win = "W"+hex4(p);
        // DEC A preserves the carry from the final trial. Restoring the
        // partial remainder with SBC cannot borrow when ADD did not wrap.
        Lines body = {"ld a,010h",loop+":","ex de,hl","add hl,hl","ex de,hl",
                      "adc hl,hl","add hl,bc","jr c,"+win,"sbc hl,bc","dec a",
                      "jr nz,"+loop,"ret",win+":","inc e","dec a","jr nz,"+loop,"ret"};
        body.insert(body.end(),12,"nop");
        replace(i,24,"restoring division",body);
        return 24;
    }

    // Long multiplication with early termination when the multiplier
    // becomes zero. Share an existing return sequence to fit in 24 bytes.
    size_t multiply(size_t i) {
        int p = code[i].pc;
        if (!match(i,{"push bc","ld b,h","ld c,l","ld hl,00000h","ld a,010h",
                      "add hl,hl","ex de,hl","add hl,hl","ex de,hl","jp nc,"+label(p+16),
                      "add hl,bc","dec a","jp nz,"+label(p+8),"pop bc","ld a,l","or h","ret"})
            || !window(i,17,24,true)) return 0;
        for (size_t j = 0; j+3 < i; ++j) {
            if (src[code[j].line].empty() || !match(j,{"pop bc","ld a,l","or h","ret"})) continue;
            string loop = "M"+hex4(p), skip = "S"+hex4(p);
            replace(i,17,"shift and add",{"push bc","ld b,h","ld c,l","ld hl,00000h",
                   loop+":","srl d","rr e","jr nc,"+skip,"add hl,bc",skip+":",
                   "sla c","rl b","ld a,d","or e","jr nz,"+loop,"jp "+wordVal(code[j].pc)});
            return 17;
        }
        return 0;
    }

    // Prove that replacing A and flags other than carry is harmless on both
    // exits. Only follow operations whose relevant effects are known.
    bool scratchAF(size_t i, int depth, bool a = true, bool flags = true) const {
        if (!a && !flags) return true;
        if (!depth || i >= code.size()) return false;
        string s = op(i);
        if (s == "ld a,(hl)" || s == "ld a,(de)") a = false;
        else if (s == "or a") flags = a;
        else if (s == "dec (hl)" || s == "inc (hl)") flags = false;
        else if (s == "adc a,a" || s == "adc a,(hl)") return !a;
        else if (s == "add hl,de" || s == "inc hl" || s == "dec hl") {}
        else if (s.rfind("ld hl,",0)==0 || s.rfind("ld de,",0)==0 ||
                 s.rfind("ld b,",0)==0) {
            if (s.find(",a") != string::npos) return false;
        } else if (s.rfind("jp nc,L",0)==0 || (!flags && s.rfind("jp nz,L",0)==0)) {
            auto t = targets.find(s.substr(s.size()-5));
            if (t == targets.end() || !scratchAF(t->second,depth-1,a,flags)) return false;
        } else return false;
        return scratchAF(i+1,depth-1,a,flags);
    }

    // Shift two bytes per iteration, passing carry through INC HL and DJNZ.
    size_t shift(size_t i) {
        string s = op(i);
        if (s.size()!=9 || s.substr(0,6)!="ld b,0" || s.back()!='h' ||
            !match(i+1,{"or a","ld a,(hl)","adc a,a","ld (hl),a","inc hl","dec b",
                        "jp nz,"+label(code[i].pc+3)}) ||
            !window(i,8,11,true) || !scratchAF(i+8,24)) return 0;
        int count = stoi(s.substr(5,3),nullptr,16);
        if (!count || count%2) return 0;
        string loop = "R"+hex4(code[i].pc);
        replace(i,8,"paired byte shift",{"ld b,"+byteVal(count/2),"or a",loop+":",
                   "rl (hl)","inc hl","rl (hl)","inc hl","djnz "+loop});
        return 8;
    }

    // A register pair loaded from an IX/IY local survives this signed
    // comparison. On the taken edge bypass a repeated load of the same pair.
    // Other predecessors still need the loads at the original target.
    bool skipReload(size_t i) {
        if (i < 4 || i+1 >= code.size() || op(i).rfind("jp ",0)!=0 ||
            op(i-1).rfind("call L",0)!=0 || !window(i-4,5,15)) return false;
        string e = op(i-4), d = op(i-3);
        if ((e.rfind("ld e,(ix",0)!=0 && e.rfind("ld e,(iy",0)!=0) ||
            (d.rfind("ld d,(ix",0)!=0 && d.rfind("ld d,(iy",0)!=0) ||
            op(i-2).rfind("ld hl,0",0)!=0) return false;
        auto func = targets.find(op(i-1).substr(5));
        auto edge = targets.find(op(i).substr(op(i).size()-5));
        if (func==targets.end() || edge==targets.end() || !match(edge->second,{e,d}) ||
            edge->second+2 >= code.size()) return false;
        size_t f = func->second;
        if (!match(f,{"ld a,h","xor d","jp m,"+label(code[f].pc+8),"sbc hl,de","ret",
                      "ld a,h","and 080h","sbc hl,de","inc a","ret"})) return false;
        replace(i,1,"skip indexed reload",{op(i).substr(0,op(i).size()-5)+
                                          wordVal(code[edge->second+2].pc)});
        return true;
    }

    // Two eight-bit multiply passes, with the entire scratch state saved.
    // Shift BC right instead and stop once all remaining bits are zero.
    size_t byteMultiply(size_t i) {
        int p = code[i].pc;
        if (!match(i,{"push bc","push af","ld a,c","push de","ex de,hl","ld hl,00000h",
                      "call "+label(p+19),"ld a,b","call "+label(p+19),"pop de","pop af",
                      "pop bc","ret","ld c,008h","rra","jp nc,"+label(p+26),"add hl,de",
                      "ex de,hl","add hl,hl","ex de,hl","dec c","jp nz,"+label(p+21),"ret"})
            || !window(i,23,34,true)) return 0;
        string loop = "B"+hex4(p), skip = "K"+hex4(p), done = "D"+hex4(p);
        Lines body = {"push bc","push af","push de","ex de,hl","ld hl,00000h",
                      loop+":","ld a,b","or c","jr z,"+done,"srl b","rr c","jr nc,"+skip,
                      "add hl,de",skip+":","ex de,hl","add hl,hl","ex de,hl","jp "+loop,
                      done+":","pop de","pop af","pop bc","ret"};
        body.insert(body.end(),6,"nop");
        replace(i,23,"byte multiply",body);
        return 23;
    }

    bool wordFetch(size_t i) const {
        if (op(i).rfind("call L",0)!=0) return false;
        auto t = targets.find(op(i).substr(5));
        return t != targets.end() &&
               match(t->second,{"ld a,(hl)","inc hl","ld h,(hl)","ld l,a","ret"});
    }

    size_t fetchOperand(size_t i) {
        auto immediate = [](const string &s) {
            return s.size()==12 && s.rfind("ld hl,0",0)==0 && s.back()=='h';
        };
        // Load straight into DE, retaining the low byte in A like the helper.
        if (wordFetch(i) && op(i+1)=="ex de,hl" && immediate(op(i+2)) && window(i,3,7)) {
            replace(i,3,"fetch operand",{"ld e,(hl)","inc hl","ld d,(hl)","ld a,e",op(i+2)});
            return 3;
        }
        // Small-C saves a constant across a stack-relative word fetch. Undo
        // the two-byte stack adjustment when eliminating its PUSH and POP.
        if (!immediate(op(i))) return 0;
        bool stack = op(i+1)=="push hl";
        if ((!stack && op(i+1)!="ex de,hl") || !immediate(op(i+2)) ||
            op(i+3)!="add hl,sp" || !wordFetch(i+4) || (stack && op(i+5)!="pop de") ||
            op(i+5+stack)!="add hl,de" || !window(i,6+stack,12+stack)) return 0;
        int offset = stoi(op(i+2).substr(6,5),nullptr,16);
        if (offset < 2*stack || offset > 127) return 0;
        Lines body = {"ld hl,"+wordVal(offset-2*stack),"add hl,sp","ld a,(hl)","inc hl",
                      "ld h,(hl)","ld l,a","ld de,"+op(i).substr(6),"add hl,de"};
        if (stack) body.push_back("nop");
        replace(i,6+stack,"indexed operand",body);
        return 6+stack;
    }

    // Test BC at the bottom of a linked-list walk, preserving the initial
    // zero-count exit and the final A and flags.
    bool walk(size_t i) {
        int p = code[i].pc;
        string exit = label(p+13), loop = "W"+hex4(p);
        if (!match(i,{"ld a,c","or b","jp z,"+exit,"ld e,(hl)","inc hl","ld d,(hl)",
                      "ex de,hl","dec bc","jp "+label(p)}) || !window(i,9,13)) return false;
        replace(i,9,"list walk",{"ld a,c","or b","jr z,"+exit,loop+":","ld e,(hl)",
                "inc hl","ld d,(hl)","ex de,hl","dec bc","ld a,c","or b","jr nz,"+loop});
        return true;
    }

    // Small-C and Q/C shift the dividend into a trial remainder via
    // two calls per bit. Check the helpers as well as the loop. The sign
    // wrapper stays in place, including the final POP AF.
    size_t trialDivide(size_t i) {
        int p=code[i].pc;
        if (i<3 || !match(i-3,{"ld a,b","or a","call m,"+label(p+58)}) ||
            !match(i,{"ld a,010h","push af","ex de,hl","ld de,00000h",
                      "add hl,hl","call "+label(p+66),"jp z,"+label(p+30),
                      "call "+label(p+74),"jp m,"+label(p+30),"ld a,l","or 001h","ld l,a",
                      "ld a,e","sub c","ld e,a","ld a,d","sbc a,b","ld d,a",
                      "pop af","dec a","jp z,"+label(p+39),"push af","jp "+label(p+7),"pop af"})
            || !window(i-3,26,44,true)) return 0;
        auto helper=targets.find(label(p+58));
        if (helper==targets.end() || !match(helper->second,
            {"ld a,b","cpl","ld b,a","ld a,c","cpl","ld c,a","inc bc","ret",
             "ld a,e","rla","ld e,a","ld a,d","rla","ld d,a","or e","ret",
             "ld a,e","sub c","ld a,d","sbc a,b","ret"})) return 0;
        emitTrial(i,23,false);
        return 23;
    }

    // MESCC inlines the shift and subtraction, with the same sign wrapper
    // and zero test. Its loop has two fewer bytes available.
    size_t inlineDivide(size_t i) {
        int p=code[i].pc;
        if (i<10 || op(i+1)!="ld de,00000h" ||
            !match(i-10,{"ld a,b","or a","jp p,"+label(p),"ld a,b","cpl","ld b,a",
                "ld a,c","cpl","ld c,a","inc bc","ex de,hl","ld de,00000h","ld a,010h",
                "push af","add hl,hl","rl e","rl d","ld a,d","or e","jr z,"+label(p+33),
                "ld a,e","sub c","ld a,d","sbc a,b","jp m,"+label(p+33),
                "ld a,l","or 001h","ld l,a","ld a,e","sub c","ld e,a","ld a,d",
                "sbc a,b","ld d,a","pop af","dec a","jr nz,"+label(p+6),"pop af"}) ||
            !window(i-10,37,49,true)) return 0;
        emitTrial(i,27,true);
        return 27;
    }

    void emitTrial(size_t i,size_t count,bool compact) {
        int p=code[i].pc;
        string half="H"+hex4(p), loop="T"+hex4(p), miss="R"+hex4(p), next="N"+hex4(p);
        // BC is the divisor magnitude. If D < BC, the first eight trials
        // all fail, leaving D as the remainder. The compact variant only
        // tests D < C, a sufficient condition. Preserve the zero test and
        // signed trial even for BC=0. Shifting the original 16 bits into
        // an initially empty remainder cannot generate a 17th bit.
        Lines body={"ld hl,00000h"};
        if (!compact) body.insert(body.end(),{"ld a,b","or a","jr nz,"+half});
        body.insert(body.end(),{"ld a,d","cp c","ld a,010h","jr nc,"+loop,
            half+":","ld l,d","ld d,e",compact?"ld e,h":"ld e,000h","ld a,008h",
            loop+":","ex de,hl","add hl,hl","ex de,hl","adc hl,hl","jr z,"+next,
            "sbc hl,bc","jp m,"+miss,"inc e","jr "+next,miss+":","add hl,bc",
            next+":","dec a","jr nz,"+loop,"ex de,hl"});
        if (compact) body.push_back("jp "+wordVal(p+37));
        replace(i,count,"trial division",body);
    }

    // Shift BC before testing the outgoing bit. Preserve both early
    // exits, including the residual BC or DE and the zero flags in AF.
    size_t pairMultiply(size_t i) {
        int p=code[i].pc;
        if (!match(i,{"ld a,c","rrca","jp nc,"+label(p+6),"add hl,de","xor a",
                      "ld a,b","rra","ld b,a","ld a,c","rra","ld c,a","or b","ret z",
                      "xor a","ld a,e","rla","ld e,a","ld a,d","rla","ld d,a",
                      "or e","ret z","jp "+label(p)}) || !window(i,23,27,true)) return 0;
        string skip="P"+hex4(p);
        Lines body={"srl b","rr c","jr nc,"+skip,"add hl,de",skip+":","ld a,b","or c",
                    "ret z","ex de,hl","add hl,hl","ex de,hl","ld a,d","or e",
                    "jr nz,"+label(p),"ret"};
        body.insert(body.end(),9,"nop");
        replace(i,23,"pair multiplication",body);
        return 23;
    }

    // Whitesmith passes the two words on the stack. Keep their running
    // values in BC and DE, then write back the exhausted multiplier and
    // product. Restore DE and replay the original epilogue for exact flags.
    size_t stackMultiply(size_t i) {
        int p=code[i].pc;
        Lines pattern={"push hl","push bc","ld hl,00000h","push hl","ld hl,00009h",
            "add hl,sp","ld a,(hl)","dec hl","or (hl)","jp z,"+label(p+57),
            "ld a,(hl)","rra","jp nc,"+label(p+31),"ld hl,0000Ah","add hl,sp",
            "ld c,(hl)","inc hl","ld b,(hl)","pop hl","add hl,bc","push hl",
            "ld hl,0000Ah","add hl,sp","ld a,(hl)","add a,a","ld (hl),a","inc hl",
            "ld a,(hl)","adc a,a","ld (hl),a","ld hl,00009h","add hl,sp","ld a,(hl)",
            "or a","rra","ld (hl),a","dec hl","ld a,(hl)","rra","ld (hl),a",
            "jp "+label(p+6),"pop bc","ld hl,00008h","add hl,sp","ld (hl),c",
            "inc hl","ld (hl),b"};
        if (!match(i,pattern) || !window(i,pattern.size(),65,true) ||
            op(i+pattern.size()).rfind("jp L",0)!=0) return 0;
        string loop="V"+hex4(p), skip="G"+hex4(p), done="J"+hex4(p);
        Lines body={"push hl","push bc","push de","ld hl,00008h","add hl,sp",
            "ld c,(hl)","inc hl","ld b,(hl)","inc hl","ld e,(hl)","inc hl","ld d,(hl)",
            "ld hl,00000h",loop+":","ld a,b","or c","jr z,"+done,"srl b","rr c",
            "jr nc,"+skip,"add hl,de",skip+":","ex de,hl","add hl,hl","ex de,hl",
            "jr "+loop,done+":","ld b,h","ld c,l","ld hl,00008h","add hl,sp",
            "ld (hl),a","inc hl","ld (hl),a","pop de","ld hl,00008h","add hl,sp",
            "ld (hl),c","inc hl","ld (hl),b","jp "+wordVal(p+65)};
        body.insert(body.end(),12,"nop");
        replace(i,pattern.size(),"stack multiplication",body);
        return pattern.size();
    }

    // BDS left-justifies the divisor and shifts it back after every
    // trial. Keep that final DE and the zero flags from the last DEC A.
    size_t normalizedDivide(size_t i) {
        int p=code[i].pc;
        if (op(i+1)!="ld a,h" || op(i+11).rfind("call L",0)!=0) return 0;
        // The comparison helper moves between BDS releases.
        string call=op(i+11);
        Lines pattern={"ld b,001h","ld a,h","or a","jp m,"+label(p+12),
            "add hl,hl","inc b","jp "+label(p+2),"ex de,hl","ld a,b","ld bc,00000h",
            "push af",call,"jp c,"+label(p+35),"inc bc","push de",
            "ld a,d","cpl","ld d,a","ld a,e","cpl","ld e,a","inc de","add hl,de",
            "pop de","xor a","ld a,d","rra","ld d,a","ld a,e","rra","ld e,a",
            "pop af","dec a","ret z","push af","ld a,c","rla","ld c,a","ld a,b",
            "rla","ld b,a","jp "+label(p+18)};
        if (!match(i,pattern) || !window(i,pattern.size(),55,true)) return 0;
        auto cmp=targets.find(call.substr(5));
        if (cmp==targets.end() ||
            !match(cmp->second,{"ld a,h","cp d","ret c","ret nz","ld a,l","cp e","ret"}))
            return 0;
        string top="A"+hex4(p), ready="B"+hex4(p), loop="C"+hex4(p);
        string ok="D"+hex4(p), next="E"+hex4(p);
        Lines body={"ld b,001h","ld a,h","or a","jr nz,"+top,"ld h,l","ld l,a","ld b,009h",
            top+":","ld a,h","or a","jp m,"+ready,"add hl,hl","inc b","jr "+top,
            ready+":","ex de,hl","ld a,b","ld bc,00000h",
            loop+":","or a","sbc hl,de","jr nc,"+ok,"add hl,de","jr "+next,ok+":","inc bc",
            next+":","srl d","rr e","or a","dec a","ret z","sla c","rl b","jr "+loop};
        body.insert(body.end(),9,"nop");
        replace(i,pattern.size(),"normalized division",body);
        return pattern.size();
    }

    // BC is the negated divisor, DE the dividend. A trial with D tests
    // whether the high quotient byte is zero. No carry means the partial
    // remainder can be restored with SBC. INC E preserves the final carry.
    Lines negativeTrial(int p,bool wide=false) const {
        string full="F"+hex4(p), loop="LQ"+hex4(p), hit="Y"+hex4(p), next="Z"+hex4(p);
        string overflow="O"+hex4(p), reset="G"+hex4(p);
        Lines body;
        // Pascal/MT has a second entry with the high dividend word in HL.
        // A shifted-out bit forces subtraction even if ADD does not carry.
        if (wide) body={"ld a,h","or l","jr nz,"+full};
        else body={"ld hl,00000h"};
        body.insert(body.end(),{"ld l,d","add hl,bc","jr c,"+reset,
            "sbc hl,bc","ld d,e","ld e,h","ld a,008h","jr "+loop,
            reset+":","ld hl,00000h",full+":","ld a,010h",loop+":","ex de,hl","add hl,hl",
            "ex de,hl","adc hl,hl"});
        if (wide) body.push_back("jr c,"+overflow);
        body.insert(body.end(),{"add hl,bc","jr c,"+hit,"sbc hl,bc","jr "+next});
        if (wide) body.insert(body.end(),{overflow+":","add hl,bc"});
        body.insert(body.end(),{hit+":","inc e",next+":","dec a","jr nz,"+loop});
        return body;
    }

    size_t negativeDivide(size_t i) {
        int p=code[i].pc;
        if (op(i+1)=="push af") {
            // SuperSoft shifts the quotient after the trial, using an
            // initial empty trial and a seventeenth shift. Keep its mask.
            if (!i || op(i-1)!="ld hl,00000h") return 0;
            Lines pattern={"ld a,011h","push af","add hl,bc","jp c,"+label(p+14),
                "ld a,l","sub c","ld l,a","ld a,h","sbc a,b","ld h,a","xor a",
                "rla","and 001h","ex de,hl","add hl,hl","push af","add a,l","ld l,a",
                "ex de,hl","pop af","rra","and 080h","add a,h","ld h,a","pop af","dec a",
                "jp z,"+label(p+44),"push af","add hl,hl","rla","and 001h","add a,l",
                "ld l,a","jp "+label(p+3)};
            if (!match(i,pattern) || !window(i-1,pattern.size()+1,47,true) ||
                !match(i+pattern.size(),{"ld a,h","and 07Fh","ld h,a","ex de,hl","pop af"}))
                return 0;
            Lines body=negativeTrial(p);
            body.push_back("jp "+label(p+44));
            body.insert(body.end(),5,"nop");
            replace(i,pattern.size(),"negative division",body);
            return pattern.size();
        }
        if (op(i+1)!="dec a" || i<15) return 0;
        // Pascal/MT has a separate divide-by-zero exit. Its dividend
        // starts in DE and it returns the remainder in HL.
        Lines pattern={"ld a,011h","dec a","jp nz,"+label(p+10),"ex de,hl",
            "jp "+label(p+48),"add hl,hl","jp c,"+label(p+36),"ex de,hl","add hl,hl",
            "ex de,hl","jp nc,"+label(p+21),"inc l","push hl","add hl,bc",
            "jp c,"+label(p+30),"pop hl","jp "+label(p+2),"inc e","inc sp","inc sp",
            "jp "+label(p+2),"ex de,hl","add hl,hl","ex de,hl","jp nc,"+label(p+43),
            "inc l","add hl,bc","inc e","jp "+label(p+2)};
        if (!match(i,pattern) || !window(i,pattern.size(),48,true) ||
            op(i-12).rfind("ld (0",0)!=0 || op(i-8).rfind("jp L",0)!=0 ||
            !match(i+pattern.size(),{"ex de,hl","ret"}) ||
            !match(i-15,{"ex de,hl","ld hl,00000h","xor a",op(i-12),"ld a,c","or b",
                "jp nz,"+label(p-7),op(i-8),"ld a,b","cpl","ld b,a","ld a,c","cpl","ld c,a","inc bc"}))
            return 0;
        Lines body=negativeTrial(p,true);
        body.push_back("ret");
        body.insert(body.end(),7,"nop");
        replace(i,pattern.size(),"negative division",body);
        return pattern.size();
    }

    // Whitesmith's shared quotient/remainder routine leaves two result
    // words plus the saved DE on the stack. Only replace it when every
    // direct caller consumes this stack convention and discards scratch
    // registers. Check both the signed fixup and common return sequence.
    bool stackCaller(size_t j) const {
        if (!match(j+1,{"pop bc","pop af"}) && !match(j+1,{"pop af","pop bc"}))
            return false;
        int p=code[j].pc;
        return match(j+3,{"pop af","jp nc,"+label(p+16),"sub a","sub c","ld c,a",
            "ld a,000h","sbc a,b","ld b,a","ld hl,0000Ah","add hl,sp","ld (hl),c",
            "inc hl","ld (hl),b","pop de"});
    }
    size_t stackDivide(size_t i) {
        if (op(i+1)!="push de" || op(i+2)!="ld de,00000h") return 0;
        int p=code[i].pc;
        Lines pattern={"pop hl","push de","ld de,00000h","push de","push bc","push hl",
            "ld d,010h","dec d","ret m","ld hl,00002h","add hl,sp","ld a,(hl)",
            "add a,a","ld (hl),a","inc hl","ld a,(hl)","adc a,a","ld (hl),a",
            "inc hl","ld a,(hl)","adc a,a","ld (hl),a","inc hl","ld a,(hl)",
            "adc a,a","ld (hl),a","dec hl","ld c,l","ld b,h","ld hl,00010h","add hl,sp",
            "ld a,(bc)","sub (hl)","ld e,a","inc bc","ld a,(bc)","inc hl","sbc a,(hl)",
            "jp c,"+label(p+10),"ld (bc),a","ld a,e","dec bc","ld (bc),a","ld hl,00002h",
            "add hl,sp","inc (hl)","jp "+label(p+10)};
        if (!match(i,pattern) || !window(i,pattern.size(),60,true) || loaded.count(p))
            return 0;
        int calls=0;
        for (size_t j=0;j<code.size();++j) {
            if (code[j].op!="call "+label(p)) continue;
            if (!stackCaller(j)) return 0;
            ++calls;
        }
        if (!calls || calls!=refs[label(p)]) return 0;
        string half="H"+hex4(p), loop="T"+hex4(p), miss="R"+hex4(p), next="N"+hex4(p);
        Lines body={"pop hl","push de","push hl","ld hl,0000Ch","add hl,sp",
            "ld e,c","ld d,b","ld c,(hl)","inc hl","ld b,(hl)","ld hl,00000h",
            "ld a,b","or a","jr nz,"+half,"ld a,d","cp c","ld a,010h","jr nc,"+loop,
            half+":","ld l,d","ld d,e","ld e,h","ld a,008h",loop+":","ex de,hl",
            "add hl,hl","ex de,hl","adc hl,hl","sbc hl,bc","jr c,"+miss,
            "inc e","jr "+next,miss+":","add hl,bc",next+":","dec a","jr nz,"+loop,
            "pop bc","push hl","push de","push bc","ret"};
        body.insert(body.end(),9,"nop");
        replace(i,pattern.size(),"stack division",body);
        return pattern.size();
    }

    size_t shiftedMultiply(size_t i) {
        int p=code[i].pc;
        if (!match(i,{"ld a,b","or c","ret z","ld a,b","rra","ld b,a","ld a,c","rra",
            "ld c,a","jp nc,"+label(p+13),"add hl,de","ex de,hl","add hl,hl","ex de,hl",
            "jp "+label(p)}) || !window(i,15,19,true)) return 0;
        string skip="P"+hex4(p);
        replace(i,15,"shifted multiplication",{"ld a,b","or c","ret z","srl b","rr c",
            "jp nc,"+skip,"add hl,de",skip+":","ex de,hl","add hl,hl","ex de,hl",
            "jp "+label(p),"nop","nop"});
        return 15;
    }

    // Whitesmith floating multiply shifts the nine-byte multiplicand
    // right (replicating its sign) and the eight-byte selector left.
    // RR/RL (HL) leave carry available to the next byte. The exponent
    // reload immediately after the loop makes BC available as scratch.
    size_t mantissa(size_t i) {
        int p=code[i].pc;
        if (op(i+2)!="ld c,009h") return 0;
        Lines pattern={"ld hl,0FFFFh","add hl,de","ld c,009h","ld a,(hl)","add a,a","inc hl",
            "dec hl","ld a,(hl)","rra","ld (hl),a","dec c","jp nz,"+label(p+9),
            "ld hl,0FFF5h","add hl,de","ld a,(hl)","or a","jp p,"+label(p+50),
            "ld hl,0FFE0h","add hl,de","ld c,l","ld b,h","ld hl,0FFF6h","add hl,de",
            "push de","ld e,009h","or a","inc bc","ld a,(bc)","inc hl","adc a,(hl)",
            "ld (bc),a","dec e","jp nz,"+label(p+40),"pop de","ld hl,0FFEDh","add hl,de",
            "ld c,008h","or a","inc hl","ld a,(hl)","rla","ld (hl),a","dec c",
            "jp nz,"+label(p+57),"ld hl,0FFEAh","add hl,de","dec (hl)","jp nz,"+label(p)};
        if (!match(i,pattern) || !window(i,pattern.size(),73,true) ||
            !match(i+pattern.size(),{"ld hl,0FFECh","add hl,de","ld c,(hl)","inc hl","ld b,(hl)"}))
            return 0;
        string right="R"+hex4(p), sum="S"+hex4(p), left="LZ"+hex4(p), shift="T"+hex4(p);
        replace(i,pattern.size(),"mantissa shifts",{
            "ld hl,0FFFFh","add hl,de","ld b,003h","ld a,(hl)","add a,a",right+":",
            "rr (hl)","dec hl","rr (hl)","dec hl","rr (hl)","dec hl","djnz "+right,
            "dec hl","ld a,(hl)","or a","jp p,"+left,
            "ld hl,0FFE0h","add hl,de","ld c,l","ld b,h","ld hl,0FFF6h","add hl,de",
            "push de","ld e,009h","or a",sum+":","inc bc","ld a,(bc)","inc hl",
            "adc a,(hl)","ld (bc),a","dec e","jp nz,"+sum,"pop de",
            left+":","ld hl,0FFEDh","add hl,de","ld b,004h","or a",shift+":",
            "inc hl","rl (hl)","inc hl","rl (hl)","djnz "+shift,"ld a,(hl)",
            "ld hl,0FFEAh","add hl,de","dec (hl)","jp nz,"+label(p)});
        return pattern.size();
    }

    // Whitesmith Pascal's subscript check compares three adjacent stack
    // words. Retain the original error handler, return PC and arguments.
    // On both failure edges HL and BC still point to the same high bytes.
    size_t checkedIndex(size_t i) {
        int p=code[i].pc;
        if (op(i+1)!="ld hl,00004h") return 0;
        auto frame=targets.find(op(i).substr(5));
        if (frame==targets.end()) return 0;
        size_t f=frame->second;
        if (!match(f,{"ld hl,00000h","add hl,sp","ex de,hl","ex (sp),hl","jp (hl)",
                      "ex de,hl","ld sp,hl","pop de","ret"})) return 0;
        Lines checks={op(i),"ld hl,00004h","add hl,de","push hl","ld hl,00006h","add hl,de",
            "pop bc","ld a,(bc)","sub (hl)","inc bc","ld a,(bc)","inc hl","sbc a,(hl)",
            "jp m,"+label(p+41),"ld hl,00008h","add hl,de","push hl","ld hl,00004h",
            "add hl,de","pop bc","ld a,(bc)","sub (hl)","inc bc","ld a,(bc)","inc hl",
            "sbc a,(hl)","jp p,"+label(p+54)};
        size_t j=i+checks.size()+7;
        Lines result={"ld hl,00004h","add hl,de","ld a,(hl)","inc hl","ld h,(hl)","ld l,a",
            "push hl","ld hl,00006h","add hl,de","pop bc","ld a,c","sub (hl)","ld c,a",
            "ld a,b","inc hl","sbc a,(hl)","ld b,a","jp "+label(code[f].pc+7)};
        if (!match(i,checks) || !window(i,checks.size(),41) || !match(j,result) ||
            code[j].pc!=p+54 || !window(j,result.size(),24)) return 0;
        replace(i,checks.size(),"inline subscript frame",{
            "push de","ld hl,00000h","add hl,sp","ex de,hl","ld hl,00004h","add hl,de",
            "ld c,l","ld b,h","inc hl","inc hl","ld a,(bc)","sub (hl)","inc bc",
            "ld a,(bc)","inc hl","sbc a,(hl)","jp m,"+label(p+41),
            "inc hl","ld c,l","ld b,h","ld hl,00004h","add hl,de","ld a,(bc)","sub (hl)",
            "inc bc","ld a,(bc)","inc hl","sbc a,(hl)","jp p,"+label(p+54),"nop","nop"});
        replace(j,result.size(),"inline subscript return",{
            "ld hl,00004h","add hl,de","ld c,(hl)","inc hl","ld b,(hl)","inc hl",
            "ld a,c","sub (hl)","ld c,a","ld a,b","inc hl","sbc a,(hl)","ld b,a",
            "ex de,hl","ld sp,hl","pop de","ret","nop","nop","nop","nop","nop"});
        return j+result.size()-i;
    }

    // The dispatcher loads the opcode into C and clears B before
    // entering these table-only handlers. Inline the return to the
    // interpreter without touching the table, saved PC or bytecode.
    size_t dispatchReturn(size_t i) {
        size_t line=code[i].line;
        if (line<2 || src[line-2]!="; Pascal/MT table handler" ||
            refs.count(label(code[i].pc)) || loaded.count(code[i].pc)) return 0;
        string mask=op(i+1), base=op(i+4), jump=op(i+10);
        if ((mask!="sub 040h" && mask!="and 03Fh") || base.rfind("ld hl,(0",0)!=0 ||
            !match(i,{"ld a,c",mask,"ld c,a","ld b,000h",base,"add hl,bc"})) return 0;
        bool byte=match(i+6,{"ld e,(hl)","ld d,000h","push de"});
        if (byte) jump=op(i+9);
        else if (!match(i+6,{"ld e,(hl)","inc hl","ld d,(hl)","push de"}) &&
                 !match(i+6,{"pop de","ld (hl),e","inc hl","ld (hl),d"})) return 0;
        if (jump.rfind("jp L",0)!=0 || !window(i,byte?10:11,17)) return 0;
        auto dest=targets.find(jump.substr(3));
        if (dest==targets.end()) return 0;
        string reload=op(dest->second);
        if (reload.rfind("ld hl,(0",0)!=0 || op(dest->second+1)!="jp (hl)") return 0;
        Lines body={"ld a,c",mask,"ld c,a",base,"add hl,bc"};
        if (byte) body.insert(body.end(),{"ld e,(hl)","ld d,b","push de"});
        else for (size_t k=6;k<=9;++k) body.push_back(op(i+k));
        body.insert(body.end(),{reload,"jp (hl)","nop"});
        if (byte) body.push_back("nop");
        replace(i,byte?10:11,"dispatch return",body);
        return byte?10:11;
    }

    // Manx uses a 16-byte little-endian product, initially containing
    // the multiplier in its upper half. The next eight trials all shift
    // without adding when the top byte is zero. LDDR then moves a whole
    // byte at once, from high to low to handle the overlap.
    size_t byteMantissa(size_t i) {
        int p=code[i].pc;
        if (op(i+1).rfind("ld de,0",0)!=0 || op(i+2)!="ld a,(hl)" ||
            op(i+20).rfind("ld hl,0",0)!=0) return 0;
        int low=stoi(op(i+20).substr(6,5),nullptr,16);
        if (low<origin+1 || low>65536-24) return 0;
        auto addr=[&](int offset){return wordVal(low+offset);};
        Lines pattern={"ld b,008h","ld de,"+addr(16),"ld a,(hl)","ld (de),a","dec hl","inc de",
            "dec b","jp nz,"+label(p+5),"pop hl","ld de,00009h","add hl,de","ld b,008h",
            "ld de,"+addr(8),"ld a,(hl)","ld (de),a","dec hl","inc de","dec b","jp nz,"+label(p+23),
            "ld b,008h","ld hl,"+addr(0),"xor a","ld (hl),a","inc hl","dec b","jp nz,"+label(p+37),
            "ld a,040h","ld ("+addr(-1)+"),a","ld hl,"+addr(0),"ld b,010h","or a",
            "ld a,(hl)","adc a,a","ld (hl),a","inc hl","dec b","jp nz,"+label(p+54),
            "jp nc,"+label(p+97),"ld b,008h","ld de,"+addr(0),"ld hl,"+addr(16),"or a",
            "ld a,(de)","adc a,(hl)","ld (de),a","inc de","inc hl","dec b","jp nz,"+label(p+74),
            "ld b,008h","ld a,(de)","adc a,000h","ld (de),a","jp nc,"+label(p+97),
            "inc de","dec b","jp nz,"+label(p+85),"ld hl,"+addr(-1),"dec (hl)",
            "jp nz,"+label(p+48)};
        string result=op(i+pattern.size());
        if (result.rfind("ld hl,(0",0)!=0) return 0;
        pattern.insert(pattern.end(),{result,"ld de,0000Ch","add hl,de","ld de,"+addr(6),
            "ld b,00Ah","ld a,(de)","ld (hl),a","inc de","dec hl","dec b","jp nz,"+label(p+116)});
        if (!match(i,pattern) || !window(i,pattern.size(),124,true) ||
            op(i+pattern.size()).rfind("jp L",0)!=0) return 0;
        // At each byte boundary B is zero. Preserve C across LDDR.
        // Carry propagation stops within the product: after k shifts
        // the partial product is below 2^(64+k), beneath the unconsumed
        // multiplier bits. It cannot carry past the 128-bit buffer.
        string id=hex4(p);
        replace(i,pattern.size(),"byte mantissa multiply",{
            "ld b,008h","ld de,"+addr(16),"A"+id+":","ld a,(hl)","ld (de),a","dec hl",
            "inc de","djnz A"+id,"pop hl","ld de,00009h","add hl,de","ld b,008h",
            "ld de,"+addr(8),"B"+id+":","ld a,(hl)","ld (de),a","dec hl","inc de",
            "djnz B"+id,"ld b,009h","ld hl,"+addr(-1),"xor a","C"+id+":","ld (hl),a",
            "inc hl","djnz C"+id,"push bc","ld a,008h","D"+id+":","push af",
            "ld hl,"+addr(15),"ld a,(hl)","or a","jr nz,E"+id,"ld d,h","ld e,l","dec hl","ld c,00Fh",
            "lddr","ld (de),a","jr I"+id,"E"+id+":","ld a,008h","F"+id+":",
            "push af","ld de,"+addr(0),"ld h,d","ld l,e","ld b,008h","or a",
            "G"+id+":","rl (hl)","inc hl","rl (hl)","inc hl","djnz G"+id,"jr nc,H"+id,"ld b,008h",
            "or a","J"+id+":","ld a,(de)","adc a,(hl)","ld (de),a","inc de",
            "inc hl","djnz J"+id,"jr nc,H"+id,"ex de,hl","K"+id+":","inc (hl)",
            "inc hl","jr z,K"+id,"H"+id+":","pop af","dec a","jr nz,F"+id,
            "I"+id+":","pop af","dec a","jr nz,D"+id,"pop bc",result,
            "ld de,0000Ch","add hl,de","ld de,"+addr(6),"ld b,00Ah","Q"+id+":","ld a,(de)",
            "ld (hl),a","inc de","dec hl","djnz Q"+id,"nop"});
        return pattern.size();
    }

    // These routines shift the quotient and remainder together, once
    // more than the number of dividend bits. Preserve the final doubled
    // remainder and let the original epilogue restore it and set flags.
    size_t rotateDivide(size_t i) {
        if (!i || op(i-1)!="ld hl,00000h") return 0;
        int p=code[i].pc;
        bool ms=op(i+1)=="push af";
        Lines pat=ms ? Lines{"ld a,011h","push af","or a","jp "+label(p+17),
            "push af","push hl","add hl,bc","jp nc,"+label(p+16),
            "pop af","scf","db 03Eh","db 0E1h","ld a,e","rla","ld e,a",
            "ld a,d","rla","ld d,a"} :
            Lines{"ld a,011h","push hl","add hl,de","jp nc,"+label(p+8),
            "ex (sp),hl","pop hl","push af","ld a,c","rla","ld c,a",
            "ld a,b","rla","ld b,a"};
        pat.insert(pat.end(),{"ld a,l","rla","ld l,a","ld a,h","rla","ld h,a",
            "pop af","dec a","jp nz,"+label(p+(ms?7:2))});
        int bytes=ms?34:27;
        if (!match(i,pat) || !window(i-1,pat.size()+1,bytes+3,true) ||
            !match(i+pat.size(),ms ? Lines{"ld a,h","or a","rra","ld h,a","ld a,l","rra","ld l,a","ret"}
                : Lines{"or a","ld a,h","rra","ld d,a","ld a,l","rra","ld e,a","ret"}))
            return 0;
        string loop="Q"+hex4(p);
        // OR clears carry. A zero high byte allows eight empty trials
        // to be skipped, even for a zero divisor (no successful trials).
        Lines body=ms ? Lines{"ld a,d","or a","ld a,011h","jp nz,"+loop,
            "ld d,e","ld e,000h","ld a,009h"} : Lines{"ld a,011h","or a"};
        string divisor=ms?"bc":"de";
        body.insert(body.end(),{loop+":",ms?"rl e":"rl c",ms?"rl d":"rl b",
            "adc hl,hl","dec a","jp z,"+wordVal(p+bytes),"add hl,"+divisor,
            "jp c,"+loop,"sbc hl,"+divisor,"or a","jp "+loop});
        body.insert(body.end(),ms?2:4,"nop");
        replace(i,pat.size(),"rotate division",body);
        return pat.size();
    }

    size_t carryDivide(size_t i) {
        int p=code[i].pc;
        Lines pat={"add hl,hl","ex de,hl","add hl,hl","ex de,hl","jp nc,"+label(p+8),
            "inc hl","push hl","add hl,bc","pop hl","jp nc,"+label(p+16),
            "add hl,bc","inc de","dec a","jp nz,"+label(p)};
        if (!match(i,pat) || !window(i,pat.size(),20,true) ||
            !match(i+pat.size(),{"ex de,hl","pop af","ret p"})) return 0;
        // ADC shifts the dividend bit straight into the remainder.
        // On a failed trial, carry is clear so SBC undoes the addition.
        string yes="Y"+hex4(p), tail="T"+hex4(p);
        replace(i,pat.size(),"carry division",{"ex de,hl","add hl,hl","ex de,hl",
            "adc hl,hl","add hl,bc","jr c,"+yes,"sbc hl,bc","jr "+tail,
            yes+":","inc de",tail+":","dec a","jp nz,"+label(p),"jp "+wordVal(p+20)});
        return pat.size();
    }

    // Shift carry into HL instead of branching on the dividend bit.
    // The original trial uses the sign of the high byte, not borrow.
    // Keep that byte in A even when restoring a negative trial.
    size_t signedTrial(size_t i) {
        int p=code[i].pc;
        Lines pattern={"jp c,"+label(p+7),"add hl,hl","jp "+label(p+9),
            "add hl,hl","inc hl","push hl","ld a,l","sub c","ld l,a",
            "ld a,h","sbc a,b","ld h,a","jp p,"+label(p+26),"pop hl",
            "ex de,hl","add hl,hl","ex de,hl","jp "+label(p+32),
            "inc sp","inc sp","ex de,hl","add hl,hl","inc hl","ex de,hl",
            "ex (sp),hl","dec l","jp z,"+label(p+41),"ex (sp),hl",
            "jp "+label(p),"pop hl","ret"};
        if (!match(i,pattern) || !window(i,pattern.size(),43,true)) return 0;
        string good="G"+hex4(p),shift="V"+hex4(p),done="D"+hex4(p);
        Lines body={"adc hl,hl","or a","sbc hl,bc","ld a,h","jp p,"+good,
            "add hl,bc","or a","jp "+shift,good+":","scf",shift+":",
            "rl e","rl d","ex (sp),hl","dec l","jp z,"+done,
            "ex (sp),hl","jp "+label(p),done+":","pop hl","ret"};
        body.insert(body.end(),13,"nop");
        replace(i,pattern.size(),"signed trial",body);
        return pattern.size();
    }

    // A single back edge and the fall-through both store HL. Carry
    // that word into the comparison instead of reading it back into DE.
    bool carriedWord(size_t i) {
        if (!i || op(i).rfind("ld hl,0",0)!=0 || op(i+1).rfind("ld de,(0",0)!=0 ||
            !window(i,2,7)) return false;
        string where=label(code[i].pc),store="ld "+op(i+1).substr(6)+",hl";
        if (op(i-1)!=store || loaded.count(code[i].pc) || refs[where]!=1) return false;
        for (size_t j=i+3; j<code.size() && j<i+64; ++j) {
            if (op(j)!="jp "+where && op(j)!="jr "+where) continue;
            if (op(j-1)!=store || !window(j-1,2,op(j)[1]=='p'?6:5)) return false;
            replace(i,2,"carried word",{"ex de,hl",op(i),"jp "+wordVal(code[i].pc+7)});
            return true;
        }
        return false;
    }

    // Keep the store, including its address, and replace the reload
    // with register copies. No intervening instruction may alias memory.
    size_t forwardWord(size_t i) {
        string store=op(i);
        if (store.size()!=14 || store.substr(11)!=",hl" || store.substr(3,2)!="(0")
            return 0;
        string addr=store.substr(3,8);
        for (string pair : {"bc","de"}) {
            Lines body={store};
            string load="ld "+pair+","+addr;
            size_t j=i+1;
            if (op(j)=="ld a,000h") body.push_back(op(j++));
            bool swap=op(j).rfind("ld hl,0",0)==0 && j==i+1;
            if (swap) ++j;
            if (op(j)!=load || !window(i,j-i+1,swap?10:j==i+1?7:9)) continue;
            if (swap && pair=="de") body.push_back("ex de,hl");
            else {
                body.push_back("ld "+pair.substr(0,1)+",h");
                body.push_back("ld "+pair.substr(1)+",l");
            }
            if (swap) body.push_back(op(i+1));
            if (swap && pair=="de") body.push_back("jp "+wordVal(code[j+1].pc));
            else body.insert(body.end(),2,"nop");
            replace(i,j-i+1,"forward word",body);
            return j-i+1;
        }
        return 0;
    }

    // Booth's two shift loops end with DJNZ followed by an unconditional
    // branch to RET. Return directly and use the shorter branch on carry
    // changes. Most iterations stay in the same run of equal bits.
    size_t booth(size_t i) {
        int p=code[i].pc;
        Lines pat={"ld b,011h","ld a,h","ld c,l","ld hl,00000h",
            "sra h","rr l","rra","rr c","jp c,"+label(p+40),"djnz "+label(p+7),
            "jr "+label(p+45),"sra h","rr l","rra","rr c","jp nc,"+label(p+35),
            "djnz "+label(p+21),"jr "+label(p+45),"add hl,de","djnz "+label(p+7),
            "jr "+label(p+45),"ccf","sbc hl,de","djnz "+label(p+21),"ret"};
        if (!match(i,pat) || !window(i,pat.size(),46,true)) return 0;
        string a="U"+hex4(p),b="V"+hex4(p),plus="P"+hex4(p),minus="M"+hex4(p);
        Lines body={"ld b,011h","ld a,h","ld c,l","ld hl,00000h",
            a+":","sra h","rr l","rra","rr c","jr c,"+minus,"djnz "+a,"ret",
            b+":","sra h","rr l","rra","rr c","jr nc,"+plus,"djnz "+b,"ret",
            plus+":","add hl,de","djnz "+a,"ret",minus+":","ccf","sbc hl,de","djnz "+b,"ret"};
        body.insert(body.end(),5,"nop");
        replace(i,pat.size(),"Booth shifts",body);
        return pat.size();
    }

    // A loop back edge that has just stored HL can bypass a matching
    // reload without changing other paths into the loop header.
    bool storedEdge(size_t i) {
        bool relative=op(i+1).rfind("jr L",0)==0;
        if (op(i).rfind("ld (0",0)!=0 || (!relative && op(i+1).rfind("jp L",0)!=0) ||
            !window(i,2,relative?5:6)) return false;
        auto it=targets.find(op(i+1).substr(3));
        if (it==targets.end() || it->second>=i) return false;
        size_t j=it->second;
        string load=op(j);
        if (load.rfind("ld hl,(0",0)!=0 || op(i)!="ld "+load.substr(6)+",hl" ||
            code[j+1].pc!=code[j].pc+3) return false;
        // The new entry must stay a block boundary for later passes.
        string &line=src[code[j].line];
        if (line.empty() || line.front()!='\t') return false;
        string dest="W"+hex4(code[j].pc);
        if (line.find("\r\n")==string::npos) line+="\r\n"+dest+":";
        replace(i+1,1,"stored loop edge",{op(i+1).substr(0,3)+dest});
        return true;
    }

    // Stack-based unsigned divider. Keep the original carry for the
    // final DEC A, and use HL for the trial while DE holds the quotient.
    size_t restoringDivide(size_t i) {
        int p=code[i].pc;
        Lines pat={"ld a,010h","push af","add hl,hl","ld a,e","rla","ld e,a",
            "ld a,d","rla","ld d,a","cp b","jp c,"+label(p+29),"jp nz,"+label(p+22),
            "ld a,e","cp c","jp c,"+label(p+29),"ld a,e","sub c","ld e,a","ld a,d",
            "sbc a,b","ld d,a","inc l","pop af","dec a","jp nz,"+label(p+2),"ret"};
        if (i<1 || op(i-1)!="ld de,00000h" || !match(i,pat) ||
            !window(i-1,pat.size()+1,38,true)) return 0;
        string loop="R"+hex4(p),ok="K"+hex4(p),next="N"+hex4(p);
        // With BC=0 every trial succeeds, even for leading zero bits.
        // Keep all sixteen iterations so the quotient is still FFFFh.
        Lines body={"push af","ld a,010h",loop+":","add hl,hl",
            "ex de,hl","adc hl,hl","or a","sbc hl,bc","jr nc,"+ok,"add hl,bc",
            "jr "+next,ok+":","inc e",next+":","ex de,hl","dec a","jp nz,"+loop,
            "pop af","ld a,001h","dec a","ret"};
        body.insert(body.end(),9,"nop");
        replace(i,pat.size(),"restoring division",body);
        return pat.size();
    }

    size_t shiftTrials(size_t i) {
        int p=code[i].pc;
        if (op(i+2)=="or a") {
            Lines pat={"ld a,010h","push af","or a","ld a,c","rla","ld c,a",
                "ld a,b","rla","ld b,a","ld a,l","rla","ld l,a","ld a,h","rla",
                "ld h,a","or a","jp m,"+label(p+49),"push hl","ld a,l","sub e",
                "ld l,a","ld a,h","sbc a,d","ld h,a","jp m,"+label(p+35),
                "ld a,c","or 001h","ld c,a","ex (sp),hl","pop hl","pop af","dec a",
                "jp nz,"+label(p+2)};
            if (!match(i,pat) || !window(i,pat.size(),41,true)) return 0;
            // Keep the counter on the stack on the overflow path. A
            // negative trial is undone by adding the divisor back.
            string loop="I"+hex4(p),yes="J"+hex4(p),next="K"+hex4(p);
            Lines body={"ld a,010h",loop+":","push af","sla c","rl b","adc hl,hl",
                "ld a,h","or a","jp m,"+label(p+49),"sbc hl,de","jp p,"+yes,
                "add hl,de","jp "+next,yes+":","inc c",next+":","pop af","dec a",
                "jp nz,"+loop,"jp "+wordVal(p+41)};
            body.insert(body.end(),9,"nop");
            replace(i,pat.size(),"signed shift trials",body);
            return pat.size();
        }
        Lines pat={"ld a,010h","push af","ld a,b","rra","ld b,a","ld a,c","rra",
            "ld c,a","jp nc,"+label(p+16),"add hl,de","jp c,"+label(p-8),
            "ex de,hl","add hl,hl","ex de,hl","pop af","dec a","jp nz,"+label(p+2),"ret"};
        if (!match(i,pat) || !window(i,pat.size(),25,true)) return 0;
        string loop="I"+hex4(p),skip="S"+hex4(p);
        replace(i,pat.size(),"paired right shift",{"ld a,010h",loop+":","push af",
            "rr b","rr c","jp nc,"+skip,"ld a,c","add hl,de","jp c,"+label(p-8),
            skip+":","ex de,hl","add hl,hl","ex de,hl","pop af","dec a",
            "jp nz,"+loop,"ret","nop"});
        return pat.size();
    }

    // Keep the quotient in A:C across iterations instead of swapping
    // it with the remainder on the stack twice per bit. On a borrow,
    // ADD restores HL and sets carry. CCF then supplies the quotient bit.
    size_t registerQuotient(size_t i) {
        int p=code[i].pc;
        Lines pattern={"push hl","ld hl,00000h","ex (sp),hl","ld a,h","cp d",
            "jr c,"+label(p+17),"jr nz,"+label(p+15),"ld a,l","cp e",
            "jr c,"+label(p+17),"sbc hl,de","ex (sp),hl","ccf","adc hl,hl",
            "srl d","rr e","ex (sp),hl","djnz "+label(p+5),"pop de","ex de,hl","pop af"};
        if (!match(i,pattern) || !window(i,pattern.size(),31,true)) return 0;
        string loop="B"+hex4(p),bit="C"+hex4(p);
        Lines body={"push bc","xor a","ld c,a",loop+":","or a","sbc hl,de",
            "jr nc,"+bit,"add hl,de",bit+":","ccf","rl c","rla","srl d","rr e",
            "djnz "+loop,"ex de,hl","ld l,c","ld h,a","pop bc","ld b,000h","pop af",
            "jp "+wordVal(p+31),"nop","nop"};
        replace(i,pattern.size(),"register quotient",body);
        return pattern.size();
    }

    // A pair of counted copies. The second reads the first destination.
    // LDIR leaves carry intact, so a final DEC reproduces the loop flags.
    size_t doubleCopy(size_t i) {
        int p=code[i].pc;
        string count=op(i+2),dst=op(i+3),srcPtr=op(i+4);
        if (count.size()!=13 || count.rfind("ld (0",0) || count.substr(10)!="),a" ||
            dst.size()!=12 || dst.rfind("ld bc,0",0) ||
            srcPtr.size()!=12 || srcPtr.rfind("ld hl,0",0)) return 0;
        string base=dst.substr(6);
        Lines pat={"ld de,00707h","ld a,e",count,dst,srcPtr,
            "ld a,(hl)","ld (bc),a","inc bc","inc hl","dec e","jp nz,"+label(p+13),
            "ld hl,"+base,"ld a,(hl)","ld (bc),a","inc bc","inc hl","dec d","jp nz,"+label(p+24)};
        if (!match(i,pat) || !window(i,pat.size(),32,true)) return 0;
        replace(i,pat.size(),"double copy",{"ld a,007h",count,"ld de,"+base,srcPtr,
            "ld bc,00007h","ldir","ld hl,"+base,"ld c,007h","ldir","ld b,d","ld c,e",
            "ld de,00100h","dec d","dec hl","ld a,(hl)","inc hl"});
        return pat.size();
    }

    // The trial is skipped for a zero remainder even when BC is zero.
    // Preserve that convention and the incoming carry saved by PUSH AF.
    size_t zeroTrial(size_t i) {
        int p=code[i].pc;
        Lines pat={"push bc","ld b,h","ld c,l","ld a,010h","push af","ex de,hl",
            "ld de,00000h","add hl,hl","ld a,e","rla","ld e,a","ld a,d","rla","ld d,a",
            "or e","jr z,"+label(p+40),"ld a,d","cp b","jr c,"+label(p+40),
            "jr nz,"+label(p+30),"ld a,e","cp c","jr c,"+label(p+40),"ld a,l",
            "or 001h","ld l,a","ld a,e","sub c","ld e,a","ld a,d","sbc a,b","ld d,a",
            "pop af","dec a","jr z,"+label(p+47),"push af","jr "+label(p+10),"pop bc","ret"};
        if (!match(i,pat) || !window(i,pat.size(),49,true)) return 0;
        string loop="U"+hex4(p),ok="K"+hex4(p),next="N"+hex4(p);
        Lines body={"push bc","ld b,h","ld c,l","push af","ex de,hl","ld de,00000h",
            "ld a,h","or a","ld a,010h","jr nz,"+loop,"ld h,l","ld l,d","ld a,008h",
            loop+":","add hl,hl","ex de,hl","adc hl,hl","push af","ld a,h","or l",
            "jr z,"+next,"sbc hl,bc","jr nc,"+ok,"add hl,bc","jr "+next,ok+":","inc e",
            next+":","pop af","ex de,hl","dec a","jp nz,"+loop,"pop af","ld a,001h",
            "dec a","pop bc","ret"};
        body.insert(body.end(),2,"nop");
        replace(i,pat.size(),"zero remainder trial",body);
        return pat.size();
    }

    // A zero test leaves HL pointing to the high byte of the element.
    // Reuse it on fall-through. The next address calculation overwrites
    // H/N/C and the following load overwrites A before either is used.
    size_t testedAddress(size_t i) {
        string frame=op(i),array=op(i+7);
        if (array.rfind("ld bc,0",0) || op(i+12).rfind("jp nz,L",0) ||
            op(i+23).rfind("ld hl,0",0)) return 0;
        Lines address={frame,"add hl,de","ld a,(hl)","inc hl","ld h,(hl)","ld l,a",
                       "add hl,hl",array,"add hl,bc"};
        if (!match(i,address) || !match(i+9,{"ld a,(hl)","inc hl","or (hl)"}) ||
            !match(i+13,address) || !match(i+22,{"push hl",op(i+23),"add hl,de","pop bc","ld a,(hl)"}) ||
            !window(i,27,39)) return 0;
        Lines body={"dec hl","jp "+wordVal(code[i+22].pc)};
        body.insert(body.end(),9,"nop");
        replace(i+13,9,"tested address",body);
        return 22;
    }

    // A bit shift across a byte array. The following LD A,B and SUB
    // overwrite the old accumulator and flags, except for the carry
    // needed between bytes. Keep both variable-count entry points.
    size_t arrayShift(size_t i) {
        if (i<6 || op(i-1)!="or a" || op(i-2)!="ret m" || op(i-3)!="dec b" ||
            op(i-4).rfind("jp nc,L",0) || op(i-5)!="sub 008h" || op(i-6)!="ld a,b") return 0;
        int p=code[i].pc;
        bool left=op(i+1)=="rla";
        string step=left?"dec hl":"inc hl";
        Lines pat={"ld a,(hl)",left?"rla":"rra","ld (hl),a",step,"dec c",
            "jp nz,"+label(p),"jp "+label(p-14)};
        if (i<8 || op(i-8)!="ld c,005h" || op(i-7).rfind("ld hl,0",0) ||
            code[i-8].pc!=p-14 || !match(i,pat) || !window(i,pat.size(),11)) return 0;
        replace(i,pat.size(),"array shift",{left?"rl (hl)":"rr (hl)",step,
            "dec c","jp nz,"+label(p),"jp "+label(p-14),"nop"});
        return pat.size();
    }

    // Move the divisor, remainder and iteration count into registers.
    // The original loop leaves the counter at zero and HL pointing to it.
    size_t memoryTrial(size_t i) {
        int p=code[i].pc;
        string addr=op(i+1);
        if (addr.size()!=12 || addr.rfind("ld hl,0",0)) return 0;
        int count=stoi(addr.substr(6,5),nullptr,16);
        if (count<origin+3 || count>=p) return 0;
        Lines pat={"ld bc,00000h",addr,"ld a,e","rla","ld e,a","ld a,d","rla",
            "ld d,a","dec (hl)","jp z,"+label(p+46),"ld a,c","rla","ld c,a",
            "ld a,b","rla","ld b,a","dec hl","dec hl","ld a,c","sub (hl)",
            "ld c,a","inc hl","ld a,b","sbc a,(hl)","ld b,a","jp nc,"+label(p+42),
            "dec hl","ld a,c","add a,(hl)","ld c,a","inc hl","ld a,b","adc a,(hl)",
            "ld b,a","ccf","jp "+label(p+3)};
        if (!match(i,pat) || !window(i,pat.size(),46,true) ||
            !match(i+pat.size(),{"ld a,("+wordVal(count-3)+")","or a"})) return 0;
        string loop="R"+hex4(p),done="D"+hex4(p),bit="B"+hex4(p);
        Lines body={"ld hl,00000h","ld bc,("+wordVal(count-2)+")","ld a,("+wordVal(count)+")",
            loop+":","rl e","rl d","dec a","jr z,"+done,"adc hl,hl","or a",
            "sbc hl,bc","jr nc,"+bit,"add hl,bc",bit+":","ccf","jp "+loop,
            done+":","ld b,h","ld c,l",addr,"ld (hl),a","jp "+label(p+46)};
        body.insert(body.end(),8,"nop");
        replace(i,pat.size(),"register trial loop",body);
        return pat.size();
    }

    // Three packed-decimal bytes are doubled per input bit. DJNZ
    // preserves carry between ADCs. DEC C still supplies the exit flags.
    size_t decimalShift(size_t i) {
        int p=code[i].pc;
        string ptr=op(i+3);
        if (ptr.size()!=12 || ptr.rfind("ld hl,0",0)) return 0;
        Lines pat={"ld c,010h","add hl,hl","ex de,hl",ptr,"ld b,003h",
            "ld a,(hl)","adc a,a","daa","ld (hl),a","inc hl","dec b",
            "jp nz,"+label(p+9),"ex de,hl","dec c","jp nz,"+label(p+2)};
        if (!match(i,pat) ||
            op(i+15).rfind("jp L",0) || !window(i,16,26,true)) return 0;
        string loop="V"+hex4(p),inner="WZ"+hex4(p);
        string step=(stoi(ptr.substr(6,5),nullptr,16)&255)<=252?"inc l":"inc hl";
        replace(i,16,"decimal shift",{"ld c,010h",loop+":","add hl,hl","ex de,hl",ptr,
            "ld b,003h",inner+":","ld a,(hl)","adc a,a","daa","ld (hl),a",step,
            "djnz "+inner,"ex de,hl","dec c","jp nz,"+loop,op(i+15),"nop","nop"});
        return 16;
    }

    // If the subtraction borrowed, adding the divisor back always
    // carries. Both paths can therefore share the quotient-bit inversion.
    size_t restoredCarry(size_t i) {
        int p=code[i].pc;
        Lines pat={"or a","sbc hl,de","ccf","jp c,"+label(p+9),"add hl,de","or a",
            "rl c","rl b","sra d","rr e","dec a","jp nz,"+label(p)};
        if (!match(i,pat) || !window(i,pat.size(),21,true) || op(i+12)!="pop af") return 0;
        string bit="BX"+hex4(p);
        replace(i,pat.size(),"restored carry",{"or a","sbc hl,de","jr nc,"+bit,"add hl,de",
            bit+":","ccf","rl c","rl b","sra d","rr e","dec a","jp nz,"+label(p),
            "nop","nop"});
        return pat.size();
    }

    // The loop's OR A already clears carry. Prime it once at entry
    // so a one-byte RRA can stand in for SRL A on every iteration.
    size_t rotateMultiplier(size_t i) {
        int p=code[i].pc;
        Lines pat={"ld a,c","ld c,e","srl a","jr nc,"+label(p+7),"add hl,de",
            "sla e","rl d","or a","jr nz,"+label(p+2),"ld a,b","or a","ret z",
            "ld d,c","ld e,000h","srl a","jr nc,"+label(p+25),"add hl,de",
            "sla d","or a","jr nz,"+label(p+20),"ret"};
        if (!match(i,pat) || !window(i,pat.size(),31,true)) return 0;
        string low="V"+hex4(p),high="W"+hex4(p),step="Y"+hex4(p),tail="T"+hex4(p);
        replace(i,pat.size(),"rotate multiplier",{"ld a,c","ld c,e","or a",low+":",
            "rra","jr nc,"+step,"add hl,de",step+":","sla e","rl d","or a","jr nz,"+low,
            "ld a,b","or a","ret z","ld d,c","ld e,000h",high+":","rra","jr nc,"+tail,
            "add hl,de",tail+":","sla d","or a","jr nz,"+high,"ret","nop"});
        return pat.size();
    }

    // DAA supplies the carry for the next decimal digit. DJNZ preserves
    // it, and the correction routine discards the other flags with OR A.
    size_t decimalTrial(size_t i) {
        int p=code[i].pc;
        Lines pat={"inc c","push bc","push de","push hl","scf","ld c,099h",
            "ld a,000h","adc a,c","sub (hl)","ex de,hl","add a,(hl)","ex de,hl",
            "daa","ld (de),a","dec de","dec hl","dec b","jp nz,"+label(p+7),
            "pop hl","pop de","pop bc","jp c,"+label(p),"ex de,hl",
            "call "+label(p-22),"ld a,c","ret"};
        auto add=targets.find(label(p-22));
        if (!match(i,pat) || !window(i,pat.size(),34,true) || add==targets.end() ||
            !match(add->second,{"push bc","push de","or a"})) return 0;
        string loop="D"+hex4(p);
        Lines body(pat.begin(),pat.begin()+6);
        body.push_back(loop+":");
        body.insert(body.end(),pat.begin()+6,pat.begin()+16);
        body.push_back("djnz "+loop);
        body.insert(body.end(),pat.begin()+18,pat.end());
        body.insert(body.end(),2,"nop");
        replace(i,pat.size(),"decimal trial",body);
        return pat.size();
    }

    // Shift the dividend through the remainder. The low quotient bit
    // is clear after SLA, so INC C cannot propagate into B. Reuse the
    // freed bytes as padding on exit. The compiler also copies this
    // routine into new programs, so branches must stay relative.
    size_t wordRemainder(size_t i) {
        int p=code[i].pc;
        Lines pat={"sla c","rl b","rl l","rl h","and a","sbc hl,de",
            "jr c,"+label(p+16),"inc bc","jr "+label(p+17),"add hl,de","dec a",
            "jr nz,"+label(p)};
        if (match(i,pat) && window(i,pat.size(),20,true)) {
            string undo="U"+hex4(p),next="N"+hex4(p);
            replace(i,pat.size(),"word remainder",{"sla c","rl b","adc hl,hl","and a",
                "sbc hl,de","jr c,"+undo,"inc c","jr "+next,undo+":","add hl,de",
                next+":","dec a","jr nz,"+label(p),"nop","nop"});
            return pat.size();
        }
        return 0;
    }

    // ADD A,A supplies the same carry as SLA A. RL C overwrites
    // the other flags. Both exits restore AF from the stack.
    size_t accumulatorTrial(size_t i) {
        int p=code[i].pc;
        Lines pat={"sla a","rl c","adc hl,hl","sbc hl,de","jp p,"+label(p+16),
            "add hl,de","djnz "+label(p),"jr "+label(p+20),"or 001h","djnz "+label(p)};
        if (!match(i,pat) || !window(i,pat.size(),20,true) ||
            !match(i+pat.size(),{"ld d,c","ld e,a","pop af"})) return 0;
        string yes="Y"+hex4(p);
        replace(i,pat.size(),"accumulator trial",{"add a,a","rl c","adc hl,hl","sbc hl,de",
            "jp p,"+yes,"add hl,de","djnz "+label(p),"jp "+label(p+20),yes+":",
            "inc a","djnz "+label(p),"nop"});
        return pat.size();
    }

    // BIT tests the outgoing sign decision in E, retaining only carry
    // from the shift. ADC HL,HL gives the same carry as RL L / RL H.
    size_t signedRemainder(size_t i) {
        int p=code[i].pc;
        Lines pat={"ex af,af'","ld a,h","xor b","cpl","rlca","rl e","rl d","rl l","rl h",
            "bit 0,e","jr z,"+label(p+22),"or a","sbc hl,bc","jr "+label(p+23),
            "add hl,bc","ex af,af'","dec a","jr nz,"+label(p)};
        if (!match(i,pat) || !window(i,pat.size(),27,true)) return 0;
        string add="X"+hex4(p),step="Y"+hex4(p);
        replace(i,pat.size(),"signed remainder",{"ex af,af'","ld a,h","xor b","cpl",
            "rlca","rl e","rl d","adc hl,hl","bit 0,e","jr z,"+add,"or a","sbc hl,bc",
            "jr "+step,add+":","add hl,bc",step+":","ex af,af'","dec a","jr nz,"+label(p),"nop","nop"});
        return pat.size();
    }

    // Multiply by repeated addition with two byte counters. DJNZ
    // handles the low byte first and then groups of 256 iterations.
    // Entry consumes ADD HL,DE (19h) as the operand of LD C,n. C is
    // scratch until POP BC. Both loop branches enter at the ADD itself.
    size_t countedProduct(size_t i) {
        int p=code[i].pc;
        Lines pat={"push bc","ld b,h","ld c,l","ld hl,00000h","ld a,c","or b",
            "jp z,"+label(p+16),"dec bc","add hl,de","jp "+label(p+6),
            "pop bc","ex (sp),hl","jp (hl)"};
        if (!match(i,pat) || !window(i,pat.size(),19,true)) return 0;
        string loop="Z"+hex4(p);
        replace(i,pat.size(),"counted product",{"push bc","ld b,l","ld a,h","ld hl,00000h",
            "inc b","inc a","db 00Eh",loop+":","add hl,de","djnz "+loop,"dec a",
            "jr nz,"+loop,"xor a","pop bc","ex (sp),hl","jp (hl)"});
        return pat.size();
    }

    // The overflow branch is rarely taken. Move the epilogue one byte
    // earlier so there is no padding on the non-overflow path.
    size_t overflowProduct(size_t i) {
        int p=code[i].pc;
        string addr="("+wordVal(p+42)+")";
        Lines pat={"push bc","ld "+addr+",a","ld a,h","or l","jp z,"+label(p+37),
            "ex de,hl","ld a,h","or l","jp z,"+label(p+37),"ld b,h","ld c,l",
            "ld hl,00000h","ld a,010h","add hl,hl","ex de,hl","add hl,hl","ex de,hl",
            "jp nc,"+label(p+33),"add hl,bc","jp c,"+label(p+37),"dec a",
            "jp nz,"+label(p+22),"ld a,"+addr,"pop bc","ret"};
        if (!match(i,pat) || !window(i,pat.size(),42,true)) return 0;
        string next="N"+hex4(p),done="D"+hex4(p),loop="M"+hex4(p);
        replace(i,pat.size(),"overflow branch",{"push bc","ld "+addr+",a","ld a,h",
            "or l","jp z,"+done,"ex de,hl","ld a,h","or l","jp z,"+done,"ld b,h",
            "ld c,l","ld hl,00000h","ld a,010h",loop+":","add hl,hl","ex de,hl",
            "add hl,hl","ex de,hl","jp nc,"+next,"add hl,bc","jr c,"+done,next+":",
            "dec a","jp nz,"+loop,done+":","ld a,"+addr,"pop bc","ret","nop"});
        return pat.size();
    }

    // Register effects for liveness. A partial flag update reads F, as in
    // the block pass. Index registers, SP and memory are not tracked.
    // RS stands for every flag except carry, for a rewrite that keeps only
    // carry. A partial update such as ADD HL,rr passes them through.
    // RY stands for the carry flag alone; ADD HL,rr does replace it.
    enum { RA=1, RB=2, RC=4, RD=8, RE=16, RH=32, RL=64, RF=128, RS=256, RY=512 };
    static bool carryRead(const string &s) {
        auto sp = s.find(' ');
        string name = s.substr(0,sp), args = sp == string::npos ? "" : s.substr(sp+1);
        string cc = args.substr(0,args.find(','));
        if ((name == "jp" || name == "jr" || name == "call" || name == "ret") &&
            (cc == "c" || cc == "nc")) return true;
        static const set<string> users = {"adc","sbc","rl","rr","rla","rra","ccf","daa"};
        return users.count(name) || s == "push af" || s == "ex af,af'";
    }
    static bool carryWrite(const string &s) {
        auto sp = s.find(' ');
        string name = s.substr(0,sp);
        static const set<string> setters = {"add","adc","sub","sbc","and","or","xor","cp",
            "neg","scf","ccf","daa","rla","rra","rlca","rrca","rl","rr","rlc","rrc",
            "sla","sra","srl","sll"};
        return setters.count(name) || s == "pop af";
    }
    enum Flow { NEXT, JUMP, BRANCH, CALL, CCALL, RET, CRET, UNKNOWN };
    // Reads of a flag other than carry: conditions other than C and NC,
    // DAA and any instruction that saves or swaps F.
    static bool signRead(const string &s) {
        auto sp = s.find(' ');
        string name = s.substr(0,sp), args = sp == string::npos ? "" : s.substr(sp+1);
        string cc = args.substr(0,args.find(','));
        if ((name == "jp" || name == "jr" || name == "call" || name == "ret") &&
            condition(cc) && cc != "c" && cc != "nc") return true;
        return s == "daa" || s == "push af" || s == "ex af,af'";
    }
    // Instructions that set S, Z, H, P/V and N regardless of their old values.
    static bool signWrite(const string &s) {
        auto sp = s.find(' ');
        string name = s.substr(0,sp), args = sp == string::npos ? "" : s.substr(sp+1);
        static const set<string> alu = {"add","adc","sub","sbc","and","or","xor","cp",
            "rl","rr","rlc","rrc","sla","sra","srl","sll"};
        if (s == "neg" || s == "pop af") return true;
        if (alu.count(name))
            return name != "add" || !(args.rfind("hl,",0) == 0 || args.rfind("ix,",0) == 0 ||
                                      args.rfind("iy,",0) == 0);
        if (name == "inc" || name == "dec")
            return !(args == "bc" || args == "de" || args == "hl" || args == "sp" ||
                     args == "ix" || args == "iy");
        return false;
    }
    static int reg8(const string &s) {
        static const map<string,int> names = {{"a",RA},{"b",RB},{"c",RC},{"d",RD},
            {"e",RE},{"h",RH},{"l",RL},{"bc",RB|RC},{"de",RD|RE},{"hl",RH|RL},
            {"af",RA|RF}};
        auto it = names.find(s);
        return it == names.end() ? 0 : it->second;
    }
    static bool imm(const string &s) {
        return s.size() >= 3 && s.front() == '0' && s.back() == 'h';
    }
    // Registers read when s is a source operand, or -1 if s is unknown.
    static int source(const string &s) {
        if (int r = reg8(s)) return s == "af" ? -1 : r;
        if (imm(s) || s == "sp" || s == "ix" || s == "iy") return 0;
        if (s.size() > 2 && s.front() == '(' && s.back() == ')') {
            string a = s.substr(1,s.size()-2);
            if (a == "hl" || a == "de" || a == "bc") return reg8(a);
            if (a.rfind("ix",0) == 0 || a.rfind("iy",0) == 0 || imm(a)) return 0;
        }
        return -1;
    }
    static bool condition(const string &s) {
        return s=="nz" || s=="z" || s=="nc" || s=="c" || s=="po" || s=="pe" || s=="p" || s=="m";
    }
    // Effects of one listing instruction; dest gets a branch target label.
    static Flow effects(const string &s, int &read, int &write, string &dest) {
        read = write = 0;
        auto sp = s.find(' ');
        string name = s.substr(0,sp), args = sp == string::npos ? "" : s.substr(sp+1);
        auto comma = args.find(',');
        string x = args.substr(0,comma), y = comma == string::npos ? "" : args.substr(comma+1);
        bool mem = !x.empty() && x.front() == '(';
        if (name == "nop" || name == "di" || name == "ei") return NEXT;
        if (name == "ld") {
            if (y.empty()) return UNKNOWN;
            int r = source(y), w = mem ? 0 : reg8(x), a = mem ? source(x) : 0;
            if (r < 0 || a < 0 || (!mem && !w && x != "sp" && x != "ix" && x != "iy") ||
                x == "af" || (y.front() == '(' && mem)) return UNKNOWN;
            read = r | a;
            write = w;
            return NEXT;
        }
        if (name == "push" || name == "pop") {
            int r = reg8(x);
            if (!r && x != "ix" && x != "iy") return UNKNOWN;
            (name == "push" ? read : write) = r;
            return NEXT;
        }
        if (s == "ex de,hl") { read = write = RD|RE|RH|RL; return NEXT; }
        if (s == "ex (sp),hl") { read = write = RH|RL; return NEXT; }
        if (s == "ex af,af'") { read = write = RA|RF; return NEXT; }
        if (s == "exx") { read = write = RB|RC|RD|RE|RH|RL; return NEXT; }
        if (name == "inc" || name == "dec") {
            int r = source(x);
            if (r < 0) return UNKNOWN;
            bool pair = x == "bc" || x == "de" || x == "hl" || x == "sp" || x == "ix" || x == "iy";
            read = r | (pair ? 0 : RF);
            write = (mem ? 0 : r) | (pair ? 0 : RF);
            return NEXT;
        }
        if ((name == "add" || name == "adc" || name == "sbc") &&
            (x == "hl" || x == "ix" || x == "iy")) {
            int r = source(y);
            if (r < 0) return UNKNOWN;
            read = r | (x == "hl" ? RH|RL : 0) | RF;
            write = (x == "hl" ? RH|RL : 0) | RF;
            return NEXT;
        }
        static const set<string> alu = {"add","adc","sub","sbc","and","or","xor","cp"};
        if (alu.count(name)) {
            string o = comma != string::npos && x == "a" ? y : args;
            int r = source(o);
            if (r < 0) return UNKNOWN;
            bool carry = name == "adc" || name == "sbc";
            bool self = o == "a" && (name == "xor" || name == "sub");
            read = self ? 0 : RA | r | (carry ? RF : 0);
            write = RF | (name == "cp" ? 0 : RA);
            return NEXT;
        }
        if (s == "rla" || s == "rra" || s == "rlca" || s == "rrca" || s == "cpl" || s == "daa") {
            read = write = RA|RF;
            return NEXT;
        }
        if (s == "neg") { read = RA; write = RA|RF; return NEXT; }
        if (s == "scf" || s == "ccf") { read = write = RF; return NEXT; }
        static const set<string> rot = {"rl","rr","rlc","rrc","sla","sra","srl","sll"};
        if (rot.count(name)) {
            int r = source(x);
            if (r < 0 || comma != string::npos) return UNKNOWN;
            read = r | RF;
            write = (mem ? 0 : r) | RF;
            return NEXT;
        }
        if (name == "bit" || name == "set" || name == "res") {
            int r = source(y);
            if (r < 0) return UNKNOWN;
            read = r | (name == "bit" ? RF : 0);
            write = name == "bit" ? RF : (y.front() == '(' ? 0 : r);
            return NEXT;
        }
        if (s == "ldir" || s == "lddr" || s == "ldi" || s == "ldd") {
            read = write = RB|RC|RD|RE|RH|RL|RF;
            return NEXT;
        }
        bool cond = comma != string::npos && condition(x);
        string target = cond ? y : x;
        bool label = target.size() == 5 && target[0] == 'L';
        if (name == "jp" || name == "jr") {
            if (!label) return UNKNOWN;
            dest = target;
            read = cond ? RF : 0;
            return cond ? BRANCH : JUMP;
        }
        if (name == "djnz") {
            if (!label) return UNKNOWN;
            dest = target;
            read = write = RB;
            return BRANCH;
        }
        if (name == "call") {
            if (!label) return UNKNOWN;
            dest = target;
            read = cond ? RF : 0;
            return cond ? CCALL : CALL;
        }
        if (s == "ret") return RET;
        if (name == "ret" && condition(args)) { read = RF; return CRET; }
        return UNKNOWN;
    }

    // True if no path from code[i] reads a register in mask before writing
    // it. Calls are followed with a return stack. A return from the routine
    // the walk started in, an unknown instruction, data, an indirect jump
    // or an instruction this pass has already rewritten counts as a read.
    bool deadAt(size_t start, int mask) const {
        struct State { size_t i; int mask; vector<size_t> rets; };
        vector<State> work{{start,mask,{}}};
        set<pair<size_t,pair<int,vector<size_t>>>> seen;
        int budget = 3000;
        while (!work.empty()) {
            State st = move(work.back());
            work.pop_back();
            if (!st.mask) continue;
            if (--budget < 0 || st.i >= code.size() || edited.count(st.i)) return false;
            if (!seen.insert({st.i,{st.mask,st.rets}}).second) continue;
            int read, write;
            string dest;
            Flow f = effects(code[st.i].op,read,write,dest);
            // OR A or AND A only clears carry for an SBC or ADC that then
            // replaces every flag, so the value of A does not matter. A keeps
            // its old value, so it is not written either.
            const string &cur = code[st.i].op, nxt = op(st.i+1);
            if ((cur == "or a" || cur == "and a") &&
                (nxt.rfind("sbc hl,",0) == 0 || nxt.rfind("adc hl,",0) == 0)) {
                read &= ~RA;
                write &= ~RA;
            }
            if (signRead(cur)) read |= RS;
            if (signWrite(cur)) write |= RS;
            if (carryRead(cur)) read |= RY;
            if (carryWrite(cur)) write |= RY;
            // EX DE,HL moves a changed DE into HL and the reverse, so the
            // question becomes whether the other pair is read later.
            if (cur == "ex de,hl") {
                int m = st.mask;
                st.mask = (m & ~(RD|RE|RH|RL)) | (m & RD ? RH : 0) | (m & RE ? RL : 0) |
                          (m & RH ? RD : 0) | (m & RL ? RE : 0);
                read = write = 0;
            }
            if (f == UNKNOWN || (read & st.mask)) return false;
            st.mask &= ~write;
            auto fall = [&](State s) {
                // Only labels may separate an instruction from the next one.
                size_t k = s.i;
                if (k+1 >= code.size()) return false;
                for (size_t l = code[k].line+1; l < code[k+1].line; ++l) {
                    const string &t = src[l];
                    if (!(t.size() == 6 && t.front() == 'L' && t.back() == ':')) return false;
                }
                s.i = k+1;
                work.push_back(move(s));
                return true;
            };
            auto jump = [&](State s) {
                auto t = targets.find(dest);
                if (t == targets.end()) return false;
                s.i = t->second;
                work.push_back(move(s));
                return true;
            };
            switch (f) {
            case NEXT: if (!fall(st)) return false; break;
            case JUMP: if (!jump(st)) return false; break;
            case BRANCH: if (!fall(st) || !jump(st)) return false; break;
            case CALL: case CCALL: {
                if (f == CCALL && !fall(st)) return false;
                State in = st;
                in.rets.push_back(st.i+1);
                if (in.rets.size() > 8 || !jump(in)) return false;
                // The return resumes after the call, which must be adjacent.
                State back = st;
                if (!fall(back)) return false;
                work.pop_back();
                break;
            }
            case RET: case CRET: {
                if (f == CRET && !fall(st)) return false;
                if (st.rets.empty()) return false;
                State back = st;
                back.i = st.rets.back();
                back.rets.pop_back();
                work.push_back(move(back));
                break;
            }
            default: return false;
            }
        }
        return true;
    }

    // A word in an IX/IY frame incremented through HL:
    //   ld l,(ix+n) / ld h,(ix+n+1) / inc hl / ld (ix+n),l / ld (ix+n+1),h
    // When HL and F are dead afterwards, increment the bytes in place:
    //   inc (ix+n) / jr nz,skip / inc (ix+n+1) / 5 x nop / skip:
    // 35 T-states instead of 82 when the low byte does not wrap; the
    // padding runs only on a carry. A decrement uses A (also dead) to see
    // the borrow. A following DEC HL that restores the old pointer, as for
    // p++, keeps the loads and only needs F dead.
    size_t frameWord(size_t i) {
        string s = op(i);
        if (s.size() < 11 || (s.compare(0,7,"ld l,(i") != 0) || s.back() != ')') return 0;
        string base = s.substr(6,2);
        int n;
        try { n = stoi(s.substr(8,s.size()-9)); } catch (...) { return 0; }
        if (n < -128 || n > 126) return 0;
        auto at = [&](int d) { return "("+base+(d < 0 ? "" : "+")+to_string(d)+")"; };
        string lo = at(n), hi = at(n+1);
        string step = op(i+2);
        if ((step != "inc hl" && step != "dec hl") ||
            !match(i,{"ld l,"+lo,"ld h,"+hi,step,"ld "+lo+",l","ld "+hi+",h"}) ||
            !window(i,5,13)) return 0;
        string skip = "FW"+hex4(code[i].pc);
        if (step == "inc hl" && op(i+5) == "dec hl" && window(i,6,14) && deadAt(i+6,RF)) {
            replace(i,6,"frame word post-increment",{"ld l,"+lo,"ld h,"+hi,"inc "+lo,
                "jr nz,"+skip,"inc "+hi,skip+":"});
            return 6;
        }
        if (step == "inc hl" && deadAt(i+5,RH|RL|RF)) {
            replace(i,5,"frame word increment",{"inc "+lo,"jr nz,"+skip,"inc "+hi,
                "nop","nop","nop","nop","nop",skip+":"});
            return 5;
        }
        if (step == "dec hl" && deadAt(i+5,RA|RH|RL|RF)) {
            replace(i,5,"frame word decrement",{"ld a,"+lo,"sub 001h","ld "+lo+",a",
                "jr nc,"+skip,"dec "+hi,skip+":"});
            return 5;
        }
        return 0;
    }

    // Signed displacement of a JR at pc, with length 2, to the label t.
    bool shortReach(int pc, const string &t) const {
        auto it = targets.find(t);
        if (it == targets.end()) return false;
        int d = code[it->second].pc - (pc+2);
        return d >= -128 && d <= 127;
    }

    // A static word incremented through HL, as for i++ at the end of a
    // loop body:  ld hl,(v) / inc hl / ld (v),hl [/ dec hl] [/ jp L]
    // When HL and all flags but carry are dead afterwards, increment in place:
    //   ld hl,v / inc (hl) / jr nz,L / inc hl / inc (hl) / jp|jr L
    // 33 T-states instead of 48-54 when the low byte does not wrap. Without
    // a jump, the DEC HL that restores the old value supplies the byte for
    // the high increment. Without DEC HL, a target that reloads v is left
    // to storedEdge, which skips that reload instead.
    size_t staticWord(size_t i) {
        string s = op(i);
        if (s.size() != 14 || s.compare(0,7,"ld hl,(") != 0 || s.back() != ')') return 0;
        string addr = s.substr(6), value = s.substr(7,6);
        if (!match(i+1,{"inc hl","ld "+addr+",hl"})) return 0;
        size_t k = i+3;
        bool post = op(k) == "dec hl";
        if (post) ++k;
        string j = op(k), dest = j.size() == 8 && j.compare(0,4,"jp L") == 0 ? j.substr(3) : "";
        int pc = code[i].pc;
        if (!dest.empty()) {
            auto t = targets.find(dest);
            if (t == targets.end() || (!post && op(t->second) == s)) return 0;
            int bytes = post ? 11 : 10;
            if (!window(i,k-i+1,bytes) || !shortReach(pc+4,dest) ||
                (!post && !shortReach(pc+8,dest)) || !deadAt(k,RH|RL|RS)) return 0;
            replace(i,k-i+1,"static word increment",{"ld hl,"+value,"inc (hl)",
                "jr nz,"+dest,"inc hl","inc (hl)",(post ? "jp " : "jr ")+dest});
            return k-i+1;
        }
        if (!post || !window(i,4,8) || !deadAt(k,RH|RL|RS)) return 0;
        string skip = "SW"+hex4(pc);
        replace(i,4,"static word increment",{"ld hl,"+value,"inc (hl)","jr nz,"+skip,
            "inc hl","inc (hl)",skip+":"});
        return 4;
    }

    // Instructions on the shortest path from code[from] to code[goal],
    // following both edges of a branch and stepping over calls, or -1.
    int distance(size_t from, size_t goal, int limit = 400) const {
        map<size_t,int> dist{{from,0}};
        deque<size_t> work{from};
        while (!work.empty()) {
            size_t k = work.front();
            work.pop_front();
            int d = dist[k];
            if (k == goal) return d;
            if (d >= limit) continue;
            auto add = [&](size_t n) {
                if (n < code.size() && dist.emplace(n,d+1).second) work.push_back(n);
            };
            const string &s = code[k].op;
            auto sp = s.find(' ');
            string name = s.substr(0,sp), arg = sp == string::npos ? "" : s.substr(sp+1);
            string to = arg.size() >= 5 ? arg.substr(arg.size()-5) : "";
            auto t = to.size() == 5 && to[0] == 'L' ? targets.find(to) : targets.end();
            bool cond = arg.find(',') != string::npos;
            if (name == "jp" || name == "jr" || name == "djnz") {
                if (t == targets.end()) continue;
                add(t->second);
                if (cond || name == "djnz") add(k+1);
            } else if (s == "ret" || s == "reti" || s == "retn" || s == "halt") {
                continue;
            } else add(k+1);
        }
        return -1;
    }

    // jp cc,exit / jp body costs an extra jump on every loop iteration.
    // Both jumps keep their sizes when swapped, so branch to the target
    // that returns here and fall through to the exit.
    bool invertLoop(size_t i) {
        static const map<string,string> inverse = {{"nz","z"},{"z","nz"},{"nc","c"},
            {"c","nc"},{"po","pe"},{"pe","po"},{"p","m"},{"m","p"}};
        string a = op(i), b = op(i+1);
        if (a.size() < 9 || b.size() != 8 || (a[1] != 'p' && a[1] != 'r') ||
            (b.compare(0,4,"jp L") != 0 && b.compare(0,4,"jr L") != 0)) return false;
        auto comma = a.find(',');
        if (a[0] != 'j' || a[2] != ' ' || comma == string::npos) return false;
        string cc = a.substr(3,comma-3), x = a.substr(comma+1), y = b.substr(3);
        auto inv = inverse.find(cc);
        if (inv == inverse.end() || x.size() != 5 || x[0] != 'L' || x == y ||
            !window(i,2,code[i+2].pc-code[i].pc) || edited.count(i) || edited.count(i+1))
            return false;
        auto tx = targets.find(x), ty = targets.find(y);
        if (tx == targets.end() || ty == targets.end()) return false;
        // Require a short loop and an exit that does not come back soon.
        // An IF whose two arms both rejoin the loop is left alone.
        int dy = distance(ty->second,i);
        if (dy < 0 || dy > 64) return false;
        int dx = distance(tx->second,i);
        if (dx >= 0 && dx < 2*dy) return false;
        string first = b.substr(0,2), second = a.substr(0,2);
        int pc = code[i].pc, mid = pc + (first == "jp" ? 3 : 2);
        if (first == "jr" && (inv->second.size() > 2 || inv->second[0] == 'p' ||
            inv->second[0] == 'm' || !shortReach(pc,y))) return false;
        if (second == "jr" && !shortReach(mid,x)) return false;
        replace(i,2,"loop branch inversion",{first+" "+inv->second+","+y,second+" "+x});
        return true;
    }

    // push rr / one instruction that leaves rr and the stack alone / pop rr.
    // Only register and immediate operands, so no memory can alias the
    // stack slot. The two padding NOPs cost 8 T-states instead of 21.
    size_t quietPush(size_t i) {
        string s = op(i);
        if (s != "push hl" && s != "push de" && s != "push bc") return 0;
        string pair = s.substr(5), x = op(i+1);
        int read, write;
        string dest;
        if (op(i+2) != "pop "+pair || x.find('(') != string::npos || x.find("sp") != string::npos ||
            x.rfind("push",0) == 0 || x.rfind("pop",0) == 0 ||
            effects(x,read,write,dest) != NEXT || (write & reg8(pair)) ||
            !window(i,3,code[i+3].pc-code[i].pc)) return 0;
        replace(i,3,"redundant push",{x,"nop","nop"});
        return 3;
    }

    // push hl ... pop de (or push de ... pop hl) copies one pair into the
    // other through the stack. Adjacent, two register loads do it in 8
    // T-states instead of 21. Otherwise EX DE,HL at the push moves the value
    // into the destination early, when the code between leaves that pair and
    // the stack alone, writes no memory (so it cannot change the slot), and
    // the pushed pair is overwritten before it is read again. The pop
    // becomes a NOP: 8 T-states instead of 21.
    size_t exchangePush(size_t i) {
        static const map<string,Lines> adjacent = {
            {"push hl/pop de",{"ld d,h","ld e,l"}},{"push hl/pop bc",{"ld b,h","ld c,l"}},
            {"push de/pop hl",{"ld h,d","ld l,e"}},{"push de/pop bc",{"ld b,d","ld c,e"}},
            {"push bc/pop hl",{"ld h,b","ld l,c"}},{"push bc/pop de",{"ld d,b","ld e,c"}}};
        string s = op(i);
        auto a = adjacent.find(s+"/"+op(i+1));
        if (a != adjacent.end()) {
            if (i+2 >= code.size() || edited.count(i+1) || !window(i,2,2)) return 0;
            replace(i,2,"stack copy",a->second);
            return 2;
        }
        if (s != "push hl" && s != "push de") return 0;
        string from = s.substr(5), to = from == "hl" ? "de" : "hl";
        static const set<string> alu = {"add","adc","sub","sbc","and","or","xor","cp"};
        size_t k = i+1;
        for (;; ++k) {
            if (k >= code.size() || k > i+12) return 0;
            string x = op(k);
            if (x == "pop "+to) break;
            int read, write;
            string dest;
            size_t paren = x.find('('), comma = x.find(','), space = x.find(' ');
            string name = x.substr(0,space);
            // Memory may only be read: a load into a register or an ALU source.
            if (paren != string::npos &&
                !((name == "ld" && comma != string::npos && paren > comma) || alu.count(name)))
                return 0;
            if (x.find("sp") != string::npos || name == "push" || name == "pop" ||
                name == "ex" || name == "exx" || effects(x,read,write,dest) != NEXT ||
                ((read|write) & reg8(to))) return 0;
        }
        for (size_t j = i+1; j <= k; ++j) if (edited.count(j)) return 0;
        if (k == i+1 || k+1 >= code.size() || !window(i,k-i+1,code[k+1].pc-code[i].pc) ||
            !deadAt(i+1,reg8(from))) return 0;
        Lines body = {"ex de,hl"};
        for (size_t j = i+1; j < k; ++j) body.push_back(op(j));
        body.push_back("nop");
        replace(i,k-i+1,"stack exchange",body);
        return k-i+1;
    }

    // A signed comparison helper, called with a constant in DE:
    //   ex de,hl / ld a,h / xor d / jp p,same / ld a,r / or a / ret p / scf / ret
    // returns carry for HL > K (same: ld a,h / cp d ...) or HL < K
    // (same: ld a,d / cp h ...). For K >= 0, HL > K exactly when adding
    // the positive 7FFFh-K overflows; HL < K when adding 8000h-K does not.
    //   ld de,C / or a / adc hl,de / jp pe|po,L
    // A, DE, HL and all flags must be dead after both edges, as the helper
    // also leaves them changed.
    size_t signedConstant(size_t i) {
        string s = op(i), call = op(i+1), j = op(i+2);
        if (s.size() != 12 || s.compare(0,6,"ld de,") != 0 || call.size() != 10 ||
            call.compare(0,6,"call L") != 0 ||
            !(j.rfind("jp c,L",0) == 0 || j.rfind("jp nc,L",0) == 0)) return 0;
        auto h = targets.find(call.substr(5));
        if (h == targets.end()) return 0;
        size_t t = h->second;
        string p = op(t+3);
        if (op(t) != "ex de,hl" || !match(t+1,{"ld a,h","xor d"}) ||
            p.size() != 10 || p.compare(0,6,"jp p,L") != 0) return 0;
        auto same = targets.find(p.substr(5));
        if (same == targets.end()) return 0;
        size_t q = same->second;
        bool greater;
        if (match(q,{"ld a,h","cp d","ret nz","ld a,l","cp e","ret"}) &&
            match(t+4,{"ld a,h","or a","ret p","scf","ret"})) greater = true;
        else if (match(q,{"ld a,d","cp h","ret nz","ld a,e","cp l","ret"}) &&
                 match(t+4,{"ld a,d","or a","ret p","scf","ret"})) greater = false;
        else return 0;
        int k = stoi(s.substr(6,5),nullptr,16);
        if (k > 0x7fff || (!greater && k == 0)) return 0;
        string dest = j.substr(j.size()-5);
        auto d = targets.find(dest);
        int mask = RA|RD|RE|RH|RL|RS|RY;
        if (d == targets.end() || !window(i,3,9) || !deadAt(i+3,mask) || !deadAt(d->second,mask))
            return 0;
        bool carry = j[3] == 'c';
        string cc = (carry == greater) ? "pe" : "po";
        replace(i,3,"signed constant comparison",{"ld de,"+wordVal(greater ? 0x7fff-k : 0x8000-k),
            "or a","adc hl,de","jp "+cc+","+dest});
        return 3;
    }

    // A word incremented through HL in memory, as for i++ on a local:
    //   ld e,(hl) / inc hl / ld d,(hl) / inc de / ld (hl),d / dec hl / ld (hl),e
    // With DE, HL and the flags other than carry dead, increment in place:
    //   inc (hl) / jr nz,skip / inc hl / inc (hl) / 2 x nop / skip:
    // 23 T-states instead of 46 when the low byte does not wrap.
    size_t memoryWord(size_t i) {
        if (!match(i,{"ld e,(hl)","inc hl","ld d,(hl)","inc de","ld (hl),d","dec hl","ld (hl),e"}) ||
            !window(i,7,7) || !deadAt(i+7,RD|RE|RH|RL|RS)) return 0;
        string skip = "MW"+hex4(code[i].pc);
        replace(i,7,"memory word increment",{"inc (hl)","jr nz,"+skip,"inc hl","inc (hl)",
            "nop","nop",skip+":"});
        return 7;
    }

    // ld de,0 / or a / sbc hl,de / jp|jr z|nz,L leaves HL unchanged and only
    // tests it for zero. Test each byte with INC/DEC instead, leaving A,
    // DE and carry alone. Z matches on both edges; the other flags, DE
    // (zero before) and carry (clear before) must be dead after both.
    //   inc h / dec h / jr nz,L|skip / inc l / dec l / jp|jr z|nz,L / skip:
    size_t zeroTest(size_t i) {
        if (op(i) != "ld de,00000h" || (op(i+1) != "or a" && op(i+1) != "and a") ||
            op(i+2) != "sbc hl,de") return 0;
        string j = op(i+3);
        if (!(j.rfind("jp z,L",0) == 0 || j.rfind("jp nz,L",0) == 0 ||
              j.rfind("jr z,L",0) == 0 || j.rfind("jr nz,L",0) == 0)) return 0;
        string dest = j.substr(j.size()-5);
        bool nz = j[3] == 'n';
        int pc = code[i].pc, bytes = j[1] == 'p' ? 9 : 8;
        auto t = targets.find(dest);
        if (t == targets.end() || !window(i,4,bytes) ||
            (nz && !shortReach(pc+2,dest)) || (j[1] == 'r' && !shortReach(pc+6,dest)) ||
            !deadAt(i+4,RD|RE|RS|RY) || !deadAt(t->second,RD|RE|RS|RY)) return 0;
        string skip = "ZT"+hex4(pc);
        Lines body = {"inc h","dec h","jr nz,"+(nz ? dest : skip),"inc l","dec l",j};
        if (!nz) body.push_back(skip+":");
        replace(i,4,"zero test",body);
        return 4;
    }

    // DJNZ leaves flags alone. Recreate the final DEC B (1 -> 0)
    // in the two spare bytes, preserving the incoming carry.
    size_t byteFill(size_t i) {
        string loop = label(code[i].pc);
        if (!match(i,{"ld (hl),c","inc hl","dec b","jp nz,"+loop}) ||
            !window(i,4,6)) return 0;
        replace(i,4,"counted byte fill",{"ld (hl),c","inc hl","djnz "+loop,"inc b","dec b"});
        return 4;
    }

    // Clear [DE,HL) modulo 65536. The original helper returns HL-DE
    // in DE. Check its full body, not just the CALL and the store.
    size_t rangeClear(size_t i) {
        string call = op(i+1);
        if (call.rfind("call L",0)!=0) return 0;
        auto t = targets.find(call.substr(5));
        if (t==targets.end() || !match(t->second,{"ld a,l","sub e","ld e,a",
                "ld a,h","sbc a,d","ld d,a","ret"})) return 0;
        string loop = label(code[i].pc+8);
        if (!match(i,{"push de",call,"pop hl","ld a,d","or e","ret z",
                      "ld (hl),000h","inc hl","dec de","ld a,d","or e",
                      "jp nz,"+loop,"ret"}) || !window(i,13,18,true)) return 0;
        // Enter at DEC E to handle an empty first chunk. Subsequent
        // chunks start with E=0 and run 256 times. OR A restores flags.
        string test = label(code[i].pc+10);
        replace(i,13,"range clear",{"xor a","sbc hl,de","ex de,hl","inc d","inc e",
            "jr "+test,loop+":","ld (hl),a","inc hl",test+":","dec e","jr nz,"+loop,
            "dec d","jr nz,"+loop,"or a","ret"});
        return 13;
    }

    void run() {
        for (size_t i = 0; i < code.size();) {
            auto s = op(i);
            size_t n = 0;
            if (s=="ld (hl),c") n=byteFill(i);
            if (s=="push de") n=rangeClear(i);
            if (n) { i+=n; continue; }
            if (s=="ld a,010h" && op(i+1)=="push af") {
                n=shiftTrials(i);
                if (!n) n=restoringDivide(i);
            }
            if (s.rfind("jp c,L",0)==0 && op(i+1)=="add hl,hl") n = signedTrial(i);
            if (s=="push hl" && op(i+1)=="ld hl,00000h") n=registerQuotient(i);
            if (s=="ld de,00707h") n=doubleCopy(i);
            if (s=="push bc" && op(i+1)=="ld b,h") {
                n=zeroTrial(i);
                if (!n) n=countedProduct(i);
            }
            if (s.rfind("ld hl,0",0)==0 && op(i+1)=="add hl,de") n=testedAddress(i);
            if (s=="ld a,(hl)" && (op(i+1)=="rla" || op(i+1)=="rra")) n=arrayShift(i);
            if (s=="ld bc,00000h") n=memoryTrial(i);
            if (s=="ld c,010h") n=decimalShift(i);
            if (s=="or a" && op(i+1)=="sbc hl,de") n=restoredCarry(i);
            if (s=="ld a,c" && op(i+1)=="ld c,e") n=rotateMultiplier(i);
            if (s=="inc c" && op(i+1)=="push bc") n=decimalTrial(i);
            if (s=="sla c") n=wordRemainder(i);
            if (s=="sla a") n=accumulatorTrial(i);
            if (s=="ex af,af'") n=signedRemainder(i);
            if (s=="push bc" && op(i+1).rfind("ld (0",0)==0) n=overflowProduct(i);
            if (s=="ld b,011h") n=booth(i);
            if (s.rfind("ld (0",0)==0) n=forwardWord(i);
            if (s.rfind("ld l,(i",0)==0) n=frameWord(i);
            if (!n && s.rfind("ld hl,(0",0)==0) n=staticWord(i);
            if (!n && s.rfind("push ",0)==0) n=quietPush(i);
            if (!n && s=="ld de,00000h") n=zeroTest(i);
            if (!n && s.rfind("ld de,0",0)==0) n=signedConstant(i);
            if (!n && s=="ld e,(hl)") n=memoryWord(i);
            if (n) { i+=n; continue; }
            if (s.rfind("ld hl,0",0)==0 && carriedWord(i)) { i+=2; continue; }
            if (s.rfind("ld (0",0)==0 && storedEdge(i)) { i+=2; continue; }
            if (s == "ld a,011h") n = rotateDivide(i);
            if (s == "add hl,hl" && op(i+1)=="ex de,hl") n = carryDivide(i);
            if (n) { i += n; continue; }
            if (s == "ld a,b") n = shiftedMultiply(i);
            if (s == "ld hl,0FFFFh") n = mantissa(i);
            if (s.rfind("call L",0)==0) n = checkedIndex(i);
            if (n) { i += n; continue; }
            if (s == "ld a,c") n = dispatchReturn(i);
            if (n) { i += n; continue; }
            if (s == "ld b,008h") n = byteMantissa(i);
            if (s == "ld b,001h") n = normalizedDivide(i);
            if (s == "ld a,011h") n = negativeDivide(i);
            if (s == "pop hl") n = stackDivide(i);
            if (s == "ld a,010h") {
                n = divide(i);
                if (!n) n = trialDivide(i);
            }
            if (s == "push hl" && op(i+1) == "push bc") n = stackMultiply(i);
            if (s == "ex de,hl") n = inlineDivide(i);
            if (s == "ld a,c") n = pairMultiply(i);
            if (s == "push bc") {
                n = multiply(i);
                if (!n) n = byteMultiply(i);
            }
            if (s == "ld a,c" && walk(i)) n = 9;
            if (s.rfind("call L",0)==0 || s.rfind("ld hl,0",0)==0) n = fetchOperand(i);
            if (!n && s.rfind("ld b,0",0)==0) n = shift(i);
            if (n) { i += n; continue; }
            if (invertLoop(i)) { i += 2; continue; }
            if (skipReload(i) || branch(i)) { ++i; continue; }

            if (s == "push hl" && (op(i+5)=="inc hl" || op(i+5)=="dec hl") &&
                match(i+1,{"ld a,(hl)","inc hl","ld h,(hl)","ld l,a"}) &&
                match(i+6,{"ex de,hl","pop hl","ld (hl),e","inc hl","ld (hl),d"}) &&
                window(i,11,11)) {
                replace(i,11,"word update",{"ld a,(hl)","ld e,a","inc hl","ld d,(hl)",
                    op(i+5)=="inc hl" ? "inc de" : "dec de","dec hl","ld (hl),e",
                    "inc hl","ld (hl),d","nop","nop"});
                i += 11;
                continue;
            }
            if (s == "ld a,h" && op(i+1) == "xor d" && op(i+2).rfind("jp m,L",0)==0 &&
                match(i+3,{"ld a,l","sub e","ld a,h","sbc a,d"})) {
                bool invert = op(i+7) == "ccf";
                size_t k = i+7+invert;
                if (match(k,{"ld a,000h","adc a,000h","ld l,a","ld h,000h","ret"}) &&
                    window(i,12+invert,17+invert)) {
                    // XOR cleared carry. Preserve the Boolean in A and HL,
                    // including the flags produced by the final 8-bit ADC.
                    Lines body = {s,"xor d",op(i+2),"sbc hl,de"};
                    if (invert) body.push_back("ccf");
                    body.insert(body.end(),{"ld hl,00000h","ld a,h","adc a,h","ld l,a",
                                            "ret","nop","nop","nop"});
                    replace(i,12+invert,"word comparison",body);
                    i += 12+invert;
                    continue;
                }
            }
            if (s == "ld a,h" && match(i+1,{"cp d","ret c","ret nz","ld a,l","cp e","ret"})
                && window(i,7,7)) {
                replace(i,7,"redundant return",{"ld a,h","cp d","ret nz","ld a,l","cp e","ret","nop"});
                i += 7;
                continue;
            }
            ++i;
        }
        // Stack copies last: their windows would hide code from the
        // liveness checks of the rules above.
        for (size_t i = 0; i < code.size();) {
            size_t n = edited.count(i) ? 0 : exchangePush(i);
            i += n ? n : 1;
        }
        src.erase(remove(src.begin(),src.end(),""),src.end());
        for (const auto &item : stats) cerr << item.first << ": " << item.second << "\n";
    }
};
