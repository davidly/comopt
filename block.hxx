// Local data flow on annotated, original instructions only. A label, unknown
// operation, previous rewrite or control transfer ends the block. Every
// register is live at the exit. F is one unit, so partial updates read it.
struct BlockPass {
    enum { A=1, B=2, C=4, D=8, E=16, H=32, L=64, F=128,
           BC=B|C, DE=D|E, HL=H|L, ALL=255 };
    struct Op {
        string text;
        int read=0, write=0, bytes=1, cycles=4;
        int value=-1;  // known register result, excluding flags
        bool redundant=false, fixed=false;
    };
    vector<Op> block;
    map<int,int> known;
    int changes=0;
    static int reg(const string &s) {
        static const map<string,int> names = {{"a",A},{"b",B},{"c",C},{"d",D},
            {"e",E},{"h",H},{"l",L},{"bc",BC},{"de",DE},{"hl",HL}};
        auto it = names.find(s);
        return it==names.end() ? 0 : it->second;
    }
    static bool pair(int r) { return r==BC || r==DE || r==HL; }
    // In each register pair the lower mask bit denotes the high byte.
    int get(int r) const {
        if (pair(r)) {
            int hi=get(r & -r), lo=get(r & (r-1));
            return hi<0 || lo<0 ? -1 : hi*256+lo;
        }
        auto it=known.find(r);
        return it==known.end() ? -1 : it->second;
    }
    void put(int r,int v) {
        if (pair(r)) {
            known[r & -r]=v<0 ? -1 : v>>8;
            known[r & (r-1)]=v<0 ? -1 : v&255;
        } else known[r]=v;
    }
    static bool immediate(const string &s) {
        return (s.size()==4 || s.size()==6) && s.front()=='0' && s.back()=='h';
    }

    bool add(const string &s) {
        Op x{s};
        if (s.rfind("ld ",0)==0) {
            auto comma=s.find(',');
            if (comma==string::npos) return false;
            string dst=s.substr(3,comma-3), src=s.substr(comma+1);
            int r=reg(dst), t=reg(src);
            if (r && (t || immediate(src))) {
                x.write=r;
                x.read=t;
                x.value=t ? get(t) : stoi(src,nullptr,16);
                if (!t) {
                    x.bytes=pair(r) ? 3 : 2;
                    x.cycles=pair(r) ? 10 : 7;
                }
                x.redundant=x.value>=0 && get(r)==x.value;
                put(r,x.value);
            } else {
                // Keep memory accesses at their original PCs. Track only
                // register effects, never assume a memory value is stable.
                string mem=r ? src : dst;
                if ((!r && !t) || mem.size()<4 || mem.front()!='(' || mem.back()!=')')
                    return false;
                string addr=mem.substr(1,mem.size()-2);
                if (!pair(reg(addr)) && !immediate(addr) &&
                    addr.rfind("ix",0)!=0 && addr.rfind("iy",0)!=0) return false;
                x.fixed=true;
                x.read=t | reg(addr);
                x.write=r;
                if (r) put(r,-1);
            }
        } else if (s.rfind("push ",0)==0 || s.rfind("pop ",0)==0) {
            bool push=s[1]=='u';
            string name=s.substr(push ? 5 : 4);
            int mask=name=="af" ? A|F : reg(name);
            if (!mask) return false;
            x.fixed=true;
            if (push) x.read=mask;
            else {
                x.write=mask;
                put(mask & ~F,-1);
            }
        } else if (s=="ex de,hl") {
            x.read=x.write=DE|HL;
            int d=get(D), e=get(E);
            put(D,get(H)); put(E,get(L)); put(H,d); put(L,e);
        } else if (s.rfind("inc ",0)==0 || s.rfind("dec ",0)==0) {
            int r=reg(s.substr(4));
            if (!r) return false;
            x.read=x.write=r | (pair(r) ? 0 : F);
            if (pair(r)) x.cycles=6;
            if (get(r)>=0) x.value=(get(r)+(s[0]=='i'?1:-1)) & (pair(r)?65535:255);
            put(r,x.value);
        } else if (s.rfind("add hl,",0)==0) {
            int r=reg(s.substr(7));
            if (!pair(r) && s!="add hl,sp") return false;
            x.read=HL|r|F;
            x.write=HL|F;
            x.cycles=11;
            if (get(HL)>=0 && get(r)>=0) x.value=(get(HL)+get(r))&65535;
            put(HL,x.value);
        } else if (s=="xor a" || s=="sub a") {
            x.write=A|F;
            x.value=0;
            put(A,0);
        } else {
            auto pos=s.find(' ');
            if (pos==string::npos) return false;
            string op=s.substr(0,pos), arg=s.substr(pos+1);
            if (op=="add" && arg.rfind("a,",0)==0) arg.erase(0,2);
            else if (op!="and" && op!="or" && op!="xor" && op!="sub" && op!="cp")
                return false;
            int r=reg(arg);
            if (!r && !immediate(arg)) return false;
            x.read=A|r;
            x.write=F;
            if (!r) { x.bytes=2; x.cycles=7; }
            if (op!="cp" && !(arg=="a" && (op=="or" || op=="and"))) {
                x.write|=A;
                int a=get(A), b=r ? get(r) : stoi(arg,nullptr,16);
                if (a>=0 && b>=0) {
                    if (op=="and") x.value=a&b;
                    if (op=="or") x.value=a|b;
                    if (op=="xor") x.value=a^b;
                    if (op=="sub") x.value=(a-b)&255;
                    if (op=="add") x.value=(a+b)&255;
                }
                put(A,x.value);
            }
        }
        block.push_back(x);
        return true;
    }

    void flush(Lines &src,size_t end,bool terminal) {
        // Work backwards. Replacing a computed constant with a literal can
        // make its inputs dead. Commit only if the space and timing work.
        int live=ALL;
        auto ops=block;
        for (size_t i=ops.size(); i-- > 0;) {
            Op &x=ops[i];
            int r=x.write & ~F;
            if (!x.fixed && (x.redundant || !(live & x.write))) {
                x.text.clear();
                x.bytes=x.cycles=0;
                continue;
            }
            if (x.value>=0 && r && x.read && !(live & x.write & F) &&
                (pair(r) || (x.write & F))) {
                string dest=pair(r) ? (r==HL ? "hl" : r==DE ? "de" : "bc") : (r==A ? "a" : x.text.substr(4));
                x={"ld "+dest+","+(pair(r)?wordVal(x.value):byteVal(x.value)),
                   0,r,pair(r)?3:2,pair(r)?10:7};
            }
            live=(live & ~x.write) | x.read;
        }
        size_t start=end-block.size();
        // A folded instruction can make definitions before a memory
        // access dead. Apply all dependent edits together or none.
        map<size_t,string> edits;
        int savings=0;
        for (size_t first=0; first<ops.size();) {
            if (ops[first].fixed) { ++first; continue; }
            size_t last=first;
            int spare=0, gain=0;
            bool changed=false;
            Lines body;
            while (last<ops.size() && !ops[last].fixed) {
                changed |= block[last].text!=ops[last].text;
                spare+=block[last].bytes-ops[last].bytes;
                gain+=block[last].cycles-ops[last].cycles;
                if (!ops[last].text.empty()) body.push_back("\t"+ops[last].text);
                ++last;
            }
            bool tail=terminal && last==ops.size();
            if (spare<0) { savings=0; break; }
            if (changed) {
                savings+=gain-(tail ? 0 : 4*spare);
                if (tail) body.push_back(src[end].substr(0,src[end].find("\t;")));
                body.insert(body.end(),spare,"\tnop");
                string text="; block "+src[start+first].substr(src[start+first].find(';')+1);
                for (const auto &line:body) text+="\r\n"+line;
                edits[start+first]=text;
                for (size_t j=start+first+1;j<start+last+tail;++j) edits[j]="";
            }
            first=last;
        }
        if (savings>0) {
            for (auto &edit:edits) src[edit.first]=move(edit.second);
            ++changes;
        }
        block.clear();
        known.clear();
    }

    void run(Lines &src) {
        bool runtime=false;
        for (size_t i=0;i<src.size();++i) {
            const string &line=src[i];
            if (line.rfind("; Turbo Pascal ",0)==0)
                runtime=line.find(" application")==string::npos;
            auto pos=line.find("\t;");
            string s;
            if (!runtime && !line.empty() && line.front()=='\t' &&
                pos!=string::npos && pos+6==line.size()) s=line.substr(1,pos-1);
            if (!s.empty() && add(s)) continue;
            if (!block.empty()) flush(src,i,s=="ret" || s.rfind("jp L",0)==0);
        }
        src.erase(remove(src.begin(),src.end(),""),src.end());
        if (changes) cerr << "data flow: " << changes << "\n";
    }
};
