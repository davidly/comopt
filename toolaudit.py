#!/usr/bin/env python3
"""Differential test of CP/M tools used by cpm_compilers/perfrun.py (Linux)."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, csv, hashlib, json, os, re, shutil, subprocess, sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent/'cpm_compilers'
sys.path.insert(0, str(REPO))
import perfrun as perf


def instrument(work,z80=False):
    # -p adds timing to stdout, which some compilers redirect into assembly.
    # Put measurements in a separate file and record chained COM reads too.
    src = ROOT.parent/'ntvcm'
    text = re.sub(r'[ \t]+\n','\n',(src/'ntvcm.cxx').read_text())
    def insert(marker, extra):
        nonlocal text
        if text.count(marker) != 1:
            raise RuntimeError('ntvcm source changed: '+marker)
        text = text.replace(marker, extra+marker)
    insert('FILE * OpenRWorR( const char * filename )', r'''
static void audit_event(const char *kind, const char *name, unsigned long long cycles=0) {
    const char *path = getenv("COMOPT_TRACE");
    if (!path) return;
    FILE *f = fopen(path, "a");
    if (!f) abort();
    fprintf(f,"%s\t%s\t%llu\n",kind,name,cycles);
    fclose(f);
}
''')
    insert('    return fp;\n} //OpenRWorR', '''
    if (fp && strlen(filename)>=4 && !strcasecmp(filename+strlen(filename)-4,".com"))
        audit_event("read",filename);
''')
    insert('        bool ok = load_file( acCOM, file_size, memory + 0x100 );',
           '        audit_event("start",acCOM);\n')
    insert('        g_consoleConfig.RestoreConsole( clearDisplayOnExit );\n\n        CloseFindFirst();',
           '        audit_event(reg.fZ80Mode ? "z80" : "8080",acCOM,total_cycles);\n')
    if z80:                       # ignore -8, since -O3 output needs a Z80
        if text.count('reg.fZ80Mode = false;') != 1:
            raise RuntimeError('ntvcm source changed: -8')
        text = text.replace('reg.fZ80Mode = false;','{}')
    source = work/'audit.cxx'
    source.write_text(text)
    subprocess.run(['g++','-Ofast','-DNDEBUG','-I',src,source,src/'x80.cxx','-o',work/'ntvcm'],check=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def key(row):
    return '%03d' % row.index


def benchfile(d, name):
    return {p.name:digest(p) for p in d.iterdir() if p.is_file() and p.stem.upper()==name.upper()}


class Runner(perf.Runner):
    def __init__(self, work, stage, tools=None):
        self.path = work/stage
        self.tools = tools
        self.first = True
        super().__init__(SimpleNamespace(timeout=75,comopt=False),str(REPO),
                         str(self.path),str(work/'ntvcm'))

    def run_bench(self,row,b,d,log,result):
        d = Path(d)
        save = self.path/'results'/key(row)
        save.mkdir(exist_ok=True)
        if self.first:
            self.first = False
            if self.tools:
                for name,binary in self.tools.items():
                    shutil.copyfile(binary,d/name)
        trace = save/(b+'.trace')
        trace.write_text('')
        self.env['COMOPT_TRACE'] = str(trace)
        before = benchfile(d,b)
        value,output = super().run_bench(row,b,str(d),log,result)
        files = {}
        for name,h in benchfile(d,b).items():
            if before.get(name)!=h or name.upper()==b.upper()+'.COM':
                files[name]=h
                shutil.copyfile(d/name,save/name)
        (save/(b+'.json')).write_text(json.dumps(dict(value=value,files=files)))
        (save/(b+'.stdout')).write_bytes(output)
        return value,output


def run_rows(work,stage,rows,jobs,tools=None):
    (work/stage/'results').mkdir(parents=True,exist_ok=True)
    def run(row):
        runner=Runner(work,stage,tools.get(row.index) if tools else None)
        res=runner.run_entry(row)
        bad=[b for b in row.benches if res[b] in ('FAIL','SKIP')]
        if bad: print(stage,key(row),row.name,bad,flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(run,sorted(rows,key=lambda r:r.build!='systemz')))

def events(work,stage,row,b):
    path=work/stage/'results'/key(row)/(b+'.trace')
    if not path.exists(): return
    for line in path.read_text().splitlines():
        action,name,cycles=line.split('\t')
        if name.upper()!=b.upper()+'.COM':
            yield action,name,int(cycles)


def inventory(work,rows):
    result={}
    for row in rows:
        tools={}
        for b in row.benches:
            for action,name,_ in events(work,'base',row,b):
                if action not in ('start','read'): continue
                path=REPO/row.folder/name
                if not path.is_file():
                    raise FileNotFoundError(path)
                tools[name]=path
        result[row.index]=tools
    return result


def optimize(work,entries,jobs,level='-O2'):
    images={digest(path):path for tools in entries.values() for path in tools.values()}
    print(len(images),'distinct binaries,',sum(map(len,entries.values())),'tool entries',flush=True)
    (work/'opt').mkdir(exist_ok=True)
    def one(item):
        sha,path=item
        dest=work/'opt'/sha
        if (dest/'run.log').exists(): return
        p=subprocess.run([sys.executable,ROOT/'optimize.py',level,path,dest],capture_output=True,timeout=120)
        (dest/'run.log').write_bytes(p.stdout+p.stderr)
        if p.returncode:
            print('reject',path.parent.name,path.name,(p.stdout+p.stderr)[-110:],flush=True)
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(one,images.items()))


def replacements(work,entries):
    fast={}
    for i,tools in entries.items():
        fast[i]={}
        for name,path in tools.items():
            sha=digest(path)
            opt=work/'opt'/sha/'FAST.COM'
            if opt.is_file() and digest(opt)!=sha:
                fast[i][name]=opt
    return fast


def normalized(p):
    out=p.read_bytes().split(b'\nelapsed milliseconds:')[0]
    return re.sub(rb'(elapsed time: |runtime in ms: +)[0-9:.]+(?=\r?\n)',rb'\1',out)


def copied_from(work,paths,name,tools):
    """Identify copied runtime edits, still flag the output for review."""
    if not name.upper().endswith('.COM') or not all((p/name).is_file() for p in paths):
        return ''
    a,b=[(p/name).read_bytes() for p in paths]
    if len(a)!=len(b): return ''
    edits=[i for i in range(len(a)) if a[i]!=b[i]]
    if not edits: return ''
    for n,p in tools.items():
        fast=work/'opt'/digest(p)/'FAST.COM'
        if not fast.is_file(): continue
        src,dst=p.read_bytes(),fast.read_bytes()
        if all(i<min(len(src),len(dst)) and (a[i],b[i])==(src[i],dst[i]) for i in edits):
            return n+' ('+str(len(edits))+' bytes)'
        # A compiler may embed the runtime at a different file offset.
        # Require matching original and optimized spans with context on
        # both sides, including every intervening unchanged byte.
        lo,hi=edits[0]-4,edits[-1]+5
        if lo<0 or hi>len(a) or hi-lo<24: continue
        pos=src.find(a[lo:hi])
        while pos>=0:
            if dst[pos:pos+hi-lo]==b[lo:hi]:
                return f'{n} ({len(edits)} bytes, matching span at {pos:#x}, output {lo:#x})'
            pos=src.find(a[lo:hi],pos+1)
    return ''


def report(work,rows,entries,dest):
    dest.mkdir(parents=True,exist_ok=True)
    cases,tools=[],[]
    for r in rows:
        counts={n:[0,0,0,0,0] for n in entries[r.index]}
        issues=set()
        for b in r.benches:
            paths=[work/stage/'results'/key(r) for stage in ('base','fast')]
            x,y=[json.loads((d/(b+'.json')).read_text()) for d in paths]
            diff=sorted(n for n in x['files'].keys()|y['files'].keys()
                        if x['files'].get(n)!=y['files'].get(n))
            errors=[]
            if any(z['value'] in ('FAIL','SKIP') for z in (x,y)):
                errors.append('failed')
            if normalized(paths[0]/(b+'.stdout'))!=normalized(paths[1]/(b+'.stdout')):
                errors.append('stdout')
            copied=copied_from(work,paths,diff[0],entries[r.index]) if len(diff)==1 else ''
            if diff: errors.append('runtime' if copied else 'files')
            traces=[list(events(work,s,r,b)) for s in ('base','fast')]
            if [(a,n) for a,n,c in traces[0]]!=[(a,n) for a,n,c in traces[1]]:
                errors.append('trace')
            cycles=[]
            for k,t in enumerate(traces):
                cycles.append(sum(c for _,_,c in t))
                for action,n,c in t:
                    if n not in counts: continue
                    v=counts[n]
                    if action in ('z80','8080'):
                        v[3+k]+=c
                        if k==0: v[0]+=1
                    elif k==0:
                        if action=='read': v[1]+=1
                        if action=='start': v[2]+=1
            issues.update(errors)
            cases.append([r.index,r.name,b,' '.join(errors) or 'ok',' '.join(diff),copied,*cycles])
        for n,p in entries[r.index].items():
            sha=digest(p)
            target=work/'opt'/sha/'FAST.COM'
            state=('rejected' if not target.exists() else
                   'identical' if digest(target)==sha else 'changed')
            completed,reads,starts,old,new=counts[n]
            tools.append([r.index,r.name,str(p.relative_to(REPO)),sha,state,
                          ' '.join(sorted(issues)) or 'ok',completed,reads,starts-completed,
                          old,new,round(100*(old-new)/old,5) if old else ''])
    for name,header,data in [
        ('cases','row compiler benchmark status different_files matching_tool base_cycles fast_cycles',cases),
        ('tools','row compiler path sha256 optimization row_status completed reads unfinished base_cycles fast_cycles saved_pct',tools)]:
        with (dest/(name+'.csv')).open('w',newline='') as f:
            writer=csv.writer(f)
            writer.writerow(header.split())
            writer.writerows(data)
    bad=[c for c in cases if c[3]!='ok']
    print(len(cases),'cases,',len(bad),'requiring review:',sorted({c[0] for c in bad}))
    return any(c[3]!='runtime' for c in bad)


def main():
    import tempfile
    if os.name=='nt':
        sys.exit('toolaudit.py builds an instrumented ntvcm with g++: run it on Linux or WSL')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=6)
    parser.add_argument('-O3',dest='level',action='store_const',const='-O3',default='-O2')
    parser.add_argument('--out',type=Path,default=ROOT/'out'/'tool-audit')
    parser.add_argument('--keep',action='store_true',help='Keep temporary logs and binaries')
    args=parser.parse_args()
    work=Path(tempfile.mkdtemp(prefix='comopt-audit-'))
    try:
        subprocess.run([ROOT/'m.sh'],check=True)
        instrument(work,args.level=='-O3')
        rows=perf.parse_table()
        run_rows(work,'base',rows,args.j)
        entries=inventory(work,rows)
        optimize(work,entries,args.j,args.level)
        run_rows(work,'fast',rows,args.j,replacements(work,entries))
        return report(work,rows,entries,args.out)
    finally:
        if args.keep: print('Kept',work)
        else: shutil.rmtree(work)


if __name__=='__main__':
    sys.exit(main())
