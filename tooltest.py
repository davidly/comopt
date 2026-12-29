#!/usr/bin/env python3
"""Build with original and optimized CP/M toolchains in isolated directories."""
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from optimize import m80_dir
from test import LEVEL, ROOT, COMPILERS, NTVCM, build_comopt, optimize, run

# Commands from each compiler's m.sh, retaining intermediate files.
CHAINS = [
    ('m80', 'M80 L80', ['M80 =@.MAC /X /O /L /Z', 'L80 @,@/N/E'], 'REL PRN COM'),
    ('manx aztec c v106d', 'CC AS LN',
     ['CC -DAZTECCPM -T -F -DCPMTIME @.C', 'AS -L @.ASM', 'LN -T @.O M.LIB C.LIB'],
     'ASM LST O SYM COM'),
    ('manx aztec c v106d', 'CZ AS LN',
     ['CZ -DAZTECCPM -T -F -DCPMTIME @.C', 'AS -Z -L @.ASM', 'LN -T @.O M.LIB C.LIB'],
     'ASM LST O SYM COM'),
    ('BDS C v160', 'CC CC2 CLINK', ['CC.COM @.C -o', 'CLINK.COM @ -sw'], 'CRL SYM COM'),
    ('hisoft hi-tech c v3.09', 'C309 CPP P1 CGEN OPTIM ZAS LINQ',
     ['C309.COM @.C -O -LF -DHISOFTC'], 'COM'),
]


def build(work, name, commands, extensions, suffix):
    src = work/(name+suffix)
    if not src.exists():
        shutil.copyfile(work/src.name.lower(), src)
    outputs = [work/(name+'.'+ext) for ext in extensions.split()]
    for path in outputs:
        path.unlink(missing_ok=True)
    cycles, messages = [], []
    for command in commands:
        log = subprocess.run([NTVCM, '-c', '-p', *command.replace('@', name).split()],
                             cwd=work, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, timeout=60, check=True).stdout
        console, _, stats = log.partition(b'\nelapsed milliseconds:')
        messages.append(console)
        cycles.append(int(re.search(rb'Z80\s+cycles: +([0-9,]+)', stats)[1].replace(b',', b'')))
    for path in outputs:
        if not path.is_file() or not path.stat().st_size:
            raise RuntimeError((work, path, messages))
    return cycles, messages, {p.name: p.read_bytes() for p in outputs}


def check(folder, tools, commands, extensions):
    print(folder, tools, flush=True)
    with TemporaryDirectory() as temp:
        base, fast = Path(temp)/'base', Path(temp)/'fast'
        assembler = folder == 'm80'
        names = 'SIEVE E TTT MMI MM TM'.split()
        if assembler:
            names = 'SIEVE E TTT MMI ZEXSUP ZEXUSUP BDOS CLOSEF HELLO INITF OPENF PUTC PUTS SYMBOLS WRITEF'.split()
        suffix = '.MAC' if assembler else '.C'
        for work in base, fast:
            shutil.copytree(m80_dir() if assembler else COMPILERS/folder, work)
        for tool in tools.split():
            out = Path(temp)/tool
            binary = fast/(tool+'.COM')
            optimize(LEVEL, binary, out)
            if assembler:
                # Both toolchains must rebuild each original COM from the
                # same generated listing, even when optimizing the tools.
                names.append(tool+'SRC')
                for work in base, fast:
                    shutil.copyfile(out/'BASE.MAC', work/(tool+'SRC.MAC'))
            shutil.copyfile(out/'FAST.COM', binary)
        totals = [[0]*len(commands) for _ in range(2)]
        for name in names:
            if folder.startswith('BDS') and name == 'MM':
                continue
            a, msg, files = build(base, name, commands, extensions, suffix)
            b, other, new = build(fast, name, commands, extensions, suffix)
            if assembler and name in ('M80SRC', 'L80SRC'):
                if files[name+'.COM'] != (base/(name[:3]+'.COM')).read_bytes():
                    raise RuntimeError('Self-build differs: '+name)
            if msg != other:
                raise RuntimeError((name, msg, other))
            for filename in files:
                if files[filename] != new[filename]:
                    raise RuntimeError('Output differs: '+filename)
            for total, sample in zip(totals, (a, b)):
                for i, count in enumerate(sample):
                    total[i] += count
            print(f'  {name:6} identical  {1-sum(b)/sum(a):8.3%} saved', flush=True)
        if assembler and any(b >= a for a, b in zip(*totals)):
            raise RuntimeError('Expected cycle savings for both M80 and L80')
        for cmd, x, y in zip(commands+['Total'], totals[0]+[sum(totals[0])],
                             totals[1]+[sum(totals[1])]):
            print(f'  {cmd.split()[0]:10} {x:14,} -> {y:14,} cycles  {1-y/x:8.3%} saved')


if __name__ == '__main__':
    build_comopt()
    for chain in CHAINS:
        check(*chain)
