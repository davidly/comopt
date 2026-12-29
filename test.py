#!/usr/bin/env python3
"""Build local Turbo Pascal examples, round-trip, and compare emulated results."""
from contextlib import contextmanager
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from optimize import COMOPT, COMPILERS, IS_WINDOWS, ROOT, find_ntvcm

NTVCM = find_ntvcm()
# The compilers' own m.sh and m.bat scripts expect ntvcm on the PATH.
if os.path.dirname(NTVCM):
    os.environ['PATH'] = os.path.dirname(NTVCM) + os.pathsep + os.environ.get('PATH', '')


def run(*args):
    args = [str(a) for a in args]
    p = subprocess.run(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=60)
    if p.returncode:
        raise RuntimeError(f'{args}: {p.stdout.decode(errors="replace")}')
    return p.stdout


# The program suites also accept -O3 as their only argument.
LEVEL = '-O3' if '-O3' in sys.argv[1:] else '-O2'


def optimize(*args):
    """Run optimize.py, the script behind optimize.sh and optimize.bat."""
    return run(sys.executable, ROOT/'optimize.py', *args)


def build_comopt():
    if IS_WINDOWS:
        run('cmd', '/c', ROOT/'m.bat')
    else:
        run(ROOT/'m.sh')


def build_script(name):
    """Run a compiler folder's own build script on one program."""
    # .\ also works when NoDefaultCurrentDirectoryInExePath is set.
    return run('cmd', '/c', r'.\m.bat', name) if IS_WINDOWS else run('bash', 'm.sh', name)


@contextmanager
def leaving_scratch():
    """Return to ROOT before a scratch directory is removed. Windows can't
    remove the current directory."""
    try:
        yield
    finally:
        os.chdir(ROOT)


def execute(path, name, *options, args=()):
    # The Windows build of ntvcm ends lines with CR LF.
    output = run(NTVCM, '-c', '-p', *options, path, *args).replace(b'\r\n', b'\n')
    result, sep, stats = output.partition(b'\nelapsed milliseconds:')
    if not sep:
        raise RuntimeError(output)
    if name == 'TTT':
        result = re.sub(rb'elapsed time: [0-9:.]+\r?\n', b'', result)
        result = re.sub(rb'runtime in ms: +[0-9]+\r?\n', b'', result)
    cycles = re.search(rb'Z80\s+cycles:\s*([0-9,]+)', stats)
    return result, int(cycles[1].replace(b',', b''))


def compile_pascal(name):
    # TurboCL expects CRLF. The samples in the repository mix LF and CRLF.
    src = Path(name + '.PAS')
    src.write_bytes(src.read_bytes().replace(b'\r\n', b'\n').replace(b'\n', b'\r\n'))
    log = run(NTVCM, '-c', 'TURBOCL.COM', src)
    binary = Path(name + '.COM')
    if not binary.exists():
        raise RuntimeError(log)
    return binary


def check(name, version):
    binary = compile_pascal(name)
    optimize(binary, name)
    original = binary.read_bytes()
    out = Path(name)
    assert (out/'BASE.COM').read_bytes() == original
    optimized = (out/'FAST.COM').read_bytes()
    assert len(optimized) == len(original)
    entry = int.from_bytes(original[1:3], 'little') - 0x100
    assert optimized[:entry] == original[:entry]
    listing = (out/'BASE.MAC').read_text()
    assert f'Turbo Pascal {version} application' in listing
    if name == 'SIEVE':
        assert 'db 011h,063h,06Fh,075h,06Eh,074h' in listing
    before, c1 = execute(binary, name)
    after, c2 = execute(out/'FAST.COM', name)
    if name == 'ARITH':
        assert before.count(b'\n') == 400, before[:100]
    assert before and before == after, (name, before, after)
    assert c2 < c1, (name, c1, c2)
    fast = Path(name+'2')
    optimize('-O2', binary, fast)
    new = (fast/'FAST.COM').read_bytes()
    result, c3 = execute(fast/'FAST.COM', name)
    assert before == result, (name, before[:100], result[:100])
    if name == 'BOUND':
        listing = (fast/'FAST.MAC').read_text()
        assert listing.count('increment and compare') == 2
        assert 'indexed zero test' in listing and 'constant word comparison' in listing
    if name == 'RELOPS':
        listing = (fast/'FAST.MAC').read_text()
        for rel in ['lt', 'le', 'gt', 'ge', 'eq', 'ne']:
            assert f' constant {rel} branch' in listing, rel
            assert re.search(rf'; [0-9A-F]{{4}} {rel} branch', listing), rel
    if name == 'LOOPS':
        listing = (fast/'FAST.MAC').read_text()
        assert listing.count('loop head') == 2 and listing.count('\nW') == 3, listing.count('\nW')
    if name == 'CASES':
        assert (fast/'FAST.MAC').read_text().count('case table') == 4
    if name == 'MULK':
        listing = (fast/'FAST.MAC').read_text()
        assert listing.count('multiply by') >= 20 and 'constant multiplier' in listing
    if name == 'TTT':
        assert b'6493' in result and c3 < 0.8*c1
        assert execute(binary, name, args=('3',))[0] == execute(fast/'FAST.COM', name, args=('3',))[0]
    assert c3 <= c2, (name, c2, c3)
    assert new[:3] == original[:3]
    if len(new) > len(original):
        offset = entry + (13 if version == 3 else 16)
        assert int.from_bytes(new[offset:offset+2], 'little') == len(new)+256
    print(f'TP{version} {name:6} {c1:12,} -> {c2:12,} -> {c3:12,} cycles  '
          f'{1-c3/c1:7.3%} saved  +{len(new)-len(original)} bytes')


def reject_unsafe_inputs():
    def rejected(args, message):
        p = subprocess.run([COMOPT, *args], capture_output=True)
        assert p.returncode != 0 and message in p.stderr, (args, p.stderr)

    rejected(['-O2', 'COPY.COM', 'NO.MAC'], b'fresh comopt listing')
    image = bytearray(Path('E.COM').read_bytes())
    entry = int.from_bytes(image[1:3], 'little') - 256
    # The TP3 startup has LD HL,heap followed by LD DE,stack.
    image[entry+16:entry+18] = (len(image)+256+1024).to_bytes(2, 'little')
    Path('TIGHT.COM').write_bytes(image)
    run(COMOPT, 'TIGHT.COM', 'TIGHT.MAC')
    rejected(['-O2', 'TIGHT.MAC', 'NO.MAC'], b'insufficient space')
    image[entry+13:entry+15] = b'\0\0'
    Path('BAD.COM').write_bytes(image)
    rejected(['BAD.COM', 'NO.MAC'], b'code limit')


def fixture(name, image, expected, *args):
    binary = Path(name + '.COM')
    binary.write_bytes(bytes.fromhex(image))
    optimize(*args, binary, name)
    assert (Path(name)/'FAST.COM').read_bytes() == bytes.fromhex(expected), name


def check_profile():
    """-O3 -g lays out branches by their measured counts."""
    # A loop that takes its middle branch once or on every pass but one.
    image = bytes.fromhex('0600 210030 7e feXX da0f01 23 c31001 2b 34 05 c20201 7a b7 c9'.replace('XX', '05'))
    Path('PROF.COM').write_bytes(image)
    run(COMOPT, 'PROF.COM', 'PROF.MAC')
    # Addresses of the instructions, from the listing's comments.
    code = re.findall(r'^\t([^\t;]+)\t;([0-9A-F]{4})\r?$', Path('PROF.MAC').read_text(), re.M)
    results = []
    for taken in (1, 255):
        rows = ['pc,count,runs,taken,asm']
        for text, pc in code:
            text = text.replace(',', ', ')
            jump = taken if text.startswith('jp c') else 255 if text.startswith('jp nz') else 0
            rows.append(f'{int(pc, 16)},4000,256,{jump},{text}')
        Path('PROF.CSV').write_text('\n'.join(rows)+'\n')
        run(COMOPT, '-O3', '-g:PROF.CSV', 'PROF.MAC', 'OUT.MAC')
        out = Path('OUT.MAC').read_text()
        assert ';ran 256 took' in out, out
        results.append(re.sub(r'\t;.*', '', out))
    assert results[0] != results[1]
    for text, message in [('pc,count,asm\n256,4,nop\n', b'no run counts'),
                          ('pc,count,runs,taken,asm\n256,4,1,2,nop\n', b'bad profile line'),
                          ('pc,count,runs,taken,asm\n', b'profile is empty')]:
        Path('PROF.CSV').write_text(text)
        p = subprocess.run([COMOPT, '-O3', '-g:PROF.CSV', 'PROF.MAC', 'OUT.MAC'], capture_output=True)
        assert p.returncode and message in p.stderr, p.stderr


def main():
    build_comopt()
    with TemporaryDirectory() as d, leaving_scratch():
        os.chdir(d)
        # A saved startup address is code only when the stack setup
        # restores the matching slot. DEC B must still set flags on exit.
        stub = '220020 2a0600 2b f9 2b 2b 220220 2a0020 e5 c9'
        header = '210601 c30d01'
        fill = '71 23 05 c20601 c9'
        fixture('STUB', f'{header} {fill} {stub}',
                f'{header} 71 23 10fc 04 05 c9 {stub}', '-O2')
        wrong = f'{header} {fill} ' + stub.replace('2a0020', '2a0420')
        fixture('SLOT', wrong, wrong, '-O2')
        entered = 'ca0501 71 23 05 c20301 c9'
        fixture('FILLIN', entered, entered, '-O2')
        # The range helper must compute exactly HL-DE, including borrow.
        helper = '7d 93 5f 7c 9a 57 c9'
        clear = 'd5 cd1201 e1 7a b3 c8 3600 23 1b 7a b3 c20801 c9'
        fixture('CLEAR', clear+helper,
                'af ed52 eb 14 1c 1802 77 23 1d 20fb 15 20f8 b7 c9 '+helper, '-O2')
        wrong = clear + helper.replace('9a', '92')
        fixture('BADSUB', wrong, wrong, '-O2')
        # Reduced examples from the compiler audit. The original dead
        # register writes are actually inline operands or patch locations.
        for name, image in [
            ('token', '01ffff 03 cd0a01 28 18f9 e15e23e5cd0500c9'),
            ('janus', 'cd0901 040003 32bb01 e34e2346235e23e3c9'),
            ('draco', '2a0600 f9 210000 2323 220500 cd0000 c9'),
            ('vector', '220701 ca0601 c30901 3e11 c9'),
            ('rstarg', 'ff 1b 110400 c9'),
        ]:
            fixture(name, image, image, '-O2')
        # A frame word incremented through HL. The tail overwrites HL, then
        # A, then F, so all three are dead after the update. A RET straight
        # after it returns flags to an unknown caller and blocks the rule.
        load, store = 'dd6efb dd66fc', 'dd75fb dd74fc'
        tail = '210000 7e b7 c9'
        for name, image, expected in [
            ('frminc', f'{load} 23 {store} {tail}',
             f'dd34fb 2008 dd34fc 0000000000 {tail}'),
            ('frmpost', f'{load} 23 {store} 2b 77 {tail}',
             f'{load} dd34fb 2003 dd34fc 77 {tail}'),
            ('frmdec', f'{load} 2b {store} {tail}',
             f'dd7efb d601 dd77fb 3003 dd35fc {tail}'),
            ('frmlive', f'{load} 23 {store} c9', f'{load} 23 {store} c9'),
            # A static word incremented through HL, with the word after the
            # code. The tail overwrites HL, A and F as above.
            ('statjp', f'2a1101 23 221101 2b c30b01 {tail} 0000',
             f'211101 34 2005 23 34 c30b01 {tail} 0000'),
            ('statjr', f'2a1001 23 221001 c30a01 {tail} 0000',
             f'211001 34 2004 23 34 1800 {tail} 0000'),
            ('statpost', f'2a0e01 23 220e01 2b {tail} 0000',
             f'210e01 34 2002 23 34 {tail} 0000'),
            ('statlive', '2a0901 23 220901 2b c9 0000', '2a0901 23 220901 2b c9 0000'),
            # jp z,exit / jp body becomes jp nz,body / jp exit when the body
            # loops back to the test and the exit does not.
            ('invert', '3e05 3d ca0c01 c30901 00 18f6 c9', '3e05 3d c20901 c30c01 00 18f6 c9'),
            ('pushpop', 'e5 3e01 e1 c9', '3e01 0000 c9'),
            ('pushlive', 'e5 210100 e1 c9', 'e5 210100 e1 c9'),
            # push hl / pop de copies HL to DE. With code between that
            # overwrites HL first, EX DE,HL moves the value at the push.
            ('stackcopy', 'e5 d1 c9', '54 5d c9'),
            ('stackex', 'e5 210d00 09 7e 23 66 6f d1 19 c9',
             'eb 210d00 09 7e 23 66 6f 00 19 c9'),
            ('stacklive', 'e5 7e 210000 d1 19 c9', 'e5 7e 210000 d1 19 c9'),
            ('stackmem', 'e5 210000 77 d1 19 c9', 'e5 210000 77 d1 19 c9'),
            ('stackuse', 'e5 210000 7b d1 19 c9', 'e5 210000 7b d1 19 c9'),
            # A zero test through DE, then DE and F are overwritten.
            ('zerotest', '110000 b7 ed52 c20901 110000 7e b7 c9',
             '24 25 2005 2c 2d c20901 110000 7e b7 c9'),
            ('zerojz', '110000 b7 ed52 ca0901 110000 7e b7 c9',
             '24 25 2005 2c 2d ca0901 110000 7e b7 c9'),
            ('zerolive', '110000 b7 ed52 c20901 c9', '110000 b7 ed52 c20901 c9'),
            # BDS C signed comparisons with a constant, through its helpers
            # for HL > DE and HL < DE. A, DE, HL and F are then overwritten.
            ('bdsgt', '2a2601 11fe1f cd1501 da0c01 210000 110000 7e b7 c9'
                      ' eb 7c aa f22001 7c b7 f0 37 c9 7c ba c0 7d bb c9 0000',
             '2a2601 110160 b7 ed5a ea0c01 210000 110000 7e b7 c9'
             ' eb 7c aa f22001 7c b7 f0 37 c9 7c ba c0 7d bb c9 0000'),
            ('bdslt', '2a2601 110900 cd1501 d20c01 210000 110000 7e b7 c9'
                      ' eb 7c aa f22001 7a b7 f0 37 c9 7a bc c0 7b bd c9 0000',
             '2a2601 11f77f b7 ed5a ea0c01 210000 110000 7e b7 c9'
             ' eb 7c aa f22001 7a b7 f0 37 c9 7a bc c0 7b bd c9 0000'),
            # A local word incremented through HL.
            ('memword', '211301 5e 23 56 13 72 2b 73 210000 110000 7e b7 c9 0000',
             '211301 34 2004 23 34 0000 210000 110000 7e b7 c9 0000'),
        ]:
            fixture(name, image, expected, '-O2')
        # Code reached only indirectly. Each image hides the frame word
        # update behind one discovery rule, so the rewrite shows it decoded.
        body = f'{load} 23 {store} {tail}'
        fast = f'dd34fb 2008 dd34fc 0000000000 {tail}'
        def at(a):
            return f'{a & 255:02x}{a >> 8:02x}'
        size = len(bytes.fromhex(body))
        pages = lambda head, lo, hi: (head + '00' * (0x100 - len(bytes.fromhex(head))) +
                                      lo + '00' * 255 + hi + '00' * 255)
        for name, image, expected in [
            # LD DE,return / PUSH DE / JP (HL) returns after the jump.
            ('pushret', f'110501 d5 e9 {body}', f'110501 d5 e9 {fast}'),
            # Startup copies a RET into RST 08h, so code follows the RST.
            ('rstcopy', f'21{at(0x10c+size)} 110800 010100 edb0 cf {body} c9',
             f'21{at(0x10c+size)} 110800 010100 edb0 cf {fast} c9'),
            # A jumped-through cell no code stores to holds its image value.
            ('gcell', f'2a{at(0x104+size)} e9 {body} 0401',
             f'2a{at(0x104+size)} e9 {fast} 0401'),
            # A table copied to RAM, indexed and jumped through.
            ('ramtable', f'21{at(0x117+size)} 1100f0 010200 edb0 5f 1600 2100f0 19 7e 23 66 6f e9'
                         f' {body} 1701',
             f'21{at(0x117+size)} 1100f0 010200 edb0 5f 1600 2100f0 19 7e 23 66 6f e9'
             f' {fast} 1701'),
            # A dispatcher reading split low and high address byte pages.
            ('split', pages(f'010601 c30601 1a 6f 2602 46 24 66 68 e9 {body}', '0f', '01'),
             pages(f'010601 c30601 1a 6f 2602 46 24 66 68 e9 {fast}', '0f', '01')),
        ]:
            fixture(name, image, expected, '-O2')
        for version in (1, 2, 3):
            tp = Path(os.environ.get(f'TP{version}_DIR',
                                     COMPILERS / f'borland turbo pascal v{version}'))
            work = Path(d) / str(version)
            work.mkdir()
            os.chdir(work)
            msg = 'TURBOMSG.OVR' if version == 1 else 'TURBO.MSG'
            for src in [tp/'TURBOCL.COM', tp/msg, *tp.glob('*.PAS')]:
                shutil.copyfile(src, src.name)
            # Force runtime expressions with signed operands, both sides of
            # the byte division cutoff, and remainders requiring a ninth bit.
            values = ['-32767-1', -32767, -257, -128, -1, 0, 1, 2, 127, 128, 129,
                      199, 254, 255, 256, 257, 511, 16383, 32512, 32767]
            init = ''.join(f'  v[{i}] := {x};\n' for i, x in enumerate(values))
            Path('ARITH.PAS').write_text(f'''program Arith;
var v: array[0..{len(values)-1}] of integer;
    i,j,a,b: integer;
begin
{init}
    for i := 0 to {len(values)-1} do
        for j := 0 to {len(values)-1} do begin
            a := v[i]; b := v[j];
            write(a*b, a<b, a>b, a<=b, a>=b);
            if b <> 0 then write(a div b, a mod b);
            writeln
        end
end.
''')
            # Signed counters, the 255/256 boundary and indexed word comparisons.
            Path('BOUND.PAS').write_text('''program Bound;
var a: array[0..3] of integer;
    i,j,k: integer;
begin
    a[0] := -1; a[1] := 0; a[2] := 256; a[3] := -32767-1;
    i := -3;
    repeat
        j := i + 3;
        if j <= 3 then begin
            if a[j] = 0 then write('Z');
            if a[j] = a[2] then write('E')
        end;
        write(i, ' ');
        i := i + 1
    until i > 8;
    writeln(i);
    k := 254;
    repeat
        write(k, ' ');
        k := k + 1
    until k > 255;
    writeln(k)
end.
''')
            # IF and WHILE on every relation, between variables and against
            # constants at the signed limits. Each test is followed by
            # another, so the fused branches leave dead registers behind.
            consts = ['$8000', '-32767', '-1', '0', '1', '255', '256', '$7FFF']
            tests = ''.join(
                f'            if a {r} {k} then n := n + {1 << (i % 15)};\n'
                for i, (r, k) in enumerate((r, k) for k in consts
                                           for r in ['<', '<=', '>', '>=', '=', '<>']))
            Path('RELOPS.PAS').write_text(f'''program Relops;
var v: array[0..{len(values)-1}] of integer;
    i,j,a,b,n,m: integer;
begin
{init}
    for i := 0 to {len(values)-1} do begin
        a := v[i];
        for j := 0 to {len(values)-1} do begin
            b := v[j];
            n := 0;
            if a < b then n := n + 1;
            if a <= b then n := n + 2;
            if a > b then n := n + 4;
            if a >= b then n := n + 8;
            if a = b then n := n + 16;
            if a <> b then n := n + 32;
            m := -20000;
            while m < b div 2 do m := m + 5000;
            write(n, ' ', m, ' ');
        end;
        n := 0;
{tests}        writeln(n)
    end
end.
''')
            # Products with constants on either side, including zero, one,
            # negative factors and the signed limits.
            factors = ['0', '1', '2', '3', '5', '10', '40', '255', '256', '1000',
                       '-1', '-3', '-10', '$7FFF', '$8000']
            products = ''.join(f'        t[{2*n}] := a * {k};\n        t[{2*n+1}] := {k} * (a + 1);\n'
                               for n, k in enumerate(factors))
            Path('MULK.PAS').write_text(f'''program Mulk;
var v: array[0..{len(values)-1}] of integer;
    t: array[0..{2*len(factors)-1}] of integer;
    i,j,a: integer;
begin
{init}
    for i := 0 to {len(values)-1} do begin
        a := v[i];
{products}        for j := 0 to {2*len(factors)-1} do write(t[j], ' ');
        writeln
    end
end.
''')
            # CASE chains with gaps, negative and distant labels, label
            # lists, ranges, a char selector and no ELSE, probed inside,
            # between and outside the labels.
            Path('CASES.PAS').write_text('''program Cases;
var v: array[0..11] of integer;
    i,n,s: integer;
    c: char;

function f(x: integer): integer;
begin
    case x of
        0: f := 10; 1: f := 11; 2: f := 12; 3: f := 13; 5: f := 15; 7: f := 17;
    else f := 99 end
end;

function g(x: integer): integer;
var r: integer;
begin
    r := -1;
    case x of
        1: r := 1; 2: r := 4; 3: r := 9; 4: r := 16; 6: r := 36; 9: r := 81;
    end;
    g := r
end;

function h(x: integer): integer;
begin
    case x of
        0,2: h := 1; 3..5: h := 2; 6: h := 3; 7: h := 4; 8: h := 5; 10: h := 6;
    else h := 0 end
end;

function k(x: integer): integer;
begin
    case x of
        -2: k := 1; -1: k := 2; 0: k := 3; 1: k := 4; 2: k := 6; 300: k := 5;
    else k := 0 end
end;

function m(x: integer): integer;
begin
    c := chr(x and 127);
    case c of
        'a': m := 1; 'b': m := 2; 'c': m := 3; 'd': m := 4; 'e': m := 5;
    else m := 0 end
end;

begin
    v[0] := -32767-1; v[1] := 32767; v[2] := 256; v[3] := 257; v[4] := 263;
    v[5] := -256; v[6] := 65; v[7] := 64; v[8] := 128; v[9] := 300; v[10] := 299;
    v[11] := -1;
    s := 0;
    for i := -5 to 110 do begin
        n := f(i)+3*g(i)+5*h(i)+7*k(i)+11*m(i);
        s := s + n;
        write(n, ' ')
    end;
    for i := 0 to 11 do begin
        n := v[i];
        n := f(n)+3*g(n)+5*h(n)+7*k(n)+11*m(n);
        write(n, ' ')
    end;
    writeln(s)
end.
''')
            # Counted loops whose heads reload the counter, as an original
            # line before a peephole and inside an indexed zero branch, with
            # bounds near 0FFh and negative counters.
            Path('LOOPS.PAS').write_text('''program Loops;
var i,s,t: integer;
    a: array[0..20] of integer;
begin
    s := 0;
    i := 0;
    repeat
        s := i + s;
        i := i + 1
    until i > 100;
    writeln(i, ' ', s);
    for i := 0 to 20 do a[i] := i and 3;
    t := 0;
    i := 0;
    repeat
        if a[i] = 0 then t := t + i;
        i := i + 1
    until i > 20;
    writeln(i, ' ', t);
    i := 250;
    repeat
        s := s - i;
        i := i + 1
    until i > 254;
    writeln(i, ' ', s);
    i := -3;
    repeat
        t := i + t;
        i := i + 1
    until i > 2;
    writeln(i, ' ', t)
end.
''')
            for name in ['ARITH', 'BOUND', 'RELOPS', 'MULK', 'CASES', 'LOOPS', 'SIEVE', 'TTT', 'E', 'MMI', 'MM', 'FLOAT']:
                check(name, version)
        fixture('FWD', '220030 ed4b0030 c9', '220030 444d0000 c9', '-O2')
        fixture('BACK', '220030 2a0030 23 220030 18f7 c9',
                '220030 2a0030 23 220030 18fa c9', '-O2')
        fixture('CARRY', '220030 210100 ed5b0030 19 220030 c30301 c9',
                '220030 eb210100c30a01 19 220030 c30301 c9', '-O2')
        # An extra entry bypassing the store invalidates forwarding.
        other = 'c20601 220030 210100 ed5b0030 19 220030 c30601 c9'
        fixture('OTHER', other, other, '-O2')
        # Counted copies preserve the last byte in A and the final DEC flags.
        fixture('TWOCOPY',
                '110707 7b 320028 010030 210020 7e02 03231d' +
                'c20d01 210030 7e02032315 c21801 c9',
                '3e07 320028 110030 210020 010700 edb0 210030 0e07 edb0 424b 110001 15 2b7e23 c9',
                '-O2')
        fixture('COPY', 'e5 29 29 d1 c9', '54 5d 29 29 c9')
        # Tracing resumes after a Janus helper's inline word, which stays data.
        fixture('INLINE', 'cd0a01 3412 e52929d1c9 e34e234623e3c9',
                'cd0a01 3412 545d2929c9 e34e234623e3c9')
        # A procedure address passed in DE and entered with JP (HL) is code,
        # also through a nested CALL and EX (SP),HL. A helper that changes
        # DE first jumps elsewhere, and an unrelated HL proves nothing.
        fixture('DEJUMP', '110701 cd0c01 c9 e52929d1c9 ebe9',
                '110701 cd0c01 c9 545d2929c9 ebe9')
        fixture('NESTED', '110701 cd0d01 c9 e52929d1c9 c9 e5d5cd0c01e3eb21000039ebe9',
                '110701 cd0d01 c9 545d2929c9 c9 e5d5cd0c01e3eb21000039ebe9')
        for name, image in [('DECHANGE', '110701 cd0c01 c9 e52929d1c9 13ebe9'),
                            ('HLJUMP', '110701 cd0c01 c9 e52929d1c9 e9')]:
            fixture(name, image, image)
        # Each CALL to a helper that dispatches on an inline index byte
        # resumes where the selected handler returns.
        fixture('DISPATCH', 'cd0e01 00 cd0e01 02ff e52929d1c9 c10a5f1600211c01195e2356ebe9 '
                '20012301 03c5c9 0303c5c9',
                'cd0e01 00 cd0e01 02ff 545d2929c9 c10a5f1600211c01195e2356ebe9 '
                '20012301 03c5c9 0303c5c9')
        # A helper that scans an inline string with CPIR resumes after it.
        fixture('STRING', 'cd0a01 0100 e52929d1c9 e101ffffafedb1e9',
                'cd0a01 0100 545d2929c9 e101ffffafedb1e9')
        # A continuation pushed onto a fresh stack is code, as is an
        # address stored in a cell that is loaded and jumped through.
        fixture('FRESH', '210701 c30c01 c9 e52929d1c9 310080e5c9',
                '210701 c30c01 c9 545d2929c9 310080e5c9')
        fixture('CELL', '210e01 220002 cd0a01 c9 2a0002e9 e52929d1c9',
                '210e01 220002 cd0a01 c9 2a0002e9 545d2929c9')
        # A helper that jumps through an inline word never returns, so the
        # bytes after its CALL stay data.
        fixture('NORETURN', 'cd0801 e52929d1c9 e15e2356ebe9', 'cd0801 e52929d1c9 e15e2356ebe9')
        # Data stays data when HL changes after a cell load before JP (HL),
        # when a jump follows a block move that may relocate code, and when
        # a helper rewrites a stack slot through an SP-relative pointer.
        for name, image in [('CELLADD', '210e01 220002 2a0002 19 e9 000000 e52929d1c9'),
                            ('RELOC', '210f01 e5 110002 010500 edb0 c9 0000 e52929d1c9'),
                            ('STACKSLOT', '211301 e5 cd0801 c9 210200 39 3600 23 3600 c1 c9 '
                             'e52929d1c9')]:
            fixture(name, image, image)
        fixture('LOAD', 'e5 2a 8031 eb e1 c9', 'ed5b 8031 0000 c9')
        # Branch into the window, data after a return, and live DE block rewrites.
        for name, image in [('TARGET', 'ca0401 e5 210100 d1 c9'),
                            ('DATA', 'c9 e5 d1'), ('LIVE', 'e5 19 d1 c9'),
                            ('SHORT', 'dd 21 01'), ('OVERLAP', 'ca0401 210000 c9'),
                            ('INDEX', 'dd21 0012 fdcb ff46 edb0 20f4 c9')]:
            fixture(name, image, image)
        # P1.COM passes -12 inline. F4 FF DD looks like CALL P,DDFF,
        # exposing a false PUSH HL / POP DE at the end of PUSH IX / POP DE.
        frame = 'cd0901 f4ff dde5 d1 c9 e1fde5dde5dd210000dd395e235623eb39f9ebe9'
        fixture('FRAME', frame, frame, '-O2')
        # Backward liveness can remove the INC even across a memory read,
        # but must retain it when H survives or HL addresses the read.
        fixture('DEAD', '23 3a0020 210100 c9', '00 3a0020 210100 c9', '-O2')
        # The following CP replaces the live flags from arithmetic.
        fixture('WRAP', '21ffff 23 c9', '210000 c9 00', '-O2')
        fixture('CONST', '210100 29 b7 c9', '210200 b7 c9 00', '-O2')
        fixture('BYTE', '3eff c602 fe01 c9', '3e01 fe01 c9 0000', '-O2')
        fixture('ALIAS', '210102 2e03 23 c9', '210402 c9 000000', '-O2')
        fixture('DUP', '010200 110200 50 59 c9','010200 110200 c9 0000','-O2')
        # A fold cannot rely on flags being dead at a block exit, or on
        # earlier values across labels, calls, stack loads or unknown ops.
        for name, image in [('LIVEF', '21ffff 29 c9'),
                            ('HIGH', '23 2e01 c9'),
                            ('ADDR', '23 7e 210000 c9'),
                            ('JOIN', 'ca0601 210100 23 c9'),
                            ('CALL', '210100 cd0500 23 c9'),
                            ('POP', '210100 e1 23 c9'),
                            ('UNKNOWN', '210100 e3 23 c9'),
                            ('COST', '010100 010200 cd0500 c9')]:
            fixture(name, image, image, '-O2')
        fixture('LEAF', 'cd0401 c9 210100 c9', '210100 c9 210100 c9', '-O2')
        fixture('CHAIN', 'c30301 c30601 210100 c9', 'c30601 c30601 210100 c9', '-O2')
        fixture('UPDATE', 'e5 7e 23 66 6f 23 eb e1 73 23 72 c9',
                '7e 5f 23 56 13 2b 73 23 72 0000 c9', '-O2')
        # A branch into an update, live A after a shift, or a second loop
        # entry must prevent the corresponding multi-instruction rewrite.
        for name, image in [('ENTRY', 'ca0501 e5 7e 23 66 6f 23 eb e1 73 23 72 c9'),
                            ('FLAGS', '0610 b7 7e 8f 77 23 05 c20301 c9'),
                            ('BRANCH', 'ca0601 0610 b7 7e 8f 77 23 05 c20601 af c9')]:
            fixture(name, image, image, '-O2')
        # -O3 may move code between fixed addresses. The bytes DJNZ saves
        # pay for the routine called in the loop, which keeps its address.
        fixture('MOVE', '210030 0608 cd1201 23 05 c20501 7a b7 c9 0000 7e 87 77 c9',
                '210030 0608 7e 87 77 23 10fa 7a b7 c9 0000 0000 7e 87 77 c9', '-O3')
        # SP differs by two inside a routine that reads it, so its call stays.
        fixture('SPLEAF', '0608 cd0e01 05 c20201 7a b7 c9 0000 210200 39 77 c9',
                '0608 cd0e01 10fb 7a b7 c9 0000 0000 210200 39 77 c9', '-O3')
        # Keep a loop whose exit exposes the flags of DEC B, a loop reached
        # only through a pointer, which might be data, and the bytes after a
        # CALL to a helper that reads them or to BDOS function 0.
        for name, image in [('LIVEDEC', '0608 23 05 c20201 c9'),
                            ('EXIT', '0e00 cd0500 0608 23 05 c20701 7a b7 c9'),
                            ('POINTER', '110701 cd1001 c9 7e 23 05 c20701 7a b7 c9 ebe9'),
                            ('INBYTES', '0608 cd1201 41 42 05 c20201 7a b7 c9 0000 e3 7e 23 e3 c9')]:
            fixture(name, image, image, '-O3')
        # CPIR counts down BC, so A, copied to C before it, no longer holds C.
        scan = '210030 af 4f 47 edb1 79 2f 4f 78 2f 47 c9'
        fixture('SCAN', scan, scan, '-O3')
        # Skipping more padding than JR can reach.
        fixture('LONGPAD', '210100'*48+'2b 7c b5 c29001 cd9001 c9',
                '210100 c39001'+'00'*138+'2b 7c b5 c29001 c39001 00', '-O3')
        # The helper at 0120h reads the byte after its CALL, which is listed
        # as EX AF,AF'. Inlining the first CALL must not move the second one.
        argument = ('310030 cd4001 210000 e5 cd2001 08 c30000'+'00'*15+
                    'c1 0a 5f 1600 213001 19 7e 6f 2601 e9'+'00'*10+'46'+'00'*7+
                    'c35001 000000 c5 c9'+'00'*8+'c9'+'00'*9+'0d01'+'00'*4)
        fixture('ARGUMENT', argument, argument.replace('cd4001', 'cd5001').replace('c35001', 'c90000'), '-O3')
        # The jump back into the middle of this loop isn't a loop of its own,
        # so the branch that closes the real one still counts as taken.
        middle = '210030 010300 112758 7c ba 3008 3600 09 d20901 1808 c21d01 7d bb da0d01 7a b7 c9'
        fixture('MIDDLE', middle, middle.replace('1808 c21d01', '1807 2005')+'00', '-O3')
        check_profile()
        reject_unsafe_inputs()
        print('Round-trip, runtime, output and peephole checks passed.')


if __name__ == '__main__':
    try:
        main()
    finally:
        os.chdir(ROOT)
