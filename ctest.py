#!/usr/bin/env python3
"""Check fixed-size -O2 optimizations on real CP/M C compiler output."""
import os
import re
import struct
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from test import COMPILERS, LEVEL, ROOT, build_comopt, build_script, execute, optimize, run

# Original vintage build scripts use uppercase short names. Work in disposable
# copies so the compilers and their output cannot collide across versions.
FOLDERS = ['manx aztec c v106d', 'manx aztec c v106b', 'manx aztec c v105',
           'BDS C v160', 'hisoft hi-tech c v3.09', 'eco-c v343']
EXPECTED = {'SIEVE': b'1899', 'E': b'27182818', 'TTT': b'6493',
            'MMI': b'465880', 'MM': b'465880', 'TM': b'success'}

ARITH = r'''int x[] = { -32767, -30000, -256, -128, -1, 0, 1, 2, 7, 127, 128,
            255, 256, 257, 1023, 8190, 16384, 32767 };
main()
{
    int i,j,a,b;
    for (i=0; i<18; i++) {
        for (j=0; j<18; j++) {
            a = x[i];
            b = x[j];
            printf("%d %d %d %d",a*b,a<b,a>=b,a==b);
            if (b) printf(" %d %d",a/b,a%b);
            printf("\n");
        }
    }
}
'''


def check_manx(out):
    """Exercise the linked 64 x 64 routine and inspect the full 128-bit product."""
    listing = (out/'FAST.MAC').read_text()
    start = int(re.search(r'^; ([0-9A-F]{4}) byte mantissa multiply', listing, re.M)[1], 16)
    pos = start-256
    original = (out/'BASE.COM').read_bytes()
    low = int.from_bytes(original[pos+34:pos+36], 'little')
    result = int.from_bytes(original[pos+105:pos+107], 'little')
    numbers = [0, 1, 2, 255, 256, 257, 65535, 1 << 32, 1 << 63,
               0x0100000000000001, 0xff00ff00ff00ff00, 0x5555555555555555,
               0xaaaaaaaaaaaaaaaa, 0x123456789abcdef0, 2**64-2, 2**64-1]
    for variant in ['BASE.COM', 'FAST.COM']:
        image = bytearray((out/variant).read_bytes())
        # Run a probe instead of the startup code, outside runtime scratch
        # storage. The routine consumes one stacked pointer and one in HL.
        image[:3] = bytes.fromhex('c30080')
        image[pos+124] = 0xc9
        assert len(image)<0x7f00 and low+24<0x8000 and result+2<0x8000
        image.extend(bytes(0x7f00-len(image)))
        image.extend(bytes.fromhex('21007022') + result.to_bytes(2,'little'))
        for x in numbers:
            for y in numbers:
                data = len(image)+256+3
                image.extend(b'\xc3'+(data+32).to_bytes(2,'little'))
                image.extend(struct.pack('>QQ', x, y) + (x*y).to_bytes(16,'little'))
                # CALL a trampoline that stacks the second operand above
                # the return address, then compare all 16 bytes in memory.
                image.extend(struct.pack('<BHBHBH', 0x21,data+6,0x11,data+7,0xcd,0xc000))
                image.extend(struct.pack('<BHBH', 0x21,low,0x11,data+16))
                image.extend(bytes.fromhex('0610 1a be c0 13 23 10f9'))
        image.extend(bytes.fromhex('0e02 1e21 c30500'))
        assert len(image)<0xbf00
        image.extend(bytes(0xbf00-len(image)))
        image.extend(bytes.fromhex('e5 eb c3') + start.to_bytes(2,'little'))
        Path('MANT.COM').write_bytes(image)
        assert execute('MANT.COM', 'MANT')[0].strip()==b'!', variant


def check(name):
    build = build_script(name)
    binary = Path(name + '.COM')
    if not binary.is_file():
        raise RuntimeError(build)
    out = Path('opt-' + name)
    optimize(LEVEL, binary, out)
    assert binary.read_bytes() == (out/'BASE.COM').read_bytes()
    assert binary.stat().st_size == (out/'FAST.COM').stat().st_size
    before, c1 = execute(binary, name)
    after, c2 = execute(out/'FAST.COM', name)
    assert before == after, (name, before[:200], after[:200])
    if name == 'ARITH':
        assert before.count(b'\n') == 324, before[:200]
    else:
        assert EXPECTED[name] in before, (name, before[:200])
    print(f'  {name:6} {c1:14,} -> {c2:14,} cycles  {1-c2/c1:8.3%} saved', flush=True)


def main():
    build_comopt()
    for folder in FOLDERS:
        print(folder, flush=True)
        with TemporaryDirectory() as d:
            work = Path(d)/'build'
            shutil.copytree(COMPILERS/folder, work)
            os.chdir(work)
            try:
                # Same programs as the repository's perfrun.py. Manx 1.05
                # lacks malloc/free and BDS 1.60 lacks floating point.
                for name in EXPECTED:
                    if (folder == 'manx aztec c v105' and name == 'TM') or (
                            folder == 'BDS C v160' and name == 'MM'):
                        continue
                    src = Path(name+'.C')
                    if not src.exists():
                        shutil.copyfile(src.name.lower(), src)
                    check(name)
                # This calls one routine by address, and -O3 moves code.
                if folder.startswith('manx') and LEVEL == '-O2':
                    check_manx(Path('opt-MM'))
                if folder == FOLDERS[0]:
                    Path('ARITH.C').write_bytes(ARITH.replace('\n', '\r\n').encode())
                    check('ARITH')
            finally:
                os.chdir(ROOT)


if __name__ == '__main__':
    main()
