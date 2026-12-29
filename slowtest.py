#!/usr/bin/env python3
"""Replay the slow compiler benchmarks from cpm_compilers/images/table.xlsx."""
from pathlib import Path
import os
import re
import shutil
import struct
from tempfile import TemporaryDirectory

import sys
from test import LEVEL, ROOT, COMPILERS, NTVCM, build_comopt, build_script, execute, optimize, run


def check(folder, name):
    binary = Path(name+'.COM')
    binary.unlink(missing_ok=True)
    if 'S-BASIC' in folder:
        run(NTVCM, '-8', 'SBASIC', name+'.BAS')
    elif folder.startswith('Nevada'):
        run(NTVCM, 'FORT', name)
        run(NTVCM, 'FRUN', name+'.c')
    elif folder.startswith('SuperSoft fortran'):
        # FOR rejects the sample's # comment. Use a fixed-form comment.
        src = Path(name+'.FOR')
        src.write_bytes(re.sub(rb'(?m)^#', b'C', src.read_bytes()))
        log = run(NTVCM, 'FOR', name)
        if b'ERRORS DETECTED' in log:
            raise RuntimeError(log[:500])
        run(NTVCM, 'LOADER', name+'/M/S/L,MLIB')
    else:
        build_script(name)
    out = Path('opt-'+name)
    optimize(LEVEL, binary, out)
    fast = out/'FAST.COM'
    assert binary.stat().st_size == fast.stat().st_size
    args = ['-n'] if 'S-BASIC' in folder else []
    if name == 'E' and folder.startswith('SuperSoft fortran'):
        check_arithmetic(binary, out, 'signed remainder', 2, setup='444d')
    if name == 'E' and folder.startswith(('small-c', 'qc compiler')):
        check_arithmetic(binary, out, 'trial division', 15)
        check_arithmetic(binary, out, 'pair multiplication', 5)
    if name == 'MMI' and folder == 'MESCC v1.24':
        check_arithmetic(binary, out, 'trial division', 22)
    if name == 'MMI' and folder == 'Whitesmith C v2.2':
        check_arithmetic(binary, out, 'stack multiplication', 0, stack=True)
    if name == 'E':
        if folder in ('BDS C v160', 'bds c v11'):
            check_arithmetic(binary, out, 'normalized division', 0, nonzero=True)
            check_arithmetic(binary, out, 'shifted multiplication', 5)
        if folder == 'Whitesmith C v2.2':
            # Both signed wrappers call the same stack helper.
            for offset in (-60, -131):
                check_arithmetic(binary, out, 'stack division', offset, stack=True)
        if folder == 'SuperSoft C v1125':
            check_arithmetic(binary, out, 'negative division', 18, nonzero=True)
        if folder == 'DR MT+ Pascal v55':
            # Copy divisor to BC. The second entry takes a high word in HL.
            check_arithmetic(binary, out, 'negative division', 23, nonzero=True,
                             setup='44 4d eb')
            check_arithmetic(binary, out, 'negative division', 19, nonzero=True,
                             setup='44 4d 21ffff')
    if name == 'TTT' and folder == 'DR MT+ Pascal v55':
        listing = (out/'FAST.MAC').read_text()
        assert listing.count('dispatch return') == 3
        first = int(re.search(r'^; ([0-9A-F]{4}) dispatch return', listing, re.M)[1], 16)
        table = first-559-256
        assert binary.read_bytes()[table:table+512] == fast.read_bytes()[table:table+512]
    if name == 'TTT' and folder == 'Whitesmith Pascal':
        listing = (out/'FAST.MAC').read_text()
        assert 'inline subscript frame' in listing
        # -O3 may rewrite the return again, which replaces this comment.
        assert LEVEL != '-O2' or 'inline subscript return' in listing
        check_subscripts(out)
    before, a = execute(binary, name, *args)
    after, b = execute(fast, name, *args)
    if not before.strip() or before != after or (name=='SIEVE' and b'1899' not in before):
        raise RuntimeError((folder, name, before[:160], after[:160]))
    print(f'{name:6} {a:14,} -> {b:14,}  {1-b/a:8.3%} saved', flush=True)


def check_subscripts(out):
    # Intercept the error call so the probe can verify both failure
    # branches, their stack cleanup and the normal return in BC.
    listing = (out/'FAST.MAC').read_text()
    entry = int(re.search(r'^; ([0-9A-F]{4}) inline subscript frame', listing, re.M)[1], 16)
    for variant in ['BASE.COM', 'FAST.COM']:
        image = bytearray((out/variant).read_bytes())
        error = entry-256+49
        assert image[error] == 0xcd
        hook = len(image)+256
        image[error+1:error+3] = struct.pack('<H', hook)
        image.extend(bytes.fromhex('3e01 320070 c9'))
        image[:3] = struct.pack('<BH', 0xc3, len(image)+256)
        for lo, hi in [(-10, -1), (-3, 4), (0, 0), (256, 300)]:
            for x in [lo-1, lo, (lo+hi)//2, hi, hi+1]:
                image.extend(bytes.fromhex('af 320070'))
                for arg in (hi, lo, x):
                    image.extend(struct.pack('<BhB', 0x21, arg, 0xe5))
                image.extend(struct.pack('<BH', 0xcd, entry))
                image.extend(bytes.fromhex('e1 e1 e1 3a0070 fe'))
                image.extend(struct.pack('<BBBh', int(x<lo or x>hi), 0xc0, 0x21, x-lo))
                image.extend(bytes.fromhex('b7 ed42 c0'))
        image.extend(bytes.fromhex('0e02 1e21 c30500'))
        assert len(image)+256 < 0x7000
        Path('BOUNDS.COM').write_bytes(image)
        assert execute('BOUNDS.COM', 'BOUNDS')[0].strip()==b'!', variant


def check_products():
    # The matrix benchmarks use small integers. Exercise sign changes,
    # dense mantissas, zero bytes and carries, comparing every result byte.
    values = ['0.0','1.0','-1.0','0.125','0.1','-0.3','1.23456789',
              '3.14159265','-32767.875','65535.0','0.000001','1.9999999',
              '0.99999999','255.00390625','-1234567.75']
    init = ''.join('    v[%d] = %s;\n' % pair for pair in enumerate(values))
    src = r'''main()
{
    double v[15], z;
    int i,j,k;
    char *p;
''' + init + r'''
    for (i=0; i<15; i++)
        for (j=0; j<15; j++) {
            z = v[i] * v[j];
            p = (char *)&z;
            for (k=0; k<sizeof(z); k++)
                printf("%d ", p[k] & 255);
            printf("\n");
        }
    return 0;
}
'''
    Path('FPROD.C').write_bytes(src.replace('\n','\r\n').encode())
    build_script('FPROD')
    optimize('-O2', 'FPROD.COM', 'opt-fprod')
    listing = Path('opt-fprod/FAST.MAC').read_text()
    assert 'mantissa shifts' in listing
    a, _ = execute('FPROD.COM', 'FPROD')
    b, _ = execute('opt-fprod/FAST.COM', 'FPROD')
    assert a == b and len(a.splitlines()) == len(values)**2
    assert len(set(a.splitlines())) > 50


def check_arithmetic(binary, out, rule, offset, stack=False, nonzero=False, setup=""):
    """Call the actual linked helpers directly and compare their register results."""
    if LEVEL != '-O2':
        return                    # moved code has no fixed entry
    listing = (out/'FAST.MAC').read_text()
    match = re.search(r'^; ([0-9A-F]{4}) '+rule+'$', listing, re.M)
    assert match, (binary, rule)
    entry = int(match[1], 16) - offset
    values = [0, 1, 2, 3, 7, 127, 128, 255, 256, 257, 511, 4095, 16384,
              32767, 32768, 32769, 65279, 65534, 65535]

    def probe(path, relocate=False):
        image = bytearray(path.read_bytes())
        if relocate:
            # Arnor BCPL copies this 20-byte loop from the compiler to
            # a different address in each application. Trap stale jumps
            # back into the old copy by filling it with RETs.
            start = int(match[1], 16)
            pos = start - 256
            target = 256 + len(image)
            image.extend(image[pos:pos+20])
            image.extend(struct.pack('<BH', 0xc3, start+20))
            image[pos:pos+20] = struct.pack('<BH', 0xc3, target) + bytes([0xc9])*17
        dump = 256 + len(image)
        # Save AF, BC, DE and HL and print the eight bytes as A-P nibbles.
        emit = dump + 22
        call = lambda addr: struct.pack('<BH', 0xcd, addr)
        image.extend(bytes.fromhex('f5 c5 d5 e5 0604 d1 c5 d5 7b') + call(emit) +
                     bytes.fromhex('d1 7a') + call(emit) + bytes.fromhex('c1 10f1 c9'))
        char = bytes.fromhex('e60f c641 5f 0e02')
        image.extend(b'\xf5' + char + call(5) + bytes.fromhex('f1 0f0f0f0f') +
                     char + bytes.fromhex('c30500'))
        image[:3] = struct.pack('<BH', 0xc3, 256 + len(image))
        for x in values:
            for y in values[nonzero:]:
                image.extend(struct.pack('<BHBH', 0x11, x, 0x21, y))
                image.extend(bytes.fromhex(setup))
                if stack:
                    image.extend(bytes.fromhex('d5 e5'))
                image.extend(call(entry))
                if stack:
                    image.append(0xe1)  # Whitesmith returns the product on the stack
                image.extend(call(dump))
        image.append(0xc9)
        Path('PROBE.COM').write_bytes(image)
        result, _ = execute('PROBE.COM', 'PROBE')
        assert len(result) == 16*len(values)*len(values[nonzero:]), (path, len(result), result[:40])
        return result

    expected = probe(binary)
    assert expected == probe(out/'FAST.COM'), (binary, rule)
    if rule == 'word remainder':
        assert expected == probe(out/'FAST.COM', relocate=True), (binary, rule)


def check_multiply():
    # Place the original S-BASIC routine at 0103h, then exercise both
    # operand orders and high bits that are uncommon in the benchmarks.
    image = bytearray.fromhex(
        'c32501 c5 f5 79 d5 eb 210000 cd1601 78 cd1601 d1 f1 c1 c9 '
        '0e08 1f d21d01 19 eb 29 eb 0d c21801 c9')
    values = [0, 1, 2, 127, 128, 255, 256, 257, 32767, 32768, 65534, 65535]
    for x in values:
        for y in values:
            # Compare HL with the low word of x*y. Return early on mismatch.
            image.extend(struct.pack('<BHBHBHBH', 0x21, x, 1, y, 0xcd, 0x103,
                                     0x11, (x*y) & 65535))
            image.extend(bytes.fromhex('b7 ed52 c0'))
    image.extend(bytes.fromhex('0e02 1e21 c30500'))  # print ! on success
    Path('MUL.COM').write_bytes(image)
    optimize('-O2', 'MUL.COM', 'opt-mul')
    assert 'byte multiply' in Path('opt-mul/FAST.MAC').read_text()
    for path in ['MUL.COM', 'opt-mul/FAST.COM']:
        assert execute(path, 'MUL')[0].strip() == b'!', path


def check_dividers():
    # Exercise the exact linked helpers and compare AF, BC, DE and HL.
    # The Janus entry skips its exception handler. The Draco entry starts
    # just after the stack argument has been loaded into HL.
    for folder,rule,offset,setup in [
            ('intel plm-80 v4.1','rotate division',10,'444d'),
            ('Microsoft fortran v344','rotate division',10,''),
            ('software toolworks c 80 v3.0','carry division',36,''),
            ('Janus Ada v145','signed trial',12,''),
            ('draco v2.3','restoring division',3,'424b')]:
        with TemporaryDirectory() as temp:
            work=Path(temp)/'build'
            shutil.copytree(COMPILERS/folder,work)
            os.chdir(work)
            try:
                if folder.startswith('intel'):
                    run(sys.executable,COMPILERS.parent/'ntvcm/plm80/compile.py','E.PLM','-o','E.COM')
                else:
                    build_script('E')
                binary=Path('E.COM')
                out=Path('opt-div')
                optimize('-O2',binary,out)
                check_arithmetic(binary,out,rule,offset,setup=setup)
                assert execute(binary,'E')[0] == execute(out/'FAST.COM','E')[0]
            finally:
                os.chdir(ROOT)


def check_loop_helpers():
    # Compare the complete register dumps. Pascal's overflow trap exits
    # the interpreter, so limit the divisor and the multiplication inputs.
    for folder,name,tests in [
            ('qc compiler v31a','E',[('zero remainder trial',0,'')]),
            # The signed divide entry checks for zero. Use odd positive divisors.
            ('InterSystems Pascal-Z v4','E',[('restored carry',84,'cbba cbcb')]),
            # Set the sign byte, divisor and trial count in the Ada runtime.
            ('SuperSoft ada v21','E',[('register trial loop',0,'af 323001 223101 3e11 323301')]),
            ('Microsoft Cobol v401','MMI',[('overflow branch',0,'')]),
            ('pascal pascal Robert A. Van Valzah v1','MMI',[('counted product',3,'')]),
            ('pro pascal v2.1','MMI',[('rotate multiplier',4,'444d')]),
            # Set bit zero to keep the BCPL divisors nonzero.
            ('Arnor BCPL v2.00','E',[('word remainder',6,'cbcd cbcb')]),
            ('z80 BCPL','E',[('accumulator trial',17,'cbcd cbcb')]),
            ('ftl modula-2 v118','MMI',[('Booth shifts',0,'')]),
            ('hisoft hi-tech c v3.09','E',[('register quotient',39,'')]),
            ('Oxford Pascal v21','E',[
                ('signed shift trials',21,'424b eb cbba cbb2 cbcb'),
                ('paired right shift',3,'0600 4d 1600 b7')])]:
        with TemporaryDirectory() as temp:
            work=Path(temp)/'build'
            shutil.copytree(COMPILERS/folder,work)
            os.chdir(work)
            try:
                build_script(name)
                binary=Path(name+'.COM')
                out=Path('opt-helper')
                optimize('-O2',binary,out)
                for rule,offset,setup in tests:
                    check_arithmetic(binary,out,rule,offset,setup=setup,
                                     stack=rule=='counted product')
                assert execute(binary,name)[0] == execute(out/'FAST.COM',name)[0]
            finally:
                os.chdir(ROOT)


def main():
    build_comopt()
    # The helper checks call one routine by address, and -O3 moves code.
    if LEVEL == '-O2':
        check_dividers()
        check_loop_helpers()
    for folder in ['g Ohnysty S-BASIC v5.4b', 'supersoft ada v120a', 'small-c v12',
                   'small-c v27', 'qc compiler v1', 'Nevada fortran v3', 'Oxford Pascal v21',
                   'Clive Partridge BCPL', 'SuperSoft fortran v32', 'MESCC v1.24',
                   'Whitesmith C v2.2', 'Whitesmith Pascal', 'mi - c v318',
                   'SuperSoft C v1125', 'BDS C v160', 'bds c v11', 'DR MT+ Pascal v55']:
        print(folder, flush=True)
        with TemporaryDirectory() as temp:
            work = Path(temp)/'build'
            shutil.copytree(COMPILERS/folder, work)
            os.chdir(work)
            try:
                if 'S-BASIC' in folder:
                    check_multiply()
                if folder == 'Whitesmith C v2.2':
                    check_products()
                check(folder, 'SIEVE')
                if folder.startswith(('Nevada', 'SuperSoft fortran')):
                    for name in ['E', 'MMI', 'MM']:
                        check(folder, name)
                if folder.startswith(('g Ohnysty','supersoft ada','small-c','qc compiler',
                                      'Whitesmith','MESCC','mi - c','SuperSoft C','BDS C','bds c','DR MT+')):
                    for name in ['E','MMI','TTT']:
                        check(folder, name)
            finally:
                os.chdir(ROOT)


if __name__ == '__main__':
    main()
