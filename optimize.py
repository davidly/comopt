#!/usr/bin/env python3
"""Reassemble a listing before trusting the optimized version.

usage: optimize.py [-O2|-O3 [-g:profile.csv]] input.com new-output-directory

comopt writes BASE.MAC from the COM image. M80 and L80 rebuild it, and the
result must match the input byte for byte. comopt then writes FAST.MAC, which
is assembled and linked into FAST.COM. All four files go to the new output
directory. M80 and L80 see only short uppercase CP/M names in a fresh scratch
directory. optimize.sh and optimize.bat are wrappers for this script, and the
other scripts import its helpers.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
IS_WINDOWS = os.name == 'nt'
COMOPT = ROOT/('comopt.exe' if IS_WINDOWS else 'comopt')
COMPILERS = Path(os.environ.get('CPM_COMPILERS', ROOT.parent/'cpm_compilers'))


class Failure(Exception):
    pass


def find_ntvcm():
    """NTVCM, then the PATH, then c:\\ntbin on Windows (as cpm_compilers/perfrun.py does)."""
    explicit = os.environ.get('NTVCM')
    if explicit:
        return explicit
    found = shutil.which('ntvcm')
    if found:
        return found
    if IS_WINDOWS and os.path.isfile(r'c:\ntbin\ntvcm.exe'):
        return r'c:\ntbin\ntvcm.exe'
    return 'ntvcm'


def m80_dir():
    return Path(os.environ.get('M80_DIR', COMPILERS/'m80'))


def run_tool(args, cwd=None):
    """Run a command and return (exit status, output as text)."""
    p = subprocess.run([str(a) for a in args], cwd=cwd, stdin=subprocess.DEVNULL,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.decode('latin-1')


def assemble(work, name, input_size, mode):
    """Assemble and link NAME.MAC in work, then trim L80's record padding."""
    ntvcm = find_ntvcm()
    status, log = run_tool([ntvcm, '-c', 'M80', '=%s.MAC' % name, '/X', '/O', '/Z'], work)
    rel = work/(name+'.REL')
    if status or 'no fatal error' not in log.lower() or not rel.is_file() or not rel.stat().st_size:
        raise Failure(log)
    status, log = run_tool([ntvcm, '-c', 'L80', '%s,%s/N/E' % (name, name)], work)
    com = work/(name+'.COM')
    if status or not com.is_file() or not com.stat().st_size:
        raise Failure(log)
    # L80 fills its final 128-byte disk record with unspecified bytes.
    # Check the exact linked extent before discarding record padding.
    end = None
    for line in log.splitlines():
        fields = line.split()
        if line.startswith('Data') and line[4:5].isspace() and len(fields) >= 3:
            end = fields[2]
    if not end or not re.fullmatch(r'[0-9A-Fa-f]{4}', end):
        raise Failure(log)
    end = int(end, 16)
    n = input_size
    if name == 'FAST' and mode in ('-O2', '-O3') and re.search(r'(?m)^XEND:', (work/'FAST.MAC').read_text('latin-1')):
        if end <= n + 256:
            raise Failure('')
        n = end - 256
    elif end != n + 256:
        raise Failure(log + 'Linked extent differs from input\n')
    if com.stat().st_size != (n + 127) // 128 * 128:
        raise Failure(log + 'Unexpected linked size\n')
    with open(com, 'r+b') as f:
        f.truncate(n)


def comopt(*args):
    status, log = run_tool([COMOPT, *args])
    sys.stdout.write(log)
    sys.stdout.flush()
    if status:
        raise Failure('')


def optimize(source, output, mode='-O', profile=None):
    source = Path(source).resolve()
    input_size = source.stat().st_size
    tools = m80_dir()
    os.mkdir(output)
    output = Path(output).resolve()
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        for tool in ('M80.COM', 'L80.COM'):
            shutil.copyfile(tools/tool, work/tool)
        comopt(source, work/'BASE.MAC')
        shutil.copyfile(work/'BASE.MAC', output/'BASE.MAC')
        assemble(work, 'BASE', input_size, mode)
        if source.read_bytes() != (work/'BASE.COM').read_bytes():
            raise Failure('%s %s differ\n' % (source, work/'BASE.COM'))
        shutil.copyfile(work/'BASE.COM', output/'BASE.COM')
        comopt(mode, *(['-g:%s' % Path(profile).resolve()] if profile else []),
               work/'BASE.MAC', work/'FAST.MAC')
        shutil.copyfile(work/'FAST.MAC', output/'FAST.MAC')
        assemble(work, 'FAST', input_size, mode)
        shutil.copyfile(work/'FAST.COM', output/'FAST.COM')


def main(argv):
    mode = '-O'
    if argv[:1] in (['-O2'], ['-O3']):
        mode = argv[0]
        argv = argv[1:]
    profile = None
    if mode == '-O3' and argv and argv[0].startswith('-g:') and argv[0][3:]:
        profile = argv[0][3:]
        argv = argv[1:]
    if len(argv) != 2:
        sys.stderr.write('usage: %s [-O2|-O3 [-g:profile.csv]] input.com new-output-directory\n' % Path(sys.argv[0]).name)
        return 1
    try:
        optimize(argv[0], argv[1], mode, profile)
    except Failure as e:
        sys.stderr.write(str(e))
        return 1
    except OSError as e:
        sys.stderr.write('%s\n' % e)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
