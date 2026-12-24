#!/bin/bash
# Reassemble a listing before trusting the optimized version. M80 and L80
# see only short uppercase CP/M names in a fresh scratch directory.
set -euo pipefail
mode=-O
if [[ ${1-} == -O2 ]]; then mode=-O2; shift; fi
if [[ $# != 2 ]]; then
    echo "usage: $0 [-O2] input.com new-output-directory" >&2
    exit 1
fi
here=$(cd "$(dirname "$0")" && pwd)
tools=${M80_DIR:-"$HOME/github/cpm_compilers/m80"}
input=$(realpath "$1")
mkdir -- "$2"
out=$(realpath "$2")
tmp=$(mktemp -d)
trap 'rm -f -- "$tmp"/{M80.COM,L80.COM,BASE.MAC,BASE.REL,BASE.COM,FAST.MAC,FAST.REL,FAST.COM,log}; rmdir -- "$tmp"' EXIT
cp "$tools"/{M80,L80}.COM "$tmp/"
cd "$tmp"
assemble() {
    local name=$1
    ntvcm -c M80 "=$name.MAC" /X /O /Z >log 2>&1 &&
        grep -qi "No Fatal error" log && test -s "$name.REL" ||
        { cat log >&2; exit 1; }
    ntvcm -c L80 "$name,$name/N/E" >log 2>&1 && test -s "$name.COM" ||
        { cat log >&2; exit 1; }
    # L80 fills its final 128-byte disk record with unspecified bytes.
    local n
    n=$(stat -c %s "$input")
    # Check the exact linked extent before discarding record padding.
    local end
    end=$(awk '/^Data[[:space:]]/ {print $3}' log)
    [[ $end =~ ^[0-9A-Fa-f]{4}$ ]] || { cat log >&2; exit 1; }
    if [[ $name == FAST && $mode == -O2 ]] && grep -q '^XEND:' FAST.MAC; then
        (( 16#$end > n+256 )) || exit 1
        n=$((16#$end-256))
    elif (( 16#$end != n+256 )); then
        cat log >&2
        echo "Linked extent differs from input" >&2
        exit 1
    fi
    test "$(stat -c %s "$name.COM")" -eq "$(( (n+127)/128*128 ))" ||
        { cat log >&2; echo "Unexpected linked size" >&2; exit 1; }
    truncate -s "$n" "$name.COM"
}
"$here/comopt" "$input" BASE.MAC
cp BASE.MAC "$out/"
assemble BASE
cmp "$input" BASE.COM
cp BASE.COM "$out/"
"$here/comopt" "$mode" BASE.MAC FAST.MAC
cp FAST.MAC "$out/"
assemble FAST
cp FAST.COM "$out/"
