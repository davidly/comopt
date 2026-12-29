#!/bin/sh
# Optimize a CP/M-80 COM file; see optimize.py, which takes the same arguments.
# usage: ./optimize.sh [-O2|-O3 [-g:profile.csv]] input.com new-output-directory
exec python3 "$(dirname "$0")/optimize.py" "$@"
