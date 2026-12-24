#!/bin/sh
set -eu
cd "$(dirname "$0")"
exec g++ -std=c++17 -O2 -Wall -Wextra -pedantic comopt.cxx -o comopt
