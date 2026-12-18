#!/bin/sh
# three_cycles.sh GRAPH... : compiles and runs the given graphs (all five without an argument); one core, 3 s each for 0 and 1, about 30 s and 750 MB each for 2 to 4
cd "$(dirname "$0")" || exit 1
clang -O3 -o three_cycles three_cycles.c || exit 1
[ $# = 0 ] && set -- 0 1 2 3 4
for g in "$@"; do nice -n 19 ./three_cycles "$g"; done
