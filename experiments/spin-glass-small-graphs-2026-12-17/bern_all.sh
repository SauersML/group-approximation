#!/bin/sh
# bern_all.sh : control first, then every choice of signed steps, up to four; about 15 seconds
cd "$(dirname "$0")" || exit 1
clang -O2 -o bern bern.c || exit 1
echo "control (must show negative coefficients):"
nice -n 19 ./bern 0 4 ctl
echo "the real question:"
for k in 2 3 4; do nice -n 19 ./bern 0 $k; nice -n 19 ./bern 1 $k; done
