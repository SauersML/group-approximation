#!/bin/bash
# The finer run of cert.c, with the parameters named in README.md.
# Success needs all three: both "outside" ratios below 1, "CLOSED",
# and "max f/fs" visibly below 1.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
gcc -O3 -march=native -fopenmp -DETA=0.0005 -DDL=0.0167 -DNX=120 -DNR=200 \
    -DNH=128 -DJM=1000 -DJMAX=2400 -o "$work/cert" cert.c -lm
"$work/cert" 1.005 100 "${1:-120}"
