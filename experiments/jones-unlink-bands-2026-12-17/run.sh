#!/bin/bash
# run.sh SECONDS "N:DEPTH ..." is not possible with the argument filter, so: run.sh SECONDS N DEPTH [N DEPTH ...]
set -u
g++ -O3 -march=native -fopenmp -std=c++20 -o ./bands bands.cpp || exit 1
SECS=${1:-120}; shift
while [ $# -ge 2 ]; do ./bands $1 $2 $SECS || exit 1; shift 2; done
