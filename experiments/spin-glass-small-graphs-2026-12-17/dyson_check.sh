#!/bin/sh
# dyson_check.sh : a few strengths, one after the other, some seconds
cd "$(dirname "$0")" || exit 1
clang -O2 -o dyson_check dyson_check.c -lm || exit 1
nice -n 19 ./dyson_check 1 0.7 0.05
nice -n 19 ./dyson_check 4 1 0.05
nice -n 19 ./dyson_check 9 1 0.02
