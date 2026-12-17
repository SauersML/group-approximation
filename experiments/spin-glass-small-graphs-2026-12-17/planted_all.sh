#!/bin/sh
# planted_all.sh : 3, 4 and 5 points, about half a minute
cd "$(dirname "$0")" || exit 1
clang -O2 -o planted planted.c -lm || exit 1
nice -n 19 ./planted 3 100 1500
nice -n 19 ./planted 4 60 1500
nice -n 19 ./planted 5 6 700
