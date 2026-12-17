#!/bin/sh
# twist_all.sh : all cases of twist.c, one after the other, a few seconds in all
cd "$(dirname "$0")" || exit 1
clang -O2 -o twist twist.c -lm || exit 1
for m in 0 1; do
  for p in 0 1 2 3; do
    for r in 2 3 4; do
      nice -n 19 ./twist $r $m $p 0.03 40 1000
    done
  done
done
