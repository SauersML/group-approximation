#!/bin/sh
cd "$(dirname "$0")" || exit 1
clang -O2 -o walk walk.c -lm || exit 1
for r in 1 2 3; do
  for b in 0.1 0.01; do nice -n 19 ./walk $r $b 200 1000; done
done
nice -n 19 ./walk 4 0.05 40 1000
