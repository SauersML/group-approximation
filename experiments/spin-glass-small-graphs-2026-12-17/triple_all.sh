#!/bin/sh
cd "$(dirname "$0")" || exit 1
clang -O2 -o triple triple.c -lm || exit 1
for b in 0.2 0.05 0.01; do nice -n 15 ./triple 3 $b 100; done
for b in 0.2 0.05 0.01; do nice -n 15 ./triple 4 $b 100; done
for b in 0.2 0.05; do nice -n 15 ./triple 5 $b 20; done
