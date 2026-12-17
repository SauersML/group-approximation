#!/bin/sh
cd "$(dirname "$0")" || exit 1
clang -O2 -o peredge peredge.c -lm || exit 1
for g in "01 02 12" "01 02 23 13" "02 12 03 13" "02 12 03 13 23" "01 02 12 03 13" "01 02 12 03 13 23"; do
  nice -n 15 ./peredge "$g"
done
