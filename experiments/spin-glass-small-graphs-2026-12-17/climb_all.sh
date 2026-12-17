#!/bin/sh
# 4 and 5 points only; one process after the other
cd "$(dirname "$0")" || exit 1
for b in 0.3 0.15 0.05 0.01 0.001; do
  nice -n 15 ./climb 4 $b 300
done
for b in 0.3 0.15 0.05 0.01; do
  nice -n 15 ./climb 5 $b 40
done
