#!/bin/sh
# grid_all.sh : grid.c for the three graphs, then the control with exponents below 1; one core, some seconds
cd "$(dirname "$0")" || exit 1
clang -O3 -o grid grid.c -lm || exit 1
for g in 0 1 2; do nice -n 19 ./grid $g; done
echo "powers of |g|:"
for q in 1 1.5 2 3 4 6; do for g in 0 1 2; do nice -n 19 ./grid $g 1 $q; done; done
echo "control:"
for g in 0 1 2; do nice -n 19 ./grid $g 0.4; done
nice -n 19 ./grid 1 0.7
nice -n 19 ./grid 1 0.9
