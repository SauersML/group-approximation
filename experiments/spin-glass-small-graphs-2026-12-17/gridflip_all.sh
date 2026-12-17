#!/bin/sh
# gridflip_all.sh : gridflip.c for the three graphs and for few random steps, each followed by its control; one core, under a minute
cd "$(dirname "$0")" || exit 1
clang -O3 -o gridflip gridflip.c -lm || exit 1
for g in 0 1 2; do nice -n 19 ./gridflip $g; nice -n 19 ./gridflip $g ctl; done
for k in 4 5 6 8; do nice -n 19 ./gridflip 9 3 $k 2000000; done
for k in 5 6 7 9; do nice -n 19 ./gridflip 9 4 $k 2000000; done
for k in 6 7 9; do nice -n 19 ./gridflip 9 5 $k 500000; done
nice -n 19 ./gridflip 9 3 5 500000 ctl
nice -n 19 ./gridflip 9 4 6 500000 ctl
for q in fair abs; do
  for k in 4 5 6 8 11; do nice -n 19 ./gridflip 9 3 $k 2000000 $q; done
  for k in 5 6 7 9 12; do nice -n 19 ./gridflip 9 4 $k 2000000 $q; done
  for k in 6 7 9 12; do nice -n 19 ./gridflip 9 5 $k 500000 $q; done
done
