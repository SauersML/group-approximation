#!/bin/bash
# usage: run.sh R SAMPLES FLOWSAMPLES     R = steps in the radius of the disc, a multiple of 200
set -eu
R=$1; S=$2; Q=$3
out=${OUT:-$PWD}; p=$(nproc)
here=$(cd "$(dirname "$0")" && pwd); w=$(mktemp -d); cd "$w"
gcc -O3 -march=native -o front "$here/front.c" -lm
gcc -O3 -march=native -o cop "$here/cop.c" -lm
NS="1 2 3 4 5 6 7 8 10 12 14 17 20 25 30"
echo "== law of V in the large annulus, start of the iteration"
for n in 20 17 14 12 10 8 7 6 5 4 3 2 1; do echo "$R $n $Q 64 $((R + n))"; done \
  | xargs -P "$p" -L 1 ./front flow > flow.txt
sort -t= -k3 -n flow.txt | tee "$out/flow.txt"; echo "seconds: $SECONDS"
echo "== boxes"
for n in 30 25 20 17 14 12 10 8 7 6 5 4 3 2 1; do echo "$R $n $S $((7 * R + n)) box$n.bin"; done \
  | xargs -P "$p" -L 1 ./cop sample
echo "seconds: $SECONDS"
files=""; for n in $NS; do files="$files box$n.bin"; done
./cop iterate 1 0,2,4,8,16,32,64 flow.txt $files | tee "$out/iterate.txt"
tar czf "$out/boxes.tgz" box*.bin
echo "seconds: $SECONDS"
