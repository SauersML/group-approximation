#!/bin/bash
# usage: run.sh R SAMPLES FLOWSAMPLES CHARGE     R = steps in the radius of the disc, a multiple of 400
set -eu
R=$1; S=$2; Q=$3; C=$4
out=${OUT:-$PWD}; p=$(nproc)
here=$(cd "$(dirname "$0")" && pwd); w=$(mktemp -d); cd "$w"
gcc -O3 -march=native -o cop "$here/cop.c" -lm
NS="0 1 2 3 4 5 6 7 8 10 12 14 17 20 25 30"
times() { if [ "$1" -le 3 ]; then echo 5; elif [ "$1" -le 8 ]; then echo 2; else echo 1; fi; }
echo "== law of V in the large annulus on two grids, start of the iteration"
for g in $((R / 2)) "$R"; do
  for n in 20 17 14 12 10 8 7 6 5 4 3 2 1 0; do echo "$g $n $Q 64 $((g + n)) $C"; done \
    | xargs -P "$p" -L 1 ./cop flow > "flow$g.txt"
  sort -t= -k3 -n "flow$g.txt" | tee "$out/flow$g.txt"
done
echo "seconds: $SECONDS"
for n in $(echo $NS | tr ' ' '\n' | sort -rn); do echo "$R $n $((S * $(times "$n"))) $((7 * R + n)) $C box$n.bin"; done \
  | xargs -P "$p" -L 1 ./cop sample
echo "== boxes done, seconds: $SECONDS"
files=""; for n in $NS; do files="$files box$n.bin"; done
for v in 0 2 4 8 16 32 64; do echo "$v"; done \
  | xargs -P "$p" -I V sh -c "./cop iterate 1 V 10,17,30 flow$((R / 2)).txt flow$R.txt $files > it-V.txt"
sed '/^start/,$d' it-0.txt
for v in 0 2 4 8 16 32 64; do sed -n '/^start/,$p' "it-$v.txt"; echo; done | tee "$out/iterate.txt"
tar czf "$out/boxes.tgz" box*.bin
echo "seconds: $SECONDS"
