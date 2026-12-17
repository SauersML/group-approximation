#!/bin/sh
# dyson_nodes.sh : the identity (L=) with 12, 18 and 26 nodes; the difference must shrink if it is only the quadrature
cd "$(dirname "$0")" || exit 1
for q in 12 18 26; do
  clang -O2 -DQ=$q -o dyson_q dyson_check.c -lm || exit 1
  echo "nodes $q"
  nice -n 19 ./dyson_q 4 1 0.05 | sed -n 2p
done
