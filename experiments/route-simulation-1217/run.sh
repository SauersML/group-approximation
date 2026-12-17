#!/bin/bash
# run.sh test                      compile, compare with the definitions, time single runs, look at the width of the strip
# run.sh first                     200 maps in the wide strip, for the height of the box of 2019
# run.sh full [PART PARTS]         main run, control, large box, start from a line; or only one part of the tasks
# run.sh box FIRSTDIR [PART PARTS] box of 2019; FIRSTDIR holds the results of "first"
# Results: one file for each task in $OUT (default: out). Tasks with a result are not done again.
# MINUTES (default 100000): no task is started later than this.
set -u
export LC_ALL=C OUT="${OUT:-$PWD/out}"
cd "$(dirname "$0")" || exit 1
mkdir -p "$OUT"
export WORK="$(mktemp -d)"
g++ -O3 -march=native -std=c++17 -Wall routes.cpp -o "$WORK/routes" || exit 1
export END=$(( $(date +%s) + 60 * ${MINUTES:-100000} ))
one() {
  name=$(printf '%s' "$1" | cut -f1); cmd=$(printf '%s' "$1" | cut -f3)
  [ -s "$OUT/$name.txt.gz" ] && exit 0
  [ "$(date +%s)" -gt "$END" ] && exit 0
  cd "$WORK" || exit 1
  if bash -o pipefail -c "$cmd" > "$name.part"; then
    gzip -c "$name.part" > "$OUT/$name.gz.part" && mv "$OUT/$name.gz.part" "$OUT/$name.txt.gz"
  else
    echo "FAILED $name"
  fi
  : > "$name.part"
}
export -f one
work() {                                      # LIST PART PARTS
  awk -v i="$2" -v k="$3" 'NR % k == i % k' "$1" > "$WORK/part"
  cores=$(nproc); free=$(awk '/MemAvailable/ {print int($2 / 1024 * 0.8)}' /proc/meminfo)
  for step in $(awk -F'\t' '{print $4 ($2 > 1000 ? "big" : "small")}' "$WORK/part" | sort -u -V); do   # round by round
    awk -F'\t' -v s="$step" '$4 ($2 > 1000 ? "big" : "small") == s' "$WORK/part" > "$WORK/some"
    [ -s "$WORK/some" ] || continue
    most=$(cut -f2 "$WORK/some" | sort -n | tail -1); p=$(( free / most ))
    [ "$p" -gt "$cores" ] && p=$cores
    [ "$p" -lt 1 ] && p=1
    echo "round $step: $(wc -l < "$WORK/some") tasks of at most $most MB, $p at a time"
    tr '\n' '\0' < "$WORK/some" | xargs -0 -P "$p" -I{} bash -c 'one "$1"' _ {}
  done
  echo "results: $(find "$OUT" -name '*.txt.gz' | wc -l), tasks in this part: $(wc -l < "$WORK/part")"
}
case "${1:-}" in
  test)
    "$WORK/routes" test || exit 1
    echo "$(nproc) cores"; free -g | sed -n 2p
    for r in 64 256 1024 4096 8192 16384; do  # run numbers from 900000 on are not used in the evaluation
      s=$(date +%s.%N); "$WORK/routes" $r 1 900000 > "$WORK/t.txt"; e=$(date +%s.%N)
      echo "r=$r: $(echo "$e $s" | awk '{printf "%.2f", $1 - $2}') s"
    done
    seq 0 3 | xargs -P 4 -I{} sh -c '"$WORK/routes" 256 500 $((910000 + 500 * {})) 2 0 > "$WORK/w{}.txt"'
    cat "$WORK"/w?.txt | awk 'NF == 8 {n[$3]++; if (min[$3] == "" || $7 < min[$3]) min[$3] = $7} END {for (k in n) print k ": " n[k] " maps with r = 256, half-width 101, smallest clearance " min[k]}' ;;
  first) python3 tasks.py first > "$WORK/list" && work "$WORK/list" 1 1 ;;
  full) python3 tasks.py full > "$WORK/list" && work "$WORK/list" "${2:-1}" "${3:-1}" ;;
  box) python3 tasks.py box "$2"/first-*.txt.gz > "$WORK/list" && work "$WORK/list" "${3:-1}" "${4:-1}" ;;
  *) sed -n '2,8p' "$0"; exit 2 ;;
esac
