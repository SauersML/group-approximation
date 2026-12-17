#!/bin/bash
# run.sh test                      compile, compare with the definitions, time single runs, look at the width of the strip
# run.sh first                     200 maps in the wide strip, for the height of the box of 2019
# run.sh full [PART PARTS]         main run, control, large box, start from a line; or only one part of the tasks
# run.sh box [PART PARTS]          box of 2019; does "first" before, if its results are not there
# run.sh now [PART PARTS]          start from a line first, then control and box of 2019 round by round
#
# Results: one file for each task in $OUT (default: out). It appears only when the task has ended without an error,
# complete and under its final name. A task that was cut off leaves nothing there and is done again from its first map.
# Tasks with a result are not done again, so the same call can be repeated until nothing is left.
# Parts: with the same PARTS, different PART have no task in common. Every task has its own maps, and every map its own
# number, from which its random numbers are made; so the result does not depend on the parts. The exception is "first":
# "box" and "now" do it in every part, if its results are not there. To save that, call "first" once before the parts.
# MINUTES (default 100000): the script ends by itself before this time. No task is started that would probably not end
# in time, and whatever still runs two minutes before the end is stopped.
# CORES, MEMORY (in MB): limits, if the machine is shared.
set -u
export LC_ALL=C OUT="${OUT:-$PWD/out}"
cd "$(dirname "$0")" || exit 1
mkdir -p "$OUT"
export WORK="$(mktemp -d)"
export LAST=$(( $(date +%s) + 60 * ${MINUTES:-100000} - 120 ))
g++ -O3 -march=native -std=c++17 -Wall routes.cpp -o "$WORK/routes" || exit 1
one() {
  name=$(printf '%s' "$1" | cut -f1); cmd=$(printf '%s' "$1" | cut -f3)
  [ -s "$OUT/$name.txt.gz" ] && exit 0
  start=$(date +%s); long=$(cat "$WORK"/seconds.* 2>/dev/null | sort -n | tail -1)
  [ $(( start + ${long:-600} * 5 / 4 + 10 )) -gt "$LAST" ] && exit 0
  cd "$WORK" || exit 1
  if timeout -k 10 $(( LAST - start )) bash -o pipefail -c "$cmd" > "$name.part"; then
    mine="$OUT/$name.$(basename "$WORK").part"
    gzip -c "$name.part" > "$mine" && mv "$mine" "$OUT/$name.txt.gz"
    echo $(( $(date +%s) - start )) > "seconds.$name"
  else
    echo "NOT FINISHED, to be done again: $name"
  fi
  : > "$name.part"
}
export -f one
work() {                                      # LIST PART PARTS
  awk -v i="$2" -v k="$3" 'NR % k == i % k' "$1" > "$WORK/part"
  cores=${CORES:-$(nproc)}; free=${MEMORY:-$(awk '/MemAvailable/ {print int($2 / 1024 * 0.8)}' /proc/meminfo)}
  for step in $(awk -F'\t' '{print $4 ($2 > 1000 ? "big" : "small")}' "$WORK/part" | sort -u -V); do   # round by round
    awk -F'\t' -v s="$step" '$4 ($2 > 1000 ? "big" : "small") == s' "$WORK/part" > "$WORK/some"
    [ -s "$WORK/some" ] || continue
    most=$(cut -f2 "$WORK/some" | sort -n | tail -1); p=$(( free / most ))
    [ "$p" -gt "$cores" ] && p=$cores
    [ "$p" -lt 1 ] && p=1
    echo "round $step: $(wc -l < "$WORK/some") tasks of at most $most MB, $p at a time"
    tr '\n' '\0' < "$WORK/some" | xargs -0 -P "$p" -I{} bash -c 'one "$1"' _ {}
  done
  left=0
  while IFS=$'\t' read -r name rest; do [ -s "$OUT/$name.txt.gz" ] || left=$(( left + 1 )); done < "$WORK/part"
  echo "part $2 of $3: $(wc -l < "$WORK/part") tasks, $left left; longest task $(cat "$WORK"/seconds.* 2>/dev/null | sort -n | tail -1) s"
}
first() {                                     # the box needs all of these results, otherwise its height would be another one
  python3 tasks.py first > "$WORK/list" || exit 1
  work "$WORK/list" 1 1
  [ "$left" -eq 0 ] || { echo "\"first\" is not complete, nothing else was started; call again"; exit 0; }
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
  first) first ;;
  full) python3 tasks.py full > "$WORK/list" && work "$WORK/list" "${2:-1}" "${3:-1}" ;;
  box) first; python3 tasks.py box "$OUT"/first-*.txt.gz > "$WORK/list" && work "$WORK/list" "${2:-1}" "${3:-1}" ;;
  now) first; python3 tasks.py box "$OUT"/first-*.txt.gz > "$WORK/list2" && python3 tasks.py full >> "$WORK/list2" &&
    awk -F'\t' -v OFS='\t' '/^line/ {$4 = 0} /^(line|control|box)/' "$WORK/list2" | sort -t "$(printf '\t')" -s -k4,4n > "$WORK/list" && work "$WORK/list" "${2:-1}" "${3:-1}" ;;
  *) sed -n '2,17p' "$0"; exit 2 ;;
esac
