#!/usr/bin/env bash
# kernel_audit.sh [SCRIPT]   runs scripts/Audit.lean, or another script that reads the
# compiled library, and watches the memory. If the machine runs out of memory, the whole
# log of the job is lost with it, so the script is ended before that happens. At the end it
# adds up what the parts of the audit have only counted, and compares with what was counted
# last (scripts/Audit/counts.txt, scripts/Audit/repeated.txt). That never fails the run.
set -euo pipefail
LEAN_PATH=$(lake env printenv LEAN_PATH); export LEAN_PATH
log=$(mktemp)
exec 3> >(tee "$log"); tee=$!
stdbuf -oL lean "${1:-scripts/Audit.lean}" >&3 2>&1 &
audit=$!
exec 3>&-
(
  n=0
  while sleep 5; do
    left=$(awk '/MemAvailable/ { print int($2 / 1024) }' /proc/meminfo)
    ((n++ % 12)) || echo "$(date +%T) memory left: $left MB"
    if ((left < 700)); then
      echo "::error::${1:-the kernel audit} needs more memory than this machine has"
      kill "$audit"
    fi
  done
) &
watch=$! code=0
wait "$audit" || code=$?
kill "$watch" || true
wait "$tee" || true   # only then is the log complete
awk '/ on advertised results; / { all[$2] += $3; bad[$2] += $6 }
  END { for (t in all) { u = t; sub(/:$/, "", u); print "whole library, " u " " all[t] " findings, " bad[t] " of them on advertised results" } }' "$log" |
  LC_ALL=C sort | tee "$log.sums"
if [[ -s $log.sums ]]; then
  awk 'NR == FNR { if ($1 == "date") date = $2; else last[$1] = $2; next }
    { t = $3; n = $4
      if (!(t in last)) print t " has no number in scripts/Audit/counts.txt yet"
      else if (n > 1.1 * last[t]) print "NOTE: " t " has grown by more than a tenth since " date ": from " last[t] " to " n }
  ' scripts/Audit/counts.txt "$log.sums"
  sed -n 's/^.*repeated statement: //p' "$log" | LC_ALL=C sort > "$log.twins"
  echo "advertised results with a twin: $(wc -l < "$log.twins")"
  LC_ALL=C sort scripts/Audit/repeated.txt | LC_ALL=C comm -13 - "$log.twins" | sed 's/^/NOTE: new since the last count: /'
fi
exit "$code"
