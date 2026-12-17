#!/usr/bin/env bash
# kernel_audit.sh [SCRIPT]   runs scripts/Audit.lean, or another script that reads the
# compiled library, and watches the memory. If the machine runs out of memory, the whole
# log of the job is lost with it, so the script is ended before that happens. At the end it
# adds up what the parts of the audit have only counted.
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
  END { for (t in all) print "whole library, " t " " all[t] " findings, " bad[t] " of them on advertised results" }' "$log"
exit "$code"
