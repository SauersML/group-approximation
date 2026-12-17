#!/usr/bin/env bash
# lean_next.sh [LANE]      Chooses what this machine builds next (see .github/workflows/lean-lanes.yml):
# first LANE, then any lane that was pushed in the last three hours and waits, in the order of incoming/ORDER.
# Takes the newest main. Writes lane, state and library to $GITHUB_OUTPUT; without a lane there is nothing to do.
set -uo pipefail
git fetch -q --depth 1 origin main && git reset -q --hard FETCH_HEAD || echo "main could not be fetched, the older state stays"
now=$(date +%s); BORN=${BORN:-$now}; echo "BORN=$BORN" >> "$GITHUB_ENV"
# What is done or taken already: artifacts with the names lane-LANE-STATE (a log) and claim-LANE-STATE
# (a machine has begun with it). A claim without a log is worth nothing after 90 minutes.
names=$(for page in 1 2 3; do
  gh api "repos/$GITHUB_REPOSITORY/actions/artifacts?per_page=100&page=$page" \
    --jq '.artifacts[] | select((.name | startswith("lane-")) or ((.name | startswith("claim-")) and (.created_at | fromdateiso8601) > now - 5400)) | .name' || echo unknown
done)

waits() { # LANE; are there files that nobody has built or taken in their present state?
  [[ $1 =~ ^[a-z0-9-]+$ && -f incoming/$1/check.txt ]] || return 1
  if grep -qxF "$1" incoming/PAUSED; then return 1; fi
  state=$(git rev-parse "HEAD:incoming/$1") || return 1
  state=$1-${state:0:12}
  ! grep -qxE "(lane|claim)-$state" <<< "$names"
}

rank() { # LANE; the place of the first name or pattern in incoming/ORDER that fits
  local i=0 name
  while read -r name; do
    if [[ -z $name || $name == '#'* ]]; then continue; fi
    i=$((i + 1))
    # shellcheck disable=SC2053 # a pattern
    if [[ $1 == $name ]]; then break; fi
  done < <(cat incoming/ORDER; echo '*')
  echo "$i"
}

lane=''
if [[ -n ${1:-} ]]; then waits "$1" && lane=$1; fi
if [[ -z $lane ]] && ! grep -qx unknown <<< "$names" && ((now - BORN < 14400)); then
  while read -r _ _ l; do
    pushed=$(sed -nE '1s/^# [a-z0-9-]+, ([0-9-]+T[0-9:]+Z): .*/\1/p' "incoming/$l/check.txt" 2> /dev/null)
    [[ -n $pushed ]] && ((now - $(date -d "$pushed" +%s) < 10800)) && waits "$l" && { lane=$l; break; }
  done < <(find incoming -mindepth 1 -maxdepth 1 -type d -printf '%f\n' | while read -r l; do echo "$(rank "$l") $RANDOM $l"; done | sort -k1,1n -k2,2n)
fi
if [[ -z $lane ]]; then echo "no lane waits"; echo "DONE=yes" >> "$GITHUB_ENV"; exit 0; fi

# Modules of the library that the lane needs. Without any the library is not unpacked.
library=$(cd "incoming/$lane" && comm -13 <(find GroupApproximation -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort -u) \
  <({ grep -rhoE '^(public )?(meta )?import +GroupApproximation[A-Za-z0-9_.]*' --include='*.lean' . | sed 's/.*import *//'; awk '!/^#/ && NF {print $1}' check.txt; } | sort -u))
echo "next: $state, modules of the library: ${library:-none}"
echo "$state, run $GITHUB_RUN_ID" > "$RUNNER_TEMP/claim.txt"
{ echo "lane=$lane"; echo "state=$state"; if [[ -n $library ]]; then echo "library=yes"; fi; } >> "$GITHUB_OUTPUT"
