#!/usr/bin/env bash
# lean_next.sh [LANE]      Chooses what this machine builds next (see .github/workflows/lean-lanes.yml):
# first LANE, then any lane that waits and was pushed in the last twelve hours, in the order of incoming/ORDER, and
# among equals the one that waits longest (incoming/SINCE). What is built are always the newest files of the lane.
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
  # A lane with a limit of its own (a line `# limit SECONDS` in check.txt) needs a machine with enough time left.
  local limit; limit=$(sed -nE 's/^# limit ([0-9]{2,5})$/\1/p' "incoming/$1/check.txt" | head -n 1)
  if [[ -n $limit ]] && ((now - BORN + limit + 5400 > 20700)); then return 1; fi
  state=$(git rev-parse "HEAD:incoming/$1") || return 1
  state=$1-${state:0:12}
  ! grep -qxE "(lane|claim)-$state" <<< "$names"
}

rank() { # LANE; the first line of incoming/ORDER with a name or pattern that fits, and the time since when the lane waits
  local i=0 name names since
  while read -ra names; do
    if [[ -z ${names[*]} || ${names[0]} == '#'* ]]; then continue; fi
    i=$((i + 1))
    # shellcheck disable=SC2053 # a pattern
    for name in "${names[@]}"; do if [[ $1 == $name ]]; then break 2; fi; done
  done < <(cat incoming/ORDER; echo '*')
  since=$(awk -v l="$1" '$1 == l {print $2}' incoming/SINCE 2> /dev/null)
  echo "$i ${since:-9999}"
}

lane=''
if [[ -n ${1:-} ]]; then waits "$1" && lane=$1; fi
if [[ -z $lane ]] && ! grep -qx unknown <<< "$names" && ((now - BORN < 14400)); then
  while read -r _ _ l; do
    pushed=$(sed -nE '1s/^# [a-z0-9-]+, ([0-9-]+T[0-9:]+Z): .*/\1/p' "incoming/$l/check.txt" 2> /dev/null)
    [[ -n $pushed ]] && ((now - $(date -d "$pushed" +%s) < 43200)) && waits "$l" && { lane=$l; break; }
  done < <(find incoming -mindepth 1 -maxdepth 1 -type d -printf '%f\n' | while read -r l; do echo "$(rank "$l") $l"; done | sort -k1,1n -k2,2)
fi
if [[ -z $lane ]]; then echo "no lane waits"; echo "DONE=yes" >> "$GITHUB_ENV"; exit 0; fi

# Modules of the library that the lane needs. Without any the library is not unpacked.
library=$(cd "incoming/$lane" && comm -13 <(find GroupApproximation -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort -u) \
  <({ grep -rhoE '^(public )?(meta )?import +GroupApproximation[A-Za-z0-9_.]*' --include='*.lean' . | sed 's/.*import *//'; awk '!/^#/ && NF {print $1}' check.txt; } | sort -u))
echo "next: $state, modules of the library: ${library:-none}"
echo "$state, run $GITHUB_RUN_ID" > "$RUNNER_TEMP/claim.txt"
{ echo "lane=$lane"; echo "state=$state"; if [[ -n $library ]]; then echo "library=yes"; fi; } >> "$GITHUB_OUTPUT"
