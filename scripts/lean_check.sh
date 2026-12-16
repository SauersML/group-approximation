#!/usr/bin/env bash
# lean_check.sh look | build      Lean files that wait in incoming/LANE/ (see incoming/README.md).
# incoming/LANE/GroupApproximation/... holds the files with their final paths, and
# incoming/LANE/check.txt names the modules to build, each with the theorems whose
# axioms are printed. The files are laid over this checkout of main, built with the
# settings of main, and taken away again. Nothing is written to the repository: the
# logs go to $OUT/LANE.txt, and $STATE lists the folders that have been built as they
# are, so each state is built once. Small lanes come first.
set -uo pipefail
OUT=${OUT:?} STATE=${STATE:?} LIMIT=${LIMIT:-5400} ROUND=${ROUND:-2700}
mkdir -p "$OUT" "$(dirname "$STATE")"; touch "$STATE"
clock() { printf '%(%s)T' -1; }

todo() { # LANE TREE of every folder that has not been built in this state
  local d lane tree
  for d in incoming/*/; do
    lane=${d#incoming/}; lane=${lane%/}
    [[ $lane =~ ^[a-z0-9-]+$ && -f incoming/$lane/check.txt ]] || continue
    tree=$(git rev-parse "HEAD:incoming/$lane") || continue
    grep -qxF "$lane $tree" "$STATE" || echo "$(find "incoming/$lane" -name '*.lean' | wc -l) $lane $tree"
  done | sort -n | cut -d' ' -f2-
}

if [[ ${1:-} == look ]]; then
  if [[ -n $(todo) ]]; then echo "work=yes"; else echo "work=no"; fi
  exit
fi

# The modules that the build did not finish: those that Lake reports as failed and
# all that import one of them. Their axioms are not printed.
unfinished() {
  local bad more
  bad=$(sed -nE -e 's/^✖ \[[0-9/]+\] [A-Za-z]+ ([^ :]+).*/\1/p' -e 's/^- ([A-Za-z0-9_.]+).*/\1/p' "$tmp/full.log" | sort -u)
  while [[ -n $bad ]]; do
    more=$(grep -rlE --include='*.lean' "^(public )?import ($(paste -sd'|' - <<< "$bad"))[[:space:]]*$" GroupApproximation |
      sed 's/\.lean$//; s#/#.#g')
    more=$(printf '%s\n%s\n' "$bad" "$more" | sed '/^$/d' | sort -u)
    [[ $more == "$bad" ]] && break
    bad=$more
  done
  echo "$bad"
}

axioms() { # EXIT-CODE
  local mod thm bad=''
  if (($1)); then
    bad=$(unfinished)
    [[ $1 == 1 && -n $bad ]] || { echo "not checked: the build stopped early"; return; }
  fi
  tr -d '\r' < "$list" | awk '!/^#/ {for (i = 2; i <= NF; i++) print $1, $i}' | while read -r mod thm; do
    if grep -qxF "$mod" <<< "$bad"; then echo "$thm: not checked, $mod is not built"
    else
      printf 'import %s\n#print axioms %s\n' "$mod" "$thm" > "$tmp/Ax.lean"
      lake env lean "$tmp/Ax.lean" < /dev/null
    fi
  done
}

# The build log without the lines on finished or older modules and without the axiom
# reports that passed.
messages() {
  awk '/^(✔|ℹ|⚠|✖) \[/ {skip = / Replayed /} /^(Some required|Build completed|error: |stopped after)/ {skip = 0} !skip' "$tmp/full.log" |
    awk '/^(info|warning|error|- |✔|ℹ|⚠|✖|Some required|Build completed|stopped after)/ {skip = 0} /^info: .*depends on axioms: / {skip = 1} !skip' |
    grep -vE '^(✔|ℹ|trace: |⚠ \[[0-9/]+\] Replayed)'
}

build() { # LANE TREE SECONDS
  local lane=$1 tree=$2 limit=$3 start code bad='' mods mod f
  list=incoming/$lane/check.txt; start=$(clock)
  mapfile -t mods < <(tr -d '\r' < "$list" | awk '!/^#/ && NF {print $1}' | sort -u)
  mapfile -t files < <(cd "incoming/$lane" && find GroupApproximation -name '*.lean' | sort)
  for f in "${files[@]}"; do
    [[ $f =~ ^GroupApproximation(/[A-Za-z0-9_]+)+\.lean$ ]] || bad+=" $f"
    mkdir -p "$(dirname "$f")"; cp "incoming/$lane/$f" "$f"
  done
  for mod in "${mods[@]}"; do
    [[ $mod =~ ^GroupApproximation(\.[A-Za-z0-9_]+)*$ && -f ${mod//.//}.lean ]] || bad+=" $mod"
  done
  if [[ -n $bad || ${#mods[@]} == 0 ]]; then echo "error: not a module or a file of this lane:$bad" > "$tmp/full.log"; code=1
  else timeout -k 30 "$limit" lake build "${mods[@]}" > "$tmp/full.log" 2>&1 < /dev/null; code=$?; fi
  ((code == 124 || code == 137)) && echo "stopped after $limit seconds" >> "$tmp/full.log"
  axioms "$code" > "$tmp/axioms.log" 2>&1
  { echo "sha $(git rev-parse HEAD)"; echo "exit $code"; echo "seconds $(($(clock) - start))"
    echo "errors $(grep -c '^error: ' "$tmp/full.log")  sorries $(grep -c 'declaration uses' "$tmp/full.log")"
    echo "folder incoming/$lane, state $tree"
    echo; messages | head -c 400000
    if [[ -s $tmp/axioms.log ]]; then echo "--- axioms"; cat "$tmp/axioms.log"; fi
    grep -HnwE 'sorry|admit|native_decide|unsafe|axiom|implemented_by|warningAsError|maxHeartbeats|maxRecDepth' "${files[@]}" > "$tmp/source.log" /dev/null
    if [[ -s $tmp/source.log ]]; then echo "--- lines that the source check of main looks at"; cat "$tmp/source.log"; fi
    if ((code)); then echo "--- modules that failed"; sed -nE 's/^✖ \[[0-9/]+\] [A-Za-z]+ ([^ :]+).*/\1/p' "$tmp/full.log" | sort -u; fi
  } > "$OUT/$lane.txt"
  echo "$lane $tree" >> "$STATE"
  echo "== $lane: $(sed -n 2,4p "$OUT/$lane.txt" | tr '\n' ' ')"
  # Back to main: changed files are restored, new ones are moved out of the tree.
  git checkout -q -- GroupApproximation GroupApproximation.lean
  for f in "${files[@]}"; do
    git ls-files --error-unmatch "$f" > /dev/null 2>&1 || { mkdir -p "$tmp/done/$lane/$(dirname "$f")"; mv "$f" "$tmp/done/$lane/$f"; }
  done
}

tmp=$(mktemp -d); born=$(clock); n=0
while read -r lane tree; do
  used=$(($(clock) - born))
  # After the first lanes the logs should go out; the rest is built by the next run.
  ((n > 0 && used > ROUND)) && { echo "left for the next run: $lane"; continue; }
  build "$lane" "$tree" "$LIMIT"; n=$((n + 1))
done < <(todo)
tail -n 500 "$STATE" > "$tmp/state" && cp "$tmp/state" "$STATE"; cp "$STATE" "$OUT/state"
echo "lanes built: $n"
