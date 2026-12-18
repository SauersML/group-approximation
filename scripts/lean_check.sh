#!/usr/bin/env bash
# lean_check.sh LANE      Builds the Lean files that wait in incoming/LANE/ (see incoming/README.md) on this checkout of main.
# incoming/LANE/GroupApproximation/... holds the files with their final paths, and
# incoming/LANE/check.txt names the modules to build, each with the theorems whose
# axioms are printed. The files are laid over the checkout and built with the settings
# of main. Nothing is written to the repository: the log goes to $OUT/LANE.STATE.txt.
# Warnings are errors, as on main. If the build fails, the unfinished files are built once
# more with warnings allowed, only to show what lies behind them; the exit code, the
# axioms and everything that a landing needs come from the first, strict build.
# Whatever is red then is compiled a third time, file by file and also on top of red files: a proof
# that failed counts as `sorry` there, so one log shows the errors of all layers. This is for reading
# only. Its results lie in a folder of their own and never get into a real build.
set -uo pipefail
[[ ${1:-} =~ ^[a-z0-9-]+$ && -f incoming/$1/check.txt ]] || { echo "usage: lean_check.sh LANE, a folder of incoming/ with a check.txt"; exit 2; }
OUT=${OUT:?} LIMIT=${LIMIT:-5400}
mkdir -p "$OUT"; tmp=$(mktemp -d)
clock() { printf '%(%s)T' -1; }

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

# The unfinished files of the lane once more, with warnings allowed. Runs after the
# axioms were printed, and before the checkout goes back to main.
second() { # LANE SECONDS
  local lane=$1 bad f n=0 code2
  bad=$(unfinished)
  for f in "${files[@]}"; do
    grep -qxF "$(sed 's/\.lean$//; s#/#.#g' <<< "$f")" <<< "$bad" || continue
    # On the line of the last import, so that the line numbers stay as they are.
    awk '{l[NR] = $0} /^(public )?(meta )?import [A-Za-z0-9_.]+[ \t]*$/ {k = NR} END {for (i = 1; i <= NR; i++) print l[i] (i == k ? " set_option warningAsError false" : "")}' "incoming/$lane/$f" > "$f"
    n=$((n + 1))
  done
  ((n)) || return
  mv "$tmp/full.log" "$tmp/strict.log"
  timeout -k 30 "$2" lake build "${mods[@]}" > "$tmp/full.log" 2>&1 < /dev/null
  code2=$?
  echo "--- the $n unfinished files once more, with warnings allowed (exit $code2)"; messages | head -c 300000
  if ((code2)); then third "${DEEP:-900}"; fi
  mv "$tmp/strict.log" "$tmp/full.log"
}

# All layers: the files that are still red or wait for red ones, in the order of their imports.
third() { # SECONDS; uses $bad of second
  local m f g d left path rest deep=$tmp/deep end=$(($(clock) + $1))
  rest=$(for m in $bad; do
    f=${m//.//}; [[ -f $f.lean && ! .lake/build/lib/lean/$f.olean -nt $f.lean ]] && echo "$m"
  done)
  [[ -n $rest ]] || return
  mkdir -p "$deep" .lake/build/lib/lean/GroupApproximation
  cp -rs --remove-destination "$PWD/.lake/build/lib/lean/GroupApproximation" "$deep/" || return
  path=$deep:$(lake env printenv LEAN_PATH)
  cat > "$tmp/Deep.lean" <<'LEAN'
import Lean.Elab.Frontend
open Lean Elab
/-- `FILE MODULE OLEAN`: what `lean -o` does, but the result is also written when the file has errors. -/
unsafe def main (args : List String) : IO UInt32 := do
  let [file, mod, olean] := args | throw (IO.userError "FILE MODULE OLEAN")
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile file) file
  let opts := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
  let mainModuleName := mod.toName
  let setup (stx : HeaderSyntax) : Language.ProcessingT IO
      (Except Language.Lean.HeaderProcessedSnapshot Language.Lean.SetupImportsResult) := do
    return .ok { mainModuleName, isModule := stx.isModule, imports := stx.imports, opts }
  let snap ← Language.Lean.process setup none { inputCtx with }
  let bad ← (Language.toSnapshotTree snap).runAndReport opts false {}
  let some state := Language.Lean.waitForFinalCmdState? snap | return 2
  writeModule state.env olean
  return if bad then 1 else 0
LEAN
  echo "--- all layers: each red file on top of the others, failed proofs count as sorry (for reading only)"
  for m in $(for m in $rest; do echo "$m $m"; imports "$m" | grep -xF "$rest" | sed "s/$/ $m/"; done | tsort); do
    f=${m//.//}; echo "== $m"
    left=$((end - $(clock))); ((left >= 20)) || { echo "no time left for this file and what comes after it"; break; }
    d=$tmp/one/$m; mkdir -p "$d" "$deep/$(dirname "$f")"
    LEAN_PATH=$path timeout -k 10 "$((left < 600 ? left : 600))" lean --run "$tmp/Deep.lean" "$f.lean" "$m" "$d/$(basename "$f").olean" 2>&1 < /dev/null |
      awk '/^[^ ].*: (error|warning|info)(\([^)]*\))?: / {skip = /declaration uses/ || /: info(\([^)]*\))?: /} !skip' | head -c 60000
    for g in "$d"/*; do [[ -f $g ]] && cp --remove-destination "$g" "$deep/$(dirname "$f")/"; done
  done
}
imports() { sed -nE 's/^(public )?(meta )?import +([A-Za-z0-9_.]+).*/\3/p' "${1//.//}.lean"; }

# The build log without the lines on finished or older modules and without the axiom
# reports that passed.
messages() {
  awk '/^(✔|ℹ|⚠|✖) \[/ {skip = / Replayed /} /^(Some required|Build completed|error: |stopped after)/ {skip = 0} !skip' "$tmp/full.log" |
    awk '/^(info|warning|error|- |✔|ℹ|⚠|✖|Some required|Build completed|stopped after)/ {skip = 0} /^info: .*depends on axioms: / {skip = 1} !skip' |
    grep -vE '^(✔|ℹ|trace: |⚠ \[[0-9/]+\] Replayed)'
}

build() { # LANE TREE SECONDS
  local lane=$1 tree=$2 limit=$3 start log code bad='' mods mod f libs
  list=incoming/$lane/check.txt; start=$(clock); log=$OUT/$lane.${tree:0:9}.txt
  mapfile -t mods < <(tr -d '\r' < "$list" | awk '!/^#/ && NF {print $1}' | sort -u)
  mapfile -t files < <(cd "incoming/$lane" && find GroupApproximation -name '*.lean' | sort)
  for f in "${files[@]}"; do
    [[ $f =~ ^GroupApproximation(/[A-Za-z0-9_]+)+\.lean$ ]] || bad+=" $f"
    mkdir -p "$(dirname "$f")"; cp "incoming/$lane/$f" "$f"
  done
  # Also a module of another library of the lakefile that is on main already, such as GrowthGivenExclusion.
  # The workflow checks out only GroupApproximation, so the files of the other library are fetched here.
  for mod in $(printf '%s\n' "${mods[@]%%.*}" | sort -u); do
    if [[ $mod =~ ^[A-Za-z0-9]+$ && ! -e $mod.lean ]]; then git sparse-checkout add "/$mod/" "/$mod.lean"; fi
  done
  libs=$(sed -nE 's/^name = "([A-Za-z0-9]+)"$/\1/p' lakefile.toml | paste -sd'|' -)
  for mod in "${mods[@]}"; do
    [[ $mod =~ ^($libs)(\.[A-Za-z0-9_]+)*$ && -f ${mod//.//}.lean ]] || bad+=" $mod"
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
    if ((code == 1)) && [[ -z $bad ]]; then second "$lane" 1800; fi
    if ((code)); then echo "--- modules that failed"; sed -nE 's/^✖ \[[0-9/]+\] [A-Za-z]+ ([^ :]+).*/\1/p' "$tmp/full.log" | sort -u; fi
  } > "$log"
  echo "== $lane: $(sed -n 2,4p "$log" | tr '\n' ' ')"
  # Back to main for the next lane: changed files are restored, new ones are moved out of the tree.
  git checkout -q -- GroupApproximation GroupApproximation.lean
  for f in "${files[@]}"; do
    git ls-files --error-unmatch "$f" > /dev/null 2>&1 || { mkdir -p "$tmp/done/$(dirname "$f")"; mv "$f" "$tmp/done/$f"; }
  done
}

own=$(sed -nE 's/^# limit ([0-9]{2,5})$/\1/p' "incoming/$1/check.txt" | head -n 1)   # a large lane may name its own limit
build "$1" "$(git rev-parse "HEAD:incoming/$1")" "${own:-$LIMIT}"
