import Lean

/-!
# Which declarations are slow in a kernel check from nothing?

`lake env lean -M 0 --run Slow.lean MODULE THEOREM THEOREM ...`

A normal build checks a file on top of its imports, and there the body of an imported definition is often hidden.
The comparison of a Challenge with a Solution starts from an empty environment that has all bodies. This program
does the same, one declaration after the other, with a limit for each, so that one run shows all slow places.

* `MODULE` is imported with all private data, by the same call as in `leanexport`.
* The constants behind the theorems, and the constants that the comparison always adds, go into an empty environment,
  each after those it needs. Marks without a meaning (`mdata`) are removed, as in the export.
* A check that reaches a limit is stopped, the declaration is added without a check, and the next one follows.

Exit code: 0 if everything was accepted within the limits, 1 if not, 2 for wrong arguments.
-/

open Lean

namespace Slow

/-- Seconds for one declaration. -/
def maxSeconds : Nat := 25

/-- Small allocations for one declaration, a second limit besides the clock. -/
def maxHeartbeats : USize := 4000000000

/-- MB by which the memory may grow during one declaration. -/
def maxGrowth : Nat := 3000

/-- MB for the whole process. Above it a check is stopped as soon as it has taken 300 MB itself. -/
def maxMemory : Nat := 11000

/-- A line with the memory after so many declarations. -/
def lineEvery : Nat := 1000

/-- Declarations that take longer than this many milliseconds are reported at once. -/
def reportFrom : Nat := 1000

/-- The constants that the comparison exports besides the theorems. -/
def always : Array Name :=
  #[`Nat, `String.ofList, `Char.ofNat, `Eq, `Quot, `propext, `Quot.sound, `Classical.choice, `Nat.add, `Nat.sub,
    `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor,
    `Nat.shiftLeft, `Nat.shiftRight, `List, `eagerReduce, `String, `Char, `optParam, `autoParam, `semiOutParam,
    `outParam]

/-- The check that is running, as the watcher sees it. -/
structure Running where
  name : Name
  start : Nat
  token : IO.CancelToken
  /-- The highest memory in MB that the watcher has seen during this check. -/
  peak : IO.Ref Nat

def say (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s
  out.flush

def seconds (ms : Nat) : String :=
  s!"{ms / 1000}.{ms / 100 % 10} s"

/-- Memory of this process in MB, without mapped files. It is 0 on machines without `/proc`. -/
def memory : IO Nat := do
  try
    let text ← IO.FS.readFile "/proc/self/status"
    for line in text.splitOn "\n" do
      if line.startsWith "RssAnon:" then
        let kb := line.toList.foldl (fun (n : Nat) (c : Char) => if c.isDigit then 10 * n + (c.toNat - 48) else n) 0
        return kb / 1024
    return 0
  catch _ =>
    return 0

/-- Runs beside the checks. Stops a check at the limit of time or memory, and says so if it does not stop. -/
partial def watch (current : IO.Ref (Option Running)) (stop : IO.Ref Bool) : IO Unit :=
  go 0 0 0
where
  /-- `last` is the start of the check seen before, `base` the memory at that time, `told` the last message. -/
  go (last base told : Nat) : IO Unit := do
    if ← stop.get then
      return
    IO.sleep 200
    match ← current.get with
    | none => go last base told
    | some c =>
      let mem ← memory
      c.peak.modify (max mem)
      if c.start != last then
        go c.start mem 0
      else
        let s := ((← IO.monoMsNow) - c.start) / 1000
        if s ≥ maxSeconds || mem > base + maxGrowth || (mem > maxMemory && mem > base + 300) then
          unless ← c.token.isSet do
            c.token.set
        -- The limits did not help: end the program with the name, before the machine dies without a word.
        if mem > maxMemory + 3000 || s ≥ 600 then
          say s!"GIVES UP  {s} s  {c.name}  memory {mem} MB, {base} MB at the start"
          IO.Process.exit 1
        if s ≥ told + 10 then
          let what := if s ≥ maxSeconds + 10 then "DOES NOT STOP" else "running"
          say s!"      {what}  {s} s  {c.name}  memory {mem} MB, {base} MB at the start"
          go last base s
        else
          go last base told

/-- The name under which a constant is added: the first type of the block for inductive types, their constructors
and recursors, `Quot` for the four constants of the quotient, and otherwise the constant itself. -/
def block (src : Kernel.Environment) (n : Name) : Name :=
  match src.find? n with
  | some (.inductInfo v) => v.all.headD n
  | some (.ctorInfo v) =>
    match src.find? v.induct with
    | some (.inductInfo w) => w.all.headD v.induct
    | _ => v.induct
  | some (.recInfo v) => v.all.headD n
  | some (.quotInfo _) => `Quot
  | _ => n

def look (src : Kernel.Environment) (n : Name) : IO ConstantInfo :=
  match src.find? n with
  | some c => return c
  | none => throw <| IO.userError s!"there is no constant {n}"

/-- The types of a block, each with its constructors. -/
def typesOf (src : Kernel.Environment) (v : InductiveVal) :
    IO (List (InductiveVal × List ConstantInfo)) :=
  v.all.mapM fun t => do
    match ← look src t with
    | .inductInfo w =>
      let ctors ← w.ctors.mapM (look src)
      return (w, ctors)
    | _ => throw <| IO.userError s!"{t} is not an inductive type"

/-- The constants that a block mentions. -/
def needs (src : Kernel.Environment) (n : Name) : IO (Array Name) := do
  match ← look src n with
  | .quotInfo _ => return #[`Eq]
  | .inductInfo v =>
    let mut r : Array Name := #[]
    for (w, ctors) in ← typesOf src v do
      r := r ++ w.type.getUsedConstants
      for c in ctors do
        r := r ++ c.type.getUsedConstants
    return r
  | c =>
    let r := c.type.getUsedConstants
    match c.value? (allowOpaque := true) with
    | some v => return r ++ v.getUsedConstants
    | none => return r

/-- All blocks that the roots need, every one after those it needs itself. -/
def inOrder (src : Kernel.Environment) (roots : Array Name) : IO (Array Name) := do
  let mut seen : NameHashSet := {}
  let mut out : Array Name := #[]
  let mut stack : Array (Name × Bool) := roots.reverse.map fun n => (block src n, false)
  while !stack.isEmpty do
    let (n, ready) := stack.back!
    stack := stack.pop
    if ready then
      out := out.push n
    else if !seen.contains n then
      seen := seen.insert n
      stack := stack.push (n, true)
      for k in ← needs src n do
        unless seen.contains k do
          let b := block src k
          unless seen.contains b do
            stack := stack.push (b, false)
  return out

/-- The expression without `mdata`. Every round removes the outermost marks and keeps shared parts shared. -/
partial def clean (e : Expr) : Expr :=
  if (e.find? Expr.isMData).isSome then
    clean <| e.replace fun
      | .mdata _ b => some b
      | _ => none
  else
    e

def declaration (src : Kernel.Environment) (n : Name) : IO Declaration := do
  match ← look src n with
  | .axiomInfo v => return .axiomDecl { v with type := clean v.type }
  | .defnInfo v => return .defnDecl { v with type := clean v.type, value := clean v.value }
  | .thmInfo v => return .thmDecl { v with type := clean v.type, value := clean v.value }
  | .opaqueInfo v => return .opaqueDecl { v with type := clean v.type, value := clean v.value }
  | .quotInfo _ => return .quotDecl
  | .inductInfo v =>
    let types := (← typesOf src v).map fun (w, ctors) =>
      { name := w.name
        type := clean w.type
        ctors := ctors.map fun c => { name := c.name, type := clean c.type } : InductiveType }
    return .inductDecl v.levelParams v.numParams types false
  | .ctorInfo _ | .recInfo _ => throw <| IO.userError s!"{n} is not the first name of its block"

/-- Why the kernel stopped. -/
def why (e : Kernel.Exception) : String :=
  match e with
  | .interrupted => "LIMIT of time or memory"
  | .deterministicTimeout => "LIMIT of heartbeats"
  | .excessiveMemory => "LIMIT of Lean's own memory option, start with -M 0"
  | .deepRecursion => "LIMIT of the stack, deep recursion"
  | .unknownConstant _ k => s!"REJECTED, unknown constant {k}"
  | .alreadyDeclared _ k => s!"REJECTED, declared twice: {k}"
  | .declTypeMismatch .. => "REJECTED, the proof has another type"
  | .appTypeMismatch .. => "REJECTED, an argument has another type"
  | .other msg => s!"REJECTED, {msg}"
  | _ => "REJECTED"

def run (env : Environment) (roots : Array Name) (current : IO.Ref (Option Running)) : IO UInt32 := do
  let src := env.toKernelEnv
  let modules := env.allImportedModuleNames
  let moduleOf (n : Name) : String :=
    match src.getModuleIdxFor? n with
    | some i => toString (modules.getD i.toNat .anonymous)
    | none => "?"
  let t0 ← IO.monoMsNow
  let order ← inOrder src roots
  say s!"{order.size} declarations, sorted in {seconds ((← IO.monoMsNow) - t0)}, memory {← memory} MB"
  let mut kernel := (← mkEmptyEnvironment).toKernelEnv
  let mut times : Array (Nat × Name) := #[]
  let mut bad : Array Name := #[]
  let mut done := 0
  for n in order do
    let info ← look src n
    if info.isUnsafe || info.isPartial then
      say s!"left out, unsafe or partial: {n}"
      continue
    let decl ← declaration src n
    let token ← IO.CancelToken.new
    let peak ← IO.mkRef 0
    IO.setNumHeartbeats 0
    let start ← IO.monoMsNow
    current.set (some { name := n, start, token, peak })
    let now := kernel
    let result ← IO.lazyPure fun _ => now.addDeclCore maxHeartbeats 0 decl (some token)
    current.set none
    let ms := (← IO.monoMsNow) - start
    times := times.push (ms, n)
    match result with
    | .ok next =>
      kernel := next
      if ms ≥ reportFrom then
        say s!"slow  {seconds ms}  {n}  ({moduleOf n})  memory {← memory} MB, highest {← peak.get} MB"
    | .error e =>
      bad := bad.push n
      say s!"{why e}  {seconds ms}  {n}  ({moduleOf n})  memory {← memory} MB, highest {← peak.get} MB"
      let used := (← needs src n).toList.take 60
      say s!"      it mentions {" ".intercalate (used.map toString)}"
      -- An inductive type is checked here a second time, without a limit; then the watcher speaks.
      current.set (some { name := n, start := ← IO.monoMsNow, token := ← IO.CancelToken.new, peak })
      let result ← IO.lazyPure fun _ => now.addDeclWithoutChecking decl
      current.set none
      match result with
      | .ok next => kernel := next
      | .error e => throw <| IO.userError s!"{n} cannot be added without a check either: {why e}"
    done := done + 1
    if done % lineEvery == 0 then
      say s!"      {done} of {order.size} after {seconds ((← IO.monoMsNow) - t0)}, memory {← memory} MB"
  say s!"{done} declarations in {seconds ((← IO.monoMsNow) - t0)}, memory {← memory} MB. The slowest:"
  for (ms, n) in ((times.filter fun a => a.1 ≥ 20).qsort fun a b => a.1 > b.1).toList.take 20 do
    say s!"  {seconds ms}  {n}  ({moduleOf n})"
  if bad.isEmpty then
    say "Every declaration was accepted within the limits."
    return 0
  say s!"{bad.size} declarations were stopped or rejected:"
  for n in bad do
    say s!"  {n}  ({moduleOf n})"
  return 1

def start (args : List String) : IO UInt32 := do
  let names := args.filterMap fun s => Syntax.decodeNameLit ("`" ++ s)
  if names.length != args.length || names.length < 2 then
    say "usage: lake env lean -M 0 --run Slow.lean MODULE THEOREM THEOREM ..."
    return 2
  let module := names.head!
  let theorems := names.tail.toArray
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module }] {}
  let src := env.toKernelEnv
  let missing := theorems.filter fun n => (src.find? n).isNone
  unless missing.isEmpty do
    say s!"not in {module}: {missing.toList}"
    return 2
  say s!"{module} is imported, memory {← memory} MB"
  let current ← IO.mkRef (none : Option Running)
  let stop ← IO.mkRef false
  let watcher ← IO.asTask (watch current stop) (prio := .dedicated)
  try
    run env (always.filter (fun n => (src.find? n).isSome) ++ theorems) current
  finally
    stop.set true
    discard <| IO.wait watcher

end Slow

def main (args : List String) : IO UInt32 :=
  Slow.start args
