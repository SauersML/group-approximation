import GroupApproximation.Aspherical.LargeAnswer

/-!
# Which declarations does the final theorem use?

A tool, not part of the proof: it follows the constants in types and proofs down from the final
theorems and prints, for each module of the library, the lines of the declarations that are used.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modOf : Name → Option Name := fun n ↦
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `GroupApproximation then some m else none
    | none => none
  let mut todo : List Name := [`GroupApproximation.Aspherical.ontoAnswerIn_of_le,
    `GroupApproximation.Aspherical.nonHopfAnswerIn_of_le,
    `GroupApproximation.Aspherical.exists_covering_of_subgroup,
    `GroupApproximation.Aspherical.davis_manifold_of_lifts,
    `GroupApproximation.Aspherical.surjective_map_of_coversOnce,
    `GroupApproximation.ZeroHomology.subsingleton_homotopyGroup]
  for n in todo do
    unless env.contains n do logInfo s!"SLICEMISSING {n}"
  let mut seen : NameSet := {}
  let mut table : NameMap (Array (Nat × Nat)) := {}
  let mut lost : Array Name := #[]
  repeat
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some m := modOf n | continue
      let some ci := env.find? n | continue
      for c in ci.getUsedConstantsAsSet do
        if (modOf c).isSome && !seen.contains c then todo := c :: todo
      let mut k := n
      let mut found := false
      repeat
        if k.isAnonymous then break
        if let some r ← findDeclarationRanges? k then
          let p := (r.range.pos.line, r.range.endPos.line)
          let old := (table.find? m).getD #[]
          unless old.contains p do table := table.insert m (old.push p)
          found := true
          break
        k := k.getPrefix
      unless found do lost := lost.push n
  let mut text := s!"SLICE constants {seen.size}\n"
  for (m, a) in table.toList do
    let b := a.qsort fun x y ↦ x.1 < y.1
    let mut line := s!"SLICE {m}"
    let mut i := 0
    for (x, y) in b do
      if i == 20 then
        text := text ++ line ++ "\n"
        line := s!"SLICE {m}"
        i := 0
      line := line ++ s!" {x}-{y}"
      i := i + 1
    text := text ++ line ++ "\n"
  for n in lost do
    text := text ++ s!"SLICELOST {n}\n"
  logInfo text
