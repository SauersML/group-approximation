# Progress

## State
Library mode: no `sorry` anywhere. The four theorems of `Solution.lean` take one hypothesis,
`Lib.Taut.PullbackDensity` (`RankOneMERigidity/Reduction/Degree.lean`), for `ℝ` in even dimension
at least 6 or for `ℂ` in dimension at least 3. Check the CI run of the head commit
(`[library rank-one-me-rigidity-real-complex]`) to see whether the newest files compile.
Run 52903529086 (commit 8b3d44b80b) compiled the earlier form (hypothesis on degrees) and printed
only propext, Classical.choice, Quot.sound for the four theorems.

## Done
* `Reduction/`: isometries from nonzero degrees, orientation, rigidity, tautness, bridge.
* `Density/Wedge.lean`: the pairing of middle degree forms; determinant rule; determinants of
  functionals.
* `Density/Stokes.lean`: exact compactly supported forms pair to zero with closed forms, also with
  pullbacks by `C^1` maps.
* `Density/Unfold.lean`, `Density/Degree.lean`: nonzero degree from density (`degree_ne_zero`).
* `Density/Test.lean`: the two forms for `ℝ` and `ℂ`.

## Remaining
`PullbackDensity`. Items 4-7 of the lemma tree in PLAN.md. Not ready for `[build-only]` or
`[preflight]`: the comparator needs the compared theorems in `Challenge.lean`, and the hypothesis
is stated with library definitions.

## Next step
von Neumann dimension for modules of sections over the coupling (item 4), then the L2 de Rham
comparison (item 5). Item 5 is Dodziuk's theorem (Topology 16 (1977) 157-165) in a measurable
family version; if it cannot be proved it can be split off as a smaller hypothesis.

No external theorem is taken as a hypothesis.
