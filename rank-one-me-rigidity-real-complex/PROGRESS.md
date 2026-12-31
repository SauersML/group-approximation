# Progress

## Current goal (unconditional): prove `PullbackDensity` for the two test forms

Route found that avoids Dodziuk's theorem, triangulations and the Poincaré lemma. Only forms with
bounded Poincaré series (`TestForm`) need to be approximated.

1. Cochains on the ordered Rips complex of `Γ` (acyclic by the Rips lemma); finitely many orbits.
2. Simplices in the chart by iterated cones, made equivariant by translating the first vertex.
3. `I a` = integrals of a test form over these simplices: square summable by the Poincaré series.
4. `W c` = Whitney forms of a partition of unity. For a test form, `a - W (I a) = d (h a)` with
   an explicit cone homotopy `h`, and `h a` is in `L²`.
5. `Θ c' = I (F^* (W' c'))` and a measurable equivariant chain map `B` back. `Θ ∘ B` is homotopic
   to the identity by acyclicity. Cut off the rows; errors have small von Neumann rank.
6. `Dimension/Chase.lean` (done, rank theory ported from constantterm/gln 9924a353, Apache-2.0):
   the complement of the pullback classes is zero. Apply `W`, then step 4.
7. The von Neumann algebra of the coupling: hull of a positive definite class function (to port
   from gln `TracialUltrapower`).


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
