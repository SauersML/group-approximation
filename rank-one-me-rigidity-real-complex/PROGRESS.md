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
6. `Dimension/Chase.lean`: the complement of the pullback classes is zero. Apply `W`, then step 4.
7. `Dimension/Hull.lean`, `Dimension/Crossed.lean`: the tracial algebra of `L^∞(Y) ⋊ Γ`
   (hull construction ported from constantterm/gln 9924a353, Apache-2.0).

The analytic half (items 2-4) is written for any cocompact action with an invariant frame:
`Whitney/Cone.lean`, `Homotopy.lean`, `Bounds.lean`, `Lattice.lean` (global homotopy
`a = d(h a) ∓ W(I a)`), `Estimates.lean`, `Cutoff.lean` (`Frame.exists_exact_approx`: `a ∓ W(I a)`
is a limit in `L²` of derivatives of compactly supported forms). `Density/Setup.lean` builds the
cover, frame and fundamental domain of a cocompact lattice.

## State
Library mode: no `sorry` anywhere. The four theorems of `Solution.lean` still take one hypothesis,
`Lib.Taut.PullbackDensity` (`RankOneMERigidity/Reduction/Degree.lean`, now only for forms with the
decay `Forms.Decaying`). Check the CI run of the head commit
(`[library rank-one-me-rigidity-real-complex]`) to see whether the newest files compile.

## Done
* `Reduction/`: isometries from nonzero degrees, orientation, rigidity, tautness, bridge.
* `Density/Wedge.lean`: the pairing of middle degree forms; determinant rule; determinants of
  functionals.
* `Density/Stokes.lean`: exact compactly supported forms pair to zero with closed forms, also with
  pullbacks by `C^1` maps.
* `Density/Unfold.lean`, `Density/Degree.lean`: nonzero degree from density (`degree_ne_zero`).
* `Density/Test.lean`: the two forms for `ℝ` and `ℂ`.

## Remaining
`PullbackDensity`. Done toward it: `Density/Decay.lean` (decay on orbits),
`Whitney/Cocycle.lean` (`I a` is a cocycle), `Dimension/Coupling.lean` (the algebra of a coupling).

Plan for the rest. `Γ_s` is the factor acting on the source (side `i`), `Γ_t` the other one,
`Y` a fundamental domain of `Γ_t`, `X` one of `Γ_s`, `M = L^∞(Y) ⋊ Γ_s`.
* Source cochains: `L²(Y × tuples of Γ_s)`, a free `M`-module on the tuples beginning at `e`.
* Target cochains: `L²(Y × tuples of Γ_t) ≅ L²(Ω)^n`; cut `X` into pieces injective into `Y`
  to get `e'` and finitely generated truncations (`Chase` then needs sizes depending on `n`).
* `A = Θ : v ↦ I (F^* (W v))`, `B u (y, x') = u (y, φ_y x')`, `φ_ω h` = the `g` with
  `g⁻¹ h⁻¹ ω ∈ X`, extended to Rips chains by `Chains/Rips.lean` fillings.
* `A B = 1 + δU + Wδ` exactly; cut the rows to make the matrices bounded; `Chase` kills the
  complement `Q` of the closed span of pullbacks and coboundaries.
* Then `I a ∈` that span over `Y`; move to `X` through the fibres of `X → Y` (finitely many
  except on a small set), apply `W`, and `Frame.exists_exact_approx` gives `Forms.Approx`.

No external theorem is taken as a hypothesis.
