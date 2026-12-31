# Progress

## Current goal (unconditional): prove `PullbackDensity` for the two test forms

Route found that avoids Dodziuk's theorem, triangulations and the Poincaré lemma. Only forms with
bounded Poincaré series (`TestForm`) need to be approximated.

1. Cochains on the ordered Rips complex of `Γ` (acyclic by the Rips lemma); finitely many orbits.
2. Simplices in the chart by iterated cones, made equivariant by translating the first vertex.
3. `I a` = integrals of a test form over these simplices: square summable by the Poincaré series.
4. `W c` = Whitney forms of a partition of unity. For a test form, `a - W (I a) = d (h a)` with
   an explicit cone homotopy `h`, and `h a` is in `L²`.
5. `Θ c' = I (F^* (W' c'))` and the vertex map `B` back. `Θ ∘ B` is homotopic to the identity
   by acyclicity of the full simplex. Cut off the rows; errors have small von Neumann rank.
6. `Dimension/Chase.lean`: the complement of the pullback classes is zero. Apply `W`, then step 4.
7. `Dimension/Hull.lean`, `Dimension/Crossed.lean`: the tracial algebra of `L^∞(Y) ⋊ Γ`
   (hull construction ported from constantterm/gln 9924a353, Apache-2.0).

The analytic half (items 2-4) is written for any cocompact action with an invariant frame:
`Whitney/Cone.lean`, `Homotopy.lean`, `Bounds.lean`, `Lattice.lean` (global homotopy
`a = d(h a) ∓ W(I a)`), `Estimates.lean`, `Cutoff.lean` (`Frame.exists_exact_approx`: `a ∓ W(I a)`
is a limit in `L²` of derivatives of compactly supported forms). `Density/Setup.lean` builds the
cover, frame and fundamental domain of a cocompact lattice.

## State
Library mode: no `sorry` anywhere, and every file compiles (see the CI run of the head
commit). The four theorems of `Solution.lean` still take one hypothesis,
`Lib.Taut.PullbackDensity` (`RankOneMERigidity/Reduction/Degree.lean`, now only for forms with the
decay `Forms.Decaying`).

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
`Whitney/Cocycle.lean` (`I a` is a cocycle), `Dimension/Coupling.lean` (the algebra of a
coupling), `Dimension/Vertex.lean` (the equivariant vertex map and its finite fibres),
`Chains/Homotopy.lean` (equivariant chain maps of the full simplex which agree on points are
naturally homotopic), `Dimension/Chase.lean` (sizes of the target may grow with the cutoff).

Also done: `Dimension/Kernel.lean` (matrices over the crossed product from kernels; identities
are checked on functions of `(y, h)` through `Kern.act`, `Kern.mat_congr_act`) and
`Dimension/Cochain.lean` (Rips coboundary `cobd` of the source side and `cobd_mat_sq`).

Next step: instantiate `Scale` for the orbit distance of a lattice; then the target-side modules
and the matrices of `Θ` and `B` with `Kern`.

Plan for the rest. `Γ_s` is the factor acting on the source (side `i`), `Γ_t` the other one,
`Y` a fundamental domain of `Γ_t`, `X` one of `Γ_s`, `M = L^∞(Y) ⋊ Γ_s`.
1. Cochains. Source: `L²(Y × tuples of Γ_s)`, a free `M`-module on the tuples beginning at `e`.
   Target: `L²(Y × tuples of Γ_t) ≅ L²(Ω)^n`; cut `X` into pieces injective into `Y` to get the
   projections `e'` and finitely generated truncations.
2. Matrices over `M` of equivariant kernels with finite support, and their composition.
3. `A = Θ : v ↦ I (F^* (W v))`; `B u (y, x') = u (y, φ_y x')` with `φ = vmap`. `B` is a cochain
   map exactly (vertex map of full simplices); `Θ B ≃ 1` by `Chains.bd_hmt`. No Rips fillings
   are needed. Truncate the rows; the errors have small rank by `tsum_measure_vertex`.
4. `Chase` kills the complement of the closed span of pullbacks and coboundaries.
5. Move from `Y` to `X` through the fibres of `X → Y`, apply `W`, and
   `Frame.exists_exact_approx` gives `Forms.Approx`.

Items 1-5 are not written; 1-3 are the bulk of the remaining work.
No external theorem is to be taken as a hypothesis.
