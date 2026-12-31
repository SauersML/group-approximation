# Progress

## Done
* `ColdIsingBox/Challenge.lean`: the full statement.
* `Mixing/Chain.lean`: chains with warm and reset steps.
* `Mixing/WorstStart.lean`: worst start from all plus and a process below all minus.
* `Mixing/Reduction.lean`: `HasChain d` gives the theorem.
* `Mixing/Densities.lean`: densities for a boundary flip and for freezing a site; relaxation of
  stages whose frozen spins all agree.
* `Mixing/Paper.lean`: the paper's chain (PLAN.md 5a to 5c); `PaperInputs n` gives `HasChain (n+2)`.
* `Mixing/Barrier.lean`: equilibria increase with the frozen spins; a barrier of minus spins
  around a site not reached by a plus path; exchange of plus and minus.
* `Mixing/Rigidity.lean`: paths of one spin do not cross a flat interface; so by
  `cylinderHeights` and `trueLaw` deep paths are exponentially unlikely.
* `Mixing/Resets.lean`: the first and last reset, and the reset along the last level coordinate.
* `Mixing/Core.lean`: `CoreInputs n` gives `PaperInputs n`; `DescentRelaxes 1` gives
  `CoreInputs 1`.

## Remaining
No `sorry` anywhere. Open hypotheses (`Mixing/Core.lean`):
1. Proposition 2 for the descent: `Relaxes b (L^(c₀ b)) (err n L) (desc L (C L) p i)`, `1 ≤ i ≤ 4L`
   (`DescentRelaxes n`). The only one for `d = 3`. Needs PLAN.md 5d, 5f, 5g.
2. For `d ≥ 4`: `Near` at the wrapped resets (`Wraps p' p`). Needs interface laws with a step in
   the boundary condition (PLAN.md 5d, 5e); the flat localisation used for the other resets does
   not apply, since both boundary conditions have steps.

`err n L = L^(-(20 d + 20))` (`d = n + 2`) is the paper's `L^(-10 (c₁ + d))` with `c₁ = d + 2`.
The proved resets have exponentially small errors. Check it against the bounds of Proposition 2.

State: library build green (commit 00c9dc0914, CI run 52910395095; 68 files).

## Next step
5d: levels, walls and groups for the boundary conditions `bdry L p i`. For the levels of the lowest
stages, `Ising/Groups*.lean` treats flat ground states only.

No `comparator-*.json` or `formalization.yaml` yet: add them when the Challenge theorem is proved.
Use `[library cold-ising-box-plus-boundary]` in commit messages.

While unfinished, `Challenge.lean` imports `Defs.lean` and states the result as the `Prop`
`PlusBoundaryMixing d` (a `sorry` theorem fails the library axiom check, and library mode imports
all modules at once, so copied definitions would clash). Before `build-only`: paste the definitions
of `Defs.lean` into the Challenge as a shared block and turn the `Prop` into a theorem with `sorry`.
