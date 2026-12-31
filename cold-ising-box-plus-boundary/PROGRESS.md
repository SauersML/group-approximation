# Progress

## Done
* `ColdIsingBox/Challenge.lean`: the full statement.
* `Mixing/Chain.lean`: chains with warm and reset steps.
* `Mixing/WorstStart.lean`: worst start from all plus and a process below all minus.
* `Mixing/Reduction.lean`: `HasChain d` gives the theorem.
* `Mixing/Densities.lean`: densities for a boundary flip and for freezing a site; relaxation of
  stages whose frozen spins all agree.
* `Mixing/Paper.lean`: the paper's chain (PLAN.md 5a to 5c); `PaperInputs n` gives `HasChain (n+2)`.

## Remaining
No `sorry` anywhere. One open hypothesis, `ColdIsing.Mixing.PaperInputs n` for
`n ≥ 1`, with two parts:
1. Proposition 2 for the descent: `Relaxes b (L^(c₀ b)) (err n L) (desc L (C L) p i)`, `1 ≤ i ≤ 4L`.
   Needs PLAN.md 5d, 5f, 5g.
2. Lemma 1: `Near` at the resets. Needs 5d and 5e (cluster expansion of the interface laws).
These are almost all of the difficulty of the paper proof.

`err n L = L^(-(20 d + 20))` (`d = n + 2`) is the paper's `L^(-10 (c₁ + d))` with `c₁ = d + 2`.
Check this against the paper's bounds when proving part 1.

State: library build green (commit 8512b3e201, CI run 52900108692).

## Next step
5d: levels, walls and groups for the boundary conditions `bdry L p i`.

No `comparator-*.json` or `formalization.yaml` yet: add them when the Challenge theorem is proved.
Use `[library cold-ising-box-plus-boundary]` in commit messages.

While unfinished, `Challenge.lean` imports `Defs.lean` and states the result as the `Prop`
`PlusBoundaryMixing d` (a `sorry` theorem fails the library axiom check, and library mode imports
all modules at once, so copied definitions would clash). Before `build-only`: paste the definitions
of `Defs.lean` into the Challenge as a shared block and turn the `Prop` into a theorem with `sorry`.
