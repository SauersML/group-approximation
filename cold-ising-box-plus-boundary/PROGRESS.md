# Progress

## Done
* `ColdIsingBox/Challenge.lean`: the full statement.
* `ColdIsingBox/Mixing/{Chain,WorstStart,Reduction}.lean` and `Solution.lean`:
  `plus_boundary_mixing_of_hasChain`, the statement under `HasChain d`.

## Remaining
No `sorry` outside the Challenge. One open proposition: `ColdIsing.Mixing.HasChain d` for `d ≥ 3`.
It contains almost all of the difficulty of the paper proof (PLAN.md, items 5a to 5g).

## Next step
5a to 5c: build the explicit stages and prove the warm bounds and the relaxation of stages 1 and 3,
so that the open part shrinks to the resets and the stages of the descent.

No `comparator-*.json` or `formalization.yaml` yet: add them when the Challenge theorem is proved.
Use `[library cold-ising-box-plus-boundary]` in commit messages.

While unfinished, `Challenge.lean` imports `Defs.lean` (library mode imports all modules at once, so
a copy of the definitions would clash). Before `build-only`, paste the definitions of `Defs.lean`
into the Challenge as a shared block.
