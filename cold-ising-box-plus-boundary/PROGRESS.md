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

* `Mixing/Transport.lean`: a weak Poincare inequality under translation and under a change of
  spins that are not next to the free sites.
* `Mixing/FlatStages.lean`: the flat stages in `d = 3` (from `ColdIsing.Flat.t2`), and
  `descentRelaxes_of_step : StepRelaxes -> DescentRelaxes 1`.
* `Mixing/Mirror.lean`, `Mixing/Step.lean`: the symmetry (P2); `HalfStepRelaxes -> StepRelaxes`.
* `Stepped/Walls.lean`: for the staircase ground state there is exactly one infinite wall; a
  stepped configuration is its base plus finitely many standard walls (`Stepped.decomposition`).
* `Stepped/Stage.lean`: `StairRelaxes -> HalfStepRelaxes`; the ground state of the box is
  `Stepped.stair`.

Changes of the setup: the padding is now `K = C log_2 L` (before `C L`), as in the paper's proof for
dimension three; the errors needed are now `L^(-2 (c1 + d + 1))`, so `err n L = L^(-(4 n + 14))`
(`L^(-18)` for `d = 3`; the flat interface gives `L^(-60)`).

## Remaining
No `sorry` anywhere. Open hypotheses:
1. `d = 3`: `StairRelaxes` only (`Stepped/Stage.lean`); see the table in PLAN.md (P3 to P8).
2. `d >= 4`: all stages of the descent, and `Near` at the wrapped resets (`Wraps p' p`). The
   padding `C log_2 L` is enough for the proved resets; whether the paper's proof for `d >= 4`,
   which takes `C L`, works with it has not been checked.

State: library build green (commit 273c87aa6a, CI run 52911856018; 91 files).

## Next step
P4, groups: the excess of the infinite wall is infinite, so measure it in a finite window as the
difference to the staircase. Then P3, P5.

No `comparator-*.json` or `formalization.yaml` yet: add them when the Challenge theorem is proved.
Use `[library cold-ising-box-plus-boundary]` in commit messages.

While unfinished, `Challenge.lean` imports `Defs.lean` and states the result as the `Prop`
`PlusBoundaryMixing d` (a `sorry` theorem fails the library axiom check, and library mode imports
all modules at once, so copied definitions would clash). Before `build-only`: paste the definitions
of `Defs.lean` into the Challenge as a shared block and turn the `Prop` into a theorem with `sorry`.
