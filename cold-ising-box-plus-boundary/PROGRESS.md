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
* `Stepped/Groups.lean`: one group contains the infinite wall; the others are standard groups of
  finite walls, far from it.
* `Words/Shuffle.lean`, `Words/Defects.lean`: W1 and W3 of PLAN.md.
* `Words/Ends.lean`: W2, `Words.variance_le_quiet` (arrangements with quiet ends, constant
  `72 n^7`). `Words/Arrangements.lean`: the same for words with given letters,
  `Words.variance_le_quietWords`.
* `Words/Coupling.lean`: `Words.sq_mean_sub_le`, two means compared through a coupling (the
  inequality for `F(D+a) - F(D)` in part (c) of Lemma 5).
* `Words/LogFact.lean`, `Words/Law.lean`, `LawGap.lean`, `LawFinal.lean`: W4 (b),
  `Words.Kinds.variance_law_le`, the law of the defect numbers. No Stirling and no smooth cut:
  `clipFact` (clipped log factorial) replaces both.
* `Words/Lists.lean`, `Moves.lean`, `Lemma.lean`: W4 (c) and Lemma 5 whole,
  `Words.Kinds.variance_words_le` (constant `2000 T^8`, moves: adjacent exchanges and `repl`, the
  replacement of one defect by signs; the paper's longer random block is not needed, since replacing
  the defect alone already has bounded densities). Hypotheses: `Kinds.Good` (in particular
  `sum p e^(30 w) <= 1/1000`, sizes `w <= l <= T/100`, quiet ends `l1 <= T/4`) and two smallness
  conditions on the errors.
* `Words/Cutting.lean`: Lemma 2 of the paper on surfaces (`variance_le_of_cut`) and the change to
  a law with bounded density (`variance_le_of_density`), for W5, section 7 and P6.
* `Stepped/Contours.lean`: P3, `Stepped.sum_varOf_stair_le` (`escapes_stair` and the general
  `Bubbles.sum_varOf_interfaces_le`; nothing new about contours was needed).

* `Words/TrueWeight.lean`: the model-free steps of W5: `variance_le_of_replace` (quiet ends for
  free, given a kernel `M` with `pi M <= B pi`), `variance_le_of_typical` (compare with the free law
  on typical states), `pow_le_choose_mul` (mode of the binomial law, for estimate (10)). Still open
  in W5: the bound (6) on `log rho` (comes from P5), the random walk estimate (9), and (10).
* P5 (law of a stepped interface), **proved**:
  `Stepped/Energy.lean` (columns = base plus standard walls; standard walls are flat outside the box,
  can be removed, and `cost_remove` splits the energy into that of the base and the excesses),
  `Stepped/Clusters.lean` (standard groups = groups without the base, i.e. all but the special
  group; removing one leaves the others; the interface is shifted away from it; its pull on all
  plaquettes, the special group included), `Stepped/Removal.lean` (`StepData`, `stepEnergy`,
  `stepWeight`, `stepRemoval`, `stepInfluence`), `Stepped/Law.lean` (`massOf_stair_near`,
  `stepData_stair`, `massOf_stair_stepWeight`: probability = constant * `stepWeight` * `exp t`).
  `stepRemoval` and `stepInfluence` assume that the interfaces before and after removal lie in the
  slab `H/2+1`; P6 has to supply this (flat version: `Ising/Heights.lean`, `GroupFamilies.lean`).

Changes of the setup: the padding is now `K = C log_2 L` (before `C L`), as in the paper's proof for
dimension three; the errors needed are now `L^(-2 (c1 + d + 1))`, so `err n L = L^(-(4 n + 14))`
(`L^(-18)` for `d = 3`; the flat interface gives `L^(-60)`).

## Remaining
No `sorry` anywhere. Open hypotheses:
1. `d = 3`: `StairRelaxes` only (`Stepped/Stage.lean`); see the table in PLAN.md (P3 to P8).
2. `d >= 4`: all stages of the descent, and `Near` at the wrapped resets (`Wraps p' p`). The
   padding `C log_2 L` is enough for the proved resets; whether the paper's proof for `d >= 4`,
   which takes `C L`, works with it has not been checked.

State: the library build is green at 752b2473fe (31 Dec).

## Next step
The goal is the theorem with no hypothesis, for every `d >= 3`. Open, in the order to take them:
1. W5 (section 6 of the paper on surfaces): the weight `rho(S)` of the square, typical words,
   quiet ends for free. It is stated for decorated curves, whose letters and weights are produced
   by the interface law (P5); state it for an abstract `Kinds` plus a density `rho` of the words
   with `|log rho|` bounded on typical words. `Kinds` wants a finite set `A` of defect kinds (all of
   size at most `l`), `p` with `sum p e^(30 w) <= 1/1000`; the signs then have weight
   `P = (1 - sum p)/2`.
3. P6: relaxation of the standard groups given the special group (from `stepRemoval`,
   `stepInfluence`; flat: `Ising/GroupFamilies.lean`, `InterfacesRelax.lean`) and removal of a group
   by single flips; flat versions in `Removal.lean`, `Rearrange*.lean`, `Sweep*.lean`. `ClusterExpansion/` already
   has the polymer expansion needed.
4. P8.
5. `d >= 4`: the paper `cold-ising-mixes-fast-in-dimension-4-and-higher` (or
   `...-in-every-dimension`); nothing of it is in Lean beyond the generic chain of `Mixing/`.
6. Wrapped resets (`Mixing.Wraps`) for `d >= 4`.

No `comparator-*.json` or `formalization.yaml` yet: add them when the Challenge theorem is proved.
Use `[library cold-ising-box-plus-boundary]` in commit messages.

While unfinished, `Challenge.lean` imports `Defs.lean` and states the result as the `Prop`
`PlusBoundaryMixing d` (a `sorry` theorem fails the library axiom check, and library mode imports
all modules at once, so copied definitions would clash). Before `build-only`: paste the definitions
of `Defs.lean` into the Challenge as a shared block and turn the `Prop` into a theorem with `sorry`.
