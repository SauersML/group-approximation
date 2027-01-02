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

* W5 (green in the library build; `Words/{TrueWeight,Square,Tilt,Replace}.lean`):
  - `Stepped.abs_logRho_sub_le`: estimate (6)/(10), the bound on `log rho`, where `rho` is the
    weight in the cylinder over the square divided by the weight in a larger cylinder
    (`massOf_stair_logRho`). The caller supplies `Compare.Shifted`/`Stays` with `Z` = cells of the
    step and walls, and the reference surface.
  - `Words.Kinds.sum_weight_le_binomial`, `sum_replace_le` (estimate (10)),
    `sum_weight_fast_le` (the random walk bound inside (9)), `variance_free` (`wordVar` is the
    variance under the free law of quiet words).
  - `Words.Kinds.variance_true_le`: section 6 for an abstract density `rho` of the words.
  - **Estimate (9) and what followed from it** (`Words/{Regular,Typical,TrueStep}.lean`, built green
    in CI run 52983874213): the typical words are `Kinds.Regular`; `sum_bad_le` is (9);
    `free_mass_ge` is the cost of conditioning on the end point (by symmetry of the defects and
    Cauchy-Schwarz, no local limit theorem); `variance_regular_le` is `variance_true_le` with
    `hG`, `hslow`, `hlo`, `hhi`, `hrep` and the two masses all proved.
    **What P7 has to supply:** `Kinds.Symm` (defects symmetric under up/down) and the two bounds
    `hup`, `hlow` on `rho` by `Kinds.cost2 κ u v = cost1 κ u + cost1 κ v.reverse` for every split
    `u ++ v` near the middle.  `cost1` charges a letter of size `w` at time `τ` with
    `w * (exp (-τ/64) + 1_{τ ≤ κ w})`, and `2 w` up to the last fast beginning: this is what
    `abs_logRho_sub_le` gives cell by cell (bound (10) of the paper).  That conversion, from the
    cells of the step group to the letters, needs P7's map and is not in Lean yet.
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

## P6 (standard groups given the special group)
Proved, library build green at 545b854861 (31 Dec):
* `Stepped/Slab.lean`: `stepClass g Q H M b₀ S` (base and special walls fixed, standard groups of
  excess at most `M`), `exists_config` (every admissible set of standard groups occurs),
  `stepClass_inSlab` (the slab `H/2+1` that `stepRemoval` and `stepInfluence` assume).
  Hypotheses: `Sizes k L H M Q`, `Room H R` (`4R <= H`), `Low g R (compose b₀ S)`: the special
  group alone is within `R` of the level. Rarity of special groups taller than `R` is not proved.
* `Stepped/Relax.lean`: `stepRemove`, `stepGroups_relax`, `stepGroups_rare`.
* `Stepped/Graft.lean`: `graft_compose` (a stepped interface is its flat standard groups grafted
  onto the special group), `graft_injective`, `graft_change` (single changes stay single changes).

* `Stepped/Lift.lean`: the flat flip paths carried to the stepped boundary.  With
  `flatOf g U` = the flat interface of *all* finite walls of `U` (nested special walls included):
  `base_regular` (the base is flat where a finite wall group covers or is irregular),
  `mem_groupsOf_flatOf`, `lift_flatOf`, `lift_remove_flatOf` (`lift` of `remove (flatOf g U) G`
  is `removeW g U G`), `lift_step`, `lift_path` (single flips stay single flips), and
  `lift_first_part` (the first half `RearrangePaths.path`, fully carried over).

**P6 (a) and (c) proved** (library build green at 17119f7929, run 52970616259):
* `Stepped/Paths.lean`: `clear` (no bad base pieces within distance two of a standard group),
  `liftState` (a flat state carried to the stepped boundary), `shifted_lift`, `bd_lift`.
* `Stepped/PathCount.lean`: `stepLabelled`: the carried paths satisfy `Bubbles.Labelled`.
* `Stepped/Loss.lean`: `cost_lift`, `exists_step_loss` (loss near a standard group, including the
  base and special group's plaquettes: boundedly many are seen from each cell near the group).
* `Stepped/StepPaths.lean`: `exists_step_paths`: for a set `Ts` satisfying `StepSet`, removal paths
  from `U` to `removeW g U G` with at most `L^(c beta)` labels and loss of probability.
* Flat side: `Ising/Trace.lean` (`Removal.Trace`, `Removal.Known`), `Removal.exists_paths` exports
  them.
**The former gap (special walls) is closed** (library build green, run 52976656474).  **P6 is finished**:
* `flatOf g U` is now the flat interface of the walls of the *standard* groups only, and the paths
  are carried onto `spec g U` (base plus special walls).  The special walls need no typicality:
  they are outside what a standard group covers (`Stepped.outer_of_group`), and by separation their
  load at `v` is at most `dist^k` (`Stepped.special_le`), like the base.
* `Stepped/Rare.lean`: `exists_chance_not_typical` (flat part typical with nearly full
  probability, from `stepGroups_rare`), `low_of_typical`, `exists_stepSet` (the `Ts` with
  `StepSet`, probability at least `1 - L^(c - beta/c)` in `stepClass g Q H L b0 S`, given
  `Low g R (compose b0 S)`).  Special groups with `Low` not holding are rare by `flat_heights` /
  `tall_rare` (under the true law; P7 has to do the decomposition over `(b0, S)`).

(b) tall special groups: **proved**, `Stepped/Tall.lean` (built green in CI run 52963224397).
  No removal estimate for special walls is needed for heights: the number of plaquettes of the whole
  interface bounds its height (`height_le_cost`, also after removing walls, `remove_height_le`),
  and `TrueLaw.lawOf_high_le` applies since `H >= 128 (k+1) (|Q|+1)`.  `flat_heights`: with fewer
  than `H/8` additional plaquettes, `U` and every `removeW g U A` are within `H/4`, so `Room H (H/4)`
  and `Low g (H/4)` hold (the hypotheses of `stepClass_inSlab`, and the slab hypotheses of
  `stepRemoval`, `stepInfluence`).  `tall_rare`: the other interfaces have probability at most
  `exp (-(beta H / 16))`.

## P7: sum over the base and the special group
* `Stepped/Sum.lean`: `true_chance_high` (many plaquettes are rare, any threshold),
  `true_mass_near` (true law = constant * `stepWeight` up to a factor `e`, long cylinder),
  `sum_bad_le`, `exists_true_typical` (**under the true law the flat part is typical with
  probability `1 - L^(c - beta/c)`**; these interfaces satisfy `StepSet` in every class, their
  special group is `Low g (H/4)`, standard groups have excess at most `L`).
* `Stepped/Cond.lean`: `class_vari_le`, `exists_cond_vari_le`: summed over classes,
  `mu(class) * Var(f | class) <= 2 e^2 * sum over typical U and standard groups G of
  mu(U) (f U - f (removeW U G))^2 + L^(c - beta/c) osc^2`.  Condition: `H >= 4096 (k+1) L (|Q|+1)`.

**The step-independent half of (7) is done** (library green, run 52987681767, 31 Dec):
* `Stepped/PathCount.lean`: paths carried for all bases and special groups at once (`spec_near`,
  `spec_determined`).
* `Stepped/PairSum.lean`: `exists_pair_sum_le` (removal changes bounded by flip energy).
* `Stepped/Given.lean`: **`exists_given_vari_le`** (d = 3): for any set of classes near the level,
  `sum mu(class) Var(meanOf F | class) <= L^(c beta) * flip energy + small errors`.

`mass_mul_vari_biUnion` (same file) splits the full variance into this part and the variance of the
class means; the second part is what the word step must bound.

**Item 1 below (`Theta_R`) is proved** (library green, CI run 53002285923):
* `ClusterExpansion/Interaction.lean`: particles with many-body interactions as a polymer gas.
* `Stepped/ThetaConfig.lean`, `ThetaBounds.lean`: clusters by their feet, shift invariance, bounds.
* `Stepped/Theta.lean`: `Env`, `sum_stepWeight_eq_Z` (the sum over a class is a partition function).
* `Stepped/ThetaKP.lean`, `ThetaSum.lean`: `Theta`, `exists_theta` (for large `beta`: the sum of
  `stepWeight` over `stepClass` is `constC * exp (-beta m + sum_R Theta_R)` and
  `|Theta_R| <= (2 + 32 (k+1) 3^k |R| (1 + sum_{v near R} load v)) exp (-c |R|)`),
  `theta_congr` (locality), `theta_flat`.  Not done: the comparison of `Theta_R` with the whole
  plane (bound (10) of the paper is `abs_logRho_sub_le` on the step side).

**Still open in P7: the step as a word.** Target:
`Words.Kinds.variance_regular_le` (W5, green). Needed, following section 5 of
`cold-ising-plus-boundary-...-dimension-3-proof` and section 4 of [S]:
1. The law of the special group alone: sum `stepWeight` over the standard groups (second polymer
   expansion in the plane, `Theta_R`, with `ClusterExpansion/Gas.lean`).
2. Positive weights: decorations `q_R >= 0`; renewals; letters as a finite alphabet with a size
   cut; the map words <-> decorated special groups (bijection, weights factorize).
3. Tail bound `sum p_a e^(30 w_a) <= 1/1000` (`Kinds.Good`), `Kinds.Symm` (rotation-reflection).
4. `hup`, `hlow`: `log rho` against `Kinds.cost2`, from `Stepped.abs_logRho_sub_le`.
5. Then apply `variance_regular_le`. P8 also needs the local moves (two short stretches).

* `Stepped/WordStep.lean` (first tools): `mass_mul_vari_le_of_fiber` (variance over classes from
  variance over words with a map `key` onto classes; needs only
  `mass(class) <= b * sum of word weights over the fiber`), `exp_sum_eq_decorations` and
  `decoration_weight` (the positive weights `q_R`).  Items 1 (the expansion giving `Theta_R`),
  2 (letters, renewals, bijection), 3 and 4 above are still open.

**Words side of the word model** (31 Dec, library green, run 53020804037):
* `Words/Renewal.lean`: renewals, irreducible blocks, unique parsing and concatenation.
* `Words/Letters.lean`: `Strips` (decorated strips: weight, size, displacement): letters are the
  irreducible blocks, normalization `lam`, `Strips.good` (tail bound by Kraft, item 3 done),
  `Strips.symm` (from a reflection of the strips), words = strip sequences (`expand_inj`,
  `exists_expand`), weights (`wwt_kinds`).
* `Stepped/StripModel.lean`: `exists_wordModel_of_strips`: a `WordModel` from a mass bound over
  strip sequences.

**Open:** the geometry only (PLAN.md, "The special group as a word"): the strip type `τ` of the
decorated special group and its encoding; its weight against `exp (-β m + ∑ Θ_R)`; `hup`, `hlow`
(item 4); then item 5 and P8.
**Words generalized** (31 Dec, library green, CI run 53031614828): `Kinds.Good.s_le` is now `|s| + t <= 2 w` (the paper's
`|(t ± s)/2| <= w`; counterexample to `|s| <= t` in PLAN.md).  `Kinds.repl` replaces a defect and
the following `2 w` signs `+ - ...` by signs (`card_open_ge`: that pattern has probability
`>= 200^(-w)`).  `variance_words_le`, `variance_regular_le`, `wordBound` carry an extra factor
`200^l`.  `Strips.IsDefect` no longer bounds the displacement; `Strips.Good.d_le : |d t| <= sz t`
is what the geometry has to supply.  Next: build `τ`.

**P7 assembly** (31 Dec):
* `Stepped/WordModel.lean`: `WordModel W keys mass` (a map `key` from words onto the classes, a
  density `rho`, and `mass κ <= b * weight of the words over κ`); `exists_step_vari_le` (P7 given a
  word model: joins `exists_given_vari_le`, `mass_mul_vari_biUnion` and the words);
  `variance_le_wordBound` (= `variance_regular_le`, bounds the hypothesis `E₂`).
* `Stepped/WordMass.lean`: `exists_class_mass_le`: a class has mass at most a common constant times
  `exp (-beta m + sum Theta_R)`; `exists_wordModel`: a `WordModel` exists once this weight is at
  most `b` times the weight of the words over each class.
* `Words/Tail.lean`: `sum_tail_le`: `Kinds.Good.small` from at most `exp (c n)` defects of size
  `n`, each of weight at most `exp (-b n)`, `b >= c + 38`.
* Still open: construct the `WordModel` (renewals, letters, decorations `q_R`), its count and
  weights for `sum_tail_le`, `Kinds.Symm`, and `hup`/`hlow` from `abs_logRho_sub_le`.  This needs
  the comparison of `Theta_R` with the whole plane if the letter weights are taken in the plane.

**P7, tools for the geometry** (31 Dec, later):
* `Words/Letters.lean`: `Strips.ok` restricts the defects to the realizable blocks (arbitrary strip
  sequences are not all special groups, but `hlow` needs every regular word to be realized;
  `symm` then needs `ok` to be invariant under the reflection).  `small_tail_of_count`,
  `good_of_small`, `card_le_of_code`: the tail bound from a count of whole blocks.  The per-strip
  condition of `Strips.good` cannot hold for the geometry: the pieces of the walls in one strip are
  connected only through other strips, so their positions are not paid for by the size of that
  strip.  Use `small_tail_of_count` (count by a walk through the walls of the block).
* `Words/CellCost.lean`: `cellSum_le_cost1`, `cellSum_le_cost2`: the cell sum of bound (10),
  collected letter by letter, is at most `2 a * cost2`; this is the word side of `hup`/`hlow`.
* Still to build: `τ`, `ok`, `enc`; the plane `Θ` and its translation invariance; the cell masses
  `M j` and distances of `cellSum_le_cost2` from the geometry and `abs_logRho_sub_le`.

## Remaining
No `sorry` anywhere. Open hypotheses:
1. `d = 3`: `StairRelaxes` only (`Stepped/Stage.lean`); see the table in PLAN.md (P3 to P8).
2. `d >= 4`: all stages of the descent, and `Near` at the wrapped resets (`Wraps p' p`). The
   padding `C log_2 L` is enough for the proved resets; whether the paper's proof for `d >= 4`,
   which takes `C L`, works with it has not been checked.

State: the library build is green (run 52987681767, 31 Dec).

## Next step
The goal is the theorem with no hypothesis, for every `d >= 3`. Open, in the order to take them:
1. W5 estimate (9): see the W5 notes.
2. The special group as a random word (letters, renewals,
   decorations, `rho`; section 5 of the dimension 3 paper). Nothing of this is in Lean.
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

**Plane cluster sums** (31 Dec, library green, run 53036000748): `Stepped/Plane.lean`.
`fval_eq_plane` (the clusters of one foot `F` do not depend on the horizontal region `B ⊇ F`,
same height and cut-off), `fvalPlane`, `fvalPlane_translate`, `cutSum_translate`.  This is the
start of the plane `Theta_R`; still open: the polymer sum `clC`/`Theta` built from `fvalPlane`,
independence of the height, and the comparison with the box (`abs_logRho_sub_le` can serve with a
large reference box instead).  `τ`, `ok`, `enc`, `hup`, `hlow`, the `WordModel` and P8 are
untouched.

## P7, DESIGN-P7.md lemma by lemma

Done and compiled:
* Prerequisite 9.1 (`Words/`).
* L1 `Stepped/Field.lean`, L2 `Stepped/Support.lean`, L3 `Stepped/Relevance.lean`,
  L4 `Stepped/Bound.lean`, L6 bounds `Stepped/Psi.lean`.
* L5 general part `Stepped/Transport.lean` (`WallSym.theta_map`).
* L15 (`exists_wordModel_of_strips` exports key, rho, b), L18 `Stepped/Typical.lean`.

Also compiled (commit 52df2c7): `Stepped/CellSym.lean` (translations, mirror `mirrorCol c`),
`Stepped/SymEnv.lean` (`BaseSym.compose_map`, `isFamily_map`), `Stepped/Shift.lean`
(L5 (i), `theta_shift`). `Stepped/Decor.lean` (probability part of L13): compiled (commit 45f8b75).
`ClusterExpansion/Perturb.lean` (analytic part of L9: `abs_log_Z_sub_le`,
`abs_sum_fiber_cluster_sub_le`): compiled. CI green at ce6349e.

L5 (ii) is replaced by symmetrizing `Θ` (DESIGN-P7.md §10).

Open: the rest of L9 (apply Perturb to the two boxes: `Q ⊆ Q'`, feet leaving `Q`); `Env` of a
mirrored or translated class, `Θ♭`, `Θsym`; L6 exact identity; L7, L8, L10, L11, L12, rest of L13,
L14, L16, L17; S1 to S5; assembly; DESIGN-P7.md §9 (E₃, short steps, atypical groups are not
designed).
openai/math (a2bbc6fd79) was searched; nothing ported.
Next step: finish L9, then `Stepped/Diag.lean` (path fields) for L7, L8.

## P7 remaining (31 Dec, second session)
Green in the library build (run 53078661940, 1 Jan), no sorry: `ClusterExpansion/Perturb.lean`, `Interaction.lean`
(`sum_polys_le`, `gas_expansion_weight`, `abs_Z_free_le`); `Stepped/TwoBox.lean` (L9,
`abs_theta_two_le`); `Stepped/Reverse.lean` (`cutSum_reverse`); `Stepped/Flip.lean` (mirror with
the same class weight, `sum_stepWeight_flip`); `Stepped/Sym.lean` (`Thetas`, L5: `thetas_flip`,
`abs_thetas_le`, `exists_sum_thetas`); `Stepped/Local.lean` (L6 identity, `sum_relevance_eq`);
`Stepped/Diag.lean` (section 1: `bad_diag`, `isWall_diag`, `isFamily_diag`; for L7: `strip_bad`,\n`exists_crossing`, a stretch of `n` times costs `n` faces; `exists_path_of_mono`: a 0/1 field
without overhangs is a path field), `Stepped/DiagClass.lean` (`env_diag`: the classes of L14).
Open: L7, L8, L10-L14, L16, L17, S1-S5, assembly, and section 9 (variance between end data,
short steps, atypical special groups), which has no full design yet.

Handoff (1 Jan, run 53087785261 green): also `psiBar_le`, `chi_le` in `Stepped/Local.lean`
(sizes of the L6 weights).  Next in order: L7 proper (excess of a block; `exists_crossing` and
`exists_path_of_mono` are the two ingredients ready), then L8 (cut and glue), L11 (count).
The main theorem is not proved yet.
Tool note: do not share a scratchpad `push.sh` between agents; a clash made one push go to
another package's worktree.

## L7 and L8 (31 Dec, third session)
The excess of a block is defined time by time, and L8 is done with ONE binary gluing operation
(simpler than the design: fields agree only at the junction time, and cutting is gluing with a
straight field).
* `Stepped/Excess.lean`: `ptime`, `texc s a t` (additional plaquettes over the bad pieces of the
  time `t`, minus 1), `texc_nonneg`, `straight_of_texc`, `texc_of_straight`, `NearPath`.
* `Stepped/Drift.lean`: `wexc`, `abs_sub_le_wexc` (L7: displacement <= 2 excess + 3 n).
* `Stepped/Clear.lean`: `Clear r N0 s a D j`, `duration_le` (L7: n <= 1 + C (excess + sum |R|)).
* `Stepped/Glue.lean`: `glue s j a b`, `Junction` (7 <= r, 27 <= N0, agree at time j, both clear).
  Excess, loads, clear times are local.  `GlueWalls.lean` (finite walls and base), `GlueGroup.lean`
  (`OneGroup`, needs `4 sqrt N0 + 10 < r`), `GlueInterface.lean` (`IsInterface`),
  `Tails.lean` (`Tail` = straight far away, gives `FewWalls`; `Junction.joint`).
* `Stepped/Translate.lean`, `Blocks.lean` (`Good`, `Front`, `Block`, `attach`, `front_attach`,
  `texc_attach`), `Cut.lean` (`line`, `cutL`, `cutR`, `glue_cut`, `front_cutL/R`).
* `Stepped/Cost.lean`: `sum_plates_sub` (energy difference = sum of `texc` differences).
Still open for L12: extracting the list of blocks of a class field from its clear times, and the
decorations (which block each `R` belongs to).  Then L10, L11, L13, L14, L16, L17, S1-S5.
Added after that: `Stepped/Extract.lean` (`exists_block`: the block between two clear times of a
field, the other direction of `attach`) and `Stepped/Split.lean` (decorations split at clear
times: `side_of_linked`, `before`, `after`).
All of the above is GREEN in library mode: commit ac95355d85, run 53105442896.
CI runs of this branch queue for 10-25 minutes; push small batches.

## State at commit ab38fddab4 (library GREEN, run 53112433556)
Also done: `Stepped/NearWeight.lean` (`nR`, `relevance_eq_nR`, `Junction.nR_left/right`: the
relevance weight of a set well inside one side of a junction is that side's) and
`Stepped/Mirror.lean` (`Good.even`, `good_mir`, `Block.mirror`: the reflection needed for S5).
Next, in the order of difficulty:
* locality of `Thetas` at a junction (with `theta_congr`: needs a lemma that `fval` only sees the
  spins near its foot, for literal agreement; `fval_shift` may already give it),
* decorated blocks and their weights (design section 4; `Split.lean` gives the decorations split),
* L11 (count of blocks) -- not designed in Lean terms yet; the existing `card_walls_le` does not
  apply to the infinite wall,
* L10, L12, L13, L14, L16, L17, S1-S4, then section 9 and the assembly.

## Locality at junctions (commits e9859b109b .. 420cb12558)
`Stepped/ThetaLocal.lean` (`compose_union_congr`, `fC_congr`, `theta_local`: `Θ_R` only sees the
field next to `R` and the groups permitted in `R`), `Stepped/FarJunction.lean`
(`farApart_iff_loads`, `Junction.farApart_left/right`), `Stepped/ThetaJunction.lean`
(`load_of_fat`, `theta_left`, `theta_right`: for `|R| <= N0` well on one side of a junction,
`Θ_R` of the glued field is that of the side).  Together with `NearWeight.lean` this is the
locality half of L12; what is left of L12 is translation (`thetas_shift`, and the flipped half
`ThetaF`, which needs `flip` of a glued field) and the bookkeeping of the weights.
`Stepped/FlipJunction.lean` (`thetas_left`, `thetas_right`: the symmetric `Θ` of design section 10
is local at junctions).  GREEN at e8a7c8d28d (run 53128238220).
`Stepped/Chain.lean` (`chain`, `front_chain`, `sum_texc_chain`: the field of a word, its duration,
displacement and excess) and `Stepped/Confine.lean` (`abs_sub_lt_card`, `near_of_group`: the two
facts which confine a block, first step of L11) are GREEN at 87f64d89c9 (run 53130820945).

## L11 without decorations (Stepped/)

Written, CI pending: Normal (blocks with straight tails), Box (bad pieces of a
normal block are in a box), CoreInf (core of an infinite wall is connected),
OneWall (a normal block has one infinite wall), Anchored and CodeCount (the two
counting lemmas), BlockData, BaseCode, CellCode, BlockCount.
Main statement: `exists_card_blocks` (BlockCount.lean).
Next: decorations (sets R) in the count, decorated blocks and weights, then
L10, rest of L12, L13, L14, L16, L17, S1-S4, section 9, P7 assembly, P8.

## P7: the strip model (S1-S5)

* `Stepped/Decorated.lean` (`Θ♭`, translation invariance, L4), `BlockDeco.lean` (mirror-symmetric
  `Θ♭`, `x_R`, `q_R`), `BlockWeight.lean` (`X B`, `wt`, mirror invariance), `Defect.lean` (defect
  blocks, L7 consequences, count), `Model.lean` (`Par`, `strips`, `code`, `isDefect_code`,
  `exists_count_words`), `ModelSym.lean` (`symm_kinds`), `Weight.lean` (`wt_le`,
  `exists_small_tail`, `good_kinds`).  CI: see the last `cold-ising box` run.
* Next: L12 (reference weight; needs the exact x-part of glued fields), L13, L10, L14, L16, L17,
  §9 points 2 and 3, assembly of P7.

L12 so far: `Window.lean` (x-part additive over a chain), `Signs.lean` (sign blocks, product of
weights), `BoxEnv.lean` (`env_step`, two-valued step ground), `BlockEnv.lean` (`Block.eq_step`),
`BlockLow.lean` (`Block.env`: every translate of a normal block has an environment in a large
cube), `DecoLocal.lean` (`HasEnv`, `thRaw_left`, `thRaw_right`: `Θ♭` ignores the field beyond a
junction). Next in L12: same for `x_R`, `q_R` of a block inside a word; the decorations of a word
as a disjoint union; the reference weight identity.
`MirrorEnv.lean` (`Block.env_mir`), `FieldDeco.lean` (`qF`, equal to `Block.qR`; `qF_left`,
`qF_right`, `qF_shift`), `Strip.lean` (`Same.qF`: `q_R` only sees the field between two clear
times around `R`; `nR_left` was already in `NearWeight.lean`).
`ChainDeco.lean` (`same_chain`, `prod_wordSet`: the decorations of a word factor into those of its
blocks; this is the identity behind L12), `LargeDeco.lean` (`sum_large_le`, exponential Chebyshev,
for the size bound in L13). L18 is `Typical.lean`. Open in P7: L12 assembly over the word set, L13,
L10, L14, L16, L17, points 2 and 3 of DESIGN-P7.md section 9.

Update: `WordCut.lean` (`exists_cut`: every decorated field is the chain of its blocks, with
`short`), `CutWeight.lean` (`prod_wt_of_cut`: the weight of that word is the base weight of the
field times `∏ qF`), `Lower.lean` (`exists_clear_of_sparse`, `sum_relevance_reach`: the pieces of
the lower bound in L13). Green: 5da14e7974 (everything up to `WordRef.lean`). Next: the lower
bound of L13 (relevant sets of a field, union over windows), then L14, L10, L16, L17.

L13 lower bound is written: `Windows.lean`, `Short.lean`, `Cover.lean`, `Allowed.lean`
(`exists_allowed_cuts`).  Typicality changed to "little excess in every window", see
DESIGN-P7.md section 10.  Next: L14, L10, L16, L17, then section 9 points 2 and 3, assembly.

L13 is green at a4ea7f1dd8 (`Windows`, `Short`, `Cover`, `Allowed`, `WordLower`, `FarSum`).
`exists_words_ge` still carries hypotheses `eb`, `ea` (environments of block fields and of the
field in the reference box) and `large` (true by `mem_large`); discharge them in the assembly.
L10 so far: `FarSum.sum_far_le`, `ThetaBox.abs_thetas_sub_thRaw_le`.

L10: `FarSum.sum_far_le`, `FarRel.sum_far_nR`, `ThetaBox.thRaw_eq_box` green (0ab27b66e2);
`ThetaDiff.sum_theta_diff_le` (sum over small R of `|Θ^Q - Θ♭|` by plaquettes and large cells)
is the last push.  Still open in L10: large `R` (`|R| > ρ₀`, by L4 and total load), `R` not
inside `Q` (bound both terms by L4), cancellation of `R` with no relevant middle cell, and the
passage from `log mass` to the sum (`true_mass_near`, `exists_theta`).

L10 analytic parts are written: `ThetaDiff.sum_theta_diff_le` (small sets, inside or leaving the
box), `LargeSets.sum_large_sets_le`, `ClassMass.exists_class_mass_ge` (with `exists_class_mass_le`).
Sets with `n_R = 0` need no cancellation argument: L4 makes both terms vanish.  Open in L10: the
mirror half of `thMean` (needs: the sum of `Θ` of the mirrored class in the mirrored box equals
that of the class, i.e. equivariance of the partition function), then the assembly into
`log rho`.  Then L14, L16, L17, section 9, assembly, P8.

Green through 48814a7d26 (`large` discharged).  Caution for the assembly: `exists_words_ge` needs
environments (`eb`) for the block fields of cuts.  Blocks produced by `exists_cut` are not known to
be `Normal`, and `BlockLow.env` is only for normal blocks; either add normality to `IsCut` (check
`exists_block`) or prove environments for cut blocks directly.  Mirror equivariance of the class
sum needs an analogue of `Flip.lean` (`sum_stepWeight_flip`) for `mir`.

Cut blocks are now `Block.Normal` (`IsCut.normal`, `exists_block_normal`), so `eb` of
`exists_words_ge` asks only for normal blocks; `BlockEnvs.lean` (`Block.envs`) gives `Envs` for
a normal block in a large cube.  Mirror half of `thMean` is done without new equivariance
(`ThetaMirror.thRaw_mir_eq_box`, `abs_thetas_sub_thMean_le`): the flipped class is a translate
of the mirrored one and `thetas_flip` applies.  `LogMass.exists_log_mass` is the passage from
`log mass` to a sum over cell sets with explicit error sums.  Remaining in L10: combine with
`sum_theta_diff_le` (with `thMean`) and `sum_large_sets_le` into the bound on `log rho`.

L10 status: `LogSmall.exists_log_mass_small` (log mass = box constant - beta*cost + sum of
`thMean` over small relevant sets, error = small differences + large sets),
`ThetaCells.sum_theta_mean_cells` (small differences by `exp(-d/4)` per plaquette and
`cellTerm` per large cell), `LogTail.sum_large_thetas_le` (large sets).  What is left is
plumbing which needs the box geometry of the assembly: the boxes `Q₁`, `Q₂` and `Envs` for
each small set, and the plaquette set `Pl`, cells `U` for the sets of `𝒦`.  Then L14 is the
definition of `Λ_e` from one reference word, L16 is `cellSum_le_cost2`.

Correction (important): `Frame.Sizes` asks the box to lie in `{1..L}^2`, so no box around `0`
has sizes.  The environment lemmas of blocks had such a hypothesis and `Θ♭` moved the corner of
`R` to `0`, so no environment could exist.  Fixed: `pin Q₀ R = corner R - mid Q₀` moves `R` to
the centre of the reference box (`Decorated.lean`), `Block.env`, `Block.env_mir` take the centre
`z` of the box, and `BlockEnvs.mid_cube`, `Block.envs`, `Block.env_at` are for translated cubes.
Take `Q₀ = cube 0 K` moved by `z = (K+1, K+1)`.  In the assembly the word fields too must be
placed in the positive quadrant.

Green: 23e4443cc6 (run 53254851168): all of L10's lemmas with the box correction.
After it: `CellLetters.lean` (L16: cells of a word letter by letter), DESIGN-P7.md section 11
(section 9 points 2 and 3: only one reference end data needs the lower bounds) and
`Redraw.lean` (the abstract lemma for it).

`LogCells.exists_log_mass_cells` is L10 in one statement (error = 1 + plaquette terms + cell
terms + large sets); it built in run 53258667226.  Open for the assembly: choose the boxes
(`Q₀ = cube` moved to the positive quadrant, `Q₁`, `Q₂`), `Pl`, `U`, `D`, `dP`, `dU`; then
`log rho` is a difference of two applications (the box constants cancel, L14), and L16 moves the
plaquette and cell sums to letters (`CellLetters`: `sum_cells_le_cellSum`, `cellTerm_min_le`,
`cellTerm_shift_le`) and applies `cellSum_le_cost2`.

Green: 22886f50ff (run 53260825130), everything above, including `LogCells`, `CellLetters`,
`Redraw`.  `CellLetters.sum_plaq_le_sum_cells` turns plaquette terms into cell terms.

Fixed two hypotheses which were asked for all sets `R` and so could not be met:
`exists_words_ge.eb` (now only for decorations of cuts of `D ⊆ S`) and the box, plaquette and
distance hypotheses of `exists_log_mass_cells` (now only for `R ∈ 𝒦`).  Watch for this in the
assembly: `Envs Q₀ … b R` can only hold for `R` near the block, and the step has infinitely many
bad plaquettes.

## After L10 (assembly pieces, newest)

* `BlockBoxes.lean`: `Block.boxes`, every box L10 asks for, for a normal block.
* `LogSub.lean`, `Cancel.lean`, `LogDiff.lean`: two fields with the same ends; sets away from
  the difference cancel (`exists_log_mass_diff`).
* `XSum.lean`: x-parts of a window against `psi n_R` of the sets inside (`sum_xT_sub_congr`).
* `CostDiff.lean`: costs of two classes are sums of excesses (`cost_sub_eq`).
* `LogRatio.lean`: **L14** (`exists_log_ratio`): `log mass - log baseField - sum over middle
  sets` is the same for two fields with the same ends, up to the L10 errors.  Junction times
  must be clear with a deep radius `Rw` (block radius `r`, `A = j+r+1`, `B = k-r-1`).
* `Inner.lean`, `BlockInner.lean`: `Theta`, `n_R`, x-parts and the block weight depend on the
  field between two clear times only.
* `SymBlock.lean`, `DefectOf.lean`: a normal block of a cut becomes a defect block of the strip
  model (`exists_defect_block`): moved to position 0, symmetric tails, same weight.  Needs
  `s` even, `r` large against `rm`.

Next: code a cut as a strip word (signs are `signB`, defects `Model.code`), so that
`exists_words_ge` gives `mass_le` of `exists_wordModel_of_strips`; `rho` from `LogRatio`;
then L16 (`CellLetters` + `cellSum_le_cost2`), L17, atypical words and end data (DESIGN 11).

## L16 pieces (newest)

* Done in code, CI pending for the last ones:
  - `Coding.lean`, `WordOf.lean`, `CutWord.lean`, `LowerWords.lean`, `StripSum.lean`: a cut is a
    strip word; the words of a field carry its weight (`exists_sum_words_ge`, L12 + L13 below).
  - `ThetaSmall.lean`: `sum |Theta - Theta-flat| <= 2 e^{-c/16} (plaquette and cell terms)`.
  - `ShortPath.lean`, `LinearConfine.lean`: blocks are confined LINEARLY in their excess
    (the old bound was quadratic and too weak for the far condition).
  - `BlockCounts.lean`, `CellBlocks.lean`, `WindowCells.lean`, `ChainTimes.lean`,
    `BlockNear.lean`, `LetterSum.lean`: the error terms of a chain, block by block.
  - `Words/Depth.lean`, `SquareDepth.lean`: in the square they add up to `216 cost2 + const`
    (`sum_square`), with `kappa >= 4096 * 36`.
* Next: `rho` = mass / (Lambda * baseField * exp(sum theta + x)); its bounds from `exists_log_ratio`,
  `sum_theta_mean_cells_small`, `sum_square` (reference = a word of signs); then
  `exists_wordModel_of_strips` (mass_le from `exists_sum_words_ge`), `variance_le_wordBound`,
  L17 (regular words fit), atypical groups, end data, P7 assembly.

**Read DESIGN-P7.md section 12 first**: the card cutoff of decorations is `N₀` in the code but must
be `≈ log L`; `exists_log_ratio`'s large-set term is not bounded otherwise.  This blocks `rho`.
