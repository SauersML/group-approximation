# The paper and the Lean proof, statement by statement

This page says which statements of the paper are proved in Lean 4 with Mathlib, under which name, and where Lean goes another way.

## The short paper

**Lean proves Theorem 1 of [the short paper](short.tex) for the same group and by the same proof, and nothing is assumed.** The theorem is `Eleven.theorem_one` in [Eleven/Theorem](../../GroupApproximation/TwoTapes/Eleven/Theorem.lean). It holds for every bijection `β` that the paper allows, for the definitions in the paper and for the usual ones.

| In the short paper | In Lean | File |
|---|---|---|
| The group of the eleven moves, and what each move does | `Eleven.PaperGroup`, `Eleven.eleven_spec` and the lemmas before it | [Eleven/Words](../../GroupApproximation/TwoTapes/Eleven/Words.lean) |
| Lemma 2: eight programs are enough | `Eleven.room_mem`, `Eleven.all_mem`, `Eleven.swp_mem`, `Eleven.c_mem` | [Eleven/Moves](../../GroupApproximation/TwoTapes/Eleven/Moves.lean) |
| Lemma 3: a group with one of the three properties has a model | `Text.not_mf`, `Text.not_hyperlinear`, `Text.not_sofic`: if `c` stays away from -1, the group has none of them | [Lamps/Text](../../GroupApproximation/TwoTapes/Lamps/Text.lean) |
| Lemma 4: copies are free, with `K = 1160` | `Hotel.copies_free_number`, `Eleven.hotel_exists_free` | [Hotel/Numbers](../../GroupApproximation/TwoTapes/Hotel/Numbers.lean), [Eleven/Theorem](../../GroupApproximation/TwoTapes/Eleven/Theorem.lean) |
| Honest labels; averages keep them | `Labels.Honest`, `Labels.honest_act` | [Labels/Honest](../../GroupApproximation/TwoTapes/Labels/Honest.lean) |
| Lemma 5: an unbeaten list | `Labels.exists_unbeaten_list` | [Labels/Game](../../GroupApproximation/TwoTapes/Labels/Game.lean) |
| Lemma 6: one higher than the best of six wins | `Labels.best_of_six_wins` | [Labels/BestOfSix](../../GroupApproximation/TwoTapes/Labels/BestOfSix.lean) |
| Section 6: the checks make the labels honest | `Labels.honest_sifted` | [Labels/View](../../GroupApproximation/TwoTapes/Labels/View.lean) |
| `H_i` is close to `H`; the average view is quiet; `V⁺` beats `X` | `Labels.LabelRooms.lnorm_clean_sub_le`, `Labels.LabelRooms.quiet_filled`, `Labels.LabelRooms.no_rooms` | [Labels/Rooms](../../GroupApproximation/TwoTapes/Labels/Rooms.lean) |
| `G` has no model, with `n = 10⁹` rooms | `Labels.away_of_labels`, `Eleven.hotel_away` | [Labels/Late](../../GroupApproximation/TwoTapes/Labels/Late.lean), [Eleven/Theorem](../../GroupApproximation/TwoTapes/Eleven/Theorem.lean) |

**Differences that remain.** A list is symmetric in the paper if it contains `u*` with each member `u`, with the same label; in Lean it is enough that for each label these `u*` form a rotation of the members with this label. The paper cuts the matrices down so that `c = -1`; Lean has `c` near `-1`, which is enough. The errors `o(1)` are explicit numbers in Lean, and "Copies are free" is proved first for actions without errors. Lean uses only rooms `k ≥ 0` for the copies and the switches, as the paper does.

**What was checked.** All ten files passed a build with warnings as errors (Lean and Mathlib 4.32.0, commit `264fc0405`, on main since `65d4cc6b1`); there is no `sorry`, and `Eleven.theorem_one` uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. An AI agent of this project that had not written the files compared the group, the definitions and the theorem with the paper and found that they match. The seven files in `Labels/` are steps of the proof; nobody but their author, an AI agent, has read them. On 17 December 2026 a second kernel, `nanoda`, which was written independently of Lean's, checked `Eleven.theorem_one` with everything it rests on, the parts of Mathlib that it uses included. For this the module with the theorem and all modules of this repository behind it were compiled afresh, at commit `8cc6a54c4` ([run 50000266312](https://github.com/SauersML/group-approximation/actions/runs/50000266312)); in the same run the checker rejected an axiom that had been planted as a test. No human expert has read the formal statement.

## The longer paper

**Lean proves Theorem 1 as it is printed, and nothing is assumed.** The theorem is `Thirteen.theorem_one_as_in_text` in [Hotel/TheoremOne](../../GroupApproximation/TwoTapes/Hotel/TheoremOne.lean), on main since commit `6aac43740`. It holds for every bijection `∘` that Detail A allows, for the definitions in Detail B and for the usual ones. Both proofs are those of version 14 of the paper (commit `4d6b849d8`), up to the small differences named below: "not MF" comes from the first proof, "not sofic" and "not hyperlinear" from the second.

For the bijection that the paper gives as an example the group is called `Thirteen.PaperGroup`, and the theorem is also there as `Thirteen.paperGroup_theorem_as_in_text` and, for the usual definitions, `Thirteen.paperGroup_usual_as_in_text` (commits `82ef78d8c` for the first proof and `ecd1a2503` for the second).

**The present text is [version 15](lamps.tex)** (commit `69bea5133bd`). It is version 14 with three pictures of a cat and some clearer sentences. The statements, the proofs, the constants and the numbering are the same. So what this page says about version 14 is true of version 15 too. **On Lean this page is newer than the paper:** the box on page 1 and the paragraph "Formal proof" there still name only the older theorems, which follow version 13.

The names below are in the namespace `GroupApproximation.TwoTapes`.

| Statement | In Lean | File |
|---|---|---|
| **Lemma 4**: (i) each `Λ_i` forgets the other rooms, (ii) copies are free | `Hotel.halves_forget`, `Hotel.copies_forget` | [Hotel/Forget](../../GroupApproximation/TwoTapes/Hotel/Forget.lean) |
| Lemma 4 for `G`, with `K = 1450` | `Thirteen.paperGroup_copies_forget` | [Hotel/PaperCount](../../GroupApproximation/TwoTapes/Hotel/PaperCount.lean) |
| Section 4, Step 1: some room hardly disturbs most of a quiet space | `Hotel.exists_room` | [Hotel/Counting](../../GroupApproximation/TwoTapes/Hotel/Counting.lean) |
| Step 2: a switch in any other room doubles the space, by Lemma 4 (i) | `Hotel.inner_switch_le`, `Hotel.exists_switched`, `Hotel.op_switched` | [Hotel/QuietSpaces](../../GroupApproximation/TwoTapes/Hotel/QuietSpaces.lean) |
| Steps 3 and 4: the doubled space is quiet, seen from room `i` | `Hotel.esqOne_switched_le`, `Hotel.op_look` | [Hotel/QuietSpaces](../../GroupApproximation/TwoTapes/Hotel/QuietSpaces.lean), [Hotel/CountQuiet](../../GroupApproximation/TwoTapes/Hotel/CountQuiet.lean) |
| The first proof works for every `n > 12K` | `Hotel.counting_switched`, `Hotel.awayOp_of_forget` | [Hotel/QuietSpaces](../../GroupApproximation/TwoTapes/Hotel/QuietSpaces.lean) |
| **Theorem 5**: `G` is not MF, with `n = 20000` rooms | `Thirteen.paperGroup_not_mf_as_in_text` | [Hotel/PaperCount](../../GroupApproximation/TwoTapes/Hotel/PaperCount.lean) |
| The score, property (c), for any probabilities | `Hotel.mixture`, `Hotel.avg_le_sc_mixture`, `Hotel.sc_mixture_le_avg` | [Hotel/Mixtures](../../GroupApproximation/TwoTapes/Hotel/Mixtures.lean) |
| Fact (4), last sentence: switches commute | `Thirteen.paperGroup_switches_commute` | [Hotel/PaperWeigh](../../GroupApproximation/TwoTapes/Hotel/PaperWeigh.lean) |
| Patterns of five switches; a check notices those that use its switch, and no others | `Hotel.pattern_sq`, `Hotel.check_pattern_of_true`, `Hotel.check_pattern_of_false` | [Hotel/LatePatterns](../../GroupApproximation/TwoTapes/Hotel/LatePatterns.lean) |
| Section 8, Claim 1: `V⁺` is quiet | `Hotel.PatternRooms.good_filled` | [Hotel/Weighing](../../GroupApproximation/TwoTapes/Hotel/Weighing.lean) |
| Claim 2: `V⁺` is close to `F` | `Hotel.PatternRooms.lnorm_filled_sub_le` | [Hotel/Weighing](../../GroupApproximation/TwoTapes/Hotel/Weighing.lean) |
| Claim 3: the switches are noticed | `Hotel.PatternRooms.switches_noticed` | [Hotel/Weighing](../../GroupApproximation/TwoTapes/Hotel/Weighing.lean) |
| The end, from the three claims | `Hotel.PatternRooms.no_rooms` | [Hotel/Weighing](../../GroupApproximation/TwoTapes/Hotel/Weighing.lean) |
| The choices of `η`, `n`, `C` and `λ`, and why a good model has the rooms | `Hotel.exists_small`, `Hotel.exists_patternRooms`, `Hotel.away_of_patterns` | [Hotel/LatePatterns](../../GroupApproximation/TwoTapes/Hotel/LatePatterns.lean) |
| **Theorem 3**, in a stronger form: the matrix of `c` keeps a fixed distance from -1, with `n = 8 · 10²²` rooms | `Thirteen.paperGroup_away_as_in_text` | [Hotel/PaperWeigh](../../GroupApproximation/TwoTapes/Hotel/PaperWeigh.lean) |
| `G` is generated by thirteen moves, each of which undoes itself | `Thirteen.paperGroup_thirteen_moves` | [Hotel/PaperWeigh](../../GroupApproximation/TwoTapes/Hotel/PaperWeigh.lean) |
| **Theorem 1**, with both proofs as in version 14 | `Thirteen.paperGroup_theorem_as_in_text` | [Hotel/PaperWeigh](../../GroupApproximation/TwoTapes/Hotel/PaperWeigh.lean) |
| Theorem 1 for the usual definitions | `Thirteen.paperGroup_usual_as_in_text` | [Hotel/PaperWeigh](../../GroupApproximation/TwoTapes/Hotel/PaperWeigh.lean) |
| **Theorem 1 for every bijection of Detail A**, all definitions, with both proofs as in version 14 | `Thirteen.theorem_one_as_in_text` | [Hotel/TheoremOne](../../GroupApproximation/TwoTapes/Hotel/TheoremOne.lean) |
| The same statement, with the proofs of version 13 | `Thirteen.theorem_one` | [Hotel/EveryBijection](../../GroupApproximation/TwoTapes/Hotel/EveryBijection.lean) |

Section 8 uses the five parts named below.

**Differences to version 14 that remain.**

- A list is symmetric in the paper if it contains `m*` with each member `m`. In Lean it is enough that these `m*` form a rotation of the list.
- In the paper a product of moves acts through the product of their matrices. In Lean each product is one element of the group and acts through the matrix of this element. In a good model the two differ by a small error. So Lemma 4 (i) holds in the paper at every term of a model, and in Lean in every model that is good enough. The proofs need no more.
- The paper carries the small errors through the proof of Lemma 4. Lean proves the lemma for actions without errors, and then a limit gives it for all good enough models.
- After the cut in Detail B the paper has `c = -1`. Lean has `c` near `-1`, which is enough, because the proofs keep `c` away from `-1` by a fixed distance.
- Where the paper writes o(1), Lean has one number `ε` for all errors of the model. A score in Lean is `d` times the score of the paper.
- The numbers `n` stand in the proofs, not in the statements.
- In the paper a program first rearranges the lamps and then counts lit lamps. Lean reads the signs at the old places. For the ten programs this is the same, because only `z` and `z_ev` count, and they move no lamp.

What versions 13 and 14 have in common is in Lean once; the tables further down say where.

**There is also an older Lean proof** of the same theorem, for the same group: `Thirteen.paperGroup_theorem` and `Thirteen.paperGroup_usual`. It is for the bijection of the example and follows **version 13** of the paper (commit `6fc2bc270`). The two versions differ in these steps:

| In version 14 | In version 13, and in the older Lean proof |
|---|---|
| Lemma 4 (i), that `Λ_i` forgets the other rooms, is stated on its own, and the small errors are added up in a slightly different order | It is a step inside the proof (`fade`). Version 13 carries the errors along; Lean proves the case without errors and then takes a limit |
| Section 4: the switch is in any room other than `i`. The two halves of the doubled space are almost perpendicular by Lemma 4 (i). `n > 12K` and the bound `λ/3` | The switch is in one more room, and the projection `P` makes the halves perpendicular. `n ≥ 6K` and 7/10 |
| Lemma 6 (ii) comes from one inner product, for `0 < η < 1` | Two lengths are compared, for `η ≤ 1/4` |
| A symmetric list contains `m*` with each member `m` | It is enough that these `m*` form a rotation of the list |
| Property (d) of the score: the bound is 6 times the square root of the distance of `Z` and `Z'`, and Detail D has no derivative | The bound is 2 times the distance, by many short steps |
| Proposition 7: five checks tell 32 products of switches apart. The bound is `4/7 - 30 √ε` | A hundred checks tell a hundred single switches apart. The bound is `5/8 - 2/N - 16 N ε` |
| Lemma 8: a game between finitely many lists (Detail E), then compactness | Compactness first: finitely many quiet lists are enough to beat every quiet list. Then a quiet list is chosen for which the sum of the squares of its losses against these is as small as possible |
| Section 8: only the average view is filled up. `η = 10⁻¹⁰`, and `n = 8 · 10²²` rooms | The list is filled up in every room. `η = 10⁻⁶`, and `n = 1.5 · 10¹¹` rooms |

**Five parts of version 14 are proved in Lean in their new form too**, with the printed proofs, on main since the commits `e4e449d86` and `a911ea9cb`. They are in files of their own. `Thirteen.paperGroup_theorem_as_in_text` uses them; the older Lean proof does not.

- **Lemma 6 (ii)**, for `0 < η ≤ 1`: `Hotel.lnorm_fill_sub_le_two_sqrt` in [Hotel/FillClose](../../GroupApproximation/TwoTapes/Hotel/FillClose.lean). The list `Z` need not be symmetric for this.
- **Property (d) with Detail D**: `Hotel.abs_sc_sub_le` in [Hotel/Calm](../../GroupApproximation/TwoTapes/Hotel/Calm.lean), for lists `X` given by their pieces. The bound of version 13 is stronger, so only the proof is new here.
- **Proposition 7**, five checks and 32 patterns: `Hotel.notice_patterns` in [Hotel/Patterns](../../GroupApproximation/TwoTapes/Hotel/Patterns.lean), with the bound `4/7 - 30 √ε`. The list `Y` is given by its pieces, and the score is multiplied by `d`, as in the tables below.
- **Detail E**: `Hotel.exists_fair` in [Hotel/FairGame](../../GroupApproximation/TwoTapes/Hotel/FairGame.lean).
- **Lemma 8**, by a game between finitely many lists and then compactness: `Hotel.exists_mixture` (Step 2) and `Hotel.exists_quiet_unbeaten` (the lemma) in [Hotel/Unbeaten](../../GroupApproximation/TwoTapes/Hotel/Unbeaten.lean). It uses Detail E and property (d) in the forms above. The statement is the same as that of `Hotel.exists_quiet_winner`. Mixtures are taken as convex combinations of covariances, that is, of lists up to rotation.

In the rest of this page "the paper" is version 13, and "Lean" is the older Lean proof, except where a file above is named.

**In short.** Lean proves Theorem 1 for the group `G` of the paper, which is the same in both versions: it is generated by thirteen moves, each of which undoes itself, and it is not sofic, not hyperlinear and not MF. The theorem has no unproved assumption. Both proofs of the paper are formalized. Lean checks its own proof, which follows the paper but differs from it in the places named below. **We know of no human expert who has read the formal statements.**

**The file to open first** is [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean). It has the definitions, the group, the theorem and tables like those below.

**The files for version 14** (the first table above, and the group with nine generators below) passed an ordinary build of the same strict kind on 16 December 2026: commit `44d3db19d`, run 49908842199, and for `Hotel/TheoremOne` commit `10d384e36`; the theorems in these tables that were asked for use only the three standard axioms. **Theorem 1 was also checked by a second kernel:** `Thirteen.theorem_one_as_in_text`, `Thirteen.theorem_one` and `Thirteen.paperGroup_usual_as_in_text` were in the same run as the theorem of the short paper, described above. Their modules were compiled afresh, and `nanoda` checked the three theorems with everything they rest on. Theorems in the tables that these three do not use had only the ordinary build. The older proof had been checked before in another way, as described here:

**The older proof was checked by** a build in GitHub Actions with warnings as errors, Lean 4.32.0, no `sorry`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. All files in the tables below are on main since commit `0f181fa2a`. Commit `6705b1958` changed only comments. Commit `580b5b48e` added the two files on the usual definitions. At commit `924ccce39`, with all later changes named below, everything was also compiled afresh: on a new machine, with only Mathlib's compiled files reused, 285 modules of this repository, among them all that the theorems need; the others belong to other results. Then Lean's checker `leanchecker` ran the 285 modules through the kernel a second time. Both passed ([run 49820255103](https://github.com/SauersML/group-approximation/actions/runs/49820255103), [log](lean-cold-build-924ccce39.txt); GitHub lists the run under the commit that requested it, the log names the commit that was built). The same was done before at commit `580b5b48e`, with the older Steps 1 to 3 of the first proof ([log](lean-cold-build-580b5b48e.txt)). Mathlib itself was not checked again, and `leanchecker` uses Lean's own kernel, so it is not an independent checker. The log ends with counts for all Lean files of the repository, among them 166 for the word `sorry`, many of them in comments, and 3 for axioms declared by hand. None of these is used here: the log shows that the theorems depend only on the three standard axioms.

**Later commits:** `a8759d55c` changed only comments, and `d8873d14f` added the file on the numbers of Detail A. `6716b2516` gave the first proof the Steps 1 to 3 of version 13 of the paper, with 8700 rooms in place of 145000; it changed Hotel/Double, CountQuiet, CountDouble, Counting and Numbers, one proof in Cheap/Count, which belongs to another result, and one comment in PaperGroup. These files, byte for byte, passed a build with warnings as errors at commit `76d9a820214d` of the branch `lean-next/ref-counting`. The fresh build and the second check by the kernel, described above, include all this.

## Theorem 1 in the paper and in Lean

> The group `G` of Section 1, generated by thirteen moves each of which undoes itself, is not sofic, not hyperlinear and not MF.

```lean
theorem paperGroup_theorem :
    (∃ m : Fin 13 → PaperGroup, (∀ i, m i * m i = 1) ∧ Subgroup.closure (Set.range m) = ⊤) ∧
      ¬ Text.Sofic PaperGroup ∧ ¬ Text.Hyperlinear PaperGroup ∧ ¬ Text.MF PaperGroup
```

`PaperGroup` is `G`, with the bijection that Detail A gives as an example. `paperMove` lists the thirteen moves, and `closure_paperMove` says that these generate `G`. `Text.Sofic`, `Text.Hyperlinear` and `Text.MF` are the definitions of Detail B.

## All statements

The names below are in the namespace `GroupApproximation.TwoTapes`, the files in [GroupApproximation/TwoTapes](../../GroupApproximation/TwoTapes).

### Definitions (Section 2 and Detail B)

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| The length of a matrix | `mnorm`, `Text.mnorm_eq` | [Lists](../../GroupApproximation/TwoTapes/Lists.lean), [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |
| Model, strict model | `Text.Seq.IsModel`, `Text.Seq.IsOpModel` | [Lamps/Text](../../GroupApproximation/TwoTapes/Lamps/Text.lean) |  |
| Hyperlinear, sofic, MF, as in Detail B | `Text.Hyperlinear`, `Text.Sofic`, `Text.MF`, `Text.hyperlinear_iff`, `Text.sofic_iff`, `Text.mf_iff` | [Lamps/Text](../../GroupApproximation/TwoTapes/Lamps/Text.lean), [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) | The three `iff` write the definitions out in full |

### The theorems

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| **Theorem 1** | `Thirteen.paperGroup_theorem` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |
| Theorem 1 for the definitions of the repository | `Thirteen.paperGroup_not_approximable` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) | See "From the usual definitions to those of Detail B" |
| **Theorem 3**: no model with the matrix -1 for `c` throughout | `Thirteen.paperGroup_no_model`, `Thirteen.paperGroup_away` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) | The second is stronger: in every good enough model the matrix of `c` keeps a fixed distance from -1 |
| **Theorem 5**: `G` is not MF, by counting | `Thirteen.paperGroup_not_mf_by_counting` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |

### Section 1 and Detail A

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| Rooms, lamps, states, moves | `Lamps.State`, `Lamps.move_apply`, `Lamps.switch_apply`, `Lamps.central_apply` | [Lamps/Signed](../../GroupApproximation/TwoTapes/Lamps/Signed.lean) | Room `k + 1` of the paper has the number `k` |
| Sequences of positive integers | `Thirteen.words` | [Hotel/Words](../../GroupApproximation/TwoTapes/Hotel/Words.lean) |  |
| Copies of a program | `Lamps.Letters.part` | [Lamps/Programs](../../GroupApproximation/TwoTapes/Lamps/Programs.lean) | In any set of rooms |
| (1), (2) | `Thirteen.run_copy`, `Thirteen.swp_comm` | [Hotel/Thirteen](../../GroupApproximation/TwoTapes/Hotel/Thirteen.lean) |  |
| (3), (4), (5) | `Hotel.x_comm`, `Hotel.check_sw`, `Hotel.check_comm_sw`, `Hotel.c_comm`, `Hotel.c_sq`, `Thirteen.hotel_c_ne_one` | [Hotel/Rooms](../../GroupApproximation/TwoTapes/Hotel/Rooms.lean), [Hotel/Thirteen](../../GroupApproximation/TwoTapes/Hotel/Thirteen.lean) | For every group that satisfies the conditions `Hotel`; `Thirteen.hotel` proves them for `G` |
| **Lemma 2**: ten programs are enough | `Thirteen.swap_mem'`, `Thirteen.room_mem`, `Thirteen.all_mem` | [Hotel/Ten](../../GroupApproximation/TwoTapes/Hotel/Ten.lean) |  |
| The example for the bijection in Detail A | `Thirteen.pairing_spec` | [Hotel/Words](../../GroupApproximation/TwoTapes/Hotel/Words.lean) | `PaperGroup` uses this example; `theorem_one_as_in_text` holds for every bijection |
| The group `G` and its thirteen moves | `Thirteen.PaperGroup`, `Thirteen.paperMove`, `Thirteen.paperMove_sq`, `Thirteen.closure_paperMove` | [Hotel/Words](../../GroupApproximation/TwoTapes/Hotel/Words.lean), [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |
| Warm-up: no errors | `Thirteen.paperGroup_warm_up` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |

### Section 3

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| **Lemma 4**, for matrices in a strict model | `Hotel.op_copies_free` | [Hotel/CopiesModels](../../GroupApproximation/TwoTapes/Hotel/CopiesModels.lean) | First without errors, then a limit |
| **Lemma 4**, for lists in every model | `Hotel.late_copies_free` | [Hotel/Copies](../../GroupApproximation/TwoTapes/Hotel/Copies.lean) | The same |

### Section 4, the first proof

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| The proof, from its four steps | `Hotel.counting`, `Hotel.awayOp` | [Hotel/Counting](../../GroupApproximation/TwoTapes/Hotel/Counting.lean) |  |
| It works with every `n ≥ 6K` | `Hotel.awayOp_of_free` | [Hotel/Counting](../../GroupApproximation/TwoTapes/Hotel/Counting.lean) |  |
| Step 1 | `Hotel.exists_room` | [Hotel/Counting](../../GroupApproximation/TwoTapes/Hotel/Counting.lean) |  |
| Step 2: `Pa` and `x'Pb` are perpendicular | `Hotel.op_perp`, `Hotel.Perp`, `Hotel.inner_asVec` | [Hotel/CountDouble](../../GroupApproximation/TwoTapes/Hotel/CountDouble.lean), [Hotel/CountQuiet](../../GroupApproximation/TwoTapes/Hotel/CountQuiet.lean) | `P` is `Hotel.halfLin` |
| Step 2: the space is doubled | `Hotel.op_double` | [Hotel/CountDouble](../../GroupApproximation/TwoTapes/Hotel/CountDouble.lean) |  |
| Steps 3 and 4 | `Hotel.op_doubled_quiet`, `Hotel.op_look` | [Hotel/CountQuiet](../../GroupApproximation/TwoTapes/Hotel/CountQuiet.lean) |  |

### Sections 5 to 8, the second proof

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| Lists: full, bounded, products, mixtures | `Full`, `Bdd`, `lmul`, `lavg` | [Lists](../../GroupApproximation/TwoTapes/Lists.lean) |  |
| Pieces, Detail C | `exists_orth`, `covSet_compact` | [OrthRep](../../GroupApproximation/TwoTapes/OrthRep.lean), [CovSet](../../GroupApproximation/TwoTapes/CovSet.lean) | For full symmetric lists |
| **Lemma 6**, filling up | `Hotel.full_fill`, `Hotel.esq_fill_le`, `Hotel.lnorm_fill_sub_le` | [Hotel/Fill](../../GroupApproximation/TwoTapes/Hotel/Fill.lean) |  |
| The score | `sc`, `sc_orth` | [Reciprocity](../../GroupApproximation/TwoTapes/Reciprocity.lean) | `sc` is `d` times the score of the paper |
| (a), (b) | `sc_lconj`, `sc_recip` | [Reciprocity](../../GroupApproximation/TwoTapes/Reciprocity.lean) | For lists given by their pieces |
| (c) | `Hotel.avg_le_sc_lavg`, `Hotel.sc_lavg_le_avg` | [Hotel/View](../../GroupApproximation/TwoTapes/Hotel/View.lean) | For equal probabilities; for any probabilities see the first table |
| (d) and Detail D | `Hotel.sc_lip'`, `score_lip` | [Hotel/Notice](../../GroupApproximation/TwoTapes/Hotel/Notice.lean), [Lipschitz](../../GroupApproximation/TwoTapes/Lipschitz.lean) | Many short steps in place of a derivative |
| (e) | `Hotel.finely_cut_le` | [Hotel/Notice](../../GroupApproximation/TwoTapes/Hotel/Notice.lean) |  |
| **Proposition 7**: hidden switches are noticed | `Hotel.notice` | [Hotel/Notice](../../GroupApproximation/TwoTapes/Hotel/Notice.lean) | With the bound of the paper |
| Its Step 1 | `Hotel.five_eighths_le` | [Hotel/Paths](../../GroupApproximation/TwoTapes/Hotel/Paths.lean) |  |
| Its Step 2 | `Hotel.hidden_sub_cutList_le`, `Hotel.cutList_fine` | [Hotel/Notice](../../GroupApproximation/TwoTapes/Hotel/Notice.lean) |  |
| **Lemma 8**: a quiet list that no quiet list beats | `Hotel.exists_unbeaten`, `Hotel.exists_quiet_winner` | [Hotel/Winner](../../GroupApproximation/TwoTapes/Hotel/Winner.lean) | Lists up to rotation; semicontinuity in place of (d) |
| The view is quiet | `Hotel.HotelRooms.esq_view_le`, `Hotel.HotelRooms.exists_winner_view` | [Hotel/Painting](../../GroupApproximation/TwoTapes/Hotel/Painting.lean), [Hotel/Winner](../../GroupApproximation/TwoTapes/Hotel/Winner.lean) | 50 in place of 36 + o(1) |
| The view is finer | `Hotel.HotelRooms.painting_end` | [Hotel/Painting](../../GroupApproximation/TwoTapes/Hotel/Painting.lean) |  |
| The end of the proof | `Hotel.away` | [Hotel/End](../../GroupApproximation/TwoTapes/Hotel/End.lean) |  |

### Detail B, from a model to one with the matrix -1 for `c`

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| For models | `Lamps.Cut.exists_model`, `Text.not_hyperlinear`, `Text.not_sofic` | [Lamps/Corner](../../GroupApproximation/TwoTapes/Lamps/Corner.lean), [Lamps/Text](../../GroupApproximation/TwoTapes/Lamps/Text.lean) | The matrix of `c` comes near -1, not to -1 |
| For strict models | `Lamps.Cut.exists_model_op`, `Text.not_mf` | [Lamps/CornerOp](../../GroupApproximation/TwoTapes/Lamps/CornerOp.lean), [Lamps/Text](../../GroupApproximation/TwoTapes/Lamps/Text.lean) | The same |

### The companion text

| In the paper | In Lean | File | Remark |
|---|---|---|---|
| `G` lies in a group with two generators | `Thirteen.paperGroup_two_generators` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |
| A finitely presented example | `Thirteen.paperGroup_finitely_presented` | [Hotel/PaperGroup](../../GroupApproximation/TwoTapes/Hotel/PaperGroup.lean) |  |

## Where Lean goes another way

- **Lemma 4.** The paper carries the errors through the proof. Lean proves the inequality for actions without errors, and then a limit gives it for all good enough models. The theorems used in the proof say only that some `K` exists. The `K` of the paper is proved in a separate file, see "The numbers of Detail A".
- **Section 4.** Lean bounds what `Λ_i` and `z'` do to a quiet matrix separately, instead of using one constant `C` for `PΛ_i`. The averages `Λ_i` are multiplied out in the group algebra before they act on matrices; by the rule of Section 3 this changes the result only by a small error.
- **Lemma 8.** The argument is that of the paper. But Lean takes lists up to rotation, as points of a compact convex set, and "who beats `X` also beats all quiet lists near `X`" comes from the semicontinuity of the score, not from (d).
- **Detail D.** The paper bounds a speed. Lean cuts the segment into many short steps.
- **Detail B.** The paper cuts to a model in which the matrix of `c` is -1. In Lean it is near -1. This is enough, because Lean's Theorem 3 keeps it away from -1. The paper also changes the matrices of all elements with square 1 a little, so that they have square 1 exactly. Lean does not do this in Section 4. So there the matrix of `z'` has square 1 only up to a small error, and `P` is a projection only up to a small error; Lean never uses that it is one.
- **Errors.** Where the paper writes o(1), Lean has explicit numbers, and some constants differ a little. The numbers `η = 10⁻⁶`, 100 switches and `n ≥ 100 K / η` are those of the paper. In Section 4 the bounds are those of the paper: `n ≥ 6K`, 7/10, 4/5 and 9/10.

## From the usual definitions to those of Detail B

The paper means the usual definitions, and Detail B shows that they give at least what is used. This step is proved in Lean too, in [`Lamps/Usual.lean`](../../GroupApproximation/TwoTapes/Lamps/Usual.lean), on main since commit `580b5b48e`:

- `Text.Sofic.of_isSoficWeak`: permutations for every finite set and every error, any two of which differ in at least a fixed part of all places, for example 1/4;
- `Text.Hyperlinear.of_isHyperlinearWeak`: the same with unitary matrices at a fixed distance. Lean bounds the square of the distance, so 1/4 in the paper is 1/16 in Lean;
- `Text.MF.of_isCDEOperatorMF`: an embedding in the unitary group of the bounded sequences of matrices modulo those that tend to 0. This is the definition that the paper quotes. A form with finite sets and errors is equivalent to it for countable groups; the repository proves this as [`isOperatorMF_iff_isLocallyModelled`](../../GroupApproximation/Manuscript/MFRecognition/LocalityAndCertificates.lean).

With them, `Thirteen.paperGroup_usual` in [`Hotel/Usual.lean`](../../GroupApproximation/TwoTapes/Hotel/Usual.lean) is Theorem 1 for the usual definitions. One small difference to the source quoted for the first two: there the error is asked to be small for `g` and `k` in the finite set `F` only if `gk` is in `F` too. This becomes the same if `F` is made larger. The theorem is also proved directly for the definitions used elsewhere in this repository (`Thirteen.paperGroup_not_approximable`).

## The numbers of Detail A

Detail A says that `K = 1450` will do in Lemma 4, and how many rooms the two proofs then need. This is proved in [`Hotel/Numbers.lean`](../../GroupApproximation/TwoTapes/Hotel/Numbers.lean), on main since commit `d8873d14f`, and with the 8700 rooms of the first proof since `6716b2516`. It assumes nothing beyond what Lemma 4 assumes.

- `Thirteen.paperGroup_twelve`: every `s_∞` with `s` in `S` is a product of at most 12 elements of `S`;
- `Hotel.copies_free_number`: Lemma 4 with the `K` of the paper, `(ℓ² + 1)|S|`, for every group built in this way;
- `Thirteen.paperGroup_copies_free`: Lemma 4 for `G` with `K = 1450`, written out for lists in every model and for single matrices in strict models;
- `Thirteen.paperGroup_not_mf_with_numbers`: the first proof, carried out with `n = 8700`;
- `Thirteen.paperGroup_away_with_numbers`: the second proof, carried out with `n = 1.5 · 10¹¹`.

In the last two the number `n` stands in the proof, not in the statement. That every `n` from there on will do is `Hotel.awayOp_of_free` and `Hotel.away_of_free`. This file passed a build with warnings as errors, with only the three standard axioms, and it was in the fresh build with the second check by the kernel described at the top.

## A second group, with nine generators

This is **not the group of the paper**. Lean has a smaller group of the same kind too, on main since commit `1e428148a`. Six programs take the place of the ten, so with `σ`, `p_1` and `x` there are nine generators, and each of them undoes itself. The rooms stand in eight corridors. One of the six programs, `h`, runs all six at once, each in a corridor of its own, and so it also runs itself. The group is not sofic, not hyperlinear and not MF. The proofs are those for the group of the paper, because they work for every group that satisfies the conditions in the structure `Hotel`.

| Statement | In Lean | File |
|---|---|---|
| What each of the six programs does to a sequence | `Nine.program_z`, `Nine.program_a`, `Nine.program_a'`, `Nine.program_f`, `Nine.program_f'_first`, `Nine.program_f'_last`, `Nine.program_f'_stays`, `Nine.program_f'_other`, `Nine.program_h`, `Nine.program_h_nothing`, `Nine.program_h_sixth` | [Hotel/NineWords](../../GroupApproximation/TwoTapes/Hotel/NineWords.lean) |
| A program that runs itself | `Lamps.Letters.selfRun_eq`, `Lamps.Letters.selfRun_of_not_leaves` | [Lamps/SelfRun](../../GroupApproximation/TwoTapes/Lamps/SelfRun.lean) |
| The six programs are enough | `Nine.finitely_many_programs` | [Hotel/NineWords](../../GroupApproximation/TwoTapes/Hotel/NineWords.lean) |
| The nine moves, and the group | `Nine.nine`, `Nine.nineGroup`, `Nine.closure_nine` | [Hotel/Nine](../../GroupApproximation/TwoTapes/Hotel/Nine.lean) |
| **The theorem**; the same for the usual definitions | `Nine.nineGroup_theorem`, `Nine.nineGroup_usual` | [Hotel/NineTheorem](../../GroupApproximation/TwoTapes/Hotel/NineTheorem.lean) |
| At most 210 factors, and `K = 264606` | `Nine.nineGroup_factors`, `Nine.nineGroup_copies_forget` | [Hotel/NineNumbers](../../GroupApproximation/TwoTapes/Hotel/NineNumbers.lean), [Hotel/NineCount](../../GroupApproximation/TwoTapes/Hotel/NineCount.lean) |

## Not in Lean

- **The paper's remarks** that are not part of the proof, for example on a question of de la Harpe.

We know of no step in the proof of Theorem 1, as version 13 has it, that is missing. For version 14 the differences that we know are named at the top.

## Who has compared the statements

AI agents of this project only. One that had written none of the files compared the group, the definitions and the final theorems with the paper and found that they match; several remarks in the tables come from that report. Another, who wrote `Hotel/PaperGroup` but none of the files with the two proofs, compared Sections 4 to 8 and Detail D with these files and found no gap. For Section 4 this was the text up to version 12. The new Lean files for Section 4 were compared with the printed steps of version 13 by three AI agents, by reading only: the one who had written the argument of Steps 1 to 3, one who had written neither the text nor the Lean, and one who had written other Lean files of this proof. All three found that the statements agree, with the same constants, up to the differences named above. The proofs in these files were not checked by reading; Lean checked them. The two files on the usual definitions were each read by at least one agent who had not written them, and the first agent compared the three usual definitions in Lean with the printed ones in the two papers that Detail B quotes: they match. It also read the statements on the numbers of Detail A. The files with both proofs as in version 14 were compared with the text by one AI agent who had not written them, by reading only. All definitions, statements and numbers are right; the agent asked for repairs in the comments only, and they were made. The general theorems were read against a draft for another group, in which these two sections are the same up to the number `K`; the theorems for `G` were read against version 14 itself. The agent did not compare the proofs of Details B to E, or of properties (a) to (c) of the score, line by line. It did read the statements of property (c) for any probabilities. The statement of `theorem_one_as_in_text`, which is word for word that of `theorem_one`, was compared with Theorem 1, Section 1 and Details A and B by an agent who had not written it, together with the definitions of the group and of the three properties, and with the two papers that Detail B quotes. It matches, for version 15 too. It says more than the print in two points: it holds for every bijection, and it has the usual definitions as well. That the thirteen moves are different from each other is not part of the statement; the print does not claim it in Theorem 1. These were readings, not a check by machine: no program can check that the Lean statements say what the paper says.

## Earlier versions

Up to version 10 this page compared the paper with a Lean proof for other groups of this kind: a [finitely presented one](../../GroupApproximation/TwoTapes/Lamps/FinitePart.lean) and [one with two generators](../../GroupApproximation/TwoTapes/Lamps/TwoGenerators.lean), on main since commit `d822c285e`.
