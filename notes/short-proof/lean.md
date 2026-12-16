# The paper and the Lean proof, statement by statement

This page says which statements of the paper are proved in Lean 4 with Mathlib, under which name, and where the Lean proof goes another way than the paper.

**This page follows the earlier version of the paper** ([commit 78e3865458](https://github.com/SauersML/group-approximation/blob/78e3865458/notes/short-proof/lamps.tex)), also in its names and numbers. The present [lamps.tex](lamps.tex) is version 10, which proves the main step in another way. Of that new proof, only the lemma that copies are free is on main in Lean (`Hotel.late_copies_free` in [Hotel/Copies.lean](../../GroupApproximation/TwoTapes/Hotel/Copies.lean)), for every group with the properties listed there.

**In short.** Lean proves the main theorem as a statement about existence: there is a group with two generators that is not sofic, not hyperlinear and not MF. It does not prove that the paper's group `G`, with its given generators, is such a group. It has the same plan as the paper, but not the same proof: the hidden sign (Section 4) is done with another list and other estimates, so **the numbers 1/300 and 1/400 of Proposition 4 and the 10^8 rooms are not checked by Lean.**

All files are in [GroupApproximation/TwoTapes](../../GroupApproximation/TwoTapes). The names below are in the namespace `GroupApproximation.TwoTapes`.

## What is proved

| Theorem in Lean | File | Says |
|---|---|---|
| `Lamps.exists_two_generator_not_hyperlinear` | [Lamps/TwoGenerators.lean](../../GroupApproximation/TwoTapes/Lamps/TwoGenerators.lean) | There is a group with two generators that is not sofic, not hyperlinear and not MF |
| `Lamps.exists_finitely_presented_not_hyperlinear` | [Lamps/FinitePart.lean](../../GroupApproximation/TwoTapes/Lamps/FinitePart.lean) | There is a finitely presented group with the same three properties missing |
| `Lamps.exists_countable_not_hyperlinear` | [Lamps/Main.lean](../../GroupApproximation/TwoTapes/Lamps/Main.lean) | The same for a countable group, the group of the lamps itself |

**Checked by:** a build in GitHub Actions with warnings as errors, Lean 4.32.0, no `sorry`. Each of the three theorems uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The files are on main since commit `d822c285e`. Commit `7c3a0557a` tidied three helper files and changed no statement; it passed the same kind of build. For commit `d822c285e`, but not yet for `7c3a0557a`, all files of the project were also compiled afresh, with a second check by Lean's kernel, in [run 49746315848](https://github.com/SauersML/group-approximation/actions/runs/49746315848) ([log](lean-cold-build-d822c285e.txt); the count of `sorry` near its end is for all Lean files of the repository, and none is in these proofs).

**The definitions** of sofic, hyperlinear and MF are those of the repository: `IsSofic` in [Sofic.lean](../../GroupApproximation/Sofic/Sofic.lean), `IsHyperlinear` in [Hyperlinear.lean](../../GroupApproximation/Sofic/Hyperlinear.lean), `IsOperatorMF` in [OperatorMF.lean](../../GroupApproximation/Sofic/OperatorMF.lean). `IsHyperlinear` asks for more than the paper does: different elements must have squared distance at least 2 - ε, while the paper asks only that the matrix of `g` does not tend to 1. The two definitions are known to be equivalent, but this is not used. The step before it, `Lamps.center_hs`, excludes the paper's version directly: in *every* approximate representation the matrix of `c` is close to the matrix of 1.

## The table

"Same" means the same idea in the same order; details and constants can differ.

| In the paper | Name in Lean | File | Same route? |
|---|---|---|---|
| **Theorem 1** | `Lamps.exists_two_generator_not_hyperlinear` | Lamps/TwoGenerators | The statement is proved, for another group (see the row "Two generators") |
| Section 1, states and moves | `Lamps.move`, `Lamps.switch`, `Lamps.central` | Lamps/Signed | Same |
| Section 1, copies `b_P` | `Lamps.Letters.part` | Lamps/Programs | Same |
| **Lemma 2** and Detail A | `Lamps.exists_programs` | Lamps/Generate, Lamps/Involutions | Same. Lean says that some finite set `S` exists and does not write it down |
| The rooms and the maps `p_j`, formula (1) | `Lamps.door_program`, `Lamps.door_seen` | Lamps/Exchange | Same |
| The group `G` | `Lamps.lampGroup`; what is used about it: `Lamps.LampData`, `Lamps.exists_lampData` | Lamps/Data | **Differs.** In Lean the generators are all programs of `A` on both halves, all `p_j` in both halves, two switches and `σ`. That finitely many moves are enough is not proved, nor that this is the paper's `G` |
| `wx = c xw`, `c` is central, `c ≠ 1` | `Lamps.side_neg_switch`, `Lamps.central_comm_move`, `Lamps.central_ne_one` | Lamps/Data, Lamps/Signed | Same |
| Warm-up: no errors | `Lamps.hom_central` | Lamps/Exact | Same idea, for Lean's group (on main since commit `c70d9ef8b`): in every representation of finite dimension `c` acts as 1. `Lamps.finite_quotient_central` in Lamps/WarmUp is a version for homomorphisms to finite groups; it compares numbers of elements in place of dimensions |
| Models, "late" | `Model`, `late` | Model | Same |
| **Theorem 3** | `Lamps.no_minus_model` | Lamps/NoLamps | Proved for Lean's group, in a slightly stronger form: in all good enough models the matrix of `c` keeps a fixed distance from -1 |
| Detail B, from a model to one with `c = -1` | `Lamps.exists_reflection`, `Lamps.exists_round`, `Lamps.Cut.exists_model`, `Lamps.center_hs`, `Lamps.center_op` | Lamps/Reflection, Lamps/Round, Lamps/Corner, Lamps/Main | Same. One argument for both ways to measure errors |
| Detail B, all `g` with `g² = 1` made exact | | | Not needed in Lean |
| Lists: full, bounded, products, mixtures | `Full`, `Bdd`, `lmul`, `lavg` | Lists, Mix | Same |
| Pieces, Detail C | `exists_orth`, `covSet_compact` | OrthRep, CovSet | Same. In place of lists up to rotation Lean uses the matrix `cov`, which does not change when a list is rotated |
| The score and formula (3) | `sc`, `sc_orth` | Reciprocity | Same. Norms are not divided by `d` there, so 1/2 becomes `d / 2` |
| (a), (b) | `sc_lconj`, `sc_recip`, `sc_self` | Reciprocity | Same |
| (c) | `score_concave`, `sc_lavg_le` | Ridge, Hide | Same |
| (d) and Detail D | `sc_lip`, `score_lip` | Hide, Lipschitz | Same, with many small steps in place of a derivative |
| **Proposition 4** as stated, with its numbers | | | **Not in Lean.** What replaces it is the inequality `Lamps.lamp_bound` in Lamps/NoLamps |
| The list `H` | `testList` | Energy | **Another list:** `Y`, `YY`, `YYY` and `YQY` with `Q` made of `x` and `x*`, each with weight 1/4 |
| Step 1 and Detail E | `exists_nearFit` | NearFit | Same idea (Pythagoras), for this other list |
| Step 2 and Detail F: the rule is small | `penalty` | Penalty | **Lean proves it by another route.** It shows that `K*K` times the rule is small, where `K = wx - xw`, and does not use the sign yet |
| Step 3: so small a rule cannot guess well | `recover`, `Lamps.anti_bound` | Recover, Lamps/NoLamps | **Lean proves it by another route.** Because of the sign, `K` is nearly `2wx`, so `K*K` is nearly 4 and commutes with everything (`anti_bound`). Then `recover` says that `K` is small, which is false |
| Conclusion of Section 4 | `Lamps.lamp_bound`, `Lamps.no_lamps` | Lamps/NoLamps | **Other constants.** Lean gets: for some number of rooms and some error the data cannot exist |
| Formula (6), identities may be used on lists | `transfer` | Transfer | **Another route:** an estimate that holds in all exact actions holds in good enough models, by a limit. One such limit serves for all lists |
| **Lemma 5**, copies are free, and Detail G | `Lamps.exists_smooth`, `Lamps.ctl_smoothL` | Lamps/Smooth | Same, first for exact actions and then `transfer` |
| **Lemma 6**, the winner | `pick_side` | PickSide, Minimax | **Another route:** Sion's minimax theorem from Mathlib in place of the smallest sum of squares. And Lean does not use the swap `σ` here: it finds a winner in one of the two halves |
| **Lemma 7** (i) | `Lamps.LampRooms.commH`, `Lamps.exists_lampRooms` | Lamps/Leave | Same |
| **Lemma 7** (ii) and Detail H | `Lamps.leave_core`, `Lamps.exists_lampRooms`, `exists_completion` | Lamps/Leave, Complete | Same |
| End of the proof: one room is left out | `lnorm_drop_le`, `Lamps.sc_room_le`, `Lamps.hide` | DropRoom, Lamps/Hide | Same |
| Two generators | `Lamps.exists_two_generator` | Lamps/TwoGenerators | **Another route:** a direct construction with a shift, not the theorem of Higman, Neumann and Neumann |
| A finitely presented example | `Lamps.AwayFromMinusOne.exists_finitely_presented` | Lamps/FinitePart | Same |
| Where finite size matters; where the rooms matter; a general criterion | | | Not in Lean |

## Not covered

* The paper's own group with its finite list of generators, and all numbers in Sections 4 and 6.
* The page [size.tex](size.tex) on how large an imitation must be.
* The new version of the proof with a fixed point, which is not in this folder yet.
* That the definitions of the repository mean what the literature means. A reader has to compare them.
