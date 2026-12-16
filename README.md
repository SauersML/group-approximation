# Positive measure naive entropy forces finite stabilizers

**State of the build.** This package uses Lean 4.37.0 and had not been compiled under it when this text was written. The
run of the workflow `Palomar package` for a commit shows whether it builds, which axioms the theorem uses, and the result
of the kernel check. The same proof was compiled under Lean 4.32.0 in the repository.

A countable group acts on a probability space and preserves the measure. The *naive entropy* of the action measures how
much information the labels of the points `w x` give for each element `w` of a finite set `W`, if `W` is chosen as well
as possible. L. Bowen asked whether an ergodic action with positive naive entropy must have finite stabilizers at almost
every point. The result of this package is that this holds for *measure* naive entropy, for every countable group. It is
a small result with a short proof, and it is new as far as we know.

The question as printed also names *topological* naive entropy. For that the answer is no, by a trivial example. It has
no weight of its own and is included only so that the theorem covers the whole printed question.

## The question

L. Bowen, *Examples in the entropy theory of countable group actions*, arXiv:1704.06349v3 (December 2018), page 59,
Question 9:

> If Γ ↷^T (X, µ) is ergodic and has positive naive entropy (topological or measure) then is Stab_T(x) finite for a.e. x?

This is the text of version 3. Versions 1 and 2 (April 2017) ask Question 9 for Rokhlin entropy and add that the same
question makes sense with naive entropy. Version 3 gives a counterexample for Rokhlin entropy and keeps naive entropy.
We have not seen the text in the journal (Ergodic Theory Dynam. Systems 40 (2020), 2593–2680).

## Earlier work

On 16 December 2026 we looked at the titles of the 45 papers that Semantic Scholar lists as citing the article, at the
arXiv papers with "naive entropy" in the abstract, at the text of arXiv:1603.02621, 1503.06360, 1901.02657 and
2410.12528 for "stabilizer", and made eight web searches. A second AI agent looked at the titles of the papers that cite
arXiv:1504.08137 (9) and 1603.02621 (17), searched the text of 18 papers for "naive" and "stabilizer", and made four more
web searches. On Zenodo no mathematical record has "naive entropy" in its title or description. The public list of
results at nilradical.ai (109 results at 16:42 UTC) does not contain the question. We found no earlier answer. MathSciNet
and zbMATH were not searched, and most of the citing papers were not opened. A search can miss work, and no claim of
priority is made.

**What was known and what is new.** T. Meyerovitch (*Positive sofic entropy implies finite stabilizer*, Entropy 18
(2016), arXiv:1504.08137v3, Theorem 1.1) proved that an ergodic action of a countable sofic group with positive sofic
entropy has finite stabilizers at almost every point. The proof counts labellings of finite models of the group, where
large stabilizers force the labels to repeat. New here, as far as we know, are the statement for measure naive entropy,
for every countable group, and the argument for points fixed by an element with infinitely many conjugates (steps 4 and 5
below), which has no counterpart in that paper. Step 3 uses the same idea of repeating labels, on an almost invariant
finite set in the group instead of a finite model; step 2, which finds such sets, is not in that paper. Steps 1, 6 and 7
are standard. The statement is the natural analogue of Meyerovitch's theorem.

Other results near this one:

* B. Weiss had pointed out the case of amenable groups in a remark, as Meyerovitch (page 1) and Bowen (page 58) say; we
  did not open the survey of Weiss. An earlier case for free groups is in B. Seward, arXiv:1205.5090.
* A. Alpeev and B. Seward, arXiv:1705.09707, Corollary 1.12: if almost all stabilizers have at least `k` elements, the
  sofic entropy is at most `1/k` times the Rokhlin entropy.
* L. Bowen, *Zero entropy is generic*, arXiv:1603.02621, Lemma 9.3: the naive entropy is `0` if infinitely many elements
  of the group act trivially.

A part of the result follows from known theorems. Let `Δ` be the subgroup of the elements with finitely many conjugates.
It is amenable. If almost every stabilizer has infinitely many elements in `Δ`, the naive entropy is at most the entropy
of the action of `Δ`, and this is `0` by the known case of amenable groups. For ergodic actions the other case is new, as
far as we know: there an element with infinitely many conjugates has fixed points of positive measure. The Lean proof
covers both cases and assumes none of these theorems.

## The statement

[`NaiveEntropy/Challenge.lean`](NaiveEntropy/Challenge.lean) states the result using only Mathlib and the definitions in
that file. The theorem `question_9` has two halves. The first is the result; the second is the trivial example.

1. `MeasureVersion`: let a countable group `Γ` act on a standard Borel space `X` by measurable maps, and let `μ` be a
   probability measure for which the action is ergodic (this includes that it preserves `μ`). If the measure naive
   entropy is positive, then the stabilizer of `μ`-almost every point is finite. The naive entropy of a partition is the
   infimum of `H(P^W) / |W|` over the finite nonempty sets `W ⊆ Γ`, where `P^W` is the common refinement of the
   partitions `w⁻¹P`. The naive entropy of the action is the supremum over all countable measurable partitions of finite
   entropy (Definition 7 of the article).
2. `¬ TopologicalVersion`: the same sentence for a continuous action on a compact metrizable space, with topological
   naive entropy (Definition 8 of the article) in place of measure naive entropy, is false.

**The second half is a trivial example.** The shift of the integers on the sequences `ℤ → {false, true}` has positive
topological naive entropy. The measure of one constant sequence is ergodic, and the whole group fixes this sequence. It
shows only that the topological naive entropy of `X` says nothing about the points that `μ` sees. The answer stays no if
`μ` has to be positive on every nonempty open set; that example is in Section 6 of the [page of the first
proof](https://github.com/SauersML/group-approximation/blob/main/research/positive-naive-entropy-forces-finite-stabilizers-proof.md)
and is not formalized.

**How the words are read.** Sets in a partition may be empty, so finite partitions are included. `W = ∅` is left out, as
on page 9 of the article. The action is a group action at every point; the article allows exceptions of measure zero, and
the Challenge says why these can be removed. Groups and spaces live in `Type`, which is no restriction for countable
groups and standard Borel spaces.

## The proof

Suppose that almost all stabilizers are infinite. We show that the measure naive entropy is `0`.

1. **Entropy on a part of the space** (`Weights.lean`, `Labels.lean`). For a set `A` and a labelling of the points let
   `L_A` be the measure of `A` times the entropy inside `A`. Cutting the space into `r` parts changes the entropy by at
   most `log r`. A right translate `E g` of a finite set `E` has the same entropy on the whole space as `E`. Where `g`
   fixes every point, `E`, `E g` and `E ∪ E g` give the same labels.
2. **Slow growth** (`Growth.lean`). Let `K` be a finite set that contains `1` and is closed under conjugation by the
   whole group. In a word over `K` all copies of one letter can be moved to the front. So the powers of `K` do not grow
   by a fixed factor in every step, and there are large finite sets that are almost invariant under `K`. This replaces
   the use of amenability.
3. **Points fixed only by elements with finitely many conjugates** (`FixedPart.lean`). On the set `Y` of these points
   take a finite set `K` that contains many elements of most of the stabilizers, and a large set `F` that is almost
   invariant under `K`. Then the labels of the points `f x`, `f ∈ F`, repeat so often that their entropy on `Y` is at
   most `ε |F|`.
4. **Moving a set** (`Translate.lean`). If each of finitely many elements `g` has infinitely many conjugates, every
   finite set `E` has a right translate `E s` that is disjoint from `E s g` for all these `g`. This uses a theorem of
   B. H. Neumann: a group is not a finite union of cosets of subgroups of infinite index.
5. **One doubling** (`Doubling.lean`). Suppose that the entropy of `E` is at least `h |E|` for every finite nonempty `E`,
   with `h > 0`. Among the sets that have little entropy on `Y` take a large one with nearly the smallest entropy for
   each element, moved as in step 4. Finitely many `g` with infinitely many conjugates fix almost all points outside `Y`.
   If `E` had much entropy on the fixed points of one of them, `E ∪ E g` would have twice as many elements but clearly
   less than twice the entropy, which is impossible. So `E` has little entropy everywhere, a contradiction.
6. **Countable partitions** (`Countable.lean`). A partition of finite entropy is a finite one together with a rest of
   small entropy, so the result for finitely many labels carries over.
7. **The ergodic statement** (`Solution.lean`). The points with finite stabilizer form a measurable invariant set. For an
   ergodic action it has full measure or measure `0`. In the second case the naive entropy is `0` by steps 1 to 6.

The trivial example is in `Topological.lean`. Steps 1 to 6 follow the [second, shorter
proof](https://github.com/SauersML/group-approximation/blob/main/research/positive-naive-entropy-finite-stabilizers-one-doubling.md)
in the repository, with two changes: step 2 counts words and does not use amenability, and the sets of fixed points in
step 5 may overlap.

## Checking it

The Challenge is not imported by any other file, because its theorem is not proved there. `NaiveEntropy/Defs.lean` repeats
its definitions word for word, and the proof files use this copy. `Solution.lean` proves the compared theorem
`NaiveEntropy.question_9`.

`comparator-naive-entropy.json` names the compared theorem. The workflow `Palomar package` builds the package and prints
the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed). It then checks every
module except the Challenge again in Lean's kernel with `leanchecker`; Mathlib is not checked again. On commits marked
`[preflight]` it also runs the complete Palomar preflight.

`NaiveEntropy/ModelTests.lean` tries each definition on examples where the answer is known. `NaiveEntropy/FairCoin.lean`
shows that the hypotheses of the first half can hold for an infinite group: the shift of the integers with independent
fair coins is ergodic, and its measure naive entropy is at least `log 2`. Neither file is part of the statement.

## How it was made

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument and wrote the Lean
proof and all text, this file included. The first written proof was committed to
[SauersML/group-approximation](https://github.com/SauersML/group-approximation) on 16 December 2026 (commit `b8af448cb`),
the shorter one on the same day (commit `d9a90548b`), and so was the Lean proof for Lean 4.32.0 (commit `59ef215f2`).
Each written proof was read by one AI agent other than its author. Three AI agents compared the formal statement with the
article and found that it matches; one of them had not seen the proof. No human expert has reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
