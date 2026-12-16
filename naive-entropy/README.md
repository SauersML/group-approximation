# Infinite stabilizers force naive entropy zero

**The question.** In a survey written in 2017, Lewis Bowen asked (*Examples in the entropy theory of countable group
actions*, [arXiv:1704.06349v3](https://arxiv.org/abs/1704.06349v3), page 59, Question 9):

> If Γ ↷^T (X, µ) is ergodic and has positive naive entropy (topological or measure) then is Stab_T(x) finite for a.e. x?

**The answer.** For measure naive entropy it is yes, for every countable group. Ergodicity is not needed: if almost every
point of a probability-measure-preserving action has an infinite stabilizer, the naive entropy is 0. For topological naive
entropy the answer is no.

**Why it is interesting.** Entropy measures how much new information the group elements give when they move a point
around. A point with an infinite stabilizer is moved to the same place again and again, so there should be no entropy.
This was known for amenable groups, and for sofic entropy. Those proofs use that the group can be approximated by finite
objects. Naive entropy is defined by one formula for every countable group, and the theorem holds without any
approximation, also for groups that are not sofic. The difficulty is that the stabilizer changes from point to point,
while one finite set of group elements has to serve all points.

## The theorems

For a partition `P` and a finite nonempty set `W` of group elements, `P^W` is the common refinement of the partitions
`w⁻¹P`, `w ∈ W`. The naive entropy of `P` is the infimum of `H(P^W) / |W|` over all `W`. The naive entropy of the action
is the supremum over all countable measurable partitions of finite Shannon entropy.

[`NaiveEntropy/Challenge.lean`](NaiveEntropy/Challenge.lean) states three theorems, with Mathlib and its own definitions
only. It also says how each word of the question is read.

1. `naiveEntropy_eq_zero_of_infinite_stabilizers`. Let a countable group act on a standard probability space and preserve
   the measure. If almost every stabilizer is infinite, the measure naive entropy is 0.
2. `finite_stabilizers_of_naiveEntropy_pos`. If an ergodic action of a countable group has positive measure naive entropy,
   almost every stabilizer is finite. This is Bowen's question.
3. `not_topologicalVersion`. The same is false for topological naive entropy, by a shift with a fixed point; a stronger
   example follows from C. Liu, [arXiv:2607.20735v2](https://arxiv.org/abs/2607.20735v2), Theorem 1.4.

## Two consequences (not in Lean)

* **Rokhlin entropy.** For a free action it is at most the naive entropy of any generating partition of finite entropy
  (B. Seward, [arXiv:1602.06680](https://arxiv.org/abs/1602.06680), Theorem 1.5). This bound does not extend to actions
  with infinite stabilizers. Their naive entropy is always 0, by theorem 1, and their Rokhlin entropy can be positive:
  Bowen's article gives such an action of ℤ² on page 59 and credits it to an anonymous reviewer.
* **Sofic entropy.** T. Meyerovitch proved that positive sofic entropy forces finite stabilizers on a set of positive
  measure. Theorem 1 gives this again wherever sofic entropy is at most naive entropy. For free actions that bound is
  printed with proof (Seward, Theorem 7.5, who credits it to M. Abért, T. Austin, L. Bowen and B. Weiss). Bowen's article
  states it in general on page 56. We found no printed proof for actions that are not free, so we do not claim that
  theorem 1 contains Meyerovitch's.

## The idea

Suppose that every finite set `E` has entropy at least `h |E|`, with `h > 0`. Take a set `E` whose entropy per element is
nearly the smallest possible, and an element `g` that fixes many points. At these points `E g` gives the same information
as `E`. So `E ∪ E g` is twice as large but has clearly less than twice the entropy, which is impossible. For this, `E` and
`E g` have to be disjoint, and finitely many `g` must serve almost all points.

* `Weights.lean`, `Labels.lean`: entropy on a part of the space; what happens where `g` fixes every point.
* `Translate.lean`: if `g` has infinitely many conjugates, some right translate of `E` is disjoint from its image under `g`.
  This rests on B. H. Neumann's theorem on coverings by cosets.
* `Growth.lean`, `FixedPart.lean`: the points that are fixed only by elements with finitely many conjugates. There large
  finite sets are almost invariant, and labels repeat along the stabilizer.
* `Doubling.lean`: the argument above, for finitely many labels.
* `Countable.lean`: partitions into countably many sets.
* `Solution.lean`, `Topological.lean`: the three theorems.

## What this builds on

* **The question and the definitions** are Bowen's (Definitions 7 and 8). Topological naive entropy is due to P. Burton,
  [arXiv:1503.06360](https://arxiv.org/abs/1503.06360). Versions 1 and 2 of the article ask the question for Rokhlin
  entropy and mention naive entropy.
* **The model** is Meyerovitch's theorem, *Positive sofic entropy implies finite stabilizer*,
  [arXiv:1504.08137](https://arxiv.org/abs/1504.08137), Theorem 1.1. That labels repeat along the stabilizer is the idea of
  its proof. B. Weiss had pointed out the amenable case, and Seward proved a case for free groups
  ([arXiv:1205.5090](https://arxiv.org/abs/1205.5090)).
* **Related.** If infinitely many elements act trivially, the naive entropy is 0 (Bowen,
  [arXiv:1603.02621](https://arxiv.org/abs/1603.02621), Lemma 9.3). For sofic groups A. Alpeev and Seward bound sofic by
  Rokhlin entropy divided by the size of the stabilizers ([arXiv:1705.09707](https://arxiv.org/abs/1705.09707), Corollary
  1.12).
* **Neumann's theorem** (*Groups covered by permutable subsets*, 1954, Lemma 4.1) is used from Mathlib. The proof is
  written in Lean 4 with Mathlib, the work of many contributors.

What is added: the statement for naive entropy and for every countable group, and the argument for elements with infinitely
many conjugates, which has no counterpart in Meyerovitch's proof. If almost all stabilizers contain infinitely many
elements with finitely many conjugates, the theorem follows from the amenable case. We found no earlier answer to the
measure half; this is not a claim of priority. The papers of Weiss and Neumann and the journal version of Bowen's article
were not opened. We claim no approval by anybody cited here.

## What can be reused

* `exists_almost_invariant` (`Growth.lean`): finitely many elements with finitely many conjugates have arbitrarily large
  almost invariant finite sets, if the group has infinitely many such elements. The proof counts words and does not use
  amenability.
* `exists_translate_apart` (`Translate.lean`): for a finite set `E` and finitely many `g` with infinitely many conjugates,
  one `s` makes `E s` disjoint from `E s g` for all these `g`.
* `cent_prod_le`, `cent_le_of_factor` (`Countable.lean`): subadditivity and monotonicity of Shannon entropy for countably
  many labels, with values in `[0, ∞]`.
* `FairCoin.lean`: the fair-coin shift of ℤ is ergodic and has positive naive entropy.

## What stays open

The theorem says nothing about free actions. Whether every countable group has an essentially free action with naive
entropy 0 is Question 3 of the same article, and we know no general answer.

## Checking and authorship

AI agents, directed by Sauers, found the argument and wrote the Lean proof and all text. The AI systems used are not named
here. The written proof is on [this
page](https://github.com/SauersML/group-approximation/blob/main/research/positive-naive-entropy-finite-stabilizers-one-doubling.md).
Nothing is assumed: only the axioms `propext`, `Classical.choice` and `Quot.sound` are allowed, and the build prints them.
`ModelTests.lean` tries every definition on known examples. No human expert has reviewed this work.
Licence: Apache 2.0, see [`LICENSE`](LICENSE).
