# Infinite stabilizers force naive entropy zero

**The question.** In 2017 Lewis Bowen asked in the survey *Examples in the entropy theory of countable group actions*
([arXiv:1704.06349v3](https://arxiv.org/abs/1704.06349v3), page 59, Question 9; Ergodic Theory Dynam. Systems 40, 2020):

> If Γ ↷^T (X, µ) is ergodic and has positive naive entropy (topological or measure) then is Stab_T(x) finite for a.e. x?

The versions of April 2017 ask this for Rokhlin entropy and add that it makes sense for naive entropy. The version of
December 2018 has the words above.

**The answer.** For measure naive entropy it is yes, for every countable group, and more is true: if almost every point of a
probability-measure-preserving action, ergodic or not, has an infinite stabilizer, then the naive entropy is 0. For
topological naive entropy the answer is no.

**Why it is interesting.** Entropy measures how much new information we get when group elements move a point around. A point
with an infinite stabilizer is moved to the same place again and again, so there should be no entropy. For amenable groups,
and for the sofic entropy of sofic groups, this was known, and the proofs use that the group is approximated by finite
objects. Naive entropy is defined by one formula for every countable group, and the theorem needs no such approximation.
If the group is not amenable, the naive entropy is always 0 or infinite (Bowen,
[arXiv:1603.02621](https://arxiv.org/abs/1603.02621), Theorem 7.1), and infinite stabilizers decide for 0.
The difficulty is that the stabilizer changes from point to point, while one finite set of group elements has to serve
all points.

Rokhlin entropy behaves differently. For free actions of infinite groups Rokhlin entropy is at most the naive entropy of a
generating partition (B. Seward, [arXiv:1602.06680](https://arxiv.org/abs/1602.06680), Theorem 1.5). The two entropies can
differ here: Bowen's survey gives an action of ℤ² with infinite stabilizers and positive Rokhlin entropy on page 59, credited
to an anonymous reviewer, while by the theorem naive entropy is always 0.

## The theorems

For a countable partition `P` and a finite nonempty set `W ⊆ Γ` let `P^W` be the common refinement of the partitions
`w⁻¹P`, `w ∈ W`. The naive entropy of `P` is the infimum of `H(P^W) / |W|` over all `W`, where `H` is Shannon entropy. The
naive entropy of the action is the supremum over all countable measurable partitions of finite entropy.

1. `naiveEntropy_eq_zero_of_infinite_stabilizers`. Let a countable group act on a standard probability space and preserve
   the measure. If the stabilizer of almost every point is infinite, the naive entropy of the action is 0.
2. `finite_stabilizers_of_naiveEntropy_pos`. If an ergodic action of a countable group has positive naive entropy, the
   stabilizer of almost every point is finite. This is Bowen's question for measure naive entropy.
3. `not_topologicalVersion`. The same is false for topological naive entropy, by a shift with a fixed point; a stronger
   example follows from C. Liu, [arXiv:2607.20735v2](https://arxiv.org/abs/2607.20735v2), Theorem 1.4.

## The idea

Suppose that the smallest possible entropy per element is `h > 0`, and take a finite set `E` of group elements that nearly
reaches it. At a point fixed by `g` the set `E g` shows the same labels as `E`. So if `E` had much entropy on the fixed
points of `g`, the set `E ∪ E g`, twice as large, would have clearly less than twice the entropy, and its entropy per
element would be below `h`. This is impossible. So `E` has little entropy wherever such a `g` fixes the points.

1. *Two parts of the space.* `Z` is the set of the points fixed by some `g` with infinitely many conjugates. The other
   points, the set `Y`, are fixed only by elements with finitely many conjugates.
2. *The part `Y`.* Finitely many elements with finitely many conjugates generate a group that grows
   slowly: in a word all copies of one letter can be moved to the front. So there are large finite sets `F` that are
   almost invariant under them. Along `F` the labels of a point repeat on the classes of its stabilizer. There are few
   classes, so `F` has little entropy on `Y`. From now on `E` is taken only among the sets with little entropy on `Y`.
3. *The part `Z`.* The doubling needs `E` and `E g` to be disjoint. If no right translate of `E` had this
   property, finitely many cosets of centralizers of infinite index would cover the group, and B. H. Neumann's theorem
   excludes that. So `E` has little entropy on the fixed points of each of finitely many `g`.
4. *Together.* The fixed points of finitely many `g` cover all but a small part of `Z`. So the entropy of `E` is less than
   `h |E|` on the whole space, a contradiction. This proves the theorem for finite partitions.
5. *Countable partitions.* A partition of finite entropy is a finite one, up to a part of small entropy.
6. *Ergodic actions.* The points with finite stabilizer form an invariant measurable set, so they have measure 0 or 1.

## What this builds on

* Bowen asked the question and wrote the definitions used here; the idea is in a preprint of Bowen of 2014, as P. Burton
  reports. T. Downarowicz, B. Frej and P.-P. Romagnoli ([2015](https://arxiv.org/abs/1502.07459), Theorem 4.2 and Section 5)
  prove that for amenable groups the infimum gives the usual entropy, and consider the same formula for arbitrary groups. So
  for amenable groups the theorem is the case that Weiss pointed out, and the part `Y` in step 2 also follows from that case.
  Topological naive entropy is due to Burton ([arXiv:1503.06360](https://arxiv.org/abs/1503.06360)).
* The model is T. Meyerovitch, *Positive sofic entropy implies finite stabilizer*
  ([arXiv:1504.08137](https://arxiv.org/abs/1504.08137)). That labels repeat along the stabilizer is the idea of that proof.
  B. Weiss had pointed out the amenable case, and Seward proved a case for free groups
  ([arXiv:1205.5090](https://arxiv.org/abs/1205.5090)). A. Alpeev and Seward bound sofic entropy by Rokhlin entropy divided
  by the size of the stabilizers ([arXiv:1705.09707](https://arxiv.org/abs/1705.09707), Corollary 1.12).
* For naive entropy Bowen had proved the case in which infinitely many elements act trivially
  ([arXiv:1603.02621](https://arxiv.org/abs/1603.02621), Lemma 9.3).
* T. Hauser and F. M. Schneider ([arXiv:2202.02088](https://arxiv.org/abs/2202.02088), Corollary 6.8; Ergodic Theory Dynam.
  Systems 45, 2025, 1461-1502) proved that the naive entropy is 0 for every measure-preserving action of a topological group that
  contains an infinite precompact subset. Their actions are continuous: `μ(A △ gA)` tends to 0 as `g` tends to 1. This is a
  condition on the topology of the group, not on stabilizers, and a discrete group has no such subset.
* B. H. Neumann's theorem on coverings by cosets (1954) is taken from Mathlib. The lemma in step 3 (`exists_translate_apart`)
  is a case of the separation lemma of P. M. Neumann (1976; [lecture notes](https://arxiv.org/abs/2307.11564), Theorem 3.1):
  if all orbits of a group are infinite, some element moves a given finite set off another one. Here the group acts on itself
  by conjugation.
* The proof is written in Lean 4 with Mathlib, the work of many contributors.

Added here: the theorem for naive entropy and all countable groups, and the doubling in step 3, which has no counterpart in
Meyerovitch's proof. We found no earlier answer for measure naive entropy.

We did not open the papers of Weiss, of B. H. Neumann (1954) and of P. M. Neumann (1976), Bowen's preprint of 2014, or the
journal version of Bowen's survey. We claim no approval by anybody
cited here.

## What can be reused

* `exists_almost_invariant`. Let `K` be a finite set of elements with finitely many conjugates, in a group with infinitely
  many such elements. For every `C` and `δ > 0` there is a finite nonempty set `F` with `|F| ≥ C` such that `f k ∉ F` for some
  `k ∈ K` holds for at most `δ |F|` elements `f ∈ F`. The proof counts words and does not mention amenability.
* `exists_translate_apart`. Let `E` and `G₀` be finite sets of group elements, where every `g ∈ G₀` has infinitely many
  conjugates. Then there is one `s` such that `E s` and `E s g` are disjoint for all `g ∈ G₀`.
* `cent_le_of_factor`, `cent_prod_le`. For labellings with countably many labels and entropy in `[0, ∞]`: a labelling that is
  determined by another has no more entropy, and a pair has at most the sum of the two entropies.
* `exists_ergodic_pos_naiveEntropy`. There is an ergodic action of an infinite countable group with positive naive entropy.
  It is the shift of ℤ on sequences of independent fair coins, and its naive entropy is at least `log 2`.

## Scope

The theorem says nothing about actions with finite stabilizers, in particular about free actions. The example for
topological naive entropy uses a measure on a single point; the case of a measure with full support is not treated.

The proof assumes nothing beyond the three standard axioms of Lean: `propext`, `Classical.choice` and `Quot.sound`.

AI agents, directed by Sauers, found and formalized the proof and wrote this text. The AI systems used are not named here.
No human expert has checked it. Released under the [Apache License 2.0](LICENSE).
