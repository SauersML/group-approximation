---
rg: 2
id: zero-naive-entropy-is-disjoint-from-bernoulli-shifts
kind: claim
title: For every countable group, a partition with zero naive entropy is independent of the Bernoulli shift in every joining; so actions with zero naive entropy are disjoint from all Bernoulli shifts and from their factors
distinct_from:
  free-actions-with-zero-naive-entropy: that builds free actions with zero naive entropy; this says what zero naive entropy forbids.
  positive-naive-entropy-forces-finite-stabilizers: that bounds the stabilizers of actions with positive naive entropy; this is about joinings.
---
Let `Γ` be a countable infinite group. All actions preserve a probability measure on a standard space. For a partition `P` and a finite set `F ⊂ Γ` let `P^F` be the common refinement of the partitions `f^{-1}P`, `f ∈ F`. The naive entropy of a finite partition is

    h(P) = inf_F H(P^F)/|F|      (F finite and not empty),

and an action has zero naive entropy if `h(P) = 0` for all finite `P`. (L. Bowen takes all partitions of finite entropy. By Lemma 7.3 of the paper cited below, finite ones are enough.) A Bernoulli shift is the action of `Γ` on `(B, β)^Γ`, for any probability space `(B, β)`. Two actions are *disjoint* if the product is their only joining.

**Lemma.** Let `Γ` be a countable infinite group. Nothing else is assumed about `Γ`.
1. Let an action of `Γ` on `X` be joined in any way with a Bernoulli shift. Let `P` be a finite partition of `X` and `Q` a finite partition of the shift that depends only on the coordinate at 1. Then the mutual information satisfies `I(P; Q) <= h(P)`.
2. Let `P` be a finite partition of `X` with `h(P) = 0`. Then `P` is independent of the Bernoulli shift in every joining, whatever the naive entropy of the action on `X` is. The same holds for factors of Bernoulli shifts. So an action with zero naive entropy is disjoint from every factor of a Bernoulli shift.
3. Let `P` be a finite partition of a factor of a Bernoulli shift. If `P` has more than one set of positive measure, then `h(P) > 0`.

**One partition says less than the whole action.** Let the free group on `a`, `b` act on `{0,1}^{F_2/<a>}`, and let `P` be the partition by the coordinate at the coset `<a>`. Then `P^F = P` for `F ⊂ <a>`, so `h(P) = 0`, and part 2 applies to `P`. But the partition `R` by the coordinates at `<a>` and at `b<a>` has `h(R) >= log 2`: the pairs `f^{-1}<a>`, `f^{-1}b<a>`, `f ∈ F`, are `|F|` edges of a tree, and `|F|` edges of a tree have at least `|F| + 1` end points.

**Relation to print.** L. Bowen, *Zero entropy is generic* (arXiv:1603.02621, Entropy 18 (2016) 220), Theorem 8.1 (p. 25 of the arXiv version), compares five strengthenings of zero entropy for ergodic essentially free actions. Among them are (5) zero naive entropy, (3) disjointness from all actions with completely positive Rokhlin entropy, and (2) disjointness from all Bernoulli shifts. The paper shows that (5) implies (3) for every countable group, and that (3) implies (2) if `Γ` is sofic. It remarks: "If `Γ` is nonsofic then we do not know whether Bernoulli shifts over `Γ` have positive Rokhlin entropy. This is why we cannot say whether" (3) implies (2) "unconditionally". Part 2 gives that (5) implies (2) for every countable group, without a detour through Rokhlin entropy. It does not say whether (3) implies (2). For some groups that are not sofic (3) does not imply (2): `bernoulli-shift-disjoint-from-all-cpe-actions`.

For whole actions part 2 also follows in a few lines from the same paper. By the argument there for "(4) implies (3)", an action that is not disjoint from a Bernoulli shift has an infinite self-joining that shares a nontrivial factor with the shift. By Proposition 7.2 there this factor has zero naive entropy if the action has, and part 3 excludes this. So this page is a lemma, not a new result in entropy theory. We did not find it stated. For `Γ = Z` part 2 is a theorem of Furstenberg (1967), and for amenable groups it is classical.

**Joinings.** The same paper (after the proof of Proposition 7.2) leaves open whether zero naive entropy is closed under joinings, for example under products. For products Bowen's survey *Examples in the entropy theory of countable group actions* (arXiv:1704.06349, the section on naive entropy) says, without a proof, that naive entropy is additive. It is closed under all joinings: the packing argument that is written out for products in `free-actions-with-zero-naive-entropy-proof` uses only the entropies of partitions of each of the two spaces, so it works for every joining.

**The converse of part 2 is false.** Free groups have free actions that are disjoint from all Bernoulli shifts and have infinite naive entropy: `disjoint-from-bernoulli-but-infinite-naive-entropy`.

**Status.** Proved on the page `zero-naive-entropy-is-disjoint-from-bernoulli-shifts-proof`, written on 2026-12-16. A second reader read the proof line by line and found it correct; the review is in `research-reviews/`. After that, parts 2 and 3 were stated for single partitions, as the reader had proposed. No human expert has read it, and there is no Lean version.

**Search** (2026-12-16): the sources of two papers of Bowen (arXiv:1603.02621, arXiv:1704.06349) and of P. Burton, *Naive entropy of dynamical systems* (arXiv:1503.06360), read for "disjoint", "joining" and "Pinsker"; two web searches. The proof is so short that it may well be known. This is not a priority claim.
