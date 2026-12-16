---
rg: 2
id: positive-naive-entropy-forces-finite-stabilizers
kind: claim
title: An ergodic action with positive naive entropy has finite stabilizers, for every countable group (a question of Bowen)
distinct_from:
  alpeev-seward-stabilizer-growth-kills-outer-entropy: that is about Rokhlin and outer entropy of factors; this is about naive entropy, and has no entropy assumption.
  free-actions-with-zero-naive-entropy: that builds free actions with zero naive entropy; this is about actions that are far from free.
---
Let a countable group `Γ` act on a standard probability space `(X, μ)` and preserve `μ`. For a partition `P` of `X` with finite entropy and a finite set `F ⊂ Γ` let `P^F` be the common refinement of the partitions `f^{-1}P`, `f ∈ F`. The *naive entropy* of `P` is the infimum of `H(P^F)/|F|` over all finite nonempty `F`. The naive entropy of the action is the supremum over all `P`. For amenable groups it is the usual entropy.

**Theorem.** If the stabilizer of almost every point is infinite, then the action has naive entropy 0. So an ergodic action with positive naive entropy has finite stabilizers at almost every point.

There is no condition on the group (it need not be sofic) and none on the action.

**The printed question.** L. Bowen, *Examples in the entropy theory of countable group actions*, arXiv:1704.06349v3, page 59, Question 9: "If Γ↷^T(X, µ) is ergodic and has positive naive entropy (topological or measure) then is Stab_T(x) finite for a.e. x?"
- *Measure* naive entropy: yes, by the theorem.
- *Topological* naive entropy: no. The full shift `{0,1}^Γ` has positive topological naive entropy for every `Γ`. If `Γ` is infinite, the point mass at a constant sequence is an ergodic measure with infinite stabilizer `Γ`. This is a trivial example, and no arXiv version of the source excludes it. In Section 6 of the proof there is a better one: an ergodic measure on `{0,1}^Γ` that is positive on every nonempty open set, with infinite stabilizers at almost every point, for the group `Γ` of permutations of the natural numbers that move finitely many points.

*How the question changed.* Versions 1 and 2 of the source (April 2017) ask it for Rokhlin entropy and add: "The same question makes sense with naive entropy (topological or measure) in place of Rokhlin entropy." Version 3 (December 2018) gives a counterexample for Rokhlin entropy and keeps naive entropy. We have not seen the text in the journal (Ergodic Theory Dynam. Systems 40 (2020), 2593-2680).

**What was known.** The same statement for sofic entropy (T. Meyerovitch, *Positive sofic entropy implies finite stabilizer*, Entropy 18 (2016), arXiv:1504.08137), and for amenable groups (B. Weiss). If almost all stabilizers have at least `k` elements, sofic entropy is at most `1/k` times Rokhlin entropy (A. Alpeev and B. Seward, arXiv:1705.09707, Corollary 1.12). For naive entropy: the case where infinitely many elements of `Γ` act trivially (Bowen, *Zero entropy is generic*, arXiv:1603.02621, Lemma 9.3). The difficulty is that the stabilizer changes from point to point, while the set `F` has to be the same for all points.

**Two proofs.** `positive-naive-entropy-forces-finite-stabilizers-proof` came first. `positive-naive-entropy-finite-stabilizers-one-doubling` is shorter, about half a page: it doubles only once, a set `F` that is nearly optimal for one partition, and first moves `F` by a translation so that the two halves are disjoint. Each proof was read by one AI agent other than its author. No human has checked either.

**The idea of the first proof.** Double the set `F` again and again: `F ∪ kF` with a well chosen `k`. At points of the orbit that are fixed by `k` the new half gives nothing new. To know which points these are costs one bit for each point that we have seen so far. If the number of different points in `Fx` is a small part of `|F|`, this price is small too. An infinite stabilizer offers infinitely many choices of `k`, so the sets `F` and `kF` can be kept disjoint while the gain does not fade.

**What it does not say.** The Rokhlin entropy of an ergodic action with infinite stabilizers can be positive: the source gives an action of `Z^2` through its quotient `Z` (page 59) and credits it to an anonymous reviewer. This action has naive entropy 0. For free actions the Rokhlin entropy is at most the naive entropy of any generating partition of finite entropy (B. Seward, arXiv:1602.06680, Theorem 1.5). This bound does not extend to actions with infinite stabilizers.

**Does it follow in a few lines from known results?** We know no published theorem from which it does; the result is short, not deep. One part does follow. Let `Δ` be the subgroup of the elements with finitely many conjugates. It is amenable. If almost every stabilizer has infinitely many elements in `Δ`, the naive entropy is at most the entropy of the action of `Δ`, and this is 0 by the theorem for amenable groups. For ergodic actions the other case, in which an element with infinitely many conjugates has fixed points of positive measure, is the new part. Meyerovitch's theorem is about sofic entropy and gives no upper bound for naive entropy, so it does not help.

**Search** (2026-12-16): the index of this repository; four web searches; the titles of the 45 papers that Semantic Scholar lists as citing the source; arXiv papers with "naive entropy" in the abstract; the text of arXiv:1603.02621, 1503.06360, 1901.02657 and 2410.12528 for "stabilizer"; Zenodo; four web searches by the reviewer. We found no earlier answer. This is not a priority claim.
