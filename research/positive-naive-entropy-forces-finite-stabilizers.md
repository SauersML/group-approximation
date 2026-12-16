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
- *Topological* naive entropy: no. The full shift `{0,1}^Γ` has positive topological naive entropy for every `Γ`. If `Γ` is infinite, the point mass at a constant sequence is an ergodic measure with infinite stabilizer `Γ`. This is a trivial example. In Section 6 of the proof there is a better one: an ergodic measure on `{0,1}^Γ` that is positive on every nonempty open set, with infinite stabilizers at almost every point, for the group `Γ` of permutations of the natural numbers that move finitely many points.

**What was known.** The same statement for sofic entropy (T. Meyerovitch, *Positive sofic entropy implies finite stabilizer*, Entropy 18 (2016), arXiv:1504.08137), and for amenable groups (B. Weiss). For naive entropy: the case where infinitely many elements of `Γ` act trivially (Bowen, *Zero entropy is generic*, arXiv:1603.02621, Lemma 9.3). The difficulty is that the stabilizer changes from point to point, while the set `F` has to be the same for all points.

**The idea.** Double the set `F` again and again: `F ∪ kF` with a well chosen `k`. At points of the orbit that are fixed by `k` the new half gives nothing new. To know which points these are costs one bit for each point that we have seen so far. If the number of different points in `Fx` is a small part of `|F|`, this price is small too. An infinite stabilizer offers infinitely many choices of `k`, so the sets `F` and `kF` can be kept disjoint while the gain does not fade.

**What it does not say.** The Rokhlin entropy of an ergodic action with infinite stabilizers can be positive: the source gives an action of `Z^2` through its quotient `Z`. (This action has naive entropy 0. So the inequality between Rokhlin and naive entropy, printed there as Theorem 2.15 for all ergodic actions, fails for it. Seward states it for free actions: arXiv:1602.06680, Theorem 1.5.)

**Does it follow in a few lines from known results?** Neither we nor the reviewer found such a way. For sofic groups Meyerovitch's theorem gives a bound for sofic entropy only, which is at most the naive entropy, so it does not help.

**Search** (2026-12-16): the index of this repository; four web searches; the titles of the 45 papers that Semantic Scholar lists as citing the source; arXiv papers with "naive entropy" in the abstract; the text of arXiv:1603.02621, 1503.06360, 1901.02657 and 2410.12528 for "stabilizer"; Zenodo; four web searches by the reviewer. We found no earlier answer. This is not a priority claim.
