---
rg: 2
id: sofic-entropy-is-at-most-naive-entropy
kind: claim
title: Sofic entropy is at most naive entropy, for every measure-preserving action of a sofic group, free or not
distinct_from:
  positive-naive-entropy-forces-finite-stabilizers: that bounds naive entropy by the size of the stabilizers; this compares naive entropy with sofic entropy.
---
Let `G` be a countable sofic group with a sofic approximation `Σ`, and let `G` act on a standard probability space `(X, μ)` and preserve `μ`. The *naive entropy* of the action is the supremum of `inf_F H(α^F)/|F|` over all countable partitions `α` of finite entropy, where `F` runs over the finite nonempty subsets of `G` and `α^F` is the common refinement of the partitions `f^{-1}α`, `f ∈ F`.

**Theorem.** `h_Σ(μ) <= h_naive(μ)`. The action need not be free or ergodic.

**Whose theorem this is.** The inequality is not ours.
- For *free* actions it is printed with proof: B. Seward, *Weak containment and Rokhlin entropy*, arXiv:1602.06680, Theorem 7.5. Seward bounds Rokhlin entropy by naive entropy, gets the bound for sofic entropy from it, and says that M. Abért, T. Austin, L. Bowen and B. Weiss found the sofic case independently.
- P. Burton, arXiv:1503.06360, page 3, says that the measurable case was proved independently by several people, among them Abért, Austin, Seward and Weiss. For topological entropies Burton proves that naive entropy 0 implies sofic entropy at most 0 (Theorem 1.1).
- L. Bowen's survey, arXiv:1704.06349v3, recalls the inequality on page 56.
- Seward's way goes through Rokhlin entropy. For actions with infinite stabilizers Rokhlin entropy can be positive while naive entropy is 0 (see `positive-naive-entropy-forces-finite-stabilizers`), so this way does not reach them. The proof on `sofic-entropy-is-at-most-naive-entropy-by-shearer` is direct and covers all actions. We found no printed proof for actions that are not free, and we do not know whether ours is the unpublished one.

**What it gives.** Together with `positive-naive-entropy-forces-finite-stabilizers` it is another proof of Meyerovitch's theorem (*Positive sofic entropy implies finite stabilizer*, arXiv:1504.08137, Theorem 1.1): if the sofic entropy is positive, the naive entropy is positive, so it is not true that almost every stabilizer is infinite, and the points with finite stabilizer have positive measure. This application is about actions that are not free, so a proof for free actions is not enough for it. It is for sofic approximations that are sequences of maps; Meyerovitch's theorem also covers random sofic approximations.

If `G` is not amenable, the naive entropy is 0 or infinite (Bowen's survey, Theorem 2.13). So for these groups the theorem says that naive entropy 0 implies sofic entropy at most 0.

**The idea.** A good model of the action on a finite set `V` is, up to a small distance, a word of labels on `V`. Take one of these words at random. The labels that it shows on the translates of a finite set `F` have on average the distribution of `α^F`. These translates cover almost every point of `V` `|F|` times, and Shearer's inequality turns this into a bound for the number of words.

**In Lean.** The theorem is proved in Lean without open assumptions, in `GroupApproximation/SoficEntropy/`: `soficEntropy_le_naiveEntropy` in the file `Main`. With the Lean proof of `positive-naive-entropy-forces-finite-stabilizers` it gives Meyerovitch's theorem for sequences of maps: `measure_finite_stabilizers_pos` (positive sofic entropy implies that the points with finite stabilizer have positive measure) and `ae_finite_stabilizers` (for ergodic actions, almost every stabilizer is finite).
- The definition of sofic entropy is that of Meyerovitch's paper, Section 2, on the space `χ^G` with `χ = {0,1}^N`. An action is put into this space by a measurable map `φ: X -> χ`, and the theorems hold for every such `φ`. For a standard Borel space there is a `φ` for which this is an embedding (`exists_measurableEmbedding_itinerary`). That the entropy does not depend on `φ` is not proved in Lean.
- The approximations need not be symmetric, and the first theorem does not ask that the measure is invariant. Random sofic approximations are not covered.

The proof was found by an AI agent and read by a second one that had no part in it. A third one compared the Lean statements with Meyerovitch's paper. No human expert has reviewed any of this.
