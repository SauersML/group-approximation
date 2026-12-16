VERDICT: correct
REVIEWER: harvest-ref-r
PROVER: ga-harvest

**How to read the verdict.** The reviewer is a fresh AI agent that was asked to break the proof. No human has checked it. Four small changes of wording were then made in the reviewer's words; they were not read again.

**What was read.** The claim, the whole proof, page 59 of arXiv:1704.06349v3 and the definitions there.

**Checks.** Every numbered step was done again: the reduction to finite partitions; (1), (2) and (3), with the exact count of classes when `C` and `kC` are joined; that `k` does not depend on the point, so that no information is hidden; that the weak limits in Section 2 exist and that their translates are of the same kind; the starting set in Section 3 (almost invariant under multiplication from the right, which is what is needed); the constants in 4.1, which do not depend on `n`; the limit in 4.2; the cases where `Y` or its complement is null; actions that are not ergodic; and the example in Section 6 (invariance, infinite stabilizers, positivity on open sets, ergodicity).

**Examples tested.** None contradicts the theorem.
- A free group acting through an infinite quotient with infinite kernel; colourings of the cosets of a random infinite subgroup of `(Z/2) ≀ F_2`.
- `F_2 × ⊕(Z/2)^n` with one uniformly random nonzero stabilizing element in each summand. All stabilizers are infinite and `Y` is null. Doubling along standard bases stops at about 0.19, but the start in Section 3 gives arbitrarily small values. So Section 3 is needed, and it works.
- Actions that are not ergodic, with finite stabilizers of unbounded size: they can have positive naive entropy, in agreement with the proof.
- Exact computation for `Sym(6)` on `{0,1,2}^6`, three product measures, 30 doublings up to `|F| = 32`: (1), (2) and (3) hold at every step.

**Literature.** Four web searches found no earlier proof, and the reviewer found no derivation in a few lines. The remark on Theorem 2.15 of the source is right.

**Not checked.** The full texts of Meyerovitch and Weiss; the paragraph "Search" of the claim.
