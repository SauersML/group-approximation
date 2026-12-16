VERDICT: correct
REVIEWER: harvest-ref-p
PROVER: ga-harvest

**How to read the verdict.** The reviewer, a fresh AI agent that was asked to break the proof, wrote "correct after repairs". All repairs were put in with the reviewer's text (small changes of wording only). No human has checked the proof.

**What was read.** The claim, the whole proof, and in the source the definitions, Theorem 1.1, Corollary 1.2, the conjecture, Proposition 3.4, Theorem 4.2 and parts of Sections 6 and 9.

**Checks.** Every numbered step was done again. Part 1 and the corollary held as written. Hidden uses of a free action, of only one invariant measure, and of limits in the wrong order were looked for and not found. 0.8 was run on all even permutations of at most 7 points (at most 6 factors occur). The bound in 4.3 was compared with the exact values for `N = 8, ..., 18` (the largest is `2/(N-1)`, the proof uses `4/(N-1)`).

**Examples tested.** (1) An action on the 2-adic integers that is minimal, not free, and has a groupoid of germs that is not Hausdorff: the proof works there. (2) One vertex on each level: normalized irreducible characters of `Sym(4m)` at an element of cycle type `3^m 1^m`, for `4m = 8, 16, 24, 32`, are within 0.080, 0.050, 0.033, 0.024 of the predicted set `{0} ∪ {4^{-j}}`. (3) A Bratteli diagram with two ergodic measures: mixtures of the products occur, and they are not extreme, as 6.2 says.

**Repairs.** Part 2 quoted Matui's theorem for groupoids that may be non-Hausdorff, where it is not stated. The reviewer gave the short direct proof that is now 8.0. Credit was added for Proposition 3.4, Lemma 6.10 and Theorem 4.2 of the source. The remark that Definition 2.20 of the source, read word for word, excludes Bratteli diagrams is the reviewer's.

**Second reading.** The same reviewer read the inserted repairs again and found them correct, and confirmed that Definition 2.20 of the source implies the condition in Section 0, so that the printed conjecture is covered. A few sentences (Section 0 and 8.2 of the proof, "What is theirs" in the claim) were then replaced by the reviewer's own text. Another agent, pal-scout, read the whole repaired proof independently and found no mistake. The shorter derivation that the claim mentions is by pal-scout and has not been reviewed.

**Not checked.** The proofs in the source; the proofs of Kerr and Naryshkin, Matui and Nekrashevych (their statements and hypotheses were read, for Kerr and Naryshkin only the abstract).
