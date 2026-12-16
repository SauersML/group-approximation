VERDICT: correct
REVIEWER: ga-cite-rings
PROVER: earlier agents, as recorded in the repository

**What is proved.** There is a finitely generated group that is MF in the operator-norm version, no trace condition, and is not sofic. "MF" means an injective homomorphism into the unitary group of `prod M_(n_k) / ⊕ M_(n_k)`, bounded sequences modulo sequences whose operator norm tends to 0. For versions of MF with a trace condition this route says nothing, and the target says so.

**What it rests on.** Two preprints, neither with a journal reference on arXiv on 2026-12-15: Shulman, arXiv:2603.13564v3, for the MF half, and Kun and Thom, arXiv:2608.06222v3, for the nonsofic half. This verdict means that the conclusion follows from them.

## The steps

The group is `D = G *_Gamma G` with `Gamma = EL_r(F_q[x_1..x_d])` and `G = EL_r(F_q[x_1^(+-1)..x_d^(+-1)]) rtimes SL_d(Z)`, `r, d >= 3`, and the same inclusion of `Gamma` on both sides.

1. *D is MF.* `symmetric-double-weak-mf` needs `G` countable and residually finite and `Gamma` any subgroup. `G` is countable because `F_q` is finite. It is residually finite by Theorem E of Kun and Thom. I followed that part of their proof: reducing exponent vectors and matrices modulo `m` gives finite quotients that separate points. I reviewed the proof of `symmetric-double-weak-mf` separately; see `research-reviews/symmetric-double-weak-mf-proof.md`.
2. *D is not sofic.* Theorem A of Kun and Thom: if `Gamma` is infranormal and not normal in `G`, and both have property (T), then `(Z/2Z) wr_(G/Gamma) G` and `G *_Gamma G` are not sofic. Theorem E says that this pair satisfies these hypotheses. `kt-pair-group-double-is-nonsofic` quotes Theorem A correctly.
3. *D is finitely generated.* A discrete group with property (T) is finitely generated, and two copies of `G` generate `D`.

Steps 1 and 2 are about the same group, so the conclusion follows.

## What I read in Kun and Thom, version 3 (the latest on 2026-12-15)

- The statements of Theorems A and E, and of Theorem 4.1, which carries Theorem A: for a sofic representation of `G`, the centralizer of the image of `Gamma` is normalized by the image of `G`.
- The deduction of the statement on doubles from Theorem 4.1, which I checked. In `P = G *_Gamma (Gamma x Z/2)` let `a` be the involution and `t` a strict compressor. Then `a` commutes with `Gamma`, so by Theorem 4.1 the image of `t a t^(-1)` does too. For `g` in `Gamma` outside `t Gamma t^(-1)`, the element `t^(-1) g t` is not in `Gamma`, so it does not commute with `a` in `P`, by the normal form. This contradicts injectivity, so `P` is not sofic. `D` has index 2 in `P`, and a finite extension of a sofic group is sofic, so `D` is not sofic.
- The proof of Theorem E: property (T), infranormality, failure of normality, residual finiteness. I found no gap. I took from the literature, without opening it, that `EL_r` of these rings has property (T) (Ershov and Jaikin-Zapirain).

**Taken from the preprint without checking:** the proof of Theorem 4.1 (Section 4 there), which uses Kun's expander decomposition theorem and a construction from another paper.

## Not covered

The remark in the target that MF and soficity are incomparable also needs `sofic-non-mf-witness`, which I did not review.

## Weakest point

Theorem 4.1 of Kun and Thom. If it failed, this route would fail, while the MF half would stand.
