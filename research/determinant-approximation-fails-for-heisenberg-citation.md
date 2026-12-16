---
rg: 2
id: determinant-approximation-fails-for-heisenberg-citation
kind: route
title: Theorem 2 of Kammeyer, arXiv:2609.15567 (preprint)
target: determinant-approximation-fails-for-heisenberg
requires: []
artifacts:
  - https://arxiv.org/abs/2609.15567
---
**By citation.** Checked 2026-12-15.

**Source.** Holger Kammeyer, *A counterexample to the determinant approximation conjecture*, arXiv:2609.15567v1,
14 September 2026.

**Theorem 2, quoted** (matrices and roots written out in plain text).

> Let H be the discrete Heisenberg group and for i ≥ 0, let H_i = ker(H_3(Z) → H_3(Z/3^i Z)) be the principal congruence
> subgroup of level 3^i. Let A be the (1 × 1)-matrix whose only entry is 1 − 2a + 2b ∈ ZH. Then
> lim sup_(i→∞) det_R(H/H_i) R_(A_i) ≤ ∛5 < 2 = det_R(H) R_A. In particular, Conjecture 1 is false even for (1 × 1)-matrices
> over integral group rings of nilpotent groups of nilpotency class two.

**Conventions there.** `H` is the group of upper triangular integer `3 x 3` matrices with ones on the diagonal, and `a`, `b`
are the elementary matrices with the extra `1` in places `(1,2)` and `(2,3)`. `R_A` is right multiplication on `l^2`.
`det_R(G) T` is `exp` of the integral of `log` over the nonzero spectrum of `|T|`, for the trace that is `n` on the identity
of `n` copies. Conjecture 1 is the convergence of determinants, for matrices over `Q[G]`, along finite-index normal subgroups
`G = G_0 > G_1 > ...` with trivial intersection.

**Status of the source.** Preprint, not refereed, and no formalisation is mentioned. Read here: all five sections, with the
proof of Theorem 2 step by step. That proof uses Deninger's determinant formula for the Heisenberg group (J. Reine Angew.
Math. 651, 2011, Theorem 11(a)) and Lück's approximation theorem, whose proofs were not checked. The reviewer recomputed the
value 2 without Deninger's formula.

**Credit.** Kammeyer says (Section 1.4) that they found the counterexample with the help of ChatGPT, and that a large part of
the credit belongs to J. Boschheidgen, whose theorem on limit eigenvalue distributions suggested it.

OpenAI's determinant paper of 23 September 2026 also cites this result and notes that it does not violate the lower bound one.
