---
rg: 2
id: explicit-polynomial-against-connes-embedding
kind: claim
title: "An explicit noncommutative polynomial of degree 72 with 33 monomials has normalized trace at least 3/4 on all 6-tuples of selfadjoint matrix contractions and trace -1 on selfadjoint unitaries of a group von Neumann algebra (Wang and Zhi)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jiaqi Wang and Lihong Zhi, [*Explicit polynomial counterexamples to Connes' embedding conjecture*](https://arxiv.org/abs/2610.01536), arXiv 2610.01536v3, 6 December 2026, Theorems 1.1 and 1.2.

**Statement.** 1. The paper writes down a Hermitian polynomial `f` with integer coefficients, degree 72 and exactly 33 monomials in six selfadjoint noncommuting variables, a group `Λ` and six involutions `a_1, ..., a_6` in `Λ`. For every `d` and all selfadjoint `d x d` matrices `A_1, ..., A_6` of norm at most 1 the normalized trace of `f(A_1, ..., A_6)` is at least 3/4, and the canonical trace of `f(a_1, ..., a_6)` in the group von Neumann algebra of `Λ` is -1.
2. It also gives a Hermitian polynomial of degree 4 in 37 variables with coefficients in `Z[i]` whose normalized trace is at least 3/4 on all selfadjoint matrices, without a bound on the norms, and -1 on selfadjoint contractions in the same von Neumann algebra. Degree 4 is least possible for this.

**The question it answers.** Connes' embedding conjecture was refuted by Ji, Natarajan, Vidick, Wright and Yuen. Klep and Schweighofer had shown that it is equivalent to a statement on polynomials, so a separating polynomial had to exist; Klep asked for a simple explicit one without a bound on the norms. The bound on the traces uses theorems of Kun and Thom and of Alekseev, Liu and Thom.

**What it gives us.** The group `Λ` is not hyperlinear: otherwise matrix tuples would approximate the traces of all words in `a_1, ..., a_6`, and the trace of `f` would come close to -1 on selfadjoint matrix contractions. The coefficients of `f` are explicit but enormous: the paper takes `M = 2^(2J+54)` with `J = 2^55226`, so some are greater than `2^(2^55227)`.
