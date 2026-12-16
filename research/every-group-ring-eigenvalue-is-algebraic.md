---
rg: 2
id: every-group-ring-eigenvalue-is-algebraic
kind: claim
title: "For every group G, every eigenvalue of every square matrix over Qbar[G] on l^2(G)^n is an algebraic number"
distinct_from:
  integral-matrices-can-have-eigenvalue-one-over-p: "That shows that eigenvalues of integral matrices need not be algebraic integers. All eigenvalues found there are algebraic numbers."
  integral-matrix-eigenvalue-exceeds-degree-bound: "That asks for an integral matrix with an eigenvalue that is transcendental or has too large a multiplicity. A transcendental one would refute this claim; a large multiplicity would not."
  galois-invariance-implies-algebraic-eigenvalues: "That derives algebraic eigenvalues from a symmetry of kernel dimensions. This is the statement for all groups, without that assumption."
---

**OPEN.** Sub-question of `kernel-dimensions-pass-to-limits-of-groups`, programme "life after sofic".

**In plain words.** A square table of algebraic numbers has only algebraic numbers as eigenvalues. Is this still true for a matrix over an infinite group, whatever the group is?

**Exact statement.** Let `G` be a group, `Qbar` the field of algebraic numbers, `n >= 1` and `A` an `n x n` matrix over `Qbar[G]`. If a complex number `z` and a nonzero vector `v` in `l^2(G)^n` satisfy `A v = z v`, then `z` is an algebraic number.

**Source.** Conjecture 4.14 of Dodziuk, Linnell, Mathai, Schick and Yates, https://arxiv.org/abs/math/0107049.

**Known.** True for sofic groups (Thom, https://arxiv.org/abs/math/0701294). Every algebraic number occurs as an eigenvalue of an integral matrix over some finitely generated group (`integral-matrices-can-have-eigenvalue-one-over-p`).

**Checked again (2026-12-16, ga-uses).** No answer in the titles of OpenAI's mathematics manuscripts, in this graph, or in one more web search.
