---
rg: 2
id: torsion-free-integral-matrix-eigenvalue-1-over-p
kind: claim
title: "For some prime p there are a torsion-free group G and a square matrix over Z[G] with the eigenvalue 1/p on l^2(G)^n"
distinct_from:
  integral-matrices-can-have-eigenvalue-one-over-p: "That proves it for every prime p over groups that have elements of finite order. This asks for a torsion-free group."
---

**OPEN.** Sub-question of `kernel-dimensions-pass-to-limits-of-groups`, programme "life after sofic".

**In plain words.** A finite table of whole numbers never has the eigenvalue 1/2. Over some infinite groups such a table does. Can this happen in a group in which no element returns to 1?

**Exact statement.** There are a prime `p`, a torsion-free group `G`, `n >= 1`, an `n x n` matrix `A` over `Z[G]` and a nonzero vector `v` in `l^2(G)^n` with `A v = v/p`.

**Known.** True without the condition "torsion-free" (`integral-matrices-can-have-eigenvalue-one-over-p`). The proof there uses elements of finite order: the group is a wreath product with finite cyclic lamps. Its first input is available without them: for every prime `p` some torsion-free group has `a, b` in `F_p[G]` with `ab = 1` and `ba != 1` (`direct-finiteness-fails-in-every-positive-char`). The lamps come in afterwards. Such a group `G` cannot be sofic, because over a sofic group the eigenvalues of integral matrices are algebraic integers (Thom, https://arxiv.org/abs/math/0701294).
