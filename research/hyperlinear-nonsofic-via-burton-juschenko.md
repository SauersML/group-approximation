---
rg: 2
id: hyperlinear-nonsofic-via-burton-juschenko
kind: route
title: The dyadic de Cornulier--Thom group is hyperlinear (Thom) and nonsofic (Burton--Juschenko)
target: hyperlinear-nonsofic-group
requires: []
---

**By citation.** Checked 2026-12-15.

- Peter Burton and Kate Juschenko, *The dyadic de Cornulier--Thom group is hyperlinear and nonsofic*,
  arXiv:2612.02968v1, 2 December 2026, https://arxiv.org/abs/2612.02968. Preprint, not refereed.
- Andreas Thom, *Examples of hyperlinear groups without factorization property*, Groups Geom. Dyn. 4 (2010),
  195--208, Proposition 3.3.

**The group.** Let `R = Z[1/2]`. Let `K_0(R)` be the group of `8 x 8` block upper triangular matrices over `R` with
diagonal blocks of sizes `1, 3, 3, 1`, where the two outer blocks are `1` and the two inner blocks lie in `SL_3(R)`.
Let `z(t) = I + t E_18`, which is central. Put `K = K_0(R)/z(Z)`.

**Nonsofic.** Theorem A of arXiv:2612.02968: `K` is nonsofic. It follows from Theorem B there, which reads as follows.
Let `P` be a countable group with an infinite, finitely generated subgroup `Gamma` having property (T). Suppose
`a, b, c, j` lie in the center of `Gamma`, `abc = j`, and `j` has order two. Suppose `Y, D` in `P` normalize `Gamma`,
with `Y a Y^-1 = b`, `Y b Y^-1 = c`, `Y c Y^-1 = a`, `D a^2 D^-1 = a` and `D b D^-1 = b`. Then `P` is nonsofic.

**Hyperlinear.** Thom, Proposition 3.3 of the published version (Proposition 3.2 in arXiv:0810.2180v1), states this for
`K_0(Z[1/p])/Z`; here `p = 2`. See also his Remark 3.5: central quotients of hyperlinear groups are hyperlinear.

So `K` is a countable hyperlinear group that is not sofic. The definitions of sofic and hyperlinear in Section 1 of the
paper are the usual ones.

**Second example (same paper, same criterion; not independent).** Theorem C: for `n >= 5` the quotient of the rational Jacobi group
`Sp_2n(Q) x| H(Q^2n)` by the integers in its center is hyperlinear and nonsofic.

**Independent support.** A Lean proof that some countable group is hyperlinear and not sofic is registered as
PALOMAR-2026-11-26-000010. The referee read its statement file and did not rebuild it. Its group is not `K`, so it
supports the existence claim but not Theorem A.
