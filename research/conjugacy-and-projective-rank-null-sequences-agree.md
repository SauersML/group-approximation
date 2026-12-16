---
rg: 2
id: conjugacy-and-projective-rank-null-sequences-agree
kind: claim
title: On nonabelian finite simple groups a sequence is null for conjugacy length iff it is null for projective rank length, so their ultraproducts embed in projective-rank ultraproducts of PSL_n(q)
distinct_from:
  nst-weakly-sofic-perfect-groups-psl-conjugacy-models: that is about approximations of an abstract group; this is the statement about finite simple groups that its last step needs, and which is only sketched in print.
  projective-rank-psl-ultraproducts-embed-by-adjoint: that goes from projective rank length on PSL_n(q) to rank length on GL_(n^2)(q); this goes from conjugacy length on any finite simple group to projective rank length on PSL_n(q).
---

**ESTABLISHED** by `conjugacy-and-projective-rank-null-sequences-agree-proof`.

For a nonabelian finite simple group `S` let `l^c(g) = log|g^S| / log|S|`, where `g^S` is the conjugacy class. For `g in PSL_N(K)`, `K` a finite field, let
`l^pr(g) = min rk(g^ - lambda)/N` over `lambda in K`, where `g^ in SL_N(K)` is a lift of `g`.

There is a choice of an injective homomorphism `theta_S : S -> PSL_N(K)` for every nonabelian finite simple group `S`, with `N` and `K` depending on `S`, such that:

1. For all sequences `S_i` of nonabelian finite simple groups, all ultrafilters `U` and all `g_i in S_i`: `lim_U l^c(g_i) = 0` if and only if `lim_U l^pr(theta_(S_i)(g_i)) = 0`.
2. So the `theta_(S_i)` induce an injective homomorphism from the metric ultraproduct of the `S_i` with conjugacy length into the metric ultraproduct of the groups `PSL_(N_i)(K_i)`
   with projective rank length.
3. If `S = PSL_n(q)` is given as a group of matrices, `theta_S` may be the identity. So on groups `PSL_n(q)` the two lengths have the same null sequences and define the same ultraproduct group.

**Where it is used.** Nikolov, Schneider and Thom (arXiv:1703.06092v2, end of Section 4) need item 2 for the last step of their Theorem 4. They introduce it with the words "Let us
briefly sketch the argument". They state more, namely that the two lengths are Lipschitz equivalent. That is not proved here and is not needed.

**Credit.** The statement and the idea of the proof are theirs. The details were written out here on 2026-12-15, from two referee reports in this graph.
