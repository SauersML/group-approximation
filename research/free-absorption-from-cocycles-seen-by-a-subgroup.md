---
rg: 2
id: free-absorption-from-cocycles-seen-by-a-subgroup
kind: claim
title: If decaying l2-cocycles of G restrict densely to one good torsion-free subgroup A, then L(G) = L(G * Z)
distinct_from:
  decaying-l2-cocycles-give-free-absorption: that is the case A = G without peripheral subgroups; here only a subgroup has to be good, so pieces of a decomposition of G suffice.
---

It is enough to look at one piece of a group. If the piece has positive first
L2-Betti number and its decaying cocycles extend to the whole group, then the von
Neumann algebra of the whole group absorbs a free copy of `L(Z)`.

**Theorem.** Let `G` be a finitely generated group and `A` a finitely generated torsion-free
subgroup that satisfies the strong Atiyah conjecture over `Q` and has
`beta_1^(2)(A) > 0`. Let `P_1, ..., P_k` (`k >= 0`) be nontrivial abelian subgroups of `A`.
Let `Z^1(A; P)` be the space of real cocycles `c : A -> l^2(A)` for which there are
`z_i` in `l^2(A)` with `c(p) = (p-1) z_i` for `p` in `P_i`, `i = 1, ..., k`.
Let `Dec` be the set of decaying real cocycles `c : G -> l^2(G)` (decaying as in
`decaying-l2-cocycles-give-free-absorption`) with `c(A)` contained in `l^2(A)`. Assume that every
element of `Z^1(A; P)` is a limit (in the `l^2` norms of the values on generators of `A`) of sums of a restriction to `A` of an element of `Dec` and an
inner cocycle of a real vector of `l^2(A)`.

Then for every `1 <= n <= infinity`, every finite `E` in `G` and `eta > 0` there is a
trace-preserving isomorphism `Phi` from `L(G)` onto `L(G * F_n)` with
`||Phi(u_g) - u_g||_2 < eta` for `g` in `E`.

The definition of "decaying" makes sense for every finitely generated `G`. `G` itself may have torsion, and nothing is assumed about the L2-Betti numbers of `G`.
