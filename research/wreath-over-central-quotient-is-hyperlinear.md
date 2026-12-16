---
rg: 2
id: wreath-over-central-quotient-is-hyperlinear
kind: claim
title: The regular wreath product A wr (G/C) is hyperlinear when A is hyperlinear, G is sofic and C is central in G
distinct_from:
  regular-wreath-over-sofic-group-permanence: "That needs a sofic acting group; here the acting group G/C is a central quotient of a sofic group and need not be sofic."
  central-quotients-preserve-hyperlinearity: "That is the statement for the acting group alone; this adds a hyperlinear lamp group."
---

Let `G` be a countable sofic group, `C` a subgroup of the center of `G`, and `A` a countable hyperlinear group. Put `H = G/C`.
Then the restricted regular wreath product `A wr H`, the semidirect product of the direct sum of copies of `A` indexed by `H`
with `H`, is hyperlinear.

**What it says about nonsofic acting groups.** `H` need not be sofic. For the dyadic de Cornulier--Thom group
`K = K_0(Z[1/2])/z(Z)` the group `K_0(Z[1/2])` is residually finite and `z(Z)` is central. So `A wr K` is hyperlinear for every
countable hyperlinear group `A`, although `K` is not sofic (`central-cyclic-quotient-can-destroy-soficity`). The same holds for the
central quotients `P_n = J_n/z_n(Z)`, `n >= 5`, of rational Jacobi groups in Theorem C of Burton--Juschenko, arXiv:2612.02968:
`J_n` is linear over `Q`, so it is locally residually finite and hence sofic. That `K` and `P_n` are not sofic is taken from
that preprint.

**Relation to the literature.** The statement follows from published results, although we found no place where it is written down
(search of 2026-12-15). The action of `G` on `G/C` is sofic because `G` is sofic and `C` is amenable (Gao--Kunnawalkam
Elayavalli--Patchell, arXiv:2408.15470, Theorem 1.7). So the permutational wreath product of `A` and `G` over `G/C` is hyperlinear
(same authors, arXiv:2401.04945, Theorem 3.8). `C` is central in it, with quotient `A wr (G/C)`, and central quotients of
hyperlinear groups are hyperlinear (`central-quotients-preserve-hyperlinearity`). The proof given here is direct.

**Superseded.** `A wr H` is hyperlinear for all countable hyperlinear groups `A` and `H`:
`wreath-products-of-hyperlinear-are-hyperlinear`, by a different and shorter proof. This node stays for its direct proof, which
starts from a sofic model of `G`.
