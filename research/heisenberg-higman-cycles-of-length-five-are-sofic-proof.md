---
rg: 2
id: heisenberg-higman-cycles-of-length-five-are-sofic-proof
kind: route
title: Reverse the cycle, so that the retraction of the Heisenberg group onto a generator kills the glued centre
target: heisenberg-higman-cycles-of-length-five-are-sofic
requires:
  - long-cyclic-amalgams-are-sofic
---
**The general statement.** Let `G`, `b`, `z` be as in the target, and let `rho : G -> <b>` be the given retraction, so `rho(z) = 1`. Apply `long-cyclic-amalgams-are-sofic` to the groups
`G'_j = G_(-j)`, `j` in `Z/k`, with

* `A'_j = <b_(-j)>`, `B'_j = <z_(-j)>`, both infinite cyclic, hence abelian;
* `phi'_j : B'_j -> A'_(j+1)`, `z_(-j) -> b_(-j-1)`, an isomorphism of infinite cyclic groups;
* `L_j = G'_j`, which is amenable, `r_j` the identity, and `rho_j = rho`.

(H1) holds because the kernel of `r_j` is trivial. (H2) holds because `r_j` is injective. (H3): `rho(b) = b`. (H4): `rho(z) = 1`. The relations of the cyclic amalgam are
`z_(-j) = b_(-j-1)`, `j` in `Z/k`. With `i = -j-1` they read `b_i = z_(i+1)`, `i` in `Z/k`. So this is the group of the target, and for `k >= 5` it is sofic and
contains every `G_i`.

**The Heisenberg group.** Let `G = < b, c | [b,[b,c]] = [c,[b,c]] = 1 >` and `z = [b,c]`. `G` is nilpotent, hence amenable. The elements `b` and `z` have infinite order: `G` is the group of integral upper
unitriangular `3 x 3` matrices, with `b` and `c` the two elementary matrices next to the diagonal and `z` or `z^(-1)` the elementary matrix in the corner. The homomorphism `G -> <b>`, `b -> b`, `c -> 1`, is
well defined, since `<b>` is abelian, and it kills the commutator `z`. So the general statement applies and gives soficity of `Gamma_k`.

**The extension.** `Gamma_k` is a normal subgroup of index `k` in `Hig_k(G,phi)` (Section 1 of arXiv:1712.07191). A group with a sofic normal subgroup and amenable quotient is sofic
(Elek and Szabó, *On sofic groups*, J. Group Theory 9 (2006), 161--171, Theorem 1, item 3). So `Hig_k(G,phi)` is sofic. ∎
