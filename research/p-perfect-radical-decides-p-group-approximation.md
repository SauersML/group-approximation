---
rg: 2
id: p-perfect-radical-decides-p-group-approximation
kind: claim
title: The union of all finitely generated p-perfect subgroups replaces O^p(G) for infinite groups, and it decides approximation by finite p-groups in the finite Hirsch length solvable case
distinct_from:
  finite-hirsch-solvable-p-group-approximation: that is the criterion subgroup by subgroup; this puts it in terms of one characteristic subgroup, which is O^p(G) for finite G, and proves that this subgroup is a radical.
  finite-groups-approximable-by-p-or-nilpotent-groups: that is the finite case, with O^p(G).
  simple-group-sofic-by-finite-p-groups: that is one simple group with such approximations; its radical is trivial for every p, which is how it fits the general picture.
---

Let `p` be a prime. A group is `p`-perfect if it has no homomorphism onto `Z/p`. For a group `G` let `E_p(G)` be the union of all finitely generated
`p`-perfect subgroups of `G`. `A_p` and `S_p` are the classes of countable groups approximable by finite `p`-groups with arbitrary invariant lengths, and
with the Hamming length of permutations, as in `finite-hirsch-solvable-p-group-approximation`.

1. **Radical.** `E_p(G)` is a characteristic subgroup, and `E_p(G/E_p(G)) = 1`. If `G` is finite, `E_p(G) = O^p(G)`. If every subgroup of `G` is finitely
   generated, for example if `G` is virtually polycyclic, `E_p(G)` is the largest `p`-perfect subgroup of `G`.
2. **Obstruction, for every countable group.** If `G` is in `A_p`, then `E_p(G)` is abelian, and all its elements have finite order prime to `p`. If `G` is in
   `S_p`, then `E_p(G) = 1`.
3. **Exact answer.** Let `G` be countable, virtually solvable and of finite Hirsch length. Then `G` is in `A_p` iff `E_p(G)` is abelian, and `G` is in `S_p` iff
   `E_p(G) = 1`. So `G` is in `A_p` iff it has an abelian normal torsion subgroup `E` without elements of order `p` such that `G/E` is in `S_p`.
4. **Compared with residually finite `p`-groups.** Let `R_p(G)` be the intersection of all normal subgroups of `p`-power index. Then `E_p(G) <= R_p(G)`, with
   equality for finite `G`. For infinite groups `R_p(G)` can itself have quotients `Z/p`. If every subgroup of `G` is finitely generated, `E_p(G)` is where the
   transfinite iteration of `R_p` stops. Without that hypothesis the iteration can stop strictly above `E_p(G)`, as for the simple group below.

**Examples.** For the Klein bottle group and odd `p`, `R_p(G)` is infinite cyclic, `R_p(R_p(G)) = 1` and `E_p(G) = 1`. For the simple group of
`simple-group-sofic-by-finite-p-groups`, `R_p(G) = G` and `E_p(G) = 1`, for every `p`. So "residually a finite `p`-group" is not the condition for infinite
groups. The condition `E_p(G) = 1` is local. It is necessary for `S_p` in general, and it is shown to be sufficient only in the class of item 3.

**Open.** Whether, for countable elementary amenable groups, `E_p(G) = 1` implies that `G` is in `S_p`, and `E_p(G)` abelian implies that `G` is in `A_p`. The same
questions for all countable sofic groups are not decided here either.
