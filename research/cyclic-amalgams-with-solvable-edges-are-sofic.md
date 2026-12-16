---
rg: 2
id: cyclic-amalgams-with-solvable-edges-are-sofic
kind: claim
title: The soficity theorem for cyclic amalgams of at least five groups holds with nonabelian glued subgroups, if two of them, at distance two in the cycle, are solvable
distinct_from:
  long-cyclic-amalgams-are-sofic: that needs all glued subgroups to be abelian; here two of them are solvable and the others are arbitrary (they are automatically amenable). The proof replaces wreath products by quotients of free products by derived subgroups of the Cartesian kernel.
  monod-groups-avoid-graphs-of-amenable-groups: that shows that Monod's groups G_n and their nontrivial quotients are not residually amalgams of amenable groups, which is what is proved here for the cyclic amalgams; the glued groups of G_n contain free groups that survive in every nontrivial quotient.
---
**Theorem.** Let `k >= 5`. For every `i` in `Z/k` let `G_i` be a group with subgroups `A_i` and `B_i`, and let `phi_i : B_i -> A_(i+1)` be an isomorphism. Suppose that for every `i` there are an amenable group `L_i` and
homomorphisms `r_i : G_i -> L_i` and `rho_i : L_i -> A_i` such that

* (H1) the kernel of `r_i` is residually solvable;
* (H2) `r_i` is injective on `B_i`;
* (H3) `rho_i(r_i(a)) = a` for every `a` in `A_i`;
* (H4) `rho_i(r_i(b)) = 1` for every `b` in `B_i`.

Suppose also that `A_3` and `A_5` are solvable. Then the cyclic amalgam

`Gamma = (G_1 * ... * G_k) / << b^(-1) phi_i(b) : i in Z/k, b in B_i >>`

is sofic, and every `G_i` embeds in it. Moreover `Gamma` is residually an amalgam of two amenable groups.

**Corollary.** Let `k >= 5`, let `A` be a solvable group, let `N` be an amenable group on which `A` acts by automorphisms, and let `beta : A -> N` be an injective homomorphism. Take `k` copies `N_i x| A_i` of the semidirect product `N x| A`, and identify `beta(a)` in `N_i` with
`a` in `A_(i+1)`, for all `a` in `A` and `i` in `Z/k`. The resulting group is sofic, and it contains the `k` copies of `N x| A`.

**Example.** Let `A` be the group of upper unitriangular `3 x 3` matrices over `Z`, with the generators `a = e_12(1)`, `b = e_23(1)`, let `N` be the same group over `Z[1/2]`, `beta` the inclusion, and let `a` and `b` act on `N` as conjugation by the diagonal matrices `diag(2,1,1)` and
`diag(1,1,1/2)`. The corollary gives a sofic group with generators `a_i, b_i` (`i` in `Z/k`), `k >= 5`, such that `<a_i, b_i>` is a Heisenberg group for every `i`, and

`a_i a_(i+1) a_i^(-1) = a_(i+1)^2`, `b_i b_(i+1) b_i^(-1) = b_(i+1)^2`, `[a_i, b_(i+1)] = [b_i, a_(i+1)] = 1`.

By Higman's argument, applied to the `a_i` and to the `b_i`, it has no nontrivial finite quotient.

**Comments.**

* The indices `3` and `5` can be replaced by `j` and `j + 2` for any `j`, by renumbering the cycle. Of course it is enough that all `A_i` are solvable.
* If all `A_i` are abelian this is `long-cyclic-amalgams-are-sofic`.
* As there, the proof needs `k >= 5`. It says nothing on shorter cycles.

**Literature check.** On 2026-12-15 we looked at this graph and searched the web for soficity of cyclic amalgams, polygonal products and Higman-type groups, and found no earlier statement.

## Attempts

**Drop the condition that `A_3` and `A_5` are solvable (2026-12-15). Open.** The hypotheses alone make all `A_i` amenable, and one would like to need no more.
- *What was tried.* In Section 1 of the proof the free group `D`, the kernel of the map from the free product of the copies of `N` to their direct sum, is divided by its derived subgroup `D^(j)`. One could divide by another normal subgroup.
- *Where it breaks.* The subgroup must be invariant under the acting group, must meet the free factor `D_M` in a subgroup that depends only on `M` and the acting group (Lemma 3), must be killed by the fold to `A_3` or `A_5` (statement (1)), and must leave an amenable quotient. Derived subgroups do all this only if the glued group is solvable. Dividing by the common kernel of all
  folds is invariant and is killed by the fold, but the quotient lies in an infinite power of an amenable group, which need not be amenable.
- *What would revive it.* For a given amenable group `M`, a rule that assigns to every free group a characteristic subgroup with amenable quotient, compatible with retractions, and small enough to be killed by the maps to `M` that occur here.
