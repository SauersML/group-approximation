---
rg: 2
id: torsion-groups-with-many-almost-representations
kind: claim
title: For every prime p there are infinite residually finite p-groups whose almost representations have many more parameters than their true ones, so they are not flexibly stable in rank
root: true
distinct_from:
  parameter-density-of-almost-representations: that defines the two numbers and compares them for stable groups; this constructs groups for which they differ.
  virtual-f2xf2-retract-forbids-flexible-stability: that is for unitary matrices and the Hilbert-Schmidt norm, and it uses commuting free subgroups; here the groups are torsion groups, the matrices are complex and errors are measured by rank.
---
Notation (the densities b(G) of almost representations and t(G) of true representations, and k-flexible stability in rank over C) as in `parameter-density-of-almost-representations`.

**Theorem.** For every prime p, every n >= 2 and 0 < e < 1 there is a group G with n generators such that

1. G is infinite, the order of every element of G is a power of p, and the finite quotients of G separate its elements;
2. t(G) <= 0 and b(G) >= n - 1 - e.

So G is not k-flexibly stable in rank over C for any k >= 1 with k^2 < n - e. In particular it is not flexibly stable.

**In plain words.** Every true representation of G in dimension d has finite image, so it cannot be bent: up to conjugation there are only countably many. But every finite list of relations of G has, for infinitely many d, families of solutions with at least (n - e)d^2 parameters. Matrices that differ from the true representations by small rank do not fill such a family. This remains so if the true representations may have dimension up to kd, as long as k^2 < n - e.

**What separates here.** All groups in the theorem are residually finite. So they have many true representations, and the usual reason for instability, too few finite quotients, does not apply. The two numbers see the difference: a finitely generated torsion group that is flexibly stable in rank has b(G) <= 0.

**Trust.** The proof is elementary: dimension theory of varieties, the theorem of Burnside and Schur, and residual properties of nilpotent groups. It was read by independent AI agents only. The lemma that makes p-groups possible was suggested by the reader of a first version, which used Dehn fillings of hyperbolic groups instead, and the short form of its proof by the second reader.

**Literature (searched 2026-12-16, WebSearch).** The groups are not the new part. Residually finite torsion groups of this kind were constructed by Osin, https://arxiv.org/abs/0905.1322 (positive rank gradient), by Schlage-Puchta, https://arxiv.org/abs/1105.1631 (p-groups with n generators and rank gradient at least n - 1 - e), by Lück and Osin, https://arxiv.org/abs/1011.4739 (positive first L2-Betti number), and by Kionke and Schesler, https://arxiv.org/abs/2401.04542 (first L2-Betti number close to n - 1). As there, we kill powers one after the other; new here is the count of almost representations and what it says about stability. Rank stability of groups and algebras is studied by Elek and Grabowski, and by Bachner, https://arxiv.org/abs/2602.05039. We found no earlier statement on instability of residually finite torsion groups in rank.

**What it says about soficity.** Nothing new: G is residually finite.

## Attempts

**The same for unitary matrices and the Hilbert-Schmidt norm (2026-12-16, open).** The true side is easy: the image of a unitary representation of G is a finite p-group, so it consists of monomial matrices in a suitable basis, whose permutations generate a p-group. So up to conjugation the true representations in dimension d can be covered by e^{O(d)} balls of a fixed radius. The almost side breaks. Near a multiple of the regular representation of a finite quotient in which the elements r_i keep their exact orders the complex variety of solutions of the relations r_1^{q_1}, ..., r_m^{q_m} has dimension at least (n - e)d^2, by counting equations. This count is not valid for its unitary points, as the real equation x^2 + y^2 = 0 shows. *What would revive it:* that for each finite list of relations and infinitely many d the unitary solutions contain at least e^{cd^2} points of mutual distance at least a fixed number, up to conjugation, with c and the distance independent of the list. For this it is not enough that the variety is smooth at a unitary point; the smooth piece must not shrink when d grows. It would also be enough that the microstates free entropy dimension of G is greater than 1. The proved lower bound of Shlyakhtenko, https://arxiv.org/abs/0710.4111, Theorem 3, does not give this: it uses cocycles with values in CG. A finitely generated infinite torsion group has one end (Stallings), so H^1(G,CG) = 0, all these cocycles are inner, and the bound is only 1. A bound by cocycles with values in l^2(G) would do, because the first L2-Betti number of G is positive; that is open, see Conjecture 1 there.

**The same for permutations (2026-12-16, open for these groups).** The densities for permutations are defined in `almost-action-density-bounds-permutation-stability`. *The true side is even smaller here:* every action of G on d points has a p-group as image, which lies in a Sylow subgroup of order e^{O(d)}, so there are only e^{O(d)} types of actions. (Torsion alone would not give this: on d points the relation r^q = 1 is automatic as soon as q is divisible by all numbers up to d.) *The almost side breaks.* We would need at least (d!)^{1+c} almost actions for each finite list of relations, each allowed error a > 0 and infinitely many d, with c > 0 independent of the list. For matrices this came from one point: near a true representation, each equation costs its share of the dimension and no more. Permutations have no such local count. Two replacements fail. (1) Cutting long cycles of r and closing them again makes r^q = 1 at little cost in freedom, but it breaks the earlier relations at a fixed share of the points, and this share must tend to 0. (2) Finite covers with a free quotient give true actions, but the rank of the free quotient is not controlled: for a surface group it is only half of what the count predicts, and we add infinitely many relations. *What would revive it:* a lower bound for the number of almost actions by the first L2-Betti number. For other residually finite groups the count does separate, see `alternating-products-more-almost-actions-than-true`.
