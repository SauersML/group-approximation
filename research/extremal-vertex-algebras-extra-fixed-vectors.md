---
rg: 2
id: extremal-vertex-algebras-extra-fixed-vectors
kind: claim
title: "On an extremal holomorphic vertex operator algebra of central charge 24k, k at least 2, every finite group of automorphisms of order at most |J4| fixes a vector of weight at most 4k + 12 outside the Virasoro subalgebra"
---

**In plain words.** In its own algebra the monster fixes, in low weights, only the vectors that every symmetry must fix. This page says that larger algebras of
the same extremal kind, if they exist, cannot do the same for a group of moderate size, among them the six sporadic groups outside the monster: such a group fixes something extra early on. The reason is a count, and only the
order of the group is used.

"Holomorphic VOA" = simple, CFT type, self-dual, rational, C2-cofinite, with itself as only irreducible module. The six groups:
J1, J3, J4, O'N, Ly, Ru. V# = moonshine module, M = Monster, V_N = lattice VOA of N.

## Statement

**Theorem.** Let V be an extremal holomorphic VOA of central charge 24k, k >= 2 (no primary vectors in weights 1,...,k), and G a finite group of
automorphisms with |G| <= |J4|; each of the six groups has such an order. Then G fixes a vector of weight at most 4k + 12 that is not in the Virasoro
subalgebra; for k >= 5 of weight at most 4k + 4. Only the order of G is used.

**Do such V exist?** The Theorem does not say so, and we know of no construction of one with k >= 2. T. Gemünden and C. Keller, [arXiv:1802.10581](https://arxiv.org/abs/1802.10581) (2018),
motivated by the extremal case, constructed about one hundred holomorphic VOAs with few states of low weight in central charge 48 and 72. Y.-H. Lin and D. Pei, [arXiv:2112.10724](https://arxiv.org/abs/2112.10724)
(2021), exclude infinitely many extremal cases, among them c = 48, 72, 96 and 120, by a divisibility that a conjecture of Segal, Stolz and Teichner requires. (Both from the abstracts.)

The proof rests on a lemma of independent use.

**Lemma.** Let V be a simple self-dual VOA of CFT type with V_1 = 0, G a finite group of automorphisms, a >= 2. Then the sum of dim V_s^G over 0 <= s <= 4a is at least (dim V_a)^2 / |G|.

**The question behind it.** R. E. Borcherds, [*Problems in moonshine*](https://math.berkeley.edu/~reb/papers/iccm/iccm.pdf) (about 2000), Problem 9; see `moonshine-problem-9-the-six-other-groups`, Form C, and `six-sporadic-groups-central-charge-24`.

## Relation to earlier work

That Y(u,z)v determines u (x) v for simple VOAs is known (Dong and Lepowsky; Dong and Mason; quoted from memory). The Lemma is a version with a bound on the weights. We found no earlier form of it, and no earlier
text with the Theorem. The search was by web, mostly in excerpts.

## Attempts

The bound max(11, 2k+2) is not proved. It needed dim V_r^G >= dim V_r / |G|, which is false in general, since traces can be negative: an involution of class 2B on the moonshine module has trace -2048 in weight 3.

Proof: page `extremal-vertex-algebras-extra-fixed-vectors-proof`.
