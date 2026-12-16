---
rg: 2
id: amenable-modulo-kernels-tree-lattices-are-sofic
kind: claim
title: A discrete group acting on a product of two trees is sofic if it is amenable modulo the two kernels of the actions on the factors
distinct_from:
  free-kernel-tree-actions-embed-in-free-generalized-wreath: that uses one kernel and needs a sofic set action of the quotient; this uses both kernels at once and needs only amenability of the quotient.
  matrix-type-bmw-lattices-are-sofic: that is an explicit family, for which the quotient is shown to be amenable; this is the general criterion.
  radu-bmw-lattice-sofic: this criterion gives nothing for Radu's lattice, where one kernel is trivial and the quotient by the other contains the free product of three groups of order 2 (`radu-horizontal-tree-group-is-linear`, unreviewed).
---

**Statement.** Let `T_1`, `T_2` be locally finite trees and let `Gamma <= Aut(T_1) x Aut(T_2)` be a discrete subgroup. Let `L_1` be the subgroup of the elements that act trivially on `T_2`, and `L_2` the
subgroup of those that act trivially on `T_1`.

1. `L_1 L_2` is a normal subgroup of `Gamma`, it is the direct product `L_1 x L_2`, and it is sofic.
2. If `Gamma/(L_1 x L_2)` is amenable, then `Gamma` is sofic.
3. Suppose that `Gamma/(L_1 x L_2)` is amenable, that `Gamma` acts cocompactly on `T_1 x T_2`, that `T_1` and `T_2` have infinitely many ends and no vertex of degree 1, and that both projections of `Gamma`
   are non-discrete. Then `Gamma` is not residually finite.

**Known lattices that it covers.** The irreducible lattices of Caprace--Vast, https://arxiv.org/abs/2607.14856v1, Theorem 6.1 (irreducible by Proposition 5.5(ii)): the proof there shows that the quotient by the two kernels is a subgroup of the
affine group `K x| K^*` of a global function field, so it is metabelian. So these lattices are sofic by a published description and the theorem of Elek and Szabo; the source does not mention soficity.
The irreducible lattices of matrix type are covered by item 3 of `matrix-type-bmw-lattices-are-sofic`.

**What it does not cover.** Every cocompact irreducible lattice covered by item 2 is not residually finite, by item 3. If both actions are faithful, the hypothesis says that `Gamma` is amenable, which no lattice of item 3 is.
Virtually simple cocompact irreducible lattices are not covered. A simple subgroup of finite index is infinite, so it equals its normal core and is normal.
If it lay in a kernel, a projection would be finite; so it meets both kernels trivially, the kernels are finite, and finite normal subgroups are trivial because the actions on the trees are minimal. So both kernels are trivial.
