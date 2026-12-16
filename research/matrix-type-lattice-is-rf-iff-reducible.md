---
rg: 2
id: matrix-type-lattice-is-rf-iff-reducible
kind: claim
title: A lattice of matrix type in a product of two trees is residually finite exactly when it is reducible
distinct_from:
  matrix-type-bmw-lattices-are-sofic: that is soficity, which holds for the whole family; this decides residual finiteness.
  non-rf-irreducible-tree-lattice-is-sofic: that is one explicit family with a direct check of a local-action criterion; this treats every member.
---

**Statement.** Let `Gamma` be one of the groups of `matrix-type-bmw-lattices-are-sofic`, with its action on `T_1 x T_2`. Then `Gamma` is residually finite if and only if it is reducible, that is, if and
only if one of its projections to `Aut(T_1)` and `Aut(T_2)` is discrete.

So every irreducible lattice of matrix type is sofic (item 2 of that claim) and not residually finite. Irreducible examples are all those of Caprace--Vast, https://arxiv.org/abs/2606.03616v2, Theorem 1.5
(`caprace-vast-matrix-type-bmw-irreducibility`), and the lattice of Bondarenko, D'Angeli and Rodaro
(Caprace, https://arxiv.org/abs/1709.05949v3, Proposition 4.6).
