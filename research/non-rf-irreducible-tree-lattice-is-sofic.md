---
rg: 2
id: non-rf-irreducible-tree-lattice-is-sofic
kind: claim
title: For every prime power q an explicit irreducible lattice in Aut(T_2q) x Aut(T_2q^2) is sofic and not residually finite
distinct_from:
  radu-bmw-lattice-sofic: that asks for soficity of Radu's lattice, which has no known infinite amenable quotient; the lattices here map onto Z^2.
  matrix-type-lattice-is-rf-iff-reducible: that treats residual finiteness for the whole family; this is one explicit subfamily, with a direct check by a local-action criterion.
  matrix-type-bmw-lattices-are-sofic: that is soficity of the whole family, residually finite or not; this exhibits members that are irreducible and not residually finite.
---

**Statement.** Let `q` be a prime power, `V_1 = F_q` and `V_2 = F_q x F_q`. Let

```text
Gamma_q = < V_1 disjoint-union V_2 | x . (x+y, x+y+z) = (y,z) . (x+z)   for all x,y,z in F_q >.
```

Elements of `V_1` and `V_2` are names of generators and the dot is the product of `Gamma_q`. Then:

1. `Gamma_q` acts simply transitively on the vertices of `T_1 x T_2`, where `T_1` is the `2q`-regular and `T_2` the `2q^2`-regular tree, so it is a cocompact
   lattice in `Aut(T_1) x Aut(T_2)`; it is torsion-free;
2. `Gamma_q` is irreducible: its projections to `Aut(T_1)` and to `Aut(T_2)` are not discrete;
3. `Gamma_q` is not residually finite;
4. `Gamma_q` is sofic.

The smallest case `q = 2` is a lattice in `Aut(T_4) x Aut(T_8)` with 6 generators and 8 relations.

**Context.** Soficity of irreducible lattices in products of trees that are not residually finite is a known question. Cornulier, *A sofic group away from amenable groups*,
https://www.normalesup.org/~cornulier/sofic.pdf, records it as unknown for the Burger--Mozes groups. Gelander, https://arxiv.org/abs/2610.08581, Section 7, states a conjecture on induced invariant random
subgroups (Conjecture 7.4) that would make every uniform lattice in `Aut(T_2r) x Aut(T_2s)` sofic, and says in a footnote that he does not know how to deal with lattices in this product.

Some irreducible lattices that are not residually finite are sofic by published descriptions and the theorem of Elek and Szabo, because they are amenable modulo the two action kernels:
see `amenable-modulo-kernels-tree-lattices-are-sofic`. A search on 2026-12-15 found no paper that says so. The groups here are also amenable modulo the two
kernels (`matrix-type-bmw-lattices-are-sofic`, item 3). They are explicit and exist for every `q`. They map onto `Z^2`, so they are not virtually simple. We know of no proof or disproof for a virtually simple lattice, for Radu's lattice (`radu-bmw-lattice-sofic`) or for Wise's lattice (`wise-lattice-is-sofic`).

**What the Cayley graph alone can say.** `Gamma_q` has the product of two regular trees as an unlabelled Cayley graph, which is a limit of finite graphs. The proof here does not use this. Timar,
*Approximating Cayley diagrams versus Cayley graphs*, https://arxiv.org/abs/1103.4968, asks in Question 2 whether one such Cayley graph forces soficity. A positive answer would make every lattice that acts simply transitively on the vertices of a product of two
regular trees sofic. If a theorem of Thom holds (https://arxiv.org/abs/2612.24298, 15 December 2026, not refereed; AI agents read the proof and found no gap, see `notes/ga-open/thom-2612-24298-proof-check.md`), the answer is negative and the route through a general positive answer is closed: see
`soficity-not-visible-in-unlabelled-cayley-graphs`. Whether the product of two trees in particular forces soficity stays open. Also if
Thom's theorem holds, uniform lattices in one locally compact group can differ in soficity. The proof for `Gamma_q` uses the map onto `Z^2`, which virtually simple lattices do not
have, so it says nothing about them.
