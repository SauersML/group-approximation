---
rg: 2
id: matrix-type-bmw-lattices-are-sofic
kind: claim
title: Every lattice in a product of two trees that comes from a bireversible automaton of matrix type is sofic
distinct_from:
  radu-bmw-lattice-sofic: that is one lattice with S_3-type local action and no known map onto an infinite amenable group; this is a family of lattices that map onto Z^2, and the proof uses that map.
  every-cocompact-product-of-trees-lattice-is-surjunctive: that asks for surjunctivity of all cocompact lattices; this proves the stronger soficity for one family.
---

**Statement.** Let `V_1`, `V_2` be finite abelian groups with at least two elements each, and let
`a: V_1 -> V_1`, `b: V_2 -> V_1`, `c: V_1 -> V_2`, `d: V_2 -> V_2` be homomorphisms such that `a`, `d` and

```text
M : V_1 + V_2 -> V_1 + V_2,   M(v_1,v_2) = (a v_1 + b v_2, c v_1 + d v_2)
```

are bijective. Let

```text
Gamma = < V_1 disjoint-union V_2 | v_1 . (c v_1 + d v_2) = v_2 . (a v_1 + b v_2)   for all v_1 in V_1, v_2 in V_2 >,
```

where the dot is the product of `Gamma` and the elements of `V_1` and `V_2` are used only as names of generators. Then:

1. there is a surjective homomorphism `h: Gamma -> Z^2` whose kernel is the union of an increasing sequence of
   subgroups, each of which contains a direct product of two finitely generated free groups with finite index;
2. `Gamma` is sofic;
3. let `L_1`, `L_2` be the subgroups of `Gamma` that act trivially on `T_2`, `T_1` (the two trees are described below). Both are
   infinite, `L_1 L_2` is their direct product, and `Gamma/(L_1 x L_2)` has a locally finite normal subgroup with abelian quotient.

**What the groups are.** `Gamma` acts simply transitively on the vertices of `T_1 x T_2`, where `T_i` is the regular tree of
degree `2|V_i|`; it is a cocompact lattice in `Aut(T_1) x Aut(T_2)`. For vector spaces over a finite field these are the groups
of "matrix type" of Caprace and Vast, *Fractal anti-tori*, https://arxiv.org/abs/2606.03616, who show that many of them are
irreducible.

**What it means.** Item 1 shows that `Gamma` is sofic for the oldest reason there is (locally residually finite, then an
amenable quotient), although `Gamma` is residually finite only when it is reducible: see `matrix-type-lattice-is-rf-iff-reducible`.
The proof uses the map onto `Z^2`, so it says nothing about virtually simple lattices such as those of Burger and Mozes.

**An example from the literature.** Take `V_1 = V_2 = F_3` and let the four maps `a`, `b`, `c`, `d` be multiplication by `1, 1, 1, -1`. Write the generators `0,1,2` of `V_1` as `a,b,c` (from here on
these letters are generators) and the generators `0,1,2` of `V_2` as `x,z,y`. Then the relations are `ax=xa, ay=zb, az=yc, bx=zc, by=ya, bz=xb, cx=yb, cy=xc, cz=za`. This is the lattice of Bondarenko, D'Angeli and Rodaro in
Caprace, https://arxiv.org/abs/1709.05949v3, Proposition 4.6.
