---
rg: 2
id: caprace-vast-matrix-type-bmw-irreducibility
kind: claim
title: A determinant condition makes the lattice of a matrix-type bireversible automaton irreducible (Caprace-Vast)
---

**Literature input.** P.-E. Caprace and J. Vast, *Fractal anti-tori*, https://arxiv.org/abs/2606.03616 (version 2, 20 July 2026), Theorem 1.5.

Let `F` be a finite field, `V_1`, `V_2` finite-dimensional vector spaces over `F`, and `a: V_1 -> V_1`, `b: V_2 -> V_1`, `c: V_1 -> V_2`, `d: V_2 -> V_2` linear
maps such that `a`, `d` and the block matrix `(a b; c d)` are invertible. Let

```text
Gamma_A = < V_1 disjoint-union V_2 | v_1 . (c v_1 + d v_2) = v_2 . (a v_1 + b v_2)   for all (v_1,v_2) >.
```

If

```text
det( 1 - a x     b x   )
   (   c y     1 - d y )   is different from   det(1 - a x) det(1 - d y)   in F[x,y],
```

then `Gamma_A` is irreducible. Here `Gamma_A` is a BMW group of degree `(2|V_1|, 2|V_2|)`, that is, it acts simply transitively on the vertices of a product
`T_1 x T_2` of regular trees of these degrees. The source takes the word *irreducible* from Caprace, https://arxiv.org/abs/1709.05949, Section 4.1: no subgroup of finite index is a
direct product of two free groups of rank at least 1. By Theorem 4.9 there, this is equivalent to: the projections of `Gamma_A` to `Aut(T_1)` and `Aut(T_2)` are not discrete.

The source proves more: `T_1 x T_2` contains an anti-torus that is a fractal tiling.
