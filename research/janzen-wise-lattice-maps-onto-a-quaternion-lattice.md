---
rg: 2
id: janzen-wise-lattice-maps-onto-a-quaternion-lattice
kind: claim
title: "The Janzen-Wise lattice modulo x^3 and y^3 is an explicit quaternion lattice over Q: a = x^-1 + y^-1 and b = 2xy - x - y"
distinct_from:
  non-rf-tree-lattices-are-lifts-of-arithmetic-lattices: that asks for such a description for several lattices and had numerical evidence for this one; this gives the formulas and the kernel for this one.
  radu-horizontal-quotient-is-arithmetic-lattice: that is the same kind of statement for Radu's lattice, over a quadratic field; this is over the rational numbers.
---

**The group.** `Gamma = < a, b, x, y | axay, ax^-1by^-1, ay^-1b^-1x^-1, bxb^-1y^-1 >` is the lattice of Janzen and Wise. It acts simply transitively on the vertices of `T_A x T_X`, two 4-regular trees; `a, b` move along `T_A` and `x, y` along `T_X`.

**The quaternions.** Let `D` be the quaternion algebra over `Q` with `i^2 = -3`, `j^2 = -5`, `k = ij = -ji`. It is ramified exactly at 5 and at infinity. Put

```text
x_0 = (1 + i)/2,        y_0 = 1/2 - i/3 + k/6.
```

Both have trace 1 and norm 1, and `x_0 y_0` has trace `3/2`. The formulas below hold for any two elements of a quaternion algebra with these norms and traces.

**Statement.**

1. There is a homomorphism `rho : Gamma -> D^*/Q^*` with

```text
x -> x_0,     y -> y_0,     a -> x_0^-1 + y_0^-1,     b -> 2 x_0 y_0 - x_0 - y_0.
```

2. The tree `T_A` is the tree of `PGL_2(Q_3)`, with `Gamma` acting through `rho`. The kernel of `rho` is the kernel of the action on `T_A`. It is the normal closure of `x^3` and `y^3` in the free group on `x, y`, a free group of infinite rank. So `rho(Gamma)` is `Gamma / << x^3, y^3 >>`.
3. `rho(Gamma)` acts simply transitively on the pairs (vertex of the 4-regular tree of `PGL_2(Q_3)`, edge of the 3-regular tree of `PGL_2(Q_2)`). In particular it is a cocompact lattice in `PGL_2(Q_3) x PGL_2(Q_2)`. It has finite index in the unit group modulo scalars of an order of `D` over `Z[1/6]`, so it is arithmetic.

**In a picture.** `T_X` is made of straight streets, the lines `...xxx...` and `...yyy...`. The quotient by the kernel rolls every street up to a triangle. The triangles are the vertices of the 3-regular tree at the prime 2, and two triangles that share a corner are neighbours (step 2 of `one-way-streets-fail-on-congruence-quotients-proof`). So the group that is not residually finite differs from an arithmetic one only by unrolling the triangles.

**What was known.** That `Gamma` has a homomorphic image which is a quaternionic arithmetic lattice over `Q` is stated, with the details omitted, by P.-E. Caprace and J. Vast, *Fractal anti-tori*, https://arxiv.org/abs/2606.03616v1, Remark 2.4. That `x^3` and `y^3` act trivially on `T_A` is in Caprace, https://arxiv.org/abs/1709.05949v3, Section 4.6, and that `x, y` act on `T_A` through the free product
`C_3 * C_3` is Theorem 15 of Bondarenko and Kivva, https://arxiv.org/abs/1707.00215 (their `a, b` are our `x, y`). This already contains the description of the kernel in item 2. We have not seen the formulas elsewhere. The algebra `D` was found by the referee `ga-ubh-referee-4` from the numerical traces on `non-rf-tree-lattices-are-lifts-of-arithmetic-lattices`.

**What it does not say.** It says nothing about soficity of `Gamma`: a free group extended by a residually finite group need not be easy.
