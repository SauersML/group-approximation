---
rg: 2
id: berlai-doubles-contain-no-infranormal-kazhdan-double-proof
kind: route
title: An infranormal Kazhdan subgroup fixes a single vertex of the Bass-Serre tree, so its double would lie in a residually finite vertex group
target: berlai-doubles-contain-no-infranormal-kazhdan-double
requires: []
---
**Item 1.** A Kazhdan group has finite abelianization, and `F_r` is free of rank `r >= 1`. Let `g in Gamma` with `g F_r g^(-1) <= F_r`. `F_r` is Zariski dense in the upper left block `B = SL_2` (step 1 of `berlai-doubles-over-free-groups-are-nonsofic-proof`), so `g B g^(-1) <= B`, and equality holds because `B` is connected and the dimensions agree.
So `g` preserves the space of vectors in `Q^n` fixed by `B`, which is spanned by `e_3, ..., e_n`. The elements of `Gamma` that preserve this space form a subgroup. It is proper: the elementary matrix `e_13(1)` sends `e_3` to `e_1 + e_3`. So `P_(F_r)` does not generate `Gamma`.

**Item 2.** Let `G` be `G_r` or `Gamma_r` and `T` its Bass-Serre tree. The vertex stabilizers are the conjugates of `Gamma`, the edge stabilizers are the conjugates of `F_r`, and there are no inversions. Suppose that `G` contains a double `D = A_0 *_C A_1`, where `A_0, A_1` are two copies of `A`, and `C` is Kazhdan, infranormal and not normal in `A`.

*The fixed vertex.* `C` is not trivial, because it is not normal. It is Kazhdan, so it fixes a vertex `v` of `T` (Watatani). Let `C'` be a nontrivial Kazhdan subgroup of `G`. If it fixed two vertices, it would fix an edge between them and lie in a free group. A subgroup of a free group is free, and a free Kazhdan group is trivial. So `C'` fixes exactly one vertex.

*The double fixes v.* Let `j` be 0 or 1 and let `g in A_j` with `g C g^(-1) <= C`. The nontrivial Kazhdan group `g C g^(-1)` fixes `gv`, and it fixes `v` because it lies in `C`. So `gv = v`. Such `g` generate `A_j`, so `A_j` fixes `v`. Hence `D` fixes `v`, and `D` is isomorphic to a subgroup of `Gamma`. `Gamma` is residually finite (reduction modulo integers prime to `p`), so `D` is.

*Contradiction.* If every `g in P_C` satisfied `g C g^(-1) = C`, then `P_C` would lie in the normalizer of `C`, and `C` would be normal in `A`. So there are `g in A` and `c in C` with `g C g^(-1) <= C` and `c` not in `g C g^(-1)`. Put `x = g^(-1) c g`. Then `x` is in `A` and not in `C`. Let `x_0, x_1` be its copies in `A_0, A_1`. By normal forms `x_0 x_1^(-1)` is not 1.
As `D` is residually finite, there is a homomorphism `f` from `D` to a finite group `K` with `f(x_0) != f(x_1)`.
Let `F : A -> K x K`, `F(a) = (f(a_0), f(a_1))`, where `a_0, a_1` are the copies of `a`. The finite group `F(g) F(C) F(g)^(-1)` lies in `F(C)` and has the same order, so the two are equal, and `F(x) = F(g)^(-1) F(c) F(g)` lies in `F(C)`. For `c' in C` the two copies agree in `D`, so `F(C)` lies in the diagonal of `K x K`. Hence `f(x_0) = f(x_1)`, a contradiction. QED
