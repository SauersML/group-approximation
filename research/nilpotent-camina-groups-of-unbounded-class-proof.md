---
rg: 2
id: nilpotent-camina-groups-of-unbounded-class-proof
kind: route
title: "A field with a surjective derivation makes every bracket with a fixed first-degree element surjective"
target: nilpotent-camina-groups-of-unbounded-class
requires: []
---
This is the proof of V. Ionin and A. Semidetnov ([arXiv:2608.29219v1](https://arxiv.org/abs/2608.29219v1), Section 4), in our words. At the end we compute the lower central series directly, where the paper cites a general theorem.

**A field.** There is a field `K` of characteristic 0 with a surjective derivation `∂`. Start with `K_0 = Q(t)` and `∂ = d/dt`. Given `K_n`, let `K_(n+1)` be the field of rational functions over `K_n` in variables `X_f`, one for every `f` in `K_n`, with `∂(X_f) = f`. Let `K` be the union.

For `a, b` in `K` put `β(a, b) = a ∂(b) - b ∂(a)`. If `a ≠ 0`, every `z` in `K` is of the form `β(a, b)`: choose `u` with `∂(u) = z/a^2` and let `b = au`.

**A Lie algebra.** Let `L` be the direct sum of `K e_1, ..., K e_c`, as a vector space over `Q`. Put `e_i = 0` for `i > c`, and define a skew-symmetric bracket that is bilinear over `Q` by

`[a e_1, b e_1] = β(a, b) e_2`, `[a e_1, b e_i] = ab e_(i+1)` for `i ≥ 2`, `[a e_i, b e_j] = 0` for `i, j ≥ 2`.

The Jacobi identity has to be checked in two cases. For `a e_1, b e_1, d e_1` it is `a β(b,d) + b β(d,a) + d β(a,b) = 0`, which one sees by expanding. For `a e_1, b e_1, u e_i` with `i ≥ 2` the three terms are `abu e_(i+2)`, `-abu e_(i+2)` and 0.

Let `F_r` be the sum of the `K e_i` with `i ≥ r`. Then `[F_r, L] = F_(r+1)` for `r ≥ 2`, and `[L, L] = F_2` by the surjectivity of `β`. So `L` is nilpotent of class `c`, and `F_2` is abelian.

**The group.** Let `G` be the set `L` with the product `x * y = x + y + [x, y]/2 + ...` of Baker, Campbell and Hausdorff. The sum is finite. `G` is a torsion-free nilpotent group, and `y^-1 * x * y = exp(-ad y)(x)`.

*Conjugacy classes.* Let `x` be in `L` but not in `F_2`. We show that the conjugacy class of `x` is `x + F_2`. It is contained in `x + F_2` because `[L, L] = F_2`. Let `x = a e_1 + x_2 e_2 + ... + x_c e_c` with `a ≠ 0`, and `y = b_1 e_1 + ... + b_(c-1) e_(c-1)`. The coefficient of `exp(-ad y)(x) - x` at `e_2` is `-β(b_1, a) = β(a, b_1)`. With a suitable `b_1` it has any given value. For `r ≥ 3` the coefficient at `e_r` is `a b_(r-1)` plus a term that depends only on `x` and `b_1, ..., b_(r-2)`. So we can choose `b_2, ..., b_(c-1)` one after the other and get every element of `x + F_2`.

*The derived subgroup is `F_2`.* The map from `G` to the additive group `L/F_2` is a homomorphism, so `G' ≤ F_2` and `x * F_2 = x + F_2` for all `x`. Conversely let `w` be in `F_2` and `x = e_1`. Then `x * w` is in `x + F_2`, so it is conjugate to `x`, say `x * w = y^-1 * x * y`. So `w` is the commutator of `x` and `y`.

Therefore the class of every `x` outside `G'` is `x * G'`, and `G` is a Camina group.

*The class is `c`.* Let `w` be in `F_r` with `r ≥ 2`. Every conjugate of `w` is in `w + F_(r+1)`, and `F_2` is abelian, where `*` is addition. So the commutator of `w` with any element is in `F_(r+1)`, and the class is at most `c`. If `w` has the coefficient `u` at `e_r`, then `exp(-ad e_1)(w) - w` has the coefficient `-u` at `e_(r+1)`, for `r < c`. So starting with `e_2` in `G'` and taking commutators with `e_1` we get after `c - 2` steps an element of the `c`-th term of the lower central series that is not trivial. ∎
