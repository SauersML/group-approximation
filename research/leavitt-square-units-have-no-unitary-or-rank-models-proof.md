---
rg: 2
id: leavitt-square-units-have-no-unitary-or-rank-models-proof
kind: route
title: "The tensor square contains 2V and has a full defect"
target: leavitt-square-units-have-no-unitary-or-rank-models
requires: [brin-2v-is-fp-simple-with-trivial-tracial-models, leavitt-square-unit-group-is-fp-simple-and-acyclic, elementary-groups-over-fg-rings-have-property-t, leavitt-center-is-coefficient-field, rings-over-nonhyperlinear-groups-lack-rank-models]
---

Let `s_0, s_1, t_0, t_1` be the standard generators of `L`: `t_i s_j = delta_ij`, `s_0 t_0 + s_1 t_1 = 1`. Let `B = L (x) L`, over `F_2`.

**1. Properties of `U`.** Finite presentation, simplicity, infinity and acyclicity are `leavitt-square-unit-group-is-fp-simple-and-acyclic`. That claim also says that `St_4(B) -> GL_4(B)` is an isomorphism, so `GL_4(B) = EL_4(B)`. The four elements `s_a s_b` and `t_b t_a` give `L = M_4(L)`, hence `B = M_4(B)` as rings and
`U = GL_4(B) = EL_4(B)`, up to isomorphism. `B` is a finitely generated ring, so `U` has property (T) by `elementary-groups-over-fg-rings-have-property-t`.

**2. `2V` in `U`.** Let `X = {0,1}^N` and let `C` be the space of locally constant functions `X x X -> F_2`. `L` acts on the locally constant functions on `X` by `(s_i f)(w) = f(w')` if `w = i w'` and `0` otherwise, and `(t_i f)(w) = f(iw)`. So `B` acts on `C`. The action is not zero, and `B` is simple, since `L` is
simple with centre `F_2` (`leavitt-center-is-coefficient-field`). So the action is faithful.

An element `v` of `2V` maps the boxes `q_j X x q'_j X`, `j = 1, ..., r`, of a partition of `X x X` onto the boxes `p_j X x p'_j X` of another partition, by `(q_j x, q'_j y) -> (p_j x, p'_j y)`. For a word `a = a_1 ... a_l` put `s_a = s_(a_1) ... s_(a_l)` and `t_a = t_(a_l) ... t_(a_1)`. The element
`u(v) = sum_j s_(p_j) t_(q_j) (x) s_(p'_j) t_(q'_j)` of `B` acts on `C` by `f -> f o v^(-1)`. As the action is faithful, `u(v)` depends only on `v`, and `u(v v') = u(v) u(v')`. So `u` is a homomorphism `2V -> U`. It is injective, since locally constant functions separate the points of `X x X`.

**3. Unitary models.** Let `f` be a homomorphism from `U` to the unitary group of a tracial matrix ultraproduct. It is trivial on `u(2V)`, by `brin-2v-is-fp-simple-with-trivial-tracial-models`. `U` is simple, so `f` is trivial.

**4. Rank models.** `B` is countable and `2 = 0` in it. Let `s = s_0 (x) 1` and `t = t_0 (x) 1`. Then `ts = 1` and `1 - st = s_1 t_1 (x) 1`, and `(t_1 (x) 1)(1 - st)(s_1 (x) 1) = 1`, so `B(1 - st)B = B`. The group `u(2V)` is finitely generated, perfect (it is simple and nonabelian) and not hyperlinear. By
`rings-over-nonhyperlinear-groups-lack-rank-models`, `U = B^x` is not linear sofic over any field of characteristic zero. QED
