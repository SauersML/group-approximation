---
rg: 2
id: binary-leavitt-units-not-char-zero-via-nonhyperlinear
kind: route
title: "The unit group of the binary Leavitt algebra is a finitely generated perfect nonhyperlinear group of units of that algebra"
target: binary-leavitt-units-not-char-zero-linear-sofic
requires: [rings-over-nonhyperlinear-groups-lack-rank-models, binary-leavitt-unit-group-is-not-hyperlinear, leavitt-gl-equals-el-and-perfect-unit-group]
---

Let `R = L_(F_2)(1,2)` with standard generators `t_i s_j = delta_ij`, `s_0 t_0 + s_1 t_1 = 1`, and let `H = R^x`. We check the two conditions of `rings-over-nonhyperlinear-groups-lack-rank-models` for `R` and this `H`. `R` is countable and `2 = 0` in `R`.

1. Let `s = s_0`, `t = t_0`. Then `ts = 1`, `1 - st = s_1 t_1` and `t_1 (s_1 t_1) s_1 = 1`. So `R(1 - st)R = R`.
2. `H` is not hyperlinear (`binary-leavitt-unit-group-is-not-hyperlinear`) and it is perfect (`leavitt-gl-equals-el-and-perfect-unit-group`). It is finitely generated: the row `(s_0, s_1 s_0, s_1 s_1)` and the column `(t_0, t_0 t_1, t_1 t_1)` give a ring isomorphism of `R` with `M_3(R)`, so `H` is isomorphic to `GL_3(R)`, which is `EL_3(R)` by the
   same claim. Let `F` be a finite set of ring generators of `R` that contains `1`. The relations `e_ij(a) e_ij(b) = e_ij(a + b)` and `[e_ik(a), e_kj(b)] = e_ij(a b)`, for different `i, j, k`, show that the elements `e_ij(x)`, `x in F`, generate `EL_3(R)`.

So `R^x` is not linear sofic over any field of characteristic zero. QED

**What this route saves.** The other route, `binary-leavitt-units-not-char-zero-lin-sofic-proof`, goes through `full-defect-rings-have-full-hyperlinear-radical`, which uses Thom, arXiv:2609.27795, besides the internality theorem. Here only the statement that `H` is not hyperlinear is needed. One proof of that, `leavitt-nonhyperlinear-from-internal-commutants`, uses
`kazhdan-commutants-are-internal` and an argument of this repository, checked by AI agents only, and not Thom's preprint. Both routes use Elek's step, `char-two-elementary-rank-models-give-unitary-models`.
