---
rg: 2
id: polynomial-mixing-gives-power-orbit-equivalence-proof
kind: route
title: "Cut at equal times; the cell of the starting point knows the whole block, and mixing makes the cells of all orbits equally frequent"
target: polynomial-mixing-gives-power-orbit-equivalence
requires: [odometer-price-is-decided-by-names]
---

Notation as on the page `polynomial-mixing-gives-power-orbit-equivalence`; jumps and `φ`-loosely Kronecker are defined on `odometer-price-is-decided-by-names`. The cuts of that page are called breaks here, and its common word `w` a centre. For a bijection `θ` of `[0, n)`, `cost(θ)` is the price of all breaks of `θ` and of `θ^(-1)`, divided by `n`.

## The theorem

(D) makes `T` mixing, since smooth functions are dense in `L^2`. So `T` is ergodic, as the theorem of `odometer-price-is-decided-by-names` requires. We may assume `b < 1`. Let `c` be a finite partition (the colours) and `ε > 0`. Choose a finite partition `c'` whose sets have boundaries of measure 0, such that `c` and `c'` agree outside a set of measure `ε`. Let `V_F` be the set of all points at distance at most `1/F` from a boundary of `c'`; `μ(V_F) -> 0` for `F -> ∞`.

*Cells.* Let `F` be a large integer. Divide `M` into `J <= F^(E_1)` sets `C_1, ..., C_J` ("cells") of diameter at most `F^(-A-2)`, namely pieces of cubes in finitely many charts. There are smooth functions `f_j` with values in `[0,1]` such that the sum of all `∫ |1_(C_j) - f_j| dμ` is at most `1/F` and `|f_j|_(C^r) <= F^(E_2)`. The constants `E_1, E_2` do not depend on `F`.

*Regular cuts.* Let `K = F^(E_3)` with an integer `E_3` to be chosen, and `n = KF`. For `x in M` let `e_j(x)` be the fraction of the `k` in `[0, K)` with `T^(kF) x in C_j`. The variance of the mean of `f_j(T^(kF) x)` over `k` is at most

    1/K + (2/K) sum over 1 <= t < K of C (tF)^(-b) F^(2 E_2)  <=  C' F^(2 E_2) K^(-b).

Hence the integral of `sum over j of |e_j - μ(C_j)|` is at most `2/F + J (C' F^(2 E_2) K^(-b))^(1/2)`, and this is at most `3/F` if `b E_3 > 2 E_1 + 2 E_2 + 2` and `F` is large.

*The centre.* So there is a point `x_0` such that `sum over j of |e_j(x) - e_j(x_0)| <= 2 F^(-1/2)` for all `x` outside a set of measure `6 F^(-1/2)`, and such that moreover the fraction of the `i` in `[0, n)` for which `c` and `c'` differ at `T^i x_0` is at most `2ε`: the first property of `x_0` fails with probability at most `6 F^(-1/2)` and the second one with probability at most `1/2`. Let `w` be the word of the colours `c(T^i x_0)`, `0 <= i < n`.

*The bijection.* For such an `x` there is a bijection `σ` of `[0, K)` such that `T^(kF) x` and `T^(σ(k)F) x_0` lie in the same cell for all `k` but a fraction `2 F^(-1/2)`. Let `θ(kF + i) = σ(k) F + i` for `0 <= i < F`. `θ` and `θ^(-1)` have breaks only at the ends of the `K` blocks, and all jumps are at most `n`. So

    cost(θ) <= 2 (1 + n^p)/F,      n = F^(E_3 + 1),

which tends to 0 for `F -> ∞` if `p < p_0 = 1/(E_3 + 1)`.

*The colours.* If the two points are in the same cell, then by (G) `T^(kF+i) x` and `T^(σ(k)F+i) x_0` have distance at most `C F^A F^(-A-2) <= 1/F` for `0 <= i < F`. So their `c'`-colours are equal unless `T^(kF+i) x in V_F`. The mean fraction of the `i` in `[0,n)` with `T^i x in V_F` is `μ(V_F)`, and the mean fraction of those for which `c` and `c'` differ at `T^i x` is at most `ε`. So for all `x` outside a set of measure `6 F^(-1/2) + ε^(1/2) + μ(V_F)^(1/2)` the fraction of the wrong letters between the word of `x` and `w` under `θ` is at most `2 F^(-1/2) + 2ε + ε^(1/2) + μ(V_F)^(1/2)`.

For `F -> ∞` this gives infinitely many `n` with a common centre, up to an error that is as small as we like. So `T` is `t^p`-loosely Kronecker. ∎

## The corollary

(G) holds with `A = 2`. (D) for one factor is a theorem of M. Ratner (*The rate of mixing for geodesic and horocycle flows*, Ergodic Theory Dynam. Systems 7, 1987): on the unit tangent bundle of a compact hyperbolic surface correlations of Hölder functions decay like a power of the time, and the exponent depends on the spectral gap. We quote it from the introduction of D. Ravotti, [arXiv:2107.02090](https://arxiv.org/abs/2107.02090); Ratner's paper itself was not opened. If `Γ_i` has torsion, lift the functions to a torsion-free subgroup of finite index. For a product apply the theorem in one variable at a time: `f(x, y) - ∫ f(x, y) dx` has mean 0 in `x` for each `y`, so with `y` fixed its correlation with `g(h_s x, h_s y)` is at most `C s^(-b)`; what remains is the function `∫ f(x, y) dx` of `y` alone.

The second sentence of the corollary is the theorem of `horocycle-square-orbit-equivalence-threshold`.
