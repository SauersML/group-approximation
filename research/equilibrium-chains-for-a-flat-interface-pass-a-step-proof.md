---
rg: 2
id: equilibrium-chains-for-a-flat-interface-pass-a-step-proof
kind: route
title: "Count the minus spins of one layer: they cannot drop from two thirds to one third without being seen in between"
target: equilibrium-chains-for-a-flat-interface-pass-a-step
requires: []
---

Notation as on the page of the statement; `f = f_h`, `U = {f ≥ 2/3}`, `M = {1/3 < f < 2/3}`. `c` is an absolute constant that may change; `ε` is small for large `β`.

## 1. The middle is seen

Let 1. and 2. hold, `π_0(U) ≥ 1/2` and `π_N(U) ≤ 1/2`. Put `m = max_i π_i(M)`.

One flip changes `f` by at most `L^(-2) < 1/3`. So a flip that leaves or enters `U` has its other end in `M`. If `v` is a site and the spins away from `v` are given, `Var_v 1_U` is 0, or it is at most the conditional probability of the end in `M`. Hence `Σ_v π_i(Var_v 1_U) ≤ |V| π_i(M) ≤ L^C m`, and by 2.

`π_i(U)(1-π_i(U)) ≤ η`, `η = L^(2C) m`, for all `i`.

If `η ≥ 1/8`, then `m ≥ L^(-2C)/8 ≥ L^(-3C)/4`, since `L^C ≥ 2`, and we are done. Otherwise each `π_i(U)` is at most `2η < 1/4` or at least `1-2η > 3/4`. It is at least `1-2η` for `i = 0` and at most `2η` for `i = N`. Take an `i` with `π_i(U) ≥ 1-2η` and `π_(i+1)(U) ≤ 2η`. By 1., `1/2 ≤ 1-2η ≤ π_i(U) ≤ L^C π_(i+1)(U) ≤ 2ηL^C`. So `η ≥ L^(-C)/4`, and `m ≥ L^(-3C)/4`. QED

## 2. Flat laws

**Lemma.** Let `π` be flat of level `k ≥ h`. Then `π(f_h < 2/3) ≤ e^(-βL/c)`. If `k < h`, then `π(f_h > 1/3) ≤ e^(-βL/c)`.

With 1. this proves the theorem: the assumptions of 1. hold for `π_0` and `π_N`, and `M` has probability at most `e^(-βL/c)` under a flat law.

*Proof.* Let `k ≥ h`; the other case is the same. We use the description of the configuration by contours and by groups of walls, as in section 4 of `cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof` (walls: Dobrushin 1972). In a cylinder of finite height the needed facts are, for contours `Γ_i` and groups `G_i`, all different:

(a) `π(Γ_1, ..., Γ_n are contours) ≤ Π e^(-β|Γ_i|)`;

(b) `π(E) ≤ e^(-βL^2/c)` for the event `E` that the excess of the interface is more than `H/8`, and `π(G_1, ..., G_n are groups of the interface; not E) ≤ 2Π e^(-(β-ε)𝔪(G_i))`.

For (b): clusters with more than `H/8` plaquettes change the weights by a factor `1+e^(-βH/c)`; the others do not see the ends of `V` if the excess of the interface is at most `H/8`, and then one can take the groups away one after the other. The probability of `E` is at most `e^(cL^2-(β-c)H/8)`, and `H ≥ 4L^2`.

If the spin at `(x,h)` is plus, then `(x,h)` lies inside a contour, or `x` is covered or surrounded by a wall of a group. So if `f_h < 2/3`, at least `L^2/6` cells are of the first kind or at least `L^2/6` of the second.

*Contours.* A contour with `m` plaquettes surrounds at most `m/2` sites of one layer, since there is a plaquette above and one below each of them. So the contours that surround a site of the layer `h` have together at least `L^2/3` plaquettes. There are at most `e^(cm)` contours of size `m` around a given site. By (a) the mean of `exp((β/2)Σ|Γ|)` over these contours is at most `Π_Γ (1+e^(-β|Γ|/2)) ≤ exp(L^2 Σ_m e^(cm-βm/2)) ≤ e^(εL^2)`, the product over all possible contours of this kind. So the probability is at most `e^(-βL^2/c)`.

*Groups.* A group with `𝔪(G) = m` covers or surrounds at most `cm^2` cells, and at most `e^(cm)` groups with `𝔪(G) = m` have a wall over a given cell. Let `K = log_2 L`. We leave out the event `E`. A group with `𝔪(G) ≥ L` then exists with probability at most `L^c e^(-(β-c)L)`. Otherwise let `n_k` be the number of groups with `2^k ≤ 𝔪(G) < 2^(k+1)`, `0 ≤ k ≤ K`. As `Σ_k n_k 4^k ≥ L^2/c`, there is a `k` with

`n_k ≥ n := ceil(a_k L^2 4^(-k)/c)`, `a_k = (k+1)^(-2)+(K-k+1)^(-2)`,

because the sum of the `a_k` is bounded. Here `2^k n ≥ L·2^(K-k)(K-k+1)^(-2)/c ≥ L/c`. Choose for each of `n` such groups a cell over which it has a wall; these cells are different for different groups. The number of ways to choose `n` cells is at most `(eL^2/n)^n ≤ (c4^k(k+1)^2)^n ≤ e^(c2^k n)`. So by (b) this `k` has probability at most

`e^(c2^k n)·2e^(-(β-ε)2^k n) ≤ 2e^(-(β-c)L/c)`.

Sum over the at most `K+1` values of `k`, and add the probability of `E`. QED

## 3. The separating line

If `1/3 < f_h < 2/3`, let `X` be the set of the cells of `Λ` with a minus spin at height `h`. Both `X` and `Λ∖X` have at least `L^2/3` cells, so at least `L/c` edges of `Λ` lead from one to the other. *(If every row meets both sets, each row contains such an edge. If one row lies in `X` and another one in `Λ∖X`, each column contains such an edge. Otherwise some row lies in one of the two sets, and none in the other. This other set has at least `L^2/3` cells, so it meets at least `L/3` columns, and each of them contains such an edge.)* QED
