---
rg: 2
id: online-spanning-tree-cost-has-a-polynomial-rate-proof
kind: route
title: "Two games with the same cut-off and different n are compared at one point, with a quadratic penalty and an exact finite equation on both sides"
target: online-spanning-tree-cost-has-a-polynomial-rate
requires:
  - online-spanning-tree-equation-has-one-solution
---

Notation. `π` is a partition of `n` points into blocks, `y_i = y_i(π)` is the fraction of the points in blocks of size `i`, `N(y) = Σ y_i/i` is the number of blocks divided by `n`, and `N_K(y) = Σ_(i ≤ K) y_i/i`, so `N - N_K ≤ 1/(K+1)`. `F_n(π)` is the least expected price of a spanning tree in the Poisson model on the time interval `[0,1]`, over all strategies that accept or refuse each offer at once, without knowledge of later offers, if the forest with the blocks of `π` is given for free. `π+e` is `π` after the edge `e` between two blocks is added. `[a]_+ = max(a,0)`.

## 1. What is used

We use the following facts. They are Lemmas 1, 2 and 3 of `online-spanning-tree-equation-has-one-solution-proof`; their proofs there are short and need nothing about limits.

**(F)** `F_n(π) = (1/2) Σ_e (F_n(π) - F_n(π+e))^2`, where `e` runs over the pairs of points in different blocks, and `F_n(π+e) < F_n(π)`. Also `F_n(π) ≤ 4N(y) ≤ 4`, and `√F_n(π) - √F_n(π+e) ≤ 2/√n`. The equation and `F_n(π+e) < F_n(π)` are Lemma 2 there, `F_n ≤ 4N` is Lemma 3(a). The last inequality is the case `b = 1` of `√F_n(π) ≤ √F_n(π'') + 2√(b/n)` in the proof of Lemma 3(b), where `π''` is coarser than `π` and has `b` blocks less. At the end we also use Lemma 3(b) itself.

**The game with a cut-off.** Let `K ≥ 1` be an integer, `A ≥ 1` and `n > K`. Blocks with more than `K` points are put together into one *pool*, for free and at once; the other blocks are *ordinary*. The pool contains one extra point that gets no offers. Offers come as in the Poisson model, but on `[0,∞)`. The buyer may stop at any time `t` and then pays `t/4` and `A/n` for each ordinary block that is left, besides the prices. If there are `k_i` ordinary blocks of size `i`, the state is `x = (x_1, ..., x_K)` with `x_i = i k_i/n`. A *state* is any such `x` with integers `k_i ≥ 0` and `Σ i k_i ≤ n`. The pool contains the other `n - Σ i k_i` points; these may be few or none. (E) and (L) below hold for all states. Let `e_n(x)` be the least expected cost. For a type `τ = {i,j}` or `{i,pool}` with `i, j ≤ K` let `n_τ` be the number of pairs of points of this type that lie in different blocks (the extra point is not counted), and `x^τ` the state after a merger of this type.

**(E)** `(1/2) Σ_τ n_τ [e_n(x) - e_n(x^τ)]_+^2 ≤ 1/4`, with equality if `e_n(x) < A N_K(x)`. Always `0 ≤ e_n(x) ≤ A N_K(x)`.

**(L)** `|e_n(x) - e_n(x')| ≤ A Σ_i |x_i - x'_i|/i`.

We write `e_n(π)` for `e_n(x)` if `x_i = y_i(π)` for `i ≤ K`.

## 2. The game and the tree, for the same n

**Lemma 1.** *Let `β = 1/A + A/(K+1)` and `n > K`. For each partition `π` of `n` points*

`e_n(π) ≤ √F_n(π)`, *and if `n ≥ 4/β^2`, then* `√F_n(π) ≤ e_n(π) + β + 4/(β√n)`.

*Proof.* Let `w = √F_n` and `δ_e = w(π) - w(π+e) ≥ 0`. Then `F_n(π) - F_n(π+e) = δ_e (2w(π) - δ_e)`, and (F) becomes

`w(π)^2 = (1/2) Σ_e δ_e^2 (2w(π) - δ_e)^2`.   (1)

If `e` joins two blocks of `π`, then the state `x` of the game either goes to `x^τ`, where `τ` is the type of `e`, or stays the same (two blocks with more than `K` points). So, with `ε_e = e_n(π) - e_n(π+e)`,

`(1/2) Σ_e [ε_e]_+^2 = (1/2) Σ_τ n_τ [e_n(x) - e_n(x^τ)]_+^2`.   (2)

*Left inequality.* Suppose that it is false. Then for some `η > 0` the maximum of `e_n(π) - (1+η)w(π)` over all `π` is positive. Let it be attained at `π`. Since `e_n` is 0 for one block, `π` has at least two blocks and `w(π) > 0`. For each `e` we have `ε_e ≥ (1+η)δ_e ≥ 0`. By (1), `w^2 ≤ 2w^2 Σ_e δ_e^2`, so `(1/2) Σ_e δ_e^2 ≥ 1/4`. So the number in (2) is at least `(1+η)^2/4`, against (E).

*Right inequality.* Let `t = 1/(β√n) ≤ 1/2` and `1+η = 1/(1-t)`, so `η ≤ 2t`. Let `η' > η`. We show `w ≤ (1+η')e_n + β` for all `π`; then let `η' -> η` and use `e_n ≤ w ≤ 2`. Suppose that this is false, and let `π` be a maximum of `w - (1+η')e_n`. The value there is greater than `β`, so `w(π) > β`.

* If `e_n(π) = A N_K`, then `w ≤ 2√N ≤ A N + 1/A ≤ A N_K + A/(K+1) + 1/A = e_n(π) + β`. This is false.
* So by (E) the number in (2) is `1/4`. For each `e` we have `δ_e ≥ (1+η')ε_e`, hence `(1/2) Σ_e δ_e^2 ≥ (1+η')^2/4`. By (F), `δ_e ≤ 2/√n ≤ 2t w(π)`. So (1) gives `w^2 ≥ (1/2) Σ_e δ_e^2 · 4w^2 (1-t)^2 ≥ (1+η')^2 (1-t)^2 w^2 > w^2`. This is false too. QED

## 3. Two games with the same cut-off

**Lemma 2.** *Let `A, K ≥ 1`, let `n, m > K`, let `ν` be the smaller one of `n` and `m`, and suppose `K^(5/2) ≤ ν`. Put `κ = A^2 K^(7/4) ν^(-1/2)`. Let `x°` be a state of the game with `n` points and `z°` one of the game with `m` points, both given by partitions, with `|x°_i - z°_i| ≤ 2i/ν` for all `i ≤ K`. If `1200κ ≤ 1`, then `e_n(x°) ≤ e_m(z°) + 2403κ`.*

*Proof.* For vectors with `K` coordinates let `<v,w> = Σ_i v_i w_i/i^2` and `|v|^2 = <v,v>`. Then

`Σ_i |v_i|/i ≤ √K |v|`,  `Σ_i |v_i| ≤ K^(3/2) |v|`,  `|v_i|/i ≤ |v|`.   (3)

Let `ε = ν^(-1/2) A^(-1) K^(-5/4)` and `η = 1200κ`. Suppose `e_n(x°) > (1+η)e_m(z°) + 3κ`. Let `(x,z)` be a maximum of

`Φ(x,z) = e_n(x) - (1+η)e_m(z) - |x-z|^2/ε`

over all states `x` for `n` and `z` for `m`. By `1200κ ≤ 1` we have `ν ≥ (1200 A^2 K^(7/4))^2 ≥ 4√K`. So `|x°-z°|^2/ε ≤ 4K/(ν^2 ε) = 4A K^(9/4) ν^(-3/2) = κ · 4√K/(Aν) ≤ κ`, and hence `Φ(x,z) ≥ Φ(x°,z°) > 2κ`.

**The distance.** Let `d = |x-z|`. Rounding down gives a state `x'` for `n` with `0 ≤ z_i - x'_i ≤ i/n`, so `|x'-z| ≤ b` with `b = √K/ν`. Let `a = εA√K`. From `Φ(x',z) ≤ Φ(x,z)`, (L) and (3) we get `d^2 ≤ a(d+b) + b^2`. So `d ≤ a+b`. Since `K^(5/2) ≤ ν`, we have `b ≤ a`, and

`d ≤ 2εA√K`.

**The slopes.** Let `P_i = 2(x_i - z_i)/(iε)` for `i ≤ K` and `P_i = 0` for `i > K`. Let `P_τ = P_i + P_j - P_(i+j)` for `τ = {i,j}` and `P_τ = P_i` for `τ = {i,pool}`. By (3), `|P_i| ≤ 2d/ε ≤ 4A√K`, so `|P_τ| ≤ L` with `L = 12A√K`. A merger of type `τ` changes `x` by `-ℓ/n`, where `ℓ` is `iδ_i + jδ_j - (i+j)δ_(i+j)` or `iδ_i`, and sizes above `K` are left out. We have `2<x-z,ℓ>/ε = P_τ` and `|ℓ|^2 ≤ 5`.

**At `x`.** `Φ(x^τ,z) ≤ Φ(x,z)` gives `n(e_n(x) - e_n(x^τ)) ≥ P_τ - s` with `s = 5/(νε)`. There are at most `n^2/2` pairs of points, and `[P-s]_+^2 ≥ [P]_+^2 - 2s[P]_+`. So (E) gives

`(1/2) Σ_τ n_τ n^(-2) [P_τ]_+^2 ≤ 1/4 + sL/2`.

The numbers `n_τ n^(-2)` are `x_i x_j` for `i < j`, `x_i^2/2 - i x_i/(2n)` for `i = j`, and `x_i g(x)` for the pool, where `g(x) = 1 - Σ_(i ≤ K) x_i`. So with

`h(x) = (1/4) Σ_(i,j ≤ K) x_i x_j [P_ij]_+^2 + (1/2) g(x) Σ_(i ≤ K) x_i [P_i]_+^2`

we get `h(x) ≤ 1/4 + sL/2 + K L^2/(4ν)`.

**At `z`.** If `e_m(z) = A N_K(z)`, then by (3) `Φ(x,z) ≤ A N_K(x) - A N_K(z) ≤ A√K d ≤ 2εA^2 K ≤ 2κ`. This is false. So there is equality in (E) at `z`. Now `Φ(x,z^τ) ≤ Φ(x,z)` gives `(1+η) m (e_m(z) - e_m(z^τ)) ≤ P_τ + s`. Since `K^(3/4) ≤ ν^(1/2)`, we have `s ≤ L`. So

`(1+η)^2/4 ≤ (1/2) Σ_τ n_τ m^(-2) ([P_τ]_+ + s)^2 ≤ h(z) + sL/2 + s^2/4 ≤ h(z) + (3/4)sL`.

**The difference.** The numbers `P` are the same at `x` and at `z`, and `h` is a polynomial of degree 2 in the coordinates. Since `|x_i x_j - z_i z_j| ≤ x_i|x_j - z_j| + z_j|x_i - z_i|`, with `D = Σ_i |x_i - z_i|` we have `|h(x) - h(z)| ≤ (3/2) L^2 D`, and `D ≤ K^(3/2) d` by (3).

Together

`(1+η)^2/4 ≤ 1/4 + (5/4)sL + K L^2/(4ν) + (3/2) L^2 K^(3/2) d`.

The three terms are at most `75 A√K/(νε) = 75κ`, `36 A^2 K^2/ν ≤ 36κ` and `432 A^3 K^3 ε = 432κ`. Their sum is less than `600κ = η/2`. But `(1+η)^2/4 > 1/4 + η/2`. This is a contradiction. So `e_n(x°) ≤ (1+η)e_m(z°) + 3κ`, and `e_m ≤ 2` by Lemma 1. QED

## 4. The theorem

**Theorem.** *There is a function `G ≥ 0` on the set `S` of all `y` with `y_i ≥ 0`, `Σ y_i ≤ 1`, continuous for the convergence of each coordinate, such that for each `n` and each partition `π` of `n` points*

`|√F_n(π) - √G(y(π))| ≤ C n^(-1/13)` *with* `C = 2409`.

*In particular the cost `C_n^P = F_n(1, ..., 1)` converges, and `|C_n^P - c| ≤ 4C n^(-1/13)` with `c = G(1,0,0,...)`.*

*Proof.* If `n < 1200^13`, the right side is larger than 2, and both roots will lie in `[0,2]`. Let `n ≥ 1200^13`, `A = n^(1/13)`, and let `K` be the integer part of `A^2`. Then `κ = A^2 K^(7/4) n^(-1/2) ≤ A^(11/2) n^(-1/2) = n^(-1/13)`, `K^(5/2) ≤ A^5 ≤ n`, and `1/A ≤ β ≤ 2/A`, `4/(β√n) ≤ 4A/√n ≤ 4n^(-1/13)`. Let `m ≥ n`, and let `π'` be a partition of `m` points with `|y_i(π) - y_i(π')| ≤ 2i/n` for all `i ≤ K`. By Lemma 1 for `n` and for `m`, and Lemma 2 in both directions,

`|√F_n(π) - √F_m(π')| ≤ 2409 n^(-1/13)`.   (4)

Let `y` be in `S`. Choose partitions `π_m` of `m` points with `y_i(π_m) -> y_i` for each `i`; put the missing mass into one block. For given `n` let `π` have `[n y_i/i]` blocks of size `i` for each `i ≤ K`, and one more block with all other points, if there are any. Then `|y_i(π) - y_i| ≤ i/n` for `i ≤ K`, so (4) holds for `π` and `π' = π_m` for all large `m`. So the numbers `√F_m(π_m)` differ by at most `4818 n^(-1/13)` for all large `m`, for each large `n`. They form a Cauchy sequence, and in the same way the limit `√G(y)` does not depend on the choice. If `y = y(π)`, then `m -> ∞` in (4) gives the claim for `π`. `G` is continuous: `|√F_n(π) - √F_n(π')| ≤ 2√ρ` with `ρ = Σ_i |y_i(π) - y_i(π')|/i` (Lemma 3(b) there), and this goes over to `G`. Finally `|a^2 - b^2| ≤ 4|a-b|` for `a, b` in `[0,2]`. QED

This proof does not use the limit equation, viscosity solutions or the convergence theorem. The exponent `1/13` is what these crude bounds give. We do not think that it is the true one.
