---
rg: 2
id: osgood-criterion-for-rates-below-a-small-power-proof
kind: route
title: "The proof for regular rates uses regularity in four places only, and a small power bound is enough in all of them"
target: osgood-criterion-for-rates-below-a-small-power
requires: [empires-percolate-iff-the-osgood-integral-is-finite, regular-rates-percolate-iff-the-osgood-integral-is-finite, when-the-infinite-empire-appears]
---

[E] is `empires-percolate-iff-the-osgood-integral-is-finite-proof`, [R] is `regular-rates-osgood-criterion-proof`, [T] is `when-the-infinite-empire-appears-proof`. We use the notation of [R].

## 1. Statement

Let `η = 10^-4`, let `h: [1,∞) → (0,∞)` be nondecreasing, and suppose that for some constant `C_0`

(1') `h(x) ≤ C_0 x^η` for all `x ≥ 1`.

Nothing else is assumed about `h`; it may have jumps. Let `I(h) = ∫_1^∞ dx/(x h(x))`.

**Theorem.** On the tori `(Z/nZ)^2` let adjacent empires merge at intensities `r(A,B) ≤ h(max(|A|,|B|))`, which may depend on everything, also on the past.

* **(a)** If `I(h) = ∞`, then `sup_n P_n(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`, for every `T`.
* **(b)** If `I(h) < ∞`, the same holds for every `T < t*`, with some `t* > 0` that depends on `h` only.

**Corollary.** Let `c h(max(1, L(A,B)/4)) ≤ r(A,B) ≤ C h(2|A| + 2|B|)` with constants `c, C > 0`. There is percolation if and only if `I(h) < ∞`, in the sense of [R]. In this case, on tori, the empire of 0 stays bounded in probability up to some time `t* > 0`, uniformly in `n`.

Since `L(A,B) ≤ 4 min(|A|,|B|)`, this covers `r = h(L(A,B))`, `h(min(|A|,|B|))`, `h(max(|A|,|B|))` and `h(|A| + |B|)`. For an `h` that jumps, `h(L/4)` can be much smaller than `h(L)`, so the factors have to be written.

*Proof of the Corollary.* We have `r(A,B) ≤ h_1(max(|A|,|B|))` with `h_1(x) = C h(4x)`. This function is nondecreasing, it satisfies (1') with another constant, and `I(h_1) = (1/C) ∫_4^∞ dx/(x h(x))` is infinite if and only if `I(h)` is. So the Theorem applies to `h_1`. For the other direction let `f(x) = c h(max(1, x/4))`. This function is nondecreasing and positive, `r(A,B) ≥ f(L(A,B))`, and `I(f) = (1/c) ( (log 4)/h(1) + I(h) )`. So if `I(h) < ∞`, there is percolation by part (b) of [E]. ∎

## 2. Proof of (a)

In [R] it is assumed that `h` is regular, that is

(1) `h(x^2) ≤ D h(x)`.

This assumption is used there in the following four places. We replace it in each of them. All other steps of [R] use only that `h` is nondecreasing.

**First place: the times `t_j` tend to infinity (section 1).** There `M_j = K^j M_0`, `H_j = M_{j+1}^β`, `F_j = h(H_j^2)` and `t_{j+1} - t_j = s/(4F_j)`. Since `H_{j+1} = K^β H_j` and `h ≥ F_j` on `[H_j^2, ∞)`,

`∫_{H_j^2}^{H_{j+1}^2} dx/(x h(x)) ≤ 2β log K / F_j`.

The sum over `j` gives `Σ_j 1/F_j ≥ (1/(2β log K)) ∫_{H_0^2}^∞ dx/(x h(x))`. So `I(h) = ∞` implies `t_j → ∞`, for every nondecreasing `h`.

(In [R] `F_j` was compared with `h(M_j)`. This is not needed. For irregular `h` the number `F_j = h(M_{j+1}^{2β})` can be much larger than `h(M_j)`. But if one replaces `x` by a fixed power of `x` in `h`, the integral `I(h)` changes only by a constant factor and a finite part.)

**Second place: the bound (2) for the number of time intervals (section 1).** `Q_m` is the number of intervals of the grid `G_m` in which there can be giants of diameter less than `ρ_{m+1}`. As in [R]

`Q_m + 1 ≤ log ρ_{m+1} + 4 t_J h(ρ_{m+1}^2)/s + 2`.

Since `ρ_{m+1} = ρ_m^2`, (1') gives `h(ρ_{m+1}^2) = h(ρ_m^4) ≤ C_0 ρ_m^{4η} = C_0 ρ_m^{1/2500}`. The number `t_J` is at most `T + s/(4h(1))`, and this does not depend on `M_0`. As `ρ_m ≥ ρ_0 = M_1^40`, the right side is at most `ρ_m^{1/2000}` for all `m`, if `M_0` is large enough, depending on `K, T, h`. This is (2).

**Third place: the first remark in section 0,** that `h` grows at most like a power of the logarithm. It is used only for (2).

**Fourth place: the Corollary in section 0.** Here it is replaced by the Corollary above.

In sections 2, 3 and 5 of [R], and in section 4, `h` enters through (2), through the definition of the lengths of the time intervals, and through the fact that two empires with diameters less than `H_j` (or less than `ρ_{m+1}`) merge at intensity at most `h(H_j^2)` (or `h(ρ_{m+1}^2)`). So the proof in [R] holds for `h` as here. ∎

## 3. Proof of (b)

Part (c) of [T] is the same statement for regular `h`. Its proof uses regularity only through sections 1 to 4 of [R], for times `t_J ≤ 1`, and there only through (2), since `I(h) = ∞` and `t_j → ∞` are not used. By the second place above, (2) holds for `h` as in (1'). The proof in [T] begins by replacing `h` by a larger function with `h(1) ≥ 1`; the function `max(h,1)` satisfies (1') with the constant `C_0 + 1`. ∎

## 4. Where a power bound is needed

A giant of diameter `ρ` takes in one layer of its small neighbours in a time of about `1/h(ρ^2)`. If `h(ρ^2)` is a small power of `ρ`, it grows in width by much less than its diameter during the whole time `T`. This is what (2) says. If `h(ρ^2)` is larger than `ρ`, a single giant can become much larger than it was, without help from others, and the proof breaks down.
