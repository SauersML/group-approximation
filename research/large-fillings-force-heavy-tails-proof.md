---
rg: 2
id: large-fillings-force-heavy-tails-proof
kind: route
title: "Cut every term off at the size of the sum, integrate, and use dominated convergence"
target: large-fillings-force-heavy-tails
requires: []
---

The notation is that of the claim. We write `min(h, m)` for the function `min(|h(x)|, m)`.

## Theorem 1

**One inequality.** *Let `g` be a sum with `ℓ` terms, `n_i` of them with the function `h_i`. Then for every `m > 0`*

    ∫ min(g, m) dμ  <=  sum over i of  n_i ∫ min(h_i, m) dμ.                       (2)

*Proof.* `|g|` is at most the sum of the absolute values of its terms, and `min(a + b, m) <= min(a, m) + min(b, m)` for `a, b >= 0`. Integrate; the measure is invariant. ∎

**A light tail makes the right side small.** *Let `φ` be as in part 2 and `∫ φ(|h|) dμ < ∞`. Then `(φ(m)/m) ∫ min(h, m) dμ -> 0` for `m -> ∞`.*

*Proof.* We have `min(t, m) φ(m)/m <= φ(t)` for all `t >= 0` and `m > 0`: if `t <= m`, because `φ(m)/m <= φ(t)/t`; if `t > m`, because `φ(m) <= φ(t)`. So the functions `min(h, m) φ(m)/m` are bounded by the integrable function `φ(|h|)`. At each point they are at most `|h(x)| φ(m)/m`, which tends to 0. Use dominated convergence. ∎

*Part 1.* For every measurable `h` the functions `min(h, m)/m` are at most 1 and tend to 0. So `∫ min(h, m) dμ = o(m)`. By (2) for `g_j` and `m = m_j` we get `δ m_j <= ℓ_j o(m_j)`. If `ℓ_j` is bounded, this is false for large `j`.

*Part 2.* Suppose that all `φ(|h_i|)` are integrable. By (2) and the last statement `δ m_j <= ℓ_j o(m_j / φ(m_j))`, so `φ(m_j) = o(ℓ_j)`. This contradicts `φ(m_j) >= ε ℓ_j`. ∎

## Corollary 2

Choose one cell `σ_i` in each orbit of cells of dimension `k - 1`, and let `h_i(x) = B_x(σ_i)`. Then `B_x(γσ_i) = B_(γ^(-1)x)(σ_i) = h_i(γ^(-1) x)`. If an element of `Γ` carries a cell to itself with the other orientation, a sign appears, which does no harm. So for a chain `u` with whole coefficients

    c(u) = (δB_x)(u) = B_x(∂u)

is a sum with `|∂u|` terms in the sense of the claim, and it does not depend on `x`.

*Parts 1 and 2.* Take chains `u_j` with `|∂u_j| <= ℓ_j` and `m_j = |c(u_j)| -> ∞`. For part 1 the `ℓ_j` are equal. For part 2 take `ℓ_j -> ∞` among the given `ℓ`, and `|c(u_j)| >= Φ_c(ℓ_j)/2` (if `Φ_c(ℓ_j) = ∞`, part 1 applies). Then `m_j -> ∞`, because `φ(2m_j) >= ε ℓ_j` and `φ` is finite, and `φ(m_j) >= φ(2m_j)/2 >= ε ℓ_j / 2`. Use Theorem 1 with `δ = 1`. For the last sentence of part 2 take `φ(t) = t^(1/D)`.

*Part 3.* If all `h_i` are integrable, `b(σ) = ∫ B_x(σ) dμ(x)` is finite for every `σ`. It is invariant, because the measure is, and `δb = c`.

*The remark on `Φ_c`.* If `b` is invariant, it is bounded, since there are finitely many orbits, and `|(δb)(u)| = |b(∂u)| <= max|b| · |∂u|`. ∎

## Corollary 3

*Suppose that `Φ_c(ℓ) <= Cℓ` for all `ℓ`.* Then `|c(u)| <= C|∂u|` for all chains with whole coefficients, so for all with rational coefficients, and by continuity on the chains with a given finite support for all real chains. So `∂u -> c(u)` is a well-defined linear form on the boundaries, with norm at most `C` for the `l^1`-norm. By the theorem of Hahn and Banach it extends to the chains of degree `k - 1`: there is a bounded real cochain `b` with `δb = c`. Let `M` be an invariant mean on the bounded functions on `Γ`, and `b'(σ) = M(γ -> b(γσ))`. This is invariant. For a cell `τ` of dimension `k` we have `(δb')(τ) = M(γ -> b(γ∂τ)) = M(γ -> c(γτ)) = c(τ)`. So `c` is the coboundary of an invariant cochain, against the hypothesis.

*So `Φ_c(ℓ)/ℓ` is not bounded.* Adding chains (one of them with the sign changed if necessary) gives `Φ_c(ℓ + ℓ') >= Φ_c(ℓ) + Φ_c(ℓ')`. Therefore `Φ_c(ℓ)/ℓ` tends to its supremum, which is `∞`.

*The function `φ`.* If `Φ_c(ℓ) = ∞` for some `ℓ`, there is no primitive at all. Otherwise choose `ℓ_1 < ℓ_2 < ...` such that with `t_j = Φ_c(ℓ_j)` the numbers `t_j` increase to `∞` and `ℓ_j / t_j` decrease to 0. Let `g(t) = ℓ_j` for `t_j <= t < t_(j+1)` and `g(t) = 0` for `t < t_1`. Then `g(t)/t -> 0`. Let `φ` be the smallest concave function on `[0,∞)` with `φ >= g`. It exists, since `g(t) <= t + C'` for a constant `C'`. For every `η > 0` there is a `C_η` with `g(t) <= ηt + C_η`, so `φ(t) <= ηt + C_η`. Hence `φ(t)/t -> 0`. A concave function that is not negative on `[0,∞)` is nondecreasing, and `φ(t)/t` is nonincreasing. And `φ(Φ_c(ℓ_j)) >= ℓ_j`. Use Corollary 2. ∎

## Use 1

As `B(1, .) = 0`, we have `B(s^(-1), x) = -B(s, s^(-1) x)`. If a word `t_1 ... t_ℓ` in the generators and their inverses represents `e^m`, then `m = B(e^m, x)` is the sum of the `B(t_i, t_(i+1) ... t_ℓ x)`, a sum with `ℓ` terms. Take `ℓ = |e^m|` and `φ(t) = t^(1/D)`.

## Use 2, and part 2 of Theorem 4

Add equation (1) at the points `γx`, `γ` in `A`:

    g_A(x) := sum over γ in A of f(γx) = sum over s of ( sum over γ in A of h_s(γx) - sum over γ with sγ in A of h_s(γx) ).

The terms with `γ` and `sγ` both in `A` cancel. What is left is a sum with at most `|∂A|` terms. (So `A` has to be almost invariant under multiplication from the left. If sets are given that are almost invariant from the right, take the inverses of their elements.)

*Its size.* Suppose that `|∂A_j|/|A_j| -> 0`. The functions `g_(A_j)/|A_j|` tend in `L^1` to the projection `f'` of `f` to the invariant functions. (For `f = v - v(s .)` with bounded `v` the sum over `A_j` has at most `|∂A_j|` terms that do not cancel; for invariant `f` there is nothing to show; such functions span a dense subspace of `L^2`, so of `L^1`, and the averages do not increase the norm.) As `∫ f' dμ = ∫ f dμ` is not 0, there is `δ > 0` such that `|f'| > 2δ` on a set of measure larger than `2δ`. So `|g_(A_j)| >= δ|A_j|` on a set of measure at least `δ` for large `j`.

Now let `|∂A_j| <= C φ(|A_j|)`, with `φ` as in Theorem 1. Then `|∂A_j|/|A_j| -> 0`, and with `m_j = δ|A_j|`, `δ <= 1`, we have `φ(m_j) >= δ φ(|A_j|) >= (δ/C)|∂A_j|`. By Theorem 1 the `h_s` are not all `φ`-integrable.

*Growth degree `d < ∞`.* The sum of `|∂B_r|` over `R <= r < 2R` is at most a constant times `V(2R)`. So for some such `r` we have `|∂B_r| <= C V(2R)/R <= C' |B_r|^(1 - 1/d)`. For `d = 1` the number of terms is bounded, and part 1 of Theorem 1 says that there is no solution.

*Part 2 of Theorem 4.* Take `φ(t) = t/log(e^2 + t)`. It is nondecreasing, and `φ(t)/t` decreases to 0. It differs from `t/log(2 + t)` at most by a constant factor.

## Theorem 4, part 1

This is the construction of part 2 of `growth-is-the-price-of-moving-everything-to-infinity-proof`, with `φ` in place of a power. We repeat what is needed. Let `f >= 0`; in general take the difference of two solutions. Let `F = ∫ f dμ > 0`.

*Nets.* Let `N_0 = X`, and for `j >= 1` let `N_j` be a measurable set such that `x` and `γx` are never both in `N_j` if `0 < |γ| <= 2^j`, and such that every `x` has a `γ` with `|γ| <= 2^j` and `γx` in `N_j` (A. Kechris, S. Solecki and S. Todorcevic 1999). The sets `γN_j` with `|γ| <= 2^(j-1)` are disjoint, so `μ(N_j) <= 1/V(2^(j-1))`.

*Steps.* Let `m_0 = f`. In step `j` each `x` in `N_j` sends all its goods `m_j(x)` along a shortest path to a point of `N_(j+1)` at distance at most `2^(j+1)`, chosen measurably. Let `m_(j+1)(y)` be what arrives at `y`. Then `∫ m_j dμ = F`. Let `h_s^(j)` be the traffic of step `j`. It satisfies (1) with `m_j - m_(j+1)` on the right.

*The price.* Fix `a > 1` and `K` with `log K >= a + 1`, and let `φ(t) = t / log(K + t)^a`. This function is concave and nondecreasing, and tends to `∞`. (With `L = log(K + t)`, the second derivative is at most `a L^(-a-1) (K+t)^(-1) (-1 + (a+1)/L) <= 0`.) So `φ(t + t') <= φ(t) + φ(t')`, and by the inequality of Jensen on the set `N_j`

    sum over s of ∫ φ(|h_s^(j)|) dμ  <=  2^(j+1) ∫_(N_j) φ(m_j) dμ  <=  2^(j+1) μ(N_j) φ( F/μ(N_j) )
                                     =   2^(j+1) F / log( K + F/μ(N_j) )^a.

Exponential growth means `V(r) >= e^(κr)` for some `κ > 0`. So the logarithm is at least `κ' 2^j` for large `j`, and the right side is at most a constant times `2^(j(1-a))`. The sum over `j` is finite.

*The sum of all steps.* So `sum over j of φ(|h_s^(j)(x)|)` is finite for almost all `x`. As `φ` of a partial sum of the `|h_s^(j)(x)|` is at most this number and `φ -> ∞`, the series `h_s = sum over j of h_s^(j)` converges absolutely almost everywhere, and `∫ φ(|h_s|) dμ < ∞`. The sum of the `μ(N_j)` is finite. So almost every point lies in only finitely many `N_j`, and there `m_j = 0` for large `j`. In the limit the `h_s` satisfy (1). The construction does not depend on `a`. With whole numbers `f(x)` everything is a whole number. ∎

## Theorem 5

Let `n >= 1`. Add `q_I` over the points `e^v x`, where `v` runs through the vectors with coordinates `0, ..., n-1` in the directions `I` and 0 in the others. In each direction `i` the sum telescopes. What is left are the terms on the `2k` sides of a cube, `2k n^(k-1)` terms `± h_(I-i)(...)`. By the mean ergodic theorem for the group `Z^k` that belongs to `I`, the sum divided by `n^k` tends in `L^1` to a function with the integral `∫ q_I dμ`. Suppose that this is not 0. Then there is `δ > 0` such that for large `n` the absolute value of the sum is at least `δ n^k` on a set of measure at least `δ`.

For `k = 1` the number of terms is 2, and part 1 of Theorem 1 gives a contradiction. For `k >= 2` let `φ(t) = t^(1 - 1/k)` and `m = δ n^k`. Then `φ(m)` is a constant times `n^(k-1)`. By part 2 of Theorem 1 not all `|h_J|^(1 - 1/k)`, `J` in `I`, are integrable. ∎

*Phases.* Let `X` be the space of the maps `ψ` with the given law. The change of the argument along an edge of the grid is a value of `θ_1` or `θ_2` at a shifted point, and `2πw` is their signed sum round a square. This is the case `d = k = 2` of Theorem 5.

*The example.* Let `v` be a stationary field with integer values on the edges of `Z^2`, with `v(square) = 1` for the sum round every square and `E|v|^p < ∞` for all `p < 1/2`. (Turn a field with divergence 1 by a quarter: `growth-is-the-price-of-moving-everything-to-infinity`, part 2, for `Z^2` and `f = 1`.) On the grid let `ψ = 1` at the vertices, and let `ψ` run along each edge `v` times round the unit circle with constant speed. On a square with centre `z` let `ψ(z + r(y - z)) = r ψ(y)` for `y` on its boundary and `0 <= r <= 1`. This is continuous, has one zero in each square, with winding number 1, and `θ_i` is `2π` times the value of `v` on the edge. The law is invariant under `Z^2`, because that of `v` is. ∎
