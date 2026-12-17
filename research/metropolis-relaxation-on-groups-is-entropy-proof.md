---
rg: 2
id: metropolis-relaxation-on-groups-is-entropy-proof
kind: route
title: "The drift of -log π_p is a non-negative potential whose sum along 1/p steps is at most the entropy; an energy estimate with this bounded potential gives the upper bound, and log π_p itself is the test function for the lower bound"
target: metropolis-relaxation-on-groups-is-entropy
requires: []
---

## 0. Notation and first facts

Write `P(x,y) = μ(x^{-1}y)`, `a = 1-p`, `q = p/a`, `π = π_p`, `R = 1/(a μ_*)`. For neighbours `x, y` (that is `y != x`, `P(x,y) > 0`) let `m = m(x,y) = min(π(x), π(y))`, `∇f = f(y) - f(x)`. Sums `Σ_(x,y)` run over ordered pairs. The Dirichlet form is

`E(f) = 1/2 Σ_(x,y) P(x,y) m (∇f)^2`.

It is bounded on `L^2(π)`, so it is enough to test with bounded `f`. Put `S(f) = Σ π f^2`. If `f(e) = 0`, then `Var(f) <= S(f)`, and both `Var` and `E` do not change if a constant is added. So **it is enough to bound `S(f)/E(f)` for bounded `f` with `f(e) = 0`.** All sums below converge absolutely, because `π` is a probability measure, `P` is symmetric, and the other functions are bounded unless we say otherwise.

**(0.1)** `π = p δ_e + a Pπ`. So `aPπ = π` and `Pπ - π = qπ` away from `e`.

**(0.2)** `π >= a^k P^k π`, so `π(xg) >= a^k μ^{*k}(g) π(x)` for all `x, g, k`. Here symmetry of `μ` is used. For `k = 1`: neighbours satisfy `π(y)/π(x) <= R`.

**(0.3)** For `u > 0` let `K(u) = u - 1 - log u >= 0`. Then `(u-1)^2 <= 2u K(u)` for `u >= 1`, since `log u <= (u - 1/u)/2`; and `(1-u)^2 <= 2 K(u)` for `u <= 1`, since `-log u >= (1-u) + (1-u)^2/2`. With `u = π(y)/π(x)`, which lies in `[1/R, R]`, both cases give

`(∇π)^2 / m <= 2R π(x) K(u)`.

For a bounded `f` with `f(e) = 0` put `J = Σ_x f(x)^2 Σ_y P(x,y) (∇π)^2/m`.

**(0.4)** `1/2 Σ P |∇π| |f(x)^2 - f(y)^2| <= √(2 E J) =: X`. Indeed `|f(x)^2 - f(y)^2| <= |∇f| (|f(x)|+|f(y)|)`. Apply Cauchy–Schwarz with weights `m` and `1/m`, and `(|f(x)|+|f(y)|)^2 <= 2f(x)^2 + 2f(y)^2`.

**(0.5)** `q S <= X`. By (0.1) and `f(e) = 0`: `qS = Σ f^2 (Pπ - π) = 1/2 Σ P (π(y)-π(x)) (f(x)^2 - f(y)^2)`.

**The crude bound.** For `x != e` we have `Σ_y P u = 1/a`. The terms with `u >= 1` give at most `R Σ P u`, those with `u < 1` at most `R`; so `J <= (R/a + R) S <= (2R/a) S`. With (0.5), `q^2 S^2 <= 2E (2R/a) S`, that is `S <= 4E/(μ_* p^2)`. So `τ(p) <= 4/(μ_* p^2)` for all `p`. For simple random walk this is `4d/p^2`, of the same order as He's bound.

## 1. The potential

Let `ℓ = -log π >= 0`. By (0.2), `ℓ(xg) - ℓ(x) <= -log μ^{*k}(g) + k log(1/a)` whenever `μ^{*k}(g) > 0`. Average over `g` with law `μ^{*k}`, and use `log(1/a) <= q`:

**(1.1)** `P^k ℓ - ℓ <= H(k) + kq` at every point.

Put `W = Pℓ - ℓ + q`. Since `-log u = K(u) - (u-1)` and `Σ_y P u <= 1/a = 1+q` at every `x` (with equality for `x != e`), we get

**(1.2)** `W(x) >= Σ_y P(x,y) K(π(y)/π(x)) >= 0`, and `W <= log R + q`.

With (0.3): **(1.3)** `J <= 2R 𝒲`, where `𝒲 = Σ π f^2 W`.

Telescoping (1.1): **(1.4)** `Σ_(i<k) P^i W = P^k ℓ - ℓ + kq <= H(k) + 2kq` at every point.

## 2. Theorem 1, first bound

Let `p <= 1/2` and `k = ⌈1/p⌉`. Then `kq <= 3` and `a^k <= 1/e`. Put `v = Σ_(i>=0) a^i P^i W`. Cut the sum into blocks of length `k`. By (1.4), `0 <= v <= (H(k)+6)/(1-1/e)`, so

`0 <= v <= M := 1.6 (H(k) + 6)`, and `aPv = v - W`.

**An identity.** For bounded `g` the expression `j_g(x,y) = g(x)π(y) - π(x)g(y)` is antisymmetric. So with `aPπ = π` away from `e` and `f(e) = 0`

**(2.1)** `(a/2) Σ P j_g (f(x)^2 - f(y)^2) = a Σ f^2 (g Pπ - π Pg) = Σ π f^2 (g - aPg)`.

If `|g| <= N`, then `|j_g| <= N |∇π| + m |∇g|`: add and subtract the product at the point with the smaller `π`.

Let `G = Σ_x π(x) f(x)^2 Σ_y P(x,y) (∇v)^2` and `Y = √(2EG)`. As in (0.4), with `m <= π(x)`: `1/2 Σ P m |∇v| |f(x)^2 - f(y)^2| <= Y`.

**(2.2)** Take `g = v` in (2.1): `𝒲 <= MX + Y`.

**(2.3)** Take `g = v^2`. Then `a Σ π f^2 (Pv^2 - v^2) = p Σ π f^2 v^2 - (a/2) Σ P j_(v^2) (f(x)^2 - f(y)^2)`. Also `a(Pv - v) = pv - W`. Since `Σ_y P (∇v)^2 = (Pv^2 - v^2) - 2v(Pv - v)`,

`aG = -p Σ π f^2 v^2 + 2 Σ π f^2 v W - (a/2) Σ P j_(v^2) (f(x)^2 - f(y)^2)`.

Here `|j_(v^2)| <= M^2 |∇π| + 2M m |∇v|`. As `a >= 1/2`: `G <= 4M𝒲 + M^2 X + 2MY`, and with (2.2) `G <= 5M^2 X + 6MY`.

**Closing.** `Y^2 = 2EG <= 10 E M^2 X + 12 E M Y`. So `Y^2 <= 20 E M^2 X` or `Y <= 24 E M`. By (1.3) and (2.2), `X^2 = 2EJ <= 4RE𝒲 <= 4RE(MX + Y)`. Write `X = x R M E`. Note `R >= 1` and `M >= 9.6`.

- If `Y <= 24EM`, then `x^2 <= 4x + 96/(RM) <= 4x + 10`, so `x < 6`.
- If `Y^2 <= 20EM^2X`, then `x^2 <= 4x + 4√20 √x / √(RM) <= 4x + 5.8 √x`, so `x <= 6.4`.

So `X <= 6.4 R M E`. By (0.5), `S <= X/q <= 6.4 M E / (μ_* p) <= 62 (1 + H(k)) E / (μ_* p)`. This is the first bound for `p <= 1/2`. For `p > 1/2` use the crude bound `16/μ_*`.

Only (0.2) and the average of `-log P^k(x,·)` were used, so the same proof works for every symmetric kernel `P`.

## 3. Theorem 1, second bound

**Mixtures.** Let `p < r < 1`. The resolvent identity gives `π_p = (p/r) π_r + ((r-p)/r) (π_p P) * π_r`. So `π_p = Σ_z ρ(z) zπ_r` with a probability measure `ρ`, where `zπ_r(x) = π_r(z^{-1}x)`. The chain for `zπ_r` is a translate of the chain for `π_r`, so it has the relaxation time `τ(r)`. The minimum of two numbers is concave, so `E_(π_p) >= Σ ρ(z) E_(zπ_r)`. Suppose `π_r >= c/n` everywhere. Let `m_z` be the mean of `f` under `zπ_r`, and `U(f)` the mean under the uniform law. By Cauchy–Schwarz `(m_z - U(f))^2 <= U((f - m_z)^2) <= (1/c) Var_(zπ_r)(f)`. Therefore

`Var_(π_p)(f) = Σ ρ(z) Var_(zπ_r)(f) + Var_ρ(m_z) <= (1 + 1/c) Σ ρ(z) Var_(zπ_r)(f)`,

and **(3.1)** `τ(p) <= (1 + 1/c) τ(r)` for all `p < r`.

**Lazy walks.** Let `μ(e) >= 1/2`. All eigenvalues of `P` are non-negative, and `|P^k(x,y) - 1/n| <= λ_2^k <= e^(-k/τ(0))`. So `μ^{*k} >= 1/(2n)` everywhere for `k >= t := max(2, ⌈τ(0) log 2n⌉)`. Hence `π_(1/t) >= (1-1/t)^t/(2n) >= 1/(8n)`. By (3.1), `τ(p) <= 9 τ(1/t)` for `p < 1/t`. For `1/t <= p <= 1/2` the first bound and `H <= log n` give `τ(p) <= 62 t (1 + log n)/μ_*`. For `p > 1/2` use the crude bound. Since `τ(0) >= 1` here, `sup_p τ(p) <= C'' τ(0) (log 2n)^2 / μ_*`.

**All walks.** Let `μ' = (δ_e + μ)/2`. A direct calculation with resolvents gives `π'_p = π_(2p/(1+p))`. The Metropolis chain for `μ'` is the lazy version of the one for `μ`, so `τ'(p) = 2 τ(2p/(1+p))`, `τ'(0) = 2τ(0)`, `μ'_* = μ_*/2`. As `p` runs through `(0,1)`, so does `2p/(1+p)`. The bound for `μ'` gives the bound for `μ`.

`H(k)` never decreases, because `H(X_(k+1)) >= H(X_(k+1) | last step) = H(X_k)`. So the first bound decreases in `p`.

## 4. Theorem 2

Take `ℓ = -log π` as test function. From (0.2) with paths of length `|x|`, `ℓ(x) <= C(1 + |x|)`, and `|X|` has all moments under `π`; so all sums converge. For positive `s <= t` we have `s log(t/s) <= t - s`. So

`E(ℓ) <= 1/2 Σ P |∇π| |∇ℓ| = 1/2 Σ P (π(x) - π(y)) (ℓ(y) - ℓ(x)) = Σ (Pπ - π) ℓ`.

By (0.1), `Pπ - π = qπ` away from `e`, and at `e` it is `q(π(e) - 1)`. So `E(ℓ) <= q (Σ πℓ - ℓ(e)) = q E log(π(e)/π)`. This is the first claim. Note `E log(π(e)/π) <= E ℓ = H(π)`, the entropy of `π`.

**The second claim.** Under `π` the place is `X_T`, with `T` independent of the walk and `P(T = k) = p a^k`. As entropy is concave, `H(π) >= P(T >= ⌈1/p⌉) H(⌈1/p⌉) >= H(⌈1/p⌉)/8`, for `p <= 1/2`.

From `π >= p a^k μ^{*k}`: `ℓ(X_k) <= log(1/p) + k log(1/a) - log μ^{*k}(X_k)`. For `k <= δ/p` the mean of the right side is at most `log(1/p) + 1.5δ + H(⌊δ/p⌋)`. As `ℓ >= 0`, Markov's inequality shows `ℓ(X_k) <= L := 2 log(1/p) + 3δ + 2H(⌊δ/p⌋)` with probability at least `1/2`. And `P(T <= δ/p) >= 1 - e^(-δ) >= δ/2`. So `ℓ <= L` has probability at least `δ/4` under `π`.

The hypothesis says `H(⌈1/p⌉) >= 32 L`, so `Eℓ = H(π) >= 4L`, and `Var(ℓ) >= (δ/4)(3/4)^2 H(π)^2 >= δ H(π)^2/8`. With `E(ℓ) <= q H(π)` and `q <= 2p` we get `τ(p) >= δ H(π)/(16p) >= δ H(⌈1/p⌉)/(128p)`.

**Powers.** Let `c_1 k^α <= H(k) <= c_2 k^α` for `k >= 1`. Choose `δ` so small that `64 c_2 δ^α <= c_1/2`. For small `p` the terms with `log(1/p)` and `δ` are smaller than `c_1 p^(-α)/2`. So the hypothesis holds, and `τ(p) >= c p^(-1-α)`. The upper bound is Theorem 1.

## 5. Theorem 3

**Lower bound.** Let `h > 0`; for `h = 0` there is nothing to show. By the theorem of Shannon–McMillan–Breiman type of Kaimanovich–Vershik and Derriennic, `-(1/k) log μ^{*k}(X_k) -> h` in probability. *Claim: `ℓ(X_T)/T -> h` in probability as `p -> 0`.*

- *Above.* `ℓ(X_k) <= log(1/p) + kq - log μ^{*k}(X_k)`. Now `pT` converges in law to a standard exponential variable `Z`, so `log(1/p)/T -> 0` and `q -> 0`.
- *Below.* Let `ε > 0`. The set `A = {x : π(x) >= e^(-(h-ε)k)}` has at most `e^((h-ε)k)` elements. So `P(X_k in A) <= P(-log μ^{*k}(X_k) <= (h-ε/2)k) + e^(-εk/2)`. This goes to 0 as `k -> ∞`, uniformly in `p`.

So `p ℓ(X_T) -> hZ` in law. Also `0 <= p ℓ(X_T) <= p log(1/p) + C pT`, because `μ^{*k}(X_k)` is at least the `k`-th power of the smallest positive value of `μ`. So the squares are uniformly integrable, `p Eℓ -> h` and `p^2 Var(ℓ) -> h^2`. By Theorem 2, `p^2 τ(p) >= p^2 Var(ℓ) / (q Eℓ) -> h`.

**Upper bound.** Take `p -> 0` along a sequence on which `p^2 τ(p)` tends to its upper limit, and suppose this limit is positive. Let `ε > 0`. There are bounded `f` with `f(e) = 0`, `S(f) = 1` and `1/E(f) >= (1-ε) τ(p)`. So `E = O(p^2)`. Then `ν = πf^2` is a probability measure.

*`ν` is almost invariant:* `‖νP - ν‖_1 <= √(12RE) + q -> 0`. For `x != e` we have `ν(x) = a f(x)^2 Σ_y P(x,y) π(y)`, so

`νP(x) - ν(x) = Σ_y P(x,y) π(y) (f(y)^2 - f(x)^2) + qν(x)`,

and this is also true at `x = e`, where `f(e) = 0`. Sum the absolute values over `x`. Use Cauchy–Schwarz, `π(y) <= Rm`, and `Σ_(x,y) P π(y) (|f(x)|+|f(y)|)^2 <= 2(1/a + 1) <= 6`.

Fix `k`. Integrate (1.4) against `ν`. Since `Σ νP^i W >= 𝒲 - i ‖W‖_∞ ‖νP - ν‖_1`, and `W` is bounded by (1.2),

`k 𝒲 <= H(k) + o(1)`.

By (0.5) and (1.3), `q^2 <= 2EJ <= 4RE𝒲`. Therefore `(1-ε) p^2 τ(p) <= p^2/E <= 4a𝒲/μ_* <= (4/μ_*)(H(k)/k + o(1))`. Let `p -> 0`, then `k -> ∞` and `ε -> 0`: `limsup p^2 τ(p) <= (4/μ_*) h`.

**The Liouville property.** For finite entropy, `h = 0` if and only if the Poisson boundary is trivial (Avez; Derriennic; Kaimanovich and Vershik).

## 6. Theorem 4

In `Z_2 ≀ Z_n` let one step be: put the lamp at the present place into a random state, make a step of the lazy walk on the cycle, put the lamp at the new place into a random state. This `μ` is symmetric with a fixed number of values. Let `R_k` be the set of places visited in `k` steps. Given the path, the lamps on `R_k` are independent and fair, and the others are off. So

`log 2 · E|R_k| <= H(k) <= log 2 · E|R_k| + 3 log(2k+2)`,

because `R_k` is an arc through 0, with at most `(k+1)^2` choices, and the position has at most `2k+1` choices. For `1 <= k <= n^2`, `E|R_k|` lies between two constant multiples of `√k`. Let `p = 1/n^2`. For a small fixed `δ` and all large `n` the hypothesis of Theorem 2 holds, and `τ(1/n^2) >= c n^3`. The relaxation time `τ(0)` has order `n^2`: Peres and Revelle, *Mixing times for random walks on finite lamplighter groups*, Electron. J. Probab. 9 (2004), show that it is of the order of the largest mean hitting time of the base graph. The diameter has order `n`, and `log|G| = n log 2 + log n`. The bound `τ(0) <= C d D^2` for Cayley graphs is due to Diaconis and Saloff-Coste.

## 7. The remark on free groups

Let `P` be simple random walk on the `d`-regular tree, `d >= 4` even. Then `π(x) = π(e) λ^(|x|)` with `λ = (1-p)(1/d + ((d-1)/d) λ^2)`. Put `(d-1)λ = 1-ε`. Then `ε = pd/(d-2) + O(p^2)`. The sphere of radius `k >= 1` has mass `c(1-ε)^k`, and the conductance between the spheres `k` and `k+1` is `c(1-ε)^(k+1)/d`. The test functions `(1-ε)^(-|x|/2)`, cut off at `|x| = N`, have mean bounded in `N`, second moment `cN + O(1)` and energy `cN (1-√(1-ε))^2/d + O(1)`. With `N -> ∞`: `τ(p) >= d/(1-√(1-ε))^2`.

This is an equality. Let `f(e) = 0`, let `x'` be the neighbour of `x` nearer to `e`, and `g = √π f`. Then `E(f) = (1/d) Σ_(x != e) (g(x) - √λ g(x'))^2`, and `Σ_(x != e) λ g(x')^2 = (1-ε) S(f)`, because every `x' != e` has `d-1` neighbours further out. By the triangle inequality in `ℓ^2`, `E(f) >= (1-√(1-ε))^2 S(f)/d`. So `p^2 τ(p) -> 4(d-2)^2/d`. The value `h = ((d-2)/d) log(d-1)` is classical.
