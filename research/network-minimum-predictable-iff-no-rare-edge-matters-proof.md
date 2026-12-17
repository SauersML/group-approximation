---
rg: 2
id: network-minimum-predictable-iff-no-rare-edge-matters-proof
kind: route
title: A Poincaré inequality in the logarithm of each weight gives one direction; making one important edge lighter gives the other
target: network-minimum-predictable-iff-no-rare-edge-matters
requires: []
---

Notation as on the claim page. `x_e = s W_e`, `u_e = log x_e`, `μ_e = t a_e`, `k_e = 1 + N_e`. `Φ` is concave, nondecreasing in each `w_e`, and `Φ(rw) = rΦ(w)` for `r > 0`. A concave function is differentiable almost everywhere, and there `c(w)` is its gradient, the only minimiser. The weights have a density, so ties have probability 0; in Step 3 finitely many linear maps occur (one weight times 3/4), and they keep null sets null. Hence `∂ log Φ/∂u_e = S_e`, and `0 <= S_e <= 1`, `Σ S_e = 1`.

## Step 1. An inequality in one variable

**Lemma 1.** *Let `p = e^(-V)` be a probability density on the line with `Λ = V''/2 + V'²/4 > 0` bounded below by a positive constant, and with exponential decay at both ends as in the two cases below. For Lipschitz `f`,*

    Var f <= ∫ (f'²/Λ) p du.

*Proof.* Let `∫ f p = 0` and define `η` by `η(u) p(u) = ∫_u^∞ f p`. Then `f = V'η - η'`. Integration by parts gives `Var f = ∫ f' η p` and

    Var f = ∫ (V'η - η')² p = ∫ (η'² + V''η²) p.

Put `k = η sqrt(p)`, so `η' sqrt(p) = k' + V'k/2`. Since `∫ V'kk' = -½ ∫ V''k²`, the last integral is `∫ k'² + ∫ Λ k² >= ∫ Λ η² p`. By Cauchy and Schwarz `Var f <= (∫ f'²p/Λ)^(1/2) (Var f)^(1/2)`. ∎

**Fixed counts.** If `x` has the Gamma law of shape `k >= 1`, then `u = log x` has `V = -ku + e^u + const`, `V' = x - k`, `V'' = x`. So `Λ = x/2 + (x-k)²/4`, with minimum `(2k-1)/4 >= k/4` at `x = k - 1`. Thus

    Var f(u) <= (4/k) E f'(u)².                                    (1)

**Random counts.** Let `x` have the law of Gamma(1 + N), `N` Poisson with mean `μ`. Its density is `e^(-μ-x) I_0(2 sqrt(μx))`.

**Lemma 2.** *Here `Λ >= (1 + x + sqrt(μx))/80`.*

*Proof.* Put `z = 2 sqrt(μx)`, `Z = z²`, `p = z I_1(z)/I_0(z)` and `F = Z - p² - p`. The equation of `I_0` gives `p' = (Z - p²)/z`. As `dz/du = z/2`, we get with `ρ = p/2`

    V' = x - 1 - ρ,     V'' = x - (Z - p²)/4 = x - ρ/2 - F/4.

*(a) `Z² <= Zp + (Z+2)p²`.* This is Amos's bound `I_1/I_0 >= z/(1/2 + sqrt(Z + 9/4))` (1974). A proof: let `q > 0` solve `Z² = Zq + (Z+2)q²`. Differentiating, `q' = 2z(2Z - q - q²)/(Z + 2(Z+2)q)`, and

    (Z - q²)(Z + 2(Z+2)q) - 2Z(2Z - q - q²) = 3Z(q² + 2q - Z) > 0,

because `q = Z/(1/2 + sqrt(Z + 9/4)) > Z/(1 + sqrt(Z+1)) = sqrt(Z+1) - 1`. So `q' < (Z - q²)/z`. Near 0, `p = Z/2 - Z²/16 + ...` and `q = Z/2 - Z²/12 + ...`, so `p > q` there; at a first later point with `p = q` we would have `p' > q'`, which is impossible. So `p > q`, and in particular `p > sqrt(Z+1) - 1`.

*(b) `F < 0.9`.* `F(0) = 0`, and `F -> 1/2` for `z -> ∞`. If `F` has a larger value, it has a maximum with `F' = 0`, that is `2Z = (2p+1)(Z - p²) = (2p+1)(F+p)`; inserting `Z = F + p² + p` gives `F(2p-1) = p`. Put `v = F/p = 1/(2p-1) > 0`; then `F = (1+v)/2`. Dividing (a) by `p²` and inserting `Z = F + p² + p` gives `F + v + v² <= 2`, so `2v² + 3v - 3 <= 0`, `v < 0.69` and `F < 0.85`.

*(c)* With `y = x - ρ`,

    Λ = (x - ρ/2 - F/4)/2 + (1 - y)²/4 = ρ/4 + y²/4 + 1/4 - F/8 >= ρ/4 + y²/4 + 0.1375.

As `y²/4 >= |y|/4 - 1/16`, this is at least `0.075 + (ρ + |y|)/4 >= 0.075 + (x + ρ)/8`. By (a), `ρ >= (z-1)/2 = sqrt(μx) - 1/2`. So `Λ >= 0.0125 + (x + sqrt(μx))/8`. ∎

**Credit for Lemma 1.** For log-concave `p` this inequality is known: F. Orabona, T. Hazan, A. Sarwate and T. Jaakkola, *On measure concentration of random maximum a-posteriori perturbations*, ICML 2014, Theorem 2 with `η = 1/2`. It extends a theorem of Brascamp and Lieb (1976, Theorem 4.1). Their Corollary 1 is the constant 4 for the Gumbel law, which is (1) with `k = 1`. We give a proof because for random counts `V` is not always convex: for large `μ` and `x` well below `μ/4`, `V''` is negative.

## Step 2. No important rare edge: concentration

By the inequality of Efron and Stein, `Var g <= Σ_e E Var_e g`, where `Var_e` is the variance in the variable `u_e` alone. Take `g = log Φ`; it is Lipschitz in each `u_e` with derivative `S_e`, and it has a finite second moment, since `Φ` lies between two positive multiples of `min W_e` and `max W_e`. With (1) and `Σ S_e = 1`,

    Var(log Φ) <= 4 E Σ_e S_e²/k_e <= 4 E max_e S_e/k_e            (fixed counts),       (2)

and with Lemmas 1 and 2

    Var(log Φ) <= 80 E max_e S_e/(1 + sqrt(μ_e x_e))               (random counts).      (3)

The maxima are at most one. So if they tend to 0 in probability, `Var(log Φ) -> 0`, and `Φ/m -> 1` in probability with `m = exp(E log Φ)`.

## Step 3. An important rare edge: no concentration

The idea, to change the weight of one important edge and keep the minimiser, is in Aldous's proof for first passage times (2016, the lower bound in Theorem 2.2).

Call `e` *critical* for `w` if `S_e/k_e >= ε` (fixed counts) or `S_e/(1 + sqrt(μ_e x_e)) >= ε` (random counts). Let `A` be the event that a critical edge exists.

**Lemma 3.** *For all `m > 0` and `0 < ε <= 1`,*

    P(A) <= P(Φ > (1 + ε/16) m) + M(ε) P(Φ <= (1 - ε/8) m),

*where `M(ε)` depends on `ε` only.*

*Proof.* On `A` let `e(W)` be the first critical edge, and let `W'` be `W` with the weight of `e(W)` multiplied by `θ = 3/4`. Then `Φ(W') <= Σ c_e(W) W'_e = (1 - S_e/4) Φ(W) <= (1 - ε/4) Φ(W)`. So on `A`, either `Φ(W) > (1 + ε/16) m`, or `Φ(W') <= (1 + ε/16)(1 - ε/4) m <= (1 - ε/8) m`. The second event we call `B'`. Two facts bound `P(B')`.

*Few origins.* Given `w'`, let `e_1, ..., e_r` be the edges such that `w'` comes from a point `w^(j)`, equal to `w'` except for `w^(j)_e = w'_e/θ` at `e = e_j`, with `e_j` critical for `w^(j)`. The slope of a concave function of one variable does not increase, so `c_e(w') >= c_e(w^(j))` for `e = e_j`. Hence

    w'_e c_e(w') >= θ w^(j)_e c_e(w^(j)) = θ S_e(w^(j)) Φ(w^(j)) >= θ ε Φ(w').

The left sides have sum at most `Φ(w')`. So `r <= 4/(3ε)`.

*Bounded change of density.* On `{e(W) = e}` the map `W -> W'` is linear, and the density of the image at `w'` is the density of `W` at `w'` times the ratio `Q = g(w'_e/θ)/(θ g(w'_e))`, where `g` is the density of `W_e`. For fixed counts `Q <= θ^(-k_e)`, and a critical edge has `k_e <= 1/ε`. For random counts `Q <= θ^(-1) I_0(2 sqrt(μ_e x_e))`, with `x_e` at the original point, and there `sqrt(μ_e x_e) <= 1/ε`; so `Q <= (4/3) e^(2/ε)`.

Together `P(B') <= M(ε) P(Φ <= (1 - ε/8) m)`, with `M(ε) = (4/(3ε)) (4/3)^(1/ε)` or `(16/(9ε)) e^(2/ε)`. ∎

If `Φ/m -> 1` in probability, both terms on the right tend to 0 for each fixed `ε`. So `max_e S_e/k_e -> 0`, respectively `max_e S_e/(1 + sqrt(μ_e x_e)) -> 0`, in probability.

## Step 4. Random counts: back to the counts

It remains to see that for random counts `max_e S_e/(1 + sqrt(μ_e x_e)) -> 0` in probability if and only if `max_e S_e/(1 + N_e) -> 0` in probability. Given `W`, the counts are independent, and `P(N_e = j | W)` is proportional to `(μ_e x_e)^j/(j!)²`. The mean of this law is `ρ_e`, with `sqrt(μ_e x_e) - 1/2 <= ρ_e <= sqrt(μ_e x_e)`. The second moment is `μ_e x_e`, so the variance is `(Z - p²)/4 = (F + p)/4 <= 1 + ρ_e`.

- If `S_e >= ε(1 + sqrt(μ_e x_e))` for some `e`, then `S_e >= ε` and `ρ_e <= 1/ε`. By Markov's inequality `N_e <= 2/ε` with conditional probability at least 1/2, and then `S_e/(1 + N_e) >= ε²/3`.
- Let `max_e S_e/(1 + sqrt(μ_e x_e)) < δ`. An edge with `S_e/(1 + N_e) >= ε` has `S_e >= ε`, `N_e <= 1/ε` and `1 + sqrt(μ_e x_e) > ε/δ`. At most `1/ε` edges have `S_e >= ε`. For each of them with `1 + sqrt(μ_e x_e) > ε/δ`, Chebyshev's inequality bounds the conditional probability of `N_e <= 1/ε` by `(1 + ρ_e)/(ρ_e - 1/ε)²`, which tends to 0 with `δ`, for fixed `ε`.

## Step 5. From probability to standard deviation

**Lemma 4.** *`P(Φ > jb) <= P(Φ > b)^j` for all `b > 0` and `j = 1, 2, ...`*

*Proof.* The density of `W_e` is log-concave. For the Gamma law with shape at least 1 this is clear. For random counts we need that `log I_0(2 sqrt(μx))` is concave in `x`: its derivative is a constant times `p/Z`, and `(p/Z)'` has the sign of `Z - p² - 2p`, which is negative by (a). So the hazard rate of `W_e` does not decrease, and `P(W_e > jy) <= P(W_e > y)^j`. This says that `W_e/j` is stochastically smaller than the minimum of `j` independent copies `W_e^(1), ..., W_e^(j)`. As `Φ` is monotone, `Φ(W)/j = Φ(W/j)` is stochastically smaller than `Φ(min_i W^(i)) <= min_i Φ(W^(i))`. ∎

For first passage times Aldous uses the stronger inequality `P(Φ > a+b) <= P(Φ > a) P(Φ > b)` for the same purpose (2016, Section 2.1).

Let `Φ/m -> 1` in probability and `δ = P(Φ > 2m) -> 0`. Then `P(Φ > 2jm) <= δ^j`, so the part of `E (Φ/m)²` with `Φ > 2m` is at most `Σ_{j>=1} 4(j+1)² δ^j -> 0`. Hence `Φ/m -> 1` in mean square, and `sd(Φ)/E Φ -> 0`. The converse is Chebyshev's inequality. This proves parts 1 and 2.

## Step 6. The square root

For fixed counts, `s W_e` has the law of `Σ_{i <= k_e} |ζ_{e,i}|²`, and for random counts the law of `|sqrt(μ_e) + ζ_e|²`, with independent standard complex Gaussian `ζ` (`E|ζ|² = 1`): a sum of `1 + N` squares with `N` Poisson is the noncentral chi-square law with two degrees of freedom. In both cases `sqrt(sΦ)` is a minimum over `c` in `C` of norms of vectors with entries `sqrt(c_e) · (...)`. So it is a Lipschitz function of the real and imaginary parts of the `ζ`, with constant `sqrt(c*)`; these parts have variance 1/2. The Gaussian Poincaré inequality gives `Var(sqrt(sΦ)) <= c*/2`. The same inequality applied to `sΦ` itself gives `Var(sΦ) <= 2c* E(sΦ)`, so `sd(Φ)/E Φ <= sqrt(2c*/(s E Φ))`. For the gap, `c_e = (x_i - x_j)² <= 2`. ∎

For first passage times with exponential weights Aldous has the better bound `Var X <= E X / (smallest rate)` (2016, Proposition 2.1), without the factor 2, and says that such bounds are classical on the lattice (Kesten 1993).

## The path

Let the graph be a path with `n` vertices, `a_e = 1` and `t` fixed. Let `x` be a unit eigenvector for the gap `γ`. The current `W_e (x_i - x_{i+1})` through the edge `e` is `γ` times the sum of `x` over one side, so it is at most `γ sqrt(n)`, and `S_e <= γn/W_e`. Take the function that is 0 on the first `m` vertices and 1 on the last `m`, where `m` is `n/3` rounded up, and has constant current in between. Its energy is `1/R` with `R = Σ 1/W_e` over the edges in between, and its squared distance from the constants is at least `n/6`. So `γ <= 6/(nR)` and `S_e <= 6/(W_e R)`. The density of `W_e` at 0 is positive and finite, so `P(1/W_e > y)` is of order `1/y`. Hence `max_e 1/W_e` is of order `n`, while `R` is of order `n log n`, in probability. So `max_e S_e -> 0`, and the gap is concentrated. In He's condition, the resistance of the edge `e` in the mean network is `1/E W_e`, so `max_e R_e/s = 1/(1 + t)` does not tend to 0.

## First passage times: the form of Aldous's theorem

Let `Φ = X` be the first passage time between two different vertices, for exponential times with any rates, and `Ξ` the largest time of an edge on the best path. Then `max_e S_e = Ξ/X`, while Aldous's condition is about `Ξ/E X`. The two are equivalent. By Lemma 4, `E Φ <= b Σ_{j>=0} P(Φ > jb) <= b/P(Φ <= b)`, so `P(Φ <= b) <= b/E Φ`. With Markov's inequality, `X/E X` is bounded away from 0 and from infinity in probability, uniformly over all graphs. So `Ξ/X -> 0` in probability if and only if `Ξ/E X -> 0` in probability.

Aldous's theorem has bounds `ψ-` and `ψ+` that are uniform over all graphs. They follow, since our statement holds for arbitrary sequences. Let `d` be the smallest number with `P(Ξ/E X > d) <= d`. Let `ψ+(δ)` be the supremum of `sd(X)/E X` over all graphs, rates and pairs of vertices with `d <= δ`. If it did not tend to 0 with `δ`, there would be a sequence with `Ξ/E X -> 0` in probability and `sd(X)/E X` bounded below, which is impossible. Let `ψ-(δ)` be the infimum over all cases with `d >= δ`. If it were 0, there would be a sequence with `sd(X)/E X -> 0` and `Ξ/E X` not tending to 0, again impossible. (`ψ+` is finite, since Lemma 4 with `b = 2E X` gives `P(X > 2j E X) <= 2^(-j)`. If no case has `d >= δ`, put `ψ-(δ) = 1`.)

## Other laws

Steps 2 and 3 use two properties of the law of `W_e` only: an inequality `Var f(log W_e) <= K E f'(log W_e)²`, and a bound `g(y/θ) <= M θ g(y)` for its density `g`, with some `θ < 1`, where `K` and `M` do not depend on the edge. For independent weights with these two properties: `Φ/m -> 1` in probability for some constants `m` if and only if `max_e S_e -> 0` in probability. (With another `θ` the numbers 1/16, 1/8 and 4/3 in Lemma 3 change.) To replace the left side by `sd(Φ)/E Φ -> 0`, Step 5 is needed too. It uses a third property: the hazard rate of `W_e` does not decrease. A log-concave density is enough for this.
