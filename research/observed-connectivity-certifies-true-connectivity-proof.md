---
rg: 2
id: observed-connectivity-certifies-true-connectivity-proof
kind: route
title: A badly connected network has one spread-out test function with small energy, and one function is easy to watch; for the converse, Gaussian shifts on few vertices handle all functions at once
target: observed-connectivity-certifies-true-connectivity
requires: []
---

For a network `w` on `V` and `f: V -> R` let `E_w(f) = Σ w_ij (f_i - f_j)²`, the sum over pairs. For `A ⊂ V` let `E_{w|A}` be the sum over pairs inside `A`, and `Var_A(f) = min_c Σ_{i in A} (f_i - c)²`. So `gap(w|A)` is the minimum of `E_{w|A}(f)/Var_A(f)`. Further `|f|² = Σ f_i²`, and `|S|` is the number of elements of a set `S`.

## Step 1. One function that shows bad connection

**Lemma 1.** *Let `0 < η <= 1/16` and `γ >= 0`, and let `gap(w|A) <= γ` for all `A` with `|A| >= (1-η)n`. Then there is `f: V -> [0,1]` such that, with `u = |{f = 1}|`,*

    u >= ηn,     E_w(f) <= 12 γ u,     |{f > 1/2}| <= 3n/4,     |{f > 1/2}| <= 4u.

*Proof.* *(a) One set.* Let `gap(w|A) <= γ`. Take `h` on `A`, not constant, with `E(h) <= γ Var_A(h)`, subtract a median, and let `x`, `y` be the positive and the negative part. Then `E(x) + E(y) <= E(h)` and `|x|² + |y|² >= Var_A(h)`. So one of them, say `x`, is not zero and has `E(x) <= γ|x|²`; and `|{x > 0}| <= |A|/2`. For integers `k` put `x_k = min((x - 2^k)_+, 2^k)/2^k`, with values in `[0,1]`, and `m_k = |{x_k = 1}| = |{x >= 2^(k+1)}|`. On each edge the differences of the `2^k x_k` have the same sign and add up to the difference of `x`, so `Σ 4^k E(x_k) <= E(x)`. If `2^(j+1) <= x_i < 2^(j+2)`, then `x_i² < 16·4^j = 12 Σ_{k<=j} 4^k`; so `|x|² <= 12 Σ 4^k m_k`. Hence some `k` has `m_k > 0` and `E(x_k) <= 12γ m_k`.

So there are functions `g: A -> [0,1]` with `|{g > 0}| <= |A|/2`, `{g = 1}` not empty, and `E(g)/|{g = 1}| <= 12γ`. Choose `g` with the smallest quotient; it exists, because there are finitely many choices for the two sets, and for each choice a quadratic form is minimised over a compact set. Then

    |{g >= 1/2}| <= 4 |{g = 1}|.                                              (1)

Indeed `min(2g, 1)` also competes, and its energy is at most `4E(g)`; this gives (1) if `E(g) > 0`. If `E(g) = 0`, then `g` is constant on connected components, and we replace it by the indicator of `{g = 1}`.

*(b) Many sets.* Start with `A_0 = V`, `U_0 = ∅`, `f_0 = 0`. While `|U_{k-1}| < ηn`, apply (a) to `A_{k-1} = V \ U_{k-1}` and get `g_k`. Put `S_k = {g_k = 1}`, `U_k = U_{k-1} ∪ S_k`, and let `f_k` be 1 on `U_{k-1}` and `max(f_{k-1}, g_k)` on `A_{k-1}`. Then

    E_w(f_k) <= E_w(f_{k-1}) + E_{w|A_{k-1}}(g_k).

For pairs inside `A_{k-1}` this holds since `|max(a,b) - max(a',b')| <= max(|a-a'|, |b-b'|)`. For a pair with `i` in `U_{k-1}` and `j` in `A_{k-1}` we have `f_k(i) = f_{k-1}(i) = 1` and `f_k(j) >= f_{k-1}(j)`, so the difference does not grow. Pairs inside `U_{k-1}` give 0. So `E_w(f_k) <= 12γ Σ_{j<=k} |S_j| = 12γ|U_k|`, and `{f_k = 1} = U_k`.

Stop when `|U_k| >= ηn`, and let `f = f_k`, `u = |U_k|`. A vertex with `f > 1/2` lies in `{g_j >= 1/2}` for some `j <= k`. By (1) there are at most `4 Σ |S_j| = 4u` such vertices. For `j = k` we may also use `|{g_k > 0}| <= n/2`; so their number is at most `4|U_{k-1}| + n/2 < 4ηn + n/2 <= 3n/4`. ∎

Part (a) is Maz'ya's comparison of the first eigenvalue with capacities. The passage through cuts would lose a square here.

**Lemma 2.** *If `a` vertices have `f = 1` and `b` vertices have `f <= 1/2`, all in `A`, then `Var_A(f) >= ab/(4(a+b))`.*

*Proof.* The minimum over `c` of `a(1-c)² + b(max(c - 1/2, 0))²`. ∎

## Step 2. What is seen is true (part 1)

Let `G = G_2δ(w)`. Lemma 1 with `η = 2δ`, `γ = G` gives a function `f` that depends on `w` only, not on the observations. Put `X(t) = E_{N(t)}(f) = Σ N_ij(t)(f_i - f_j)²`. It is a sum of independent Poisson processes with jumps in `[0,1]`, and `E X(t) <= 12Gut`. Since `e^(θd) - 1 <= d(e^θ - 1)` for `0 <= d <= 1`, the process `exp(θX(t) - (e^θ - 1) E X(t))` is a nonnegative supermartingale that starts at 1. Take `θ = log 2`. By Ville's inequality, with probability at least `1 - e^(-r)`, for all `t` at once,

    X(t) log 2 <= 12 G u t + r.

On this event let `|A| >= (1-δ)n`. In `A` there are at least `u - δn >= u/2` vertices with `f = 1`, and at least `n/4 - δn >= 7n/32` vertices with `f <= 1/2`. As `u <= 3n/4`, Lemma 2 gives

    Var_A(f) >= (1/4) (u/2) (7/32)/(3/8 + 7/32) >= 0.046 u.

So `gap(N(t)|A) <= X(t)/(0.046u) <= 377 G t + 31.4 r/u <= 400 G t + 16 r/(δn)`, because `u >= 2δn`. This holds for all `A` at once, as the event does not depend on `A`. ∎

This is the whole point of the logic: to refute a badly connected network, one bad function is enough, and it is chosen before the observation. No union bound over sets `A` or over functions is needed.

## Step 3. What is true is seen (part 2)

Let `A_0` be a set with `|A_0| = n_0 >= (1-δ/2)n` and `gap(w|A_0) = γ`. From now on all networks are restricted to `A_0`. Write `d_e(f)` for the difference of `f` along `e`, `N_e = N_e(t)` and `X(f) = Σ N_e d_e(f)²`.

**Lemma 3.** *Let `0 < η < 1` and `tγ >= 42(1 + log(1/η))`. With probability at least `1 - 4e^(-ηn_0)` the following holds for all `Z ⊂ A_0` with `ηn_0 <= |Z| <= 3n_0/4` and all `f: A_0 -> [0,1]` that vanish outside `Z` at once: with `m = |Z|`,*

    X(f) >= (t/4) E_w(f) - 16m - 2m log(en_0/m).

*Proof.* Fix `Z`. Let `L` be the matrix of the form `E_w` on the functions that vanish outside `Z`. For such `f`, `(Σ f_i)² <= m|f|²`, so

    E_w(f) >= γ Var(f) = γ(|f|² - (Σ f_i)²/n_0) >= γ(1 - m/n_0)|f|² >= (γ/4)|f|².      (2)

So `L >= γ/4`. Put `Λ(g) = Σ t w_e (1 - exp(-d_e(g)²))`. For fixed `g`, `E exp(-X(g) + Λ(g)) = 1`. Let `ν` be the centred Gaussian law on the functions that vanish outside `Z`, with covariance `τL^(-1)`, `τ = 8/t`. Put `r = 2m log(en_0/m)`. By Fubini and Markov, `∫ exp(-X + Λ) dν <= e^r` except with probability `e^(-r)`. By the variational formula of Donsker and Varadhan, then for all probability laws `ρ` at once

    ∫ Λ dρ <= ∫ X dρ + KL(ρ|ν) + r.

Take for `ρ` the law `ν` shifted by `f`. Under it the difference along `e` is `d_e(f) + ξ_e`, with `ξ_e` centred Gaussian of variance `τR_e`, where `R_e` is the value of the form `L^(-1)` at the vector of `e`, restricted to `Z`. The three terms are as follows.

- `KL = E_w(f)/(2τ) = (t/16) E_w(f)`.
- `∫ X dρ = X(f) + τ Σ N_e R_e`. The sum `Σ w_e R_e` is the trace of `L^(-1)L`, that is `m` (Foster's theorem). So `Σ N_e R_e` has mean `tm`. Its jumps are at most `2·4/γ = 8/γ`. So it is at most `2tm`, except with probability at most `exp(-0.386 tmγ/8)` (Chernoff's bound, `2 log 2 - 1 > 0.386`); since `log(en_0/m) <= 1 + log(1/η)`, this is at most `e^(-r)`. Then `τ Σ N_e R_e <= 16m`.
- With probability at least 1/2, `ξ_e` does not have the sign opposite to `d_e(f)`. As `|d_e(f)| <= 1`, `∫ Λ dρ >= Σ t w_e (1/2)(1 - exp(-d_e(f)²)) >= (1/2)(1 - 1/e) t E_w(f) >= 0.316 t E_w(f)`.

Together `(0.316 - 0.0625) t E_w(f) <= X(f) + 16m + r`, as claimed for this `Z`. There are at most `(en_0/m)^m` sets `Z` with `m` elements, and `e^(-r) = (en_0/m)^(-2m)`. So the probability that something fails for some `Z` is at most `2 Σ_{m >= ηn_0} (en_0/m)^(-m) <= 2 Σ_{m >= ηn_0} e^(-m) <= 4e^(-ηn_0)`. ∎

Now put `η = δ/2`, let `t >= 2500ℓ/γ` with `ℓ = 1 + log(1/δ)`, and let the event of Lemma 3 hold. Suppose that `gap(N(t)|A) <= tγ/1536` for all `A ⊂ A_0` with `|A| >= (1-η)n_0`. Lemma 1, applied to the network `N(t)` on `A_0`, gives `f` with `u >= ηn_0` and `X(f) <= 12u tγ/1536 = tγu/128`. Let

    f' = (2f - 1)_+ ,     Z = {f > 1/2},     m = |Z|.

Then `f'` vanishes outside `Z`, it is 1 on `{f = 1}`, and `X(f') <= 4X(f) <= tγu/32`. By Lemma 1, `m <= 3n_0/4` and `u <= m <= 4u`. By (2), `E_w(f') >= (γ/4)|f'|² >= γu/4`. As `log(en_0/m) <= 1 + log(1/η)`, Lemma 3 gives

    tγu/16 - 64u - 8u(1 + log(1/η)) <= X(f') <= tγu/32,

so `tγ <= 32(72 + 8 log(2/δ)) < 2500ℓ`, a contradiction. So some `A ⊂ A_0` with `|A| >= (1-δ/2)² n >= (1-δ)n` has `gap(N(t)|A) > tγ/1536`. The probability is at least `1 - 4e^(-δn_0/2) >= 1 - 4e^(-δn/3)`. ∎

## Step 4. The stopping rule (part 3)

The function `t -> G_δ(N(t))` does not decrease. Let the event of part 1 hold with `r = δnℓ`; its probability is at least `1 - e^(-δn)`. At the time `T` put `g = G_δ(N(T)) >= 32ℓ`. Then `g <= 400 T G_2δ(w) + 16ℓ <= 400 T G_2δ(w) + g/2`, so `ĝ = g/T <= 800 G_2δ(w)`.

Let `γ = G_δ/2(w) > 0` and `t* = 1536·32ℓ/γ = 49152ℓ/γ`. This is larger than `2500ℓ/γ`, so by part 2, with probability at least `1 - 4e^(-δn/3)`, `G_δ(N(t*)) >= t*γ/1536 = 32ℓ`. Then `T <= t*`, and `ĝ >= 32ℓ/t* = γ/1536`. ∎

## Credit

The question and the model are by Aldous, and by Aldous and Li; the logic of "one bad network is refuted by one event" is explained in Section 4.2 of their paper. Part (a) of Lemma 1 is Maz'ya's capacity method.

Lemma 3 follows R. Oliveira, *The lower tail of random quadratic forms with applications to ordinary least squares* (Probab. Theory Related Fields 166, 2016; arXiv:1312.2903, Proposition 3.1 and its use there), who credits Audibert and Catoni for many of the ideas, and through them Langford and Shawe-Taylor for the Gaussian smoothing. Oliveira first changes coordinates so that the mean of the form is the identity, and then takes a multiple of the identity as covariance. In our coordinates that is a multiple of `L^(-1)`, so this choice is Oliveira's. What is added here is the restriction to the small sets `Z`, which Lemma 1 makes possible.

Lemma 1(b) joins many small bad pieces into one function without losing energy. It is close to the subadditivity of capacity, which is also proved with the maximum of the functions. What is added is that the pieces are taken out one after the other, and that the level 1/2 stays under control. We have no source for this form; only the author has searched for one, and briefly.
