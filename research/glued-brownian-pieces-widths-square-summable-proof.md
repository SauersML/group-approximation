---
rg: 2
id: glued-brownian-pieces-widths-square-summable-proof
kind: route
title: "Proof: push Lebesgue measure through the stopping rules"
target: glued-brownian-pieces-two-sided-iff-widths-square-summable
requires: []
---

## Notation

`W` is a two-sided Brownian motion with `W_0 = 0`, `𝐖` its law, and `(θ_s w)(t) = w(s+t) - w(s)`. The law `𝐖` is invariant under every `θ_s`. `TV` is the total variation distance, with values in `[0,1]`. `U_L` is uniform on `[0,L]` and independent of everything else. `S_(-n) = -R_n` is the start of piece `-n`. By the strong Markov property the path `V^n = (X_(S_(-n)+t) - X_(S_(-n)))_(t>=0)` is a Brownian motion.

## Part 1. Tight centred lengths give a Brownian origin

Let `R_n - a_n` be tight. As `R_n -> ∞`, also `a_n -> ∞`. Fix `K` and `L`.

- On `{R_n >= K}` the path `θ_(U_L) X` on `[-K,∞)` is the path `V^n` seen from the time `R_n + U_L`.
- For `a_n >= K` the path `V^n` seen from `a_n + U_L` is on `[-K,∞)` exactly a Brownian motion, since this time is independent of `V^n`.
- Given all the pieces, the laws of `R_n + U_L` and `a_n + U_L` have distance `min(1, |R_n - a_n|/L)`.

So on `[-K,∞)` the distance between `θ_(U_L) X` and `𝐖` is at most `P(R_n < K) + E min(1, |R_n - a_n|/L)`. Let `n -> ∞`, then `K -> ∞`:

`TV(θ_(U_L) X, 𝐖) <= sup_n E min(1, |R_n - a_n|/L)`, and this tends to 0 as `L -> ∞`.

If `A` is a set of paths that is invariant under all `θ_s`, then `P(X in A) = P(θ_(U_L) X in A)`, so `P(X in A) = 𝐖(A)`. By Thorisson's theorem (*Transforming random elements and shifting random fields*, Ann. Probab. 24 (1996), 2057-2064, [abstract](https://projecteuclid.org/euclid.aop/1041903217); we read the abstract, not the full text) two random paths whose laws agree on the invariant sets differ by a random shift. This is the time `S`. The same proof works with random `A_n` independent of `V^n` in place of `a_n`. ∎ (Proposition)

*Statement 1 of the theorem.* If `sum w_k^2 < ∞`, only finitely many windows are wider than 1/2. For the others `Var(T_k) <= w_k^2/4`, so their centred sum converges almost surely. The finitely many remaining `T_k` add a finite random variable. So `R_n - a_n` is tight. ∎

## Part 2. The rules

Now let `sum_(k<0) w_k^2 = ∞`. Put `d_k = w_k/2` and `p_k = α_k + d_k`. All `T_k` for `k < 0` will lie in `[p_k, p_k + d_k]`, which is inside `[α_k, β_k]`. If `d_k = 0`, then `T_k = p_k`. For `k >= 0` take `T_k = 1`.

**The marks.** Let `h(u) = √2 sin(2πu)` on `[0,1]`. For `0 < η <= 1` put

`Y^η_t = η^(-1/2) ∫ h((t-s)/η) dW_s = η^(-3/2) ∫_(t-η)^t h'((t-s)/η) W_s ds`.

The second form makes sense for every continuous path and is continuous in `t`. `Y^η` is stationary, `Y^η_t` has law `N(0,1)` and depends only on the path on `[t-η,t]`. Since `∫h = 0`, it does not change if a linear function is added to the path there.

For `u > 0` let `D = {t : Y^η_t >= u}`. This set is closed, and it moves with the path.

**Lemma 1.** For every `d` in `(0,1]` one can choose `η = η(u)` for all large `u`, with `η(u) -> 0` as `u -> ∞`, such that for every finite union `J` of disjoint compact intervals and every integrable function `ξ` of `W`

`E[ ξ ; D ∩ J = ∅ ] -> E[ξ] exp(-|J|/d)` as `u -> ∞`.

*Proof.* *Without `ξ`.* First take `η = 1` and write `D_u` for the set. Let `q(τ) = P(D_u ∩ [0,τ] = ∅)`. This is continuous in `τ`, it is at least 1/2 at `τ = 0`, and it tends to 0 as `τ -> ∞`, since values of `Y^1` at distance more than 1 are independent. So there is a `τ_u` with `q(τ_u) = 1/e`. For fixed `τ` we have `q(τ) -> 1` as `u -> ∞`, so `τ_u -> ∞`. Cut `[0,τ_u]` into `r` equal parts and leave out the last unit of each. What is left is independent, and the parts left out meet `D_u` with probability at most `r P(D_u ∩ [0,1] ≠ ∅) -> 0`. So each part is free of `D_u` with probability tending to `e^(-1/r)`. Putting `s` such parts together gives `q(sτ_u/r) -> e^(-s/r)`, and by monotonicity `q(ℓτ_u) -> e^(-ℓ)` for all real `ℓ >= 0`. Disjoint compact intervals, stretched by `τ_u`, move apart, so the probabilities multiply. Now take `η(u) = d/τ_u`. By Brownian scaling `D` has the law of `η D_u`, which gives the claim for `ξ = 1`.

*With `ξ`.* Let first `ξ` be a bounded function of the values `W_(jg)`, `j` an integer, for a mesh `g > 0`. If `[t-η,t]` lies in one cell `[jg,(j+1)g]`, then `Y^η_t` depends only on the Brownian bridge in this cell, and the bridges are independent of all the values `W_(jg)`. The other `t` in `J` lie in finitely many intervals `(jg, jg+η)`, whose number stays bounded, and each of them meets `D` with probability at most `P(D_u ∩ [0,1] ≠ ∅) -> 0`. So the claim holds for `ξ`. Such `ξ`, with `g = 2^(-i)`, are dense in the integrable functions of `W`. ∎

**The rule.** For the index `k` choose `u = u_k`, which is fixed below, with `η < d_k`, and let

`T_k(w) = inf{ t in [p_k, p_k + d_k] : t in D(w) }`, or `p_k + d_k` if there is no such `t`.

As `t - η >= p_k - η >= 0`, this is a stopping time. A piece with this rule that starts at `s` in the path `W` ends at

`φ_k(s) = min( first point of D in [s + p_k, ∞), s + p_k + d_k )`,

which is non-decreasing in `s`. For real `x` we have `φ_k(s) <= x` if and only if `s + p_k + d_k <= x` or `D` meets `[s + p_k, x]`. So

`{ s : φ_k(s) <= x } = (-∞, λ_k(x)]`, `λ_k(x) = x - p_k - e_k(x)`, `e_k(x) = min( x - max(D ∩ (-∞,x]), d_k )`.

Here `0 <= e_k <= d_k`, and `e_k(x)` depends only on the path before `x`.

**Lemma 2.** Let `x_1 <= x_2` be functions of `W` with values in a fixed compact interval. Let `Π` be a Poisson process on the line with density `1/d_k`, independent of `W`, and `ê(x) = min( x - max(Π ∩ (-∞,x]), d_k )`. As `u -> ∞`,

`E[ ξ g(x_1, x_2, e_k(x_1), e_k(x_2)) ] -> E[ ξ g(x_1, x_2, ê(x_1), ê(x_2)) ]`

for every bounded `ξ` that is a function of `W` and every bounded continuous `g`.

*Proof.* If `x_1, x_2` are constant: for `0 <= a, b < d_k` the event `e_k(x_1) > a, e_k(x_2) > b` means that `D` misses `[x_1 - a, x_1] ∪ [x_2 - b, x_2]`. So this is Lemma 1. In general round `x_1` and `x_2` up to a grid of mesh `ω`. This changes `e_k(x_i)` by at most `ω`, unless `D` meets the grid cell of `x_i`. By Lemma 1, applied with the indicator that `x_i` lies in a given cell and summed over the finitely many cells, the probability of this tends to `1 - e^(-ω/d_k) <= ω/d_k`. The same holds for `ê`. Let `ω -> 0`. ∎

**Lemma 3.** Let `z = x_2 - x_1 >= 0` for constants `x_1, x_2`, and `ζ = ê(x_1) - ê(x_2)`. Then `Eζ = 0`, `|ζ| <= d_k`, and `E ζ^2 >= d_k^2 min(1,z)/30`.

*Proof.* `ê(x_1)` and `ê(x_2)` have the same law. For the last claim scale so that `d_k = 1`; then `z` becomes `z' = z/d_k >= z`. With probability `1/e` the process `Π` misses `(x_1 - 1, x_1]`, and then `ê(x_1) = 1`. Independently, with probability at least `0.78 min(z', 1/2)` it has a point in the last part of `(x_1, x_2]` of length `min(z', 1/2)`, and then `ê(x_2) <= 1/2`. So `E ζ^2 >= (1/4)(1/e)(0.78) min(z',1/2) >= min(1,z')/30`. ∎

## Part 3. The mass that arrives

For `n > j >= 0` let `Φ_(n,j) = φ_(-j-1) ∘ ... ∘ φ_(-n)`: the rules of the pieces `-n, ..., -j-1`, in this order. For an integer `L >= 1` let

`Z_n = Z_n^(j,L)(w) = Leb{ s : Φ_(n,j)(s) in (-L,0] }`, and `Z_j = L`.

By the formula for `λ_k`, `Z_n = l_n(0) - l_n(-L)` with `l_n = λ_(-n) ∘ ... ∘ λ_(-j-1)`. So `Z_n` depends only on a bounded stretch of the path before time 0, and

`Z_n - Z_(n-1) = e_(-n)(l_(n-1)(-L)) - e_(-n)(l_(n-1)(0))`.   (1)

**Lemma 4 (density).** Read `Φ_(n,j)` in the path `W`. For every set `A` of paths

`P( θ_(Φ_(n,j)(0) + U_L) W in A ) = (1/L) E[ Z_n(W) ; W in A ]`.

*Proof.* `𝐖` is invariant and the rules move with the path. Read in `θ_s W`, the point `Φ(0)` becomes `Φ(s) - s`. So the left side does not change if `Φ(0)` is replaced by `Φ(s)`, for every start `s`. Average over `s` in `[0,1]` and put `t = Φ(s) + u`. This gives

`(1/L) E ∫_0^1 ds ∫ dt 1{ t - L < Φ(s) <= t } 1{ θ_t W in A }`.

Cut the `t`-line into unit intervals and shift each of them to `[0,1]`. The `s`-intervals then fill the line, and the result is `(1/L) ∫_0^1 dt E[ Z_n(θ_t W) ; θ_t W in A ] = (1/L) E[ Z_n(W) ; W in A ]`. ∎

In particular `E Z_n = L` for all `n`.

**Choice of the rules.** Choose `u_(-1), u_(-2), ...` one after the other. When `u_(-m)` is chosen, the rules `-1, ..., -m+1` are fixed. Put `d = d_(-m)`. Require for all `j < m`, `L <= m`, `i <= m` and `j <= n < m`:

- (C1) `| E[ Z_m - Z_(m-1) ; Z_n <= 2^(-i) L ] | <= 2^(-m)`.
- (C2) `E e^(-Z_m) >= E[ e^(-Z_(m-1)) (1 + d^2 min(1, Z_(m-1))/90) ] - 2^(-m)`.

These are finitely many conditions, and they hold for all large `u_(-m)`. By (1) and Lemma 2 the expectations converge to those with `ζ` from Lemma 3 in place of `Z_m - Z_(m-1)`, where `x_1 = l_(m-1)(-L)` and `x_2 = l_(m-1)(0)`. For (C1) use `Eζ = 0`. For (C2) use `e^(-x) >= 1 - x + x^2/3` for `|x| <= 1`, so that `E e^(-ζ) >= 1 + E ζ^2/3`. If `d = 0`, both conditions are trivial.

**Lemma 5.** For all `j` and `L` there is a sequence of `n` along which `Z_n^(j,L) -> 0` in probability under `𝐖`.

*Proof.* `E e^(-Z_m)` is at most 1. So by (C2) `sum_m d_(-m)^2 E[ e^(-Z_(m-1)) min(1, Z_(m-1)) ] < ∞`. As `sum d_(-m)^2 = ∞`, the expectations tend to 0 along a sequence. Since `E Z_m = L`, the `Z_m` cannot escape to infinity, so along this sequence they tend to 0 in probability. ∎

## Part 4. No Brownian past

**Lemma 6.** For all `j` and `L` the laws of `θ_(S_(-j) + U_L) X` and of `𝐖`, both restricted to the past `(-∞,0]`, have distance 1.

*Proof.* Let `κ = 2^(-i)` and `n >= max(i, j+1, L)`. The event `G = {Z_n <= κL}` depends on a bounded stretch of the past. As `T_k >= d_k` and `sum d_k = ∞`, for all large `m` this stretch, seen from any time after `S_(-j)`, begins after `S_(-m)`. From `S_(-m)` on `X` is a Brownian motion, and `Φ_(m,j)` leads from `S_(-m)` to `S_(-j)`. So by Lemma 4 and (C1)

`P( θ_(S_(-j)+U_L) X in G ) = (1/L) E[ Z_m ; Z_n <= κL ] <= κ + 2^(-n)/L`.

But `𝐖(G) -> 1` along the sequence of Lemma 5. So the distance is at least `1 - κ`, for every `κ`. ∎

*Statement 2 of the theorem.* Suppose that the past of `X` from a random time `S` is a Brownian motion. Then the same holds from `S - U_L`, for every `L`. Put `S` and the pieces on one probability space, by drawing them independently given `X`. Given all pieces and `S`, the times `S - U_L` and `S_(-j) + U_L` are uniform on two intervals of length `L`, whose left ends differ by `|S - L + R_j|`. So on the past

`TV( θ_(S_(-j)+U_L) X, 𝐖 ) <= E min(1, |S - L + R_j|/L)`.

Take `L = L_j`, the mean `E R_j` rounded up. As `Var(T_k) <= d_k^2/4 <= E T_k/4`, we have `Var(R_j) <= E R_j/4`, and `E R_j -> ∞`. So `R_j/L_j -> 1` in probability, and the right side tends to 0 as `j -> ∞`. This contradicts Lemma 6. ∎

## Origin

Found on 16 December 2026 by an AI agent (Claude). Part 1 and the picture of coalescing walkers came before it opened the draft that Burdzy's page links. Parts 2 to 4 were worked out after reading the draft, and the form of the rule, "first mark or else the end of the window", is the one of the draft. What is different here: the marks of different pieces are made independent by looking at smaller and smaller scales, not by separating the pieces, and the arriving mass, a martingale up to errors with a finite sum, replaces the argument on backward orbits. This is what allows arbitrary windows. A second AI agent, who worked on the same problem but did not write this proof, has read it in full and found no gap. So has a third AI agent, who worked on neither side of the problem.
