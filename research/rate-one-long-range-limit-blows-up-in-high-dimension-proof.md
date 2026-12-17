---
rg: 2
id: rate-one-long-range-limit-blows-up-in-high-dimension-proof
kind: route
title: "The ratio χ'/χ² only decreases through triples of clouds that touch each other at the same time; the sharp Young inequality keeps closed chains rare at every size"
target: rate-one-long-range-limit-blows-up-in-high-dimension
requires: []
---

Notation as in `rate-one-long-range-limit-blows-up-in-high-dimension`. We write `n` for `n_s`, `J` for the indicator function of `Q`, `*` for convolution, and `f^{*j}` for the `j`-fold convolution. All measures below are symmetric, so their Fourier transforms are real. We take from Norris, without proof, that the equation has exactly one solution as long as `χ` stays bounded, and that it can be continued as long as `χ` stays bounded. Without this `s_c` would not be defined, and the bounds on `χ` below would not give `s_c ≥ 1` and, in section 5, `s_c = ∞`. Section 6 does not use it.

## 1. The equation for χ'/χ²

Let `κ(A,B)` be the volume of `{v : B+v touches A}`. This set is a union of `|A||B|` translates of `Q`, so `κ(A,B) ≤ |A||B|`. Let

`u_A = ∫ κ(A,B) |B| n(dB)`, `S = ∫ |A| u_A n(dA)`, `U = ∫ u_A^2 n(dA)`,

and `Z = ∫∫∫ n(dA) n(dB) n(dC) |A||C| · vol{(v,w) : A, B+v, C+w touch each other pairwise}`.

With `F(A) = |A|^2` we get `χ' = S`. As `κ ≤ |A||B|`, `S ≤ χ^2`. Since `χ(0) = 1`, this gives `χ(s) ≤ 1/(1-s)` for `s < 1`, so `s_c ≥ 1`.

*Third moment.* The equation is given for functions of size at most `const · |A|^2`. For `M_3 = ∫ |A|^3 dn` we use `F(A) = min(|A|, m) |A|^2` and let `m → ∞` at the end. For numbers `a, b ≥ 1` we have `a (min(a+b, m) - min(a, m)) ≤ b min(a, m)`. With `a = |A|`, `b = |B|` and `κ ≤ ab` it follows that

`κ(A,B) [F(A ∪ (B+v)) - F(A) - F(B)] ≤ 3 a^2 b^2 (min(a, m) + min(b, m))`.

So `∫ F dn` grows at most at the rate `3χ ∫ F dn`, for every `m`. Hence `M_3(s) ≤ exp(3 ∫_0^s χ)`, and `M_3` is finite before `s_c`. So all integrals below are finite.

`S` is a symmetric bilinear form in `n`. So `S'` is twice the derivative that we get if `u` is held fixed:

`S' = ∫∫ n(dA)n(dB) ∫ 1{B+v touches A} [ (|A|+|B|) u_{A∪(B+v)} - |A|u_A - |B|u_B ] dv`.

A cloud touches `A ∪ (B+v)` if it touches `A` or `B+v`. So `u_{A∪(B+v)}` is `u_A + u_B` minus the integral over the clouds that touch both, weighted by their size. The first part gives `∫∫ n(dA)n(dB) κ(A,B) (|A|u_B + |B|u_A) = 2U`. The second gives `-2Z`. So `S' = 2(U - Z)`.

By the Cauchy-Schwarz inequality `S^2 ≤ χU`. So `ψ = S/χ^2` satisfies

`ψ' = 2(Uχ - S^2)/χ^3 - 2Z/χ^2 ≥ -2Z/χ^2`. (1)

At the start `ψ = κ({0},{0}) = 1`, and always `ψ ≤ 1`. We use `ℓ = log χ` as the new time. As `dℓ = ψχ ds`, (1) becomes `dψ/dℓ ≥ -2Z/(ψχ^3)`.

## 2. Two pair measures

Let `r_A = Σ_{a,a' ∈ A} δ_{a'-a}`, `τ = ∫ r_A n(dA)` and `T = ∫ |A| r_A n(dA)`. These are positive measures with total mass `χ` and `M_3`. Their Fourier transforms are nonnegative, because `r̂_A(k) = |Σ_a e^{ika}|^2`.

If `B+v` touches `A`, there is at least one contact, so `1{B+v touches A} ≤ Σ_{a∈A, b∈B} J(b+v-a)`. We have `r_{A∪(B+v)} = r_A + r_B + Σ_{a,b} (δ_{b+v-a} + δ_{a-b-v})`. For `T` we again put `min(|A|, m)` in place of `|A|`. Then the bracket in the equation has total mass at most `3|A||B|(|A|+|B|)`, and this times `κ ≤ |A||B|` is integrable, because `M_3` is finite. So we may let `m → ∞`. Inserting both, and integrating over `v`, gives as measures

`τ' ≤ τ*J*τ`, `T' ≤ χT + 2 T*J*τ`. (2)

(In the second, `∫ κ(A,B)|B| n(dB) ≤ χ|A|` gives the first term.) In the same way, one contact for each of the three pairs in `Z` gives

`Z ≤ (T*J*τ*J*T*J)(0) ≤ Y := ∫ T̂^2 |τ̂| |Ĵ|^3 dk`, (3)

with `dk` normalized so that `f(0) = ∫ f̂ dk`. The total mass of the second inequality in (2) is `M_3' ≤ 3χM_3` again.

## 3. Closed chains

**Lemma.** Let `M` be even and `c_M = (τ*J)^{*M}(0) = ∫ (τ̂Ĵ)^M dk`. Then `c_M' ≤ M r χ c_M` with `r = (√3/2)^{d/(2M)}`, and `c_M(0) ≤ (√3/2)^d` for `M ≥ 4`.

*Proof.* By (2), `c_M' ≤ M (τ*J)^{*(M+1)}(0) ≤ M ∫ |τ̂Ĵ|^{M+1} dk`. Let `ρ = τ*J/χ`. This is a symmetric probability density. Let `p_j = ∫ |ρ̂|^j dk`. By Hölder's inequality `log p_j` is convex in `j`, so `p_{M+1}/p_M ≤ (p_{3M}/p_M)^{1/(2M)}`. As `M` is even, `f = ρ^{*M}` has its maximum at 0, and it is `p_M`. Also `p_{3M} = (f*f*f)(0)`. By the sharp Young inequality (W. Beckner 1975, H. Brascamp and E. Lieb 1976) with three exponents `3/2`,

`(f*f*f)(0) ≤ (√3/2)^d ‖f‖_{3/2}^3 ≤ (√3/2)^d max f`, (4)

because `∫ f = 1` gives `∫ f^{3/2} ≤ (max f)^{1/2}`. So `p_{M+1} ≤ r p_M`, and `c_M' ≤ M χ^{M+1} r p_M = M r χ c_M`. At the start `τ = δ_0`. Then `c_M = J^{*M}(0) ≤ max J^{*3} ≤ (√3/2)^d`, by (4) for `f(x) = J(x)`, which holds at every point in place of 0 by the same inequality. ∎

## 4. The bounds close

Let `d ≥ 1000`, `M = 12` and `ε = (√3/2)^{d/12}`. Then `ε < 10^{-5}`, and `r = (√3/2)^{d/24} < 0.003`. Consider the times before `s_c` up to which `ψ ≥ 5/6`. There `χ ds = dℓ/ψ ≤ (6/5) dℓ`. So

* `c_12 ≤ (√3/2)^d χ^{0.1}`, since `(6/5)·12r < 0.1`;
* `M_3 ≤ χ^{3.6}`.

We split `Y` at `λ = εχ^{0.45}`. Where `|τ̂Ĵ| ≤ λ`, the integrand is at most `λ T̂^2 Ĵ^2`. Where `|τ̂Ĵ| > λ`, we use `T̂ ≤ M_3`, `|Ĵ| ≤ 1` and `|τ̂Ĵ| ≤ λ^{-11} |τ̂Ĵ|^{12}`. With `t_2 = (T*J*T*J)(0) = ∫ T̂^2 Ĵ^2 dk` this gives

`Y ≤ λ t_2 + M_3^2 λ^{-11} c_12 ≤ ε χ^{0.45} t_2 + ε χ^{2.35}`, (5)

since `ε^{-11} (√3/2)^d = ε` and `7.2 - 4.95 + 0.1 = 2.35`.

By (2), `t_2' ≤ 2χt_2 + 4Y`, and `t_2(0) = ∫ J^2 = 1`. So `t_2 = χ^{2.4} w` with

`dw/dℓ ≤ (24/5) (ε χ^{-0.55} w + ε χ^{-1.05})`, `w(0) = 1`.

The integrals of `χ^{-0.55}` and `χ^{-1.05}` over `ℓ ≥ 0` are less than 2 and 1. So `w ≤ 2`, and by (5) `Z ≤ Y ≤ 3ε χ^{2.85}`. Now (1) gives

`ψ ≥ 1 - (12/5) ∫_0^∞ 3ε e^{-0.15ℓ} dℓ = 1 - 48ε > 5/6`.

`ψ` is continuous in time and starts at 1. So `ψ` cannot reach `5/6` before `s_c`, and `ψ ≥ 1 - 48ε` holds up to `s_c`. Then `χ' ≥ (1-48ε)χ^2`, so `1/χ ≤ 1 - (1-48ε)s`, and `s_c ≤ 1/(1-48ε) < 1 + 50ε`. This proves (a). In particular there is no solution for which `χ` is finite up to the time `1 + 50ε`.

*`s_c > 1` for all `d` and `Q`.* Let `0 < s < s_c`. The pairs `{0,x}` and `{0,y}` with `x, y ∈ Q` and `x - y` small have positive density. For them `Q` and `Q + x - y` overlap, so `κ < |A||B|`, and `ψ(s) < 1`. As `(1/χ)' = -ψ`, we have `1/χ(s) ≥ 1 - ∫_0^1 ψ > 0` for all `s ≤ 1`, `s < s_c`. So `χ` stays bounded up to time 1, and the solution can be continued beyond it.

## 5. Dimension 1

Let `d = 1` and `Q = [-1/2, 1/2]`. For a cloud `A` let `g_A` be 1 plus the distance between its first and its last point. If `B+v` touches `A`, the intervals spanned by the two clouds have distance at most `1/2`. So `κ(A,B) ≤ g_A + g_B`, and `g_{A∪(B+v)} ≤ g_A + g_B`. At the start `g = 1`. We use the equation for four functions `F`; as long as `χ` is finite, all four integrals are finite, because `g_A ≤ |A|`.

* `F = |A|`: `∫ |A| dn = 1` at all times, since `|A ∪ (B+v)| = |A| + |B|` for almost every `v`.
* `F = g`: `∫ g dn` does not increase, so it is at most 1.
* `F = g^2`: `m = ∫ g^2 dn` satisfies `m' ≤ (1/2)∫∫ (g_A + g_B) 2 g_A g_B dn dn = 2m ∫ g dn ≤ 2m`, so `m ≤ e^{2s}`.
* `F = |A| g`: `X = ∫ |A| g dn` satisfies `X' ≤ (1/2)∫∫ (g_A + g_B)(|A| g_B + |B| g_A) dn dn = X ∫ g dn + m ≤ X + e^{2s}`, so `X ≤ e^{2s}`.

Finally `χ' = ∫∫ κ(A,B) |A||B| dn dn ≤ 2X ≤ 2e^{2s}`, so `χ ≤ e^{2s}`. ∎

## 6. Long range on the lattice

*Before time `1/K`.* If `x` and `y` are in the same region at time `s/K`, there is a path from `x` to `y` along edges at whose ends a merger has taken place across this edge (see the clocks below). So the region of `x` lies in its cluster in Bernoulli percolation with parameter `1 - e^{-s/K} ≤ s/K`, whose mean size is at most `Σ_j (K · s/K)^j = 1/(1-s)`.

*The other bound.* Let `ε` be as in section 4 and `s_* = 1 + 50ε`. Suppose the claim is false. Then there are `X` and sequences `R → ∞`, `N/R → ∞` along which the mean size `χ_R(s)` of the region of a vertex at time `s/K` is below `X` for `s = s_*`, and so for all `s ≤ s_*`. We show that a limit then solves the equation of the claim with `χ ≤ X` up to the time `s_*`. By section 4 there is no such solution.

*Clocks.* Let `s < s_*` and let the partition at time `s/K` be given. From then on every edge has a Poisson clock of rate 1, and every edge gets a random label, uniform in `[0,1]`, all independent of each other and of the past. When the clock of an edge between two different regions `A, B` rings, they merge if this edge has the smallest label among all edges between `A` and `B` at this moment. So any two adjacent regions merge at rate 1, as they should.

*Induction.* Let `C_s(x)` be the region of `x` at time `s/K`, and `𝒞_s(x) = (C_s(x) - x)/R`, a finite set that contains 0. We claim for all `s ≤ s_*`, along these sequences:

(H) There is a random cloud `𝒞_s ∋ 0` with `E|𝒞_s| ≤ X` such that for all `k` and `L` the following holds. Let `x_1 = 0`, and let `x_2, ..., x_k` be independent and uniform in `[-LR, LR]^d`, independent of the process. Then the pairs `(x_i/R, 𝒞_s(x_i))` converge jointly in law to `(U_i, 𝒞^i)`, where the `𝒞^i` are independent copies of `𝒞_s`, also independent of the `U_i`, and `U_1 = 0`, and the other `U_i` are independent and uniform in `[-L, L]^d`.

For `s = 0` this is clear. Suppose (H) holds for `s`, and let `0 < h ≤ 1/(2X)`. We find the region of `x_1` at time `(s+h)/K` as follows. Start with `C_s(x_1)`. Look at all edges at its vertices whose clocks ring in the time from `s/K` to `(s+h)/K`, add the regions at time `s/K` of their other ends, and go on in the same way with the new vertices. Regions that are not found have no ringing edge to those that are found. So the region of `x_1` at time `(s+h)/K` is determined by the regions found, the times of the rings between them, and the labels of the edges between them.

At a given vertex `a` the number of ringing edges converges to a Poisson variable with mean `h`, and their other ends are independent and uniform in `a + RQ`. By (H), and because the boundary of `Q` has volume 0, the regions at these ends are asymptotically independent copies of `𝒞_s`, also given what was found before. (Such an end has a bounded density with respect to a uniform point of a box.) The displacement between two different clouds has a density in the limit, so the number of contacts between them converges, too. So the search converges, step by step, to a branching process: every point has a Poisson number of ends with mean `h`, at positions uniform in `Q` around it, and at each end there is a new independent copy of `𝒞_s`, whose origin is this end. The mean number of new clouds per cloud is `h E|𝒞_s| ≤ 1/2`. So the limit search ends almost surely. Hence for every `η > 0` there is an `m` such that for all large `R` the search ends with at most `m` vertices with probability at least `1-η`. With probability tending to 1 no region is found twice by at most `m` steps, there is only the one ringing edge between a region and the region from which it was found, and the searches from `x_1, ..., x_k` find different regions with no ringing edges between them, because each of these events has a probability of order `1/K` for given regions, or asks two uniform points to lie in the same region of at most `m` vertices. So the regions of `x_1, ..., x_k` at time `(s+h)/K` converge to independent copies of one random cloud `𝒞_{s+h}`, and `E|𝒞_{s+h}| ≤ X` by Fatou's lemma. This is (H) for `s+h`. After finitely many steps we have (H) up to `s_*`.

*The equation.* Define `n_s` by `∫ F dn_s = E[F(𝒞_s)/|𝒞_s|]` for functions `F` of clouds up to translation. Then `∫ |A| dn_s = 1`, and `χ(s) = E|𝒞_s| ≤ X`. Given the cloud `𝒞_s` up to translation, its origin is a uniform one of its points, because the torus is translation-invariant. A cloud `A` of the limit has at each of its points ringing ends at rate 1, uniform in `Q` around the point, and at each end there is an independent cloud with the law it has at this moment. So clouds `B+v` that have `j` contacts with `A` are met at the rate `j n_s(dB) dv`, and the meeting is a merger with probability `1/j`, the probability that the ringing edge has the smallest label. So `A` becomes `A ∪ (B+v)` at the rate `1{B+v touches A} n_s(dB) dv`. The total rate is at most `|A|`. We get the derivative from the step from `s` to `s+h` if we let `h → 0`: two or more new clouds have probability `o(h)`, because `E|𝒞_s| ≤ X`. For bounded `F` this gives

`d/ds ∫ F dn_s = ∫∫ n_s(dA) n_s(dB) ∫ 1{B+v touches A} [ |A| F(A ∪ (B+v))/(|A|+|B|) - F(A) ] dv`,

and, if we exchange `A` and `B` and take the mean, the equation of the claim. As `χ ≤ X`, we get the third moment from `F(A) = min(|A|, m)^3`: the bracket `F(A ∪ (B+v)) - F(A) - F(B)` is at most 0 if `|A| ≥ m` or `|B| ≥ m`, and `3|A||B|(|A|+|B|)` otherwise, so `∫ F dn_s` grows at most at the rate `3X ∫ F dn_s`, for every `m`. So `∫ |A|^3 dn_s` is finite up to `s_*`, and then the equation holds for all `F` with `|F(A)| ≤ const · |A|^2` by dominated convergence. So `n_s` is a solution with `χ ≤ X` up to the time `s_*`, which is impossible. ∎
