---
rg: 2
id: horocycle-square-orbit-equivalence-threshold-proof
kind: route
title: "Two orbits that are told the same word align at every scale, and a second alignment is too rare"
target: horocycle-square-orbit-equivalence-threshold
requires: []
---

`C` is a constant that depends only on `Γ_1, Γ_2`; it may change from line to line. `|·|` is a norm on `2 x 2` matrices. Elements of `PSL_2(R)` are written as matrices up to sign, and "close to 1" means that one of the two signs is close to 1. `u^s` is the matrix with rows `(1, s), (0, 1)`; for a pair `g = (g_1, g_2)` we write `u^s g` for `(u^s g_1, u^s g_2)`.

## 0. Setting

`M = G/Γ`, `G = PSL_2(R)^2`, `Γ = Γ_1 x Γ_2` with cocompact lattices `Γ_i`; `H(gΓ) = u gΓ`; `m` is the invariant probability measure on `M`. `T` is an ergodic transformation of `(X, μ)`, and `π: X -> M` is a factor map from `T` to `H`. `S` is an ergodic transformation of `(X, μ)` with the same orbits, `S x = T^(β(x)) x`, of local rank at least `c > 0`. Suppose `B = ∫ |β|^p dμ < ∞` with `7/8 < p < 1`. We derive a contradiction. Put `δ = 1/p - 1`, so `0 < δ < 1/7`.

Let `K_i` be a compact set with `K_i Γ_i = PSL_2(R)`. There is a `c_0 > 0` such that for all `z in PSL_2(R)` and `γ in Γ_i`, `γ != 1`, the matrix `z γ z^(-1)` has distance at least `c_0` from `±1`: one may take `z in K_i`, and then only finitely many `γ` matter.

Fix a small `ε_0 > 0` and a finite partition `P` of `M` into sets of diameter less than `ε_0`. Two points `x, x'` in the same set of `P` have lifts `Z, Z' in G` with `Z' Z^(-1)` close to 1 (up to `C ε_0`), and by the choice of `c_0` the pair `(Z, Z')` is unique up to a common right factor in `Γ`. We call it the *lift* of `(x, x')`.

`κ > 0` is a small number that depends only on `δ`. `O(κ)` stands for a term of absolute value at most `κ` times an absolute constant.

## 1. What a long alignment says

For `W >= N >= 1` let `A(N, W)` be the set of all `g = (g_1, g_2) in G` close to 1 (up to `C ε_0`) such that, with `r = g_2^(-1) g_1`,

    |(g_i)_21| <= C/N  (i = 1, 2),     |r_21| <= C/N^2,     |r_11 - r_22| <= C W/N^2.

**Lemma 1.** *Let `N >= 100`, and let `Q` be a set of at least `N` pairs `(s, s')` of integers with `|s|, |s'| <= W`, with `(0,0) in Q`, all `s` different and all `s'` different. If `u^(s') g u^(-s)` is close to 1 for all `(s, s') in Q`, then `g in A(N, W)`. The volume of `A(N, W)` is at most `C W/N^5`.*

*Proof.* Let `g_i` have the rows `(a_i, b_i), (c_i, d_i)`. Then `u^(s') g_i u^(-s)` has the rows

    ( a_i + c_i s',  b_i + s' d_i - s a_i - c_i s s' ),     ( c_i,  d_i - c_i s ).

For each element of `Q` there are two signs, one for `i = 1` and one for `i = 2`. At least `N/4` elements of `Q` have the same two signs. We use only these. Among them are two with `|s'_1 - s'_2| >= N/8`, and `c_i (s'_1 - s'_2) = O(ε_0)`. This gives the first bound. The upper right entry gives `s' (d_i - c_i s) = s a_i - b_i + O(ε_0)` for `i = 1, 2`, and `d_i - c_i s` is `±1 + O(ε_0)`. Multiply the equation for `i = 1` by `d_2 - c_2 s`, the one for `i = 2` by `d_1 - c_1 s`, and subtract:

    r_21 s^2 + (r_11 - r_22) s - r_12 = O(ε_0),

since `r` has the rows `(d_2 a_1 - b_2 c_1, d_2 b_1 - b_2 d_1), (a_2 c_1 - c_2 a_1, a_2 d_1 - c_2 b_1)`. This holds for `N/4` integers `s`, so for three of them with mutual distances at least `N/16`. The second divided difference gives `|r_21| <= C/N^2`, the first one `|r_21 (s_1 + s_2) + r_11 - r_22| <= C/N`. For the volume use the coordinates `(r, g_2)`, which preserve the Haar measure. ∎

## 2. A second alignment is rare

Let `N <= W <= W'`, `Λ = W'/N`. Let `Bad(N, W, W')` be the set of all `x in M` with a lift `Z` for which there are `γ in Γ`, `γ != 1`, `g, g' in A(N, W)` and integers `|s|, |s'| <= W'` with

    Z γ Z^(-1) = g^(-1) u^(-s') g' u^s.                                                    (2.1)

**Lemma 2.** *If `Λ^2 W/N^2` is smaller than a constant that depends only on `Γ`, then `m(Bad(N, W, W')) <= C Λ^12 W^2/N^4`.*

*Proof.* Let `a` be the diagonal matrix with entries `N^(-1/2), N^(1/2)`. Conjugation by `a` divides the upper right entry by `N` and multiplies the lower left entry by `N`. The map `x -> a x` preserves `m`. So it suffices to estimate the measure of the set of all `a x`, that is, of the points with a lift `Z in K_1 x K_2` for which there is a `γ != 1` with

    Z γ Z^(-1) = e = h^(-1) u^(-τ') h' u^τ,     h = a g a^(-1),  h' = a g' a^(-1),  |τ|, |τ'| <= Λ.

Here `h` and `h'` are bounded, so `|e_i| <= C Λ^2`. Let `ρ = h_2^(-1) h_1 = a r a^(-1)`. Its entries outside the diagonal are at most `C/N`. The product of the diagonal entries is `1 + r_12 r_21 = 1 + O(N^(-2))`, their difference at most `C W/N^2`. So `|ρ - 1| <= C W/N^2`, and the same for `ρ' = h'_2^(-1) h'_1`. From `e_1 = ρ^(-1) h_2^(-1) u^(-τ') h'_2 ρ' u^τ` we get

    |e_1 - e_2| <= C Λ^2 W/N^2 =: η.

If `γ_1 = 1` or `γ_2 = 1`, then one of the `e_i` is `±1`, and the other one has distance at most `η` from `±1`. For small `η` this means `γ = 1`, a contradiction. So both are different from 1. There are at most `C Λ^4` elements `γ_i in Γ_i` with `|z γ_i z^(-1)| <= C Λ^2` for some `z in K_i`, since the set of all matrices in `SL_2(R)` of norm at most `t` has volume at most `C t^2`. So there are at most `C Λ^8` pairs `(γ_1, γ_2)`. It remains to show: for given `γ_1 != 1` and a given matrix `e_2` the volume of the set of all `z in K_1` with `|z γ_1 z^(-1) ∓ e_2| <= η` is at most `C η^2`. We fix a matrix for `γ_1` and treat the two signs separately.

Let `z_0` be one of these `z` and `e = z_0 γ_1 z_0^(-1)`. The others are `z = ζ z_0` with bounded `ζ` and `|ζ e - e ζ| <= C η`. Let `ζ°` and `e°` be the parts of trace 0. Then `[ζ°, e°] = O(η)`. The commutator of two matrices of trace 0 is, up to an invertible linear map, their vector product in `R^3`. As `e` has distance at least `c_0` from `±1`, `|e°|` is bounded from below. So `ζ°` has distance at most `C η` from the line `R e°`, and `ζ` has distance at most `C η` from the plane `Π = R 1 + R e°` in the space `R^4` of all matrices. The same holds for all `t ζ`, `1 <= t <= 2`. The set of all these `t ζ` is bounded, so its volume in `R^4` is at most `C η^2`. This volume is a constant times the Haar measure of the set of the `ζ`. ∎

## 3. Scales

Let `f` be a large number, to be chosen before `n`. For `n > f` put `F_K = n` and `F_k = ⌈n^((1+κ)^(-(K-k)))⌉`, where `K` is the largest number for which `n^((1+κ)^(-K)) >= f`. Then `f <= F_0 <= f^(1+κ) + 1`, and for large `f`

    F_k^(κ/2) <= F_(k+1)/F_k <= 2 F_k^κ,     F_k >= f^((1+κ/2)^k).

Let `W_0 = N_0 = F_0`, and for `k >= 1`

    W_k = F_k^(1/p + κ) = F_k^(1 + δ + κ),     q_k = 2^(-k-2),     N_k = q_1 q_2 ... q_k F_k.

For large `f`, `N_k >= F_k^(1-κ)` for all `k`, because `(k+2)^2` grows more slowly than `(1+κ/2)^k log f`. Let `Bad_k = Bad(N_k, W_k, W_(k+1))` for `0 <= k < K`, and `Bad` their union. The numbers `Λ` of Lemma 2 are `W_(k+1)/N_k <= F_k^(δ + O(κ))`. So `Λ^2 W_k/N_k^2 <= F_k^(3δ - 1 + O(κ))` is small, and

    m(Bad_k) <= C F_k^(12 δ + 2(1 + δ) - 4 + O(κ)) = C F_k^(14 δ - 2 + O(κ)) <= C F_k^(-κ),

if `κ` is small enough; here `δ < 1/7` is used. So `m(Bad)` is as small as we like if `f` is large, for every `n`.

## 4. Two points of the base

Let `ζ > 0` be small. Choose `f` large, then `D` so large that for all `x in X` outside a set of measure `ζ` the points `T^i x`, `0 <= i <= f^(1+κ) + 1`, are among the `S^q x`, `|q| <= D`. Let `β_q` be defined by `S^q x = T^(β_q(x)) x`. There is a finite partition `R` of `X` such that outside a set of measure `ζ` the set `R(x)` determines all `P(π(S^q x))` and all `β_q(x)`, `|q| <= D`. By the definition of local rank there are `n`, a set `E` with `E, SE, ..., S^(n-1) E` disjoint and `n μ(E) >= c`, and a word `w` such that for random `y in E` the mean fraction of the `p` in `[0, n)` with `R(S^p y) != w(p)` is less than `ζ`. Here `n` is as large as we like: given `n_0`, refine `R` until each of its sets has measure less than `c/(2 n_0)`, which is possible since `μ` has no atoms. For `ζ < 1/2` some `p` has `R(S^p y) = w(p)` for more than half of the `y in E`, so one set of `R` has measure at least `μ(E)/2 >= c/(2n)`, and `n > n_0`. For every set `V` in `X`, the mean fraction of the `p` with `S^p y in V` is at most `μ(V)/c`.

Let `y, y'` be independent random points of `E`. For `0 <= p < n` let `S^p y = T^(a_p) y`, `S^p y' = T^(b_p) y'`, `x_p = π(S^p y)`, `x'_p = π(S^p y')`. The `a_p` are pairwise different, and so are the `b_p`; `a_0 = b_0 = 0`; and `x_q = H^(a_q - a_p) x_p`, `x'_q = H^(b_q - b_p) x'_p`.

An index `p` is *clean* if `x_p` is not in `Bad`, and if for every `0 <= i < F_0` there is an index `q` with `a_q = a_p + i`, `b_q = b_p + i` and `P(x_q) = P(x'_q)`. The mean fraction of the indices that are not clean is at most `m(Bad)/c + 4ζ/c + 2ζ + 2D/n`.

If `p` is clean, then `x_p` and `x'_p` have a lift `(Z, Z')`, and `(u^i Z, u^i Z')` is the lift of `(H^i x_p, H^i x'_p)` for all `0 <= i < F_0`: go from `i` to `i + 1` and use that the lift is unique. By Lemma 1 for the pairs `(i, i)`, `Z' Z^(-1) in A(N_0, W_0)`.

Two clean indices `p, q` are *aligned* if the lift `(Z, Z')` of `(x_p, x'_p)` is carried to the lift of `(x_q, x'_q)`, that is, if `(u^(a_q - a_p) Z, u^(b_q - b_p) Z')` is the lift of `(x_q, x'_q)`. This is an equivalence relation.

## 5. From one scale to the next

*Intervals of level `K`:* only `[0, n)`. Each interval of level `k + 1`, `k >= 1`, is cut into intervals of level `k`, which have length `F_k`, and a rest that is shorter than `F_k`.

An interval `J` of level `k` is *short* if `|a_q - a_p| <= W_k` and `|b_q - b_p| <= W_k` for all `p, q in J`. *Good* intervals are defined step by step. `J` of level 1 is good if it is short and at least `q_1 F_1` of its indices are clean; then `Q(J)` is the set of these clean indices. `J` of level `k + 1` is good if it is short and at least `q_(k+1) F_(k+1)/F_k` of its intervals of level `k` are good; then `Q(J)` is the union of their sets `Q`. So `|Q(J)| >= N_k` for each good `J` of level `k`.

**Lemma 3.** *If `J` is good, then all indices in `Q(J)` are aligned with each other.*

*Proof.* Induction over the level. For level `k + 1` let `J_1, J_2` be good intervals of level `k` in `J`, `p in Q(J_1)`, `q in Q(J_2)`; for level 1 let `p, q` be clean indices in `J`, and `k = 0`. Let `(Z, Z')` be the lift at `p`, and `(u^s Z, u^(s') Z' γ)`, `γ in Γ`, the lift at `q`, with `s = a_q - a_p`, `s' = b_q - b_p`. (We may choose the first lift freely.) As `J` is short, `|s|, |s'| <= W_(k+1)`. The indices of `Q(J_1)` are aligned with `p`, and those of `Q(J_2)` with `q`. So by Lemma 1 (for `k = 0` by Section 4) `g = Z' Z^(-1)` and `g' = u^(s') Z' γ Z^(-1) u^(-s)` are in `A(N_k, W_k)`. Hence `Z γ Z^(-1) = g^(-1) u^(-s') g' u^s`. As `p` is clean, `x_p` is not in `Bad_k`, so `γ = 1`. ∎

**The top interval is good with probability at least 1/2.** Let `θ_k` be the mean fraction of `[0, n)` that lies in intervals of level `k` that are not good.

*Intervals that are not short.* Since `p < 1`, `|a_q - a_(q')|^p <= sum over the i in J of |β(S^i y)|^p` for `q, q' in J`. So the mean fraction of `[0, n)` in intervals of level `k` that are not short is at most `2 F_k W_k^(-p) B/c <= (2B/c) F_k^(-κ p)`.

*Rests.* In an interval of level `k + 1` the rest makes up at most the fraction `F_k/F_(k+1) <= F_k^(-κ/2)`.

If `J` is of level `k + 1`, short and not good, then its good intervals of level `k` make up less than the fraction `q_(k+1)` of `J`; so its rest and its intervals of level `k` that are not good make up at least the fraction `1 - q_(k+1)`. Hence `θ_(k+1) <= (2B/c) F_(k+1)^(-κ p) + (θ_k + F_k^(-κ/2))/(1 - q_(k+1))`. For level 1 the same holds without the term for the rest and with the mean fraction of the indices that are not clean in place of `θ_0`. The product of all `1/(1 - q_k)` is at most 2. So

    θ_K <= 2 ( m(Bad)/c + 4ζ/c + 2ζ + 2D/n + sum over k of ( (2B/c) F_k^(-κ p) + F_k^(-κ/2) ) ),

and this is less than `1/2` if `ζ` is small, `f` is large, and then `n` is large.

## 6. The contradiction

Let `[0, n)` be good, `N = N_K >= n^(1-κ)`, `W = W_K = n^(1+δ+κ)`. For each `p` in `Q([0,n))` we have `|a_p|, |b_p| <= W`, since `a_0 = b_0 = 0`, and by Lemmas 1 and 3 `x'_p in A(N, W) x_p`. So there are at least `N` pairs `(a, b)` of integers with

    |a|, |b| <= W   and   H^b π(y') in A(N, W) H^a π(y).

For random `y, y'` in `X`, with the measure `μ x μ`, each pair `(a, b)` has this property with probability at most `C W/N^5`. For random points of `E` this grows at most by the factor `μ(E)^(-2) <= (n/c)^2`. So the mean number of the pairs is at most `(C/c^2) n^2 W^2 · W/N^5`, and the probability that `[0, n)` is good is at most

    (C/c^2) n^2 W^3/N^6 <= (C/c^2) n^(3δ - 1 + O(κ)),

which tends to 0. This contradicts the probability at least `1/2`. ∎
