---
rg: 2
id: kazhdan-cocycles-into-hyperbolic-groups-one-rate-proof
kind: route
title: "Rescale to a measurable family of real trees for the first bound; then property (T) alone improves the bound step by step"
target: kazhdan-cocycles-into-hyperbolic-groups-have-one-rate
requires: []
---

## 0. Notation

`S` is symmetric. By property (T) there is `κ > 0` such that for every unitary or orthogonal representation `π` of `Γ` and every vector `ξ`, with `Pξ` its projection to the invariant vectors,

    ‖ξ - Pξ‖  <=  κ^(-1) max over s in S of ‖π(s)ξ - ξ‖.                                   (0)

We may take `κ <= 1`. Put `ε_0 = κ²/1000` and `C = 400/κ²`, so `C ε_0 < 1/2`.

`d` is the metric of the Cayley graph `Z` of `H`; `H` acts on it from the left. A *system* is an ergodic action of `Γ` on a standard probability space `(X, μ)` with a cocycle `α` into `H`. A *section* is a measurable map `z: X -> H`. For `ε > 0` let `λ(z; ε)` be the smallest integer `M >= 0` with

    μ{ x : d(z(sx), α(s,x) z(x)) > M for some s in S }  <=  ε.

With `f(x) = z(x)^(-1)` we have `d(z(sx), α(s,x)z(x)) = |f(sx) α(s,x) f(x)^(-1)| = |α^f(s,x)|`. So we look for good sections.

**Lemma A.** *There is `M_0` such that every system has a section with `λ(z; ε_0) <= M_0`.*

**Lemma B.** *For `0 < ε' <= ε <= ε_0` and `M` there is `M'` such that in every system, for every section `z` with `λ(z; ε) <= M`, there is a section `z'` with `μ(z' ≠ z) <= Cε` and `λ(z'; ε') <= M'`.*

**The theorem follows.** Let `ε_k = 4^(-k) ε_0`. Start with `z_0` from Lemma A. Lemma B gives, one after the other, sections `z_k` with `μ(z_(k+1) ≠ z_k) <= C ε_k` and `λ(z_k; ε_k) <= M_k`, where the numbers `M_k` depend only on `Γ, S, H`; we may take them strictly increasing. Since `Σ ε_k < ∞`, for almost every `x` the sequence `z_k(x)` is constant from some `k` on. Let `z(x)` be this value. Then `μ(z ≠ z_k) <= 2C ε_k`. If `x` and all `sx` are outside this set, the distances for `z` and `z_k` are the same at `x`. So

    μ{ |α^f(s,x)| > M_k for some s }  <=  ε_k + (|S| + 1) 2C ε_k  =:  C_1 4^(-k).

A nondecreasing unbounded `φ` with `φ(0) = 0` which is at most `c(k+1)` on `[0, M_(k+1)]` and at most `c` on `[0, M_0]`, with a small `c`, satisfies `∫ φ(|α^f(s,.)|) <= c + Σ c(k+2) C_1 4^(-k) <= 1`. ∎

## 1. The limit space

Let `(X_n, μ_n, α_n)` be systems and `λ_n -> ∞`. Fix a free ultrafilter `𝔲` on the natural numbers. Let `(X, μ)` be the ultraproduct of the `(X_n, μ_n)` with the Loeb measure. `Γ` acts on it and preserves `μ`. A sequence of sections `q_n: X_n -> H` is called an *internal section* `q`. For `x = [x_n]` let `T_x` be the set of all sequences `y = [y_n]` of points of `Z`, where two are the same if their distance

    d(y, y') = lim over 𝔲 of d(y_n, y'_n)/λ_n   in [0, ∞]

is 0. An internal section `q` gives a point `q(x)` of `T_x`, and `x -> d(q(x), q'(x))` is measurable. `g` in `Γ` maps `T_x` to `T_(gx)` by `y_n -> α_n(g, x_n) y_n`, isometrically, and this is an action on the family of all `T_x`. So `Γ` acts on internal sections by `(gq)(x) = g(q(g^(-1)x))`.

**(1.1) `Γ` acts ergodically on `X`.** Let `F` be bounded and invariant, `F = [F_n]`. Then `‖F_n(s^(-1) .) - F_n‖_2 -> 0` along `𝔲`. By (0) in the functions with integral 0 on `X_n`, where no vector is invariant, `‖F_n - ∫F_n‖_2 -> 0`. So `F` is constant.

**(1.2) From measurable to internal.** Let `q^1, q^2, ...` be internal sections, `k: X -> {1, 2, ...}` measurable and `τ > 0`. Then there is an internal section `c'` with `c'(x) = q^(k(x))(x)` outside a set of measure `τ`. For this one approximates finitely many of the sets `{k = j}` by internal sets.

**(1.3) Hilbert spaces.** Let `Q` be a countable set of internal sections, invariant under `Γ`, and let `K_x` be positive definite kernels on the sets `Q_x = {q(x) : q in Q}` with `K_x(y,y) = 1`, invariant under `Γ`, and measurable in `x`. Let `𝓗_x` be the Hilbert space with vectors `e_y`, `y` in `Q_x`, that span it, and `<e_y, e_y'> = K_x(y, y')`. Let `𝓗` be the space of measurable square integrable `η: x -> η_x` in `𝓗_x`. `Γ` acts on `𝓗` by orthogonal transformations. For `z` in `Q` let `ξ = e_z`, that is `ξ_x = e_(z(x))`, a unit vector, and `η = Pξ`. By (1.1) `‖η_x‖` is constant, so it is `‖η‖ <= 1`. If

    ∫ K_x(z(x), (sz)(x)) dμ >= 1 - ε'' for all s in S,     then ‖ξ - η‖² <= 2ε''/κ²

by (0). (Here `(sz)(x) = s(z(s^(-1)x))`, so the set where `sz` and `z` are far apart is the image under `s` of the corresponding set in the definition of `λ(z; ε)`. It has the same measure. As `Q` is countable, all `𝓗_x` are separable, although `X` is not a standard space.) Call `x` *good* if `‖ξ_x - η_x‖ <= 1/10`. The points that are not good have measure at most `200 ε''/κ²`. If `x` is good, then `‖η_x‖ >= 9/10` and

    <e_(z(x)), η_x>  =  (1 + ‖η_x‖² - ‖ξ_x - η_x‖²)/2  >=  0.9.                             (1.4)

## 2. Proof of Lemma B

Suppose the lemma is false for `ε, ε', M`. Then for every `n` there are a system `X_n` and a section `z_n` with `λ(z_n; ε) <= M`, such that `λ(z'; ε') > n` for all `z'` in the set `N_n` of sections with `μ_n(z' ≠ z_n) <= Cε`. Let `λ_n` be the minimum of `λ(z'; ε')` over `N_n`. It is finite since `z_n` is in `N_n`, and `λ_n > n`. Take the limit space for these `λ_n`. Let `Q` be the set of all `gz`, `z = [z_n]`, and let `K_x(y, y') = 1` if `y = y'`, and `0` otherwise. So `𝓗_x` is the space `l²(Q_x)`.

Since `M/λ_n -> 0`, we have `(sz)(x) = z(x)` outside a set of measure `ε`, for every `s`. So the points that are not good have measure at most `200ε/κ² = Cε/2 < 1/4`. Since `‖η_x‖ <= 1`, there is at most one `y` in `Q_x` with `η_x(y) >= 0.9`. The set of all `x` for which there is one is invariant and, by (1.4), contains the good points. By (1.1) it is everything, up to a null set. Let `c(x)` be this `y`. Then `c(gx) = g c(x)` almost everywhere, and `c(x) = z(x)` for all good `x`.

By (1.2) there is an internal section `c'` with `c' = c` outside a set of measure `τ`, where `τ` is small. Let `z'_n(x) = z_n(x)` if `d(c'_n(x), z_n(x)) <= λ_n/40`, and `z'_n(x) = c'_n(x)` otherwise. Then:

- `z'_n(x) ≠ z_n(x)` only if `d(c'_n(x), z_n(x)) > λ_n/40`. For almost all `n` (in the sense of `𝔲`) this has measure at most `Cε/2 + 2τ <= Cε`. So `z'_n` is in `N_n`.
- `d(z'(x), c(x)) <= 1/40` outside a set of measure `τ`. As `c` is equivariant, `d(z'(sx), s z'(x)) <= 1/20` for all `s` in `S`, outside a set of measure `(|S|+1)τ < ε'`. So for almost all `n` the set where `d(z'_n(sx), α_n(s,x) z'_n(x)) > λ_n/10` for some `s` has measure at most `ε'`, that is `λ(z'_n; ε') <= λ_n/10`.

This contradicts the choice of `λ_n`. ∎

Only the metric of `H` and its invariance were used here, not hyperbolicity.

## 3. Proof of Lemma A

Suppose the lemma is false. Then there are systems `X_n` such that `λ_n`, the minimum of `λ(z; ε_0)` over all sections `z`, is larger than `n`. Let `z_n` be a section with `λ(z_n; ε_0) = λ_n`. Take the limit space for these `λ_n`, and `z = [z_n]`. So `d((sz)(x), z(x)) <= 1` for all `s` in `S`, outside a set of measure `ε_0`.

**Trees.** `Z` is a geodesic hyperbolic space and `λ_n -> ∞`. So the points of `T_x` at finite distance from a given one form a complete real tree, and `T_x` is a disjoint union of such trees, at distance `∞` from each other. For internal sections `q, q'` and rational `r` in `[0,1]` let `m_r(q, q')` be the internal section that chooses the point at distance `r d(q_n(x), q'_n(x))` from `q_n(x)` on a geodesic from `q_n(x)` to `q'_n(x)`, up to a rounding to a vertex. Let `Q` be a countable set of internal sections that contains `z` and is closed under `Γ` and under all `m_r`. Let `T'_x` be the closure of `Q_x` in `T_x`. Each of its components is closed and convex, so it is a complete real tree, and `g T'_x = T'_(gx)`.

**A fixed point.** The metric of a tree is conditionally negative definite. So `K_x(y,y') = e^(-ε_0 d(y,y'))`, with `e^(-∞) = 0`, is positive definite on `T'_x`, by Schoenberg's theorem and since the sum over the components is orthogonal. We have

    ∫ K_x(z(x), (sz)(x)) dμ  >=  (1 - ε_0) e^(-ε_0)  >=  1 - 2ε_0.

By (1.3) the points that are not good have measure at most `400 ε_0/κ² = 0.4`. Here `e_y` is defined for all `y` in `T'_x`, by continuity. Let `u_x(y) = <e_y, η_x>`. This is continuous on `T'_x`, and `u_(gx)(gy) = u_x(y)`. So `sup u_x` is an invariant function; it is at least 0.9 at good points by (1.4), so almost everywhere. Hence

    A_x = { y in T'_x : u_x(y) > 0.85 }

is not empty, open in `T'_x`, and `g A_x = A_(gx)`. For `y, y'` in `A_x` we have `‖e_y - η_x‖² <= 2 - 1.7 = 0.3`, so `‖e_y - e_y'‖² <= 1.2` and `e^(-ε_0 d(y,y')) >= 0.4`. So `A_x` lies in one tree and is bounded. A bounded set `A` in a complete real tree has a centre `c`: with a number `r`, `sup over y in A of d(p, y) = d(p, c) + r` for all `p` of the tree. Let `c(x)` be the centre of `A_x`. Then `c(gx) = g c(x)` almost everywhere.

**A better section.** Let `Q = {q^1, q^2, ...}`. The function `d(q^k(x), c(x))` is measurable: it is the supremum of `d(q^k(x), y)` over `y` in `A_x` minus half the diameter of `A_x`, and the points `q^j(x)` in `A_x` are dense in `A_x`. Let `k(x)` be the smallest `k` with `d(q^k(x), c(x)) < 1/40`. By (1.2) there is an internal section `c'` with `d(c'(x), c(x)) < 1/40` outside a set of measure `τ`, where `(|S| + 1) τ < ε_0`. As at the end of part 2, `d(c'(sx), s c'(x)) <= 1/20` for all `s` outside a set of measure less than `ε_0`, and so `λ(c'_n; ε_0) <= λ_n/10` for almost all `n`. This contradicts the choice of `λ_n`. ∎

## 4. Proof of the corollary

Let `(Ω, m)` be an ergodic coupling: `G × G` acts on `Ω`, and each copy of `G` acts freely with a fundamental domain of finite measure. Let `X` be a fundamental domain of the second copy, with the measure normalized. The first copy acts on the quotient, which we identify with `X`; this action is ergodic, and moving points back to `X` by the second copy defines a cocycle `α: G × X -> G`. Another fundamental domain of the second copy that is described by `f: X -> G` has the cocycle `α^f`. So the theorem, with `Γ = H = G`, gives a fundamental domain with a `φ`-integrable cocycle; from the generators one passes to all elements after `φ` is replaced by a smaller concave function. The same holds with the two copies exchanged. Two free ergodic actions with the same orbits define such a coupling. ∎

**What is missing for one orbit equivalence.** Let `ρ` and `σ` be actions with the same orbits, and `ρ_g x = σ_(α(g,x)) x`. The theorem gives `p(x) = σ_(f(x)) x` with a bounded behaviour of `p`, but `p` need not be injective. If the number of points in `p^(-1)(y)` had a tail that is bounded by one law for all pairs, then a matching in the orbits of `σ`, where property (T) gives expansion with a fixed constant, should turn `p` into an invertible map with the same kind of bound. We have neither this tail nor a counterexample. (A sketch, not a proof: in a limit of bad examples the limit cocycle seems to describe `G` as a part of itself of infinite covolume, in the sense of measure. For injective homomorphisms `G -> G` this cannot happen, since `G` is co-Hopfian.)
