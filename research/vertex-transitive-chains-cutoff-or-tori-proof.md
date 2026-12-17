---
rg: 2
id: vertex-transitive-chains-cutoff-or-tori-proof
kind: route
title: "Symmetry makes the return probability the same everywhere, so the eigenfunctions are uniformly bounded, and everything converges: densities, distances and symmetry groups"
target: vertex-transitive-chains-have-cutoff-or-a-limit-on-tori
requires:
  - finite-reversible-chains-compactify-to-markov-semigroups
---

We use the notation and the results of `finite-reversible-chains-compactify-proof`, called [C], with `θ = 1`. (If `G_n(t)` is bounded in `n` for all `t > 0`, take `θ = 0`.) Let `V_n` be the set of states, `Γ_n` the group of all permutations of `V_n` that preserve the rates, `π_n` the uniform distribution. `Γ_n` preserves `p_n`.

## 1. Convergence

Since `p_n(x,x;t)` does not depend on `x`,

`(1)  Σ_u e^(-λ_u^n t) φ_u^n(x)^2 = p_n(x,x;t) = G_n(t)` for all `x ∈ V_n`, `t > 0`.

Pass to the subsequence of [C, section 1], with `λ_u^n -> λ_u`, `I = {u : λ_u < ∞}` and the limit law `η`. By (1) with `t = 1`, `|φ_u^n| ≤ C_u` for all `n`, if `u ∈ I`. So the second moments converge too, the coordinates `a_u`, `u ∈ I`, are orthonormal in `L^2(η)`, and nothing is lost. The limit is the process on one point if and only if `I = {1}`, that is `λ_2^n -> ∞`; by the end of [C, section 1] this is case 1. If `λ_2^n` does not tend to infinity, choose the subsequence with `λ_2 < ∞`. This is case 2. The two cases exclude each other.

Assume case 2. Let `Φ_n(x) = (φ_u^n(x))_(u ∈ I)`, a map from `V_n` to the compact space `Π = ∏_(u ∈ I) [-C_u, C_u]`. Pass to a subsequence for which the sets `Φ_n(V_n)` converge to a compact set `T'` in the sense of Hausdorff.

**(2)** *If `Φ_n(x_n) -> a` and `Φ_n(y_n) -> b`, then `p_n(x_n,y_n;t) -> q_t(a,b) = Σ_(u ∈ I) e^(-λ_u t) a_u b_u` for each `t > θ`.* Let `θ < s < t`. By (1) and Cauchy-Schwarz the terms with `u > N` contribute at most `e^(-λ_N^n (t-s)) G_n(s)`, which is small for large `N`, uniformly in `n`. The terms with `u ≤ N`, `u ∉ I`, contribute at most `e^(-λ_u^n (t-s)) G_n(s) -> 0`. The others converge.

By (2) with `x_n = y_n` we have `Σ_I e^(-λ_u t) a_u^2 ≤ g(t)` on `T'`, for each `t > θ`. So the tails are uniformly small, and the product topology on `T'` is given by the metric `d = d_θ`. By compactness (2) holds uniformly: `sup |p_n(x,y;t) - q_t(a,b)| -> 0`, where the supremum is over all `x, y ∈ V_n`, `a, b ∈ T'` with `Φ_n(x)` within `ε_n` of `a` and `Φ_n(y)` within `ε_n` of `b`, for a suitable sequence `ε_n -> 0` and a fixed metric on `Π`, and each `x` and each `a` occurs. The distance `d_θ` is a uniformly convergent series of continuous functions of these densities. So `(V_n, d_n) -> (T',d)` in the sense of Gromov and Hausdorff.

**`T'` is the support `T` of `η`.** Clearly `T ⊂ T'`. Let `r > 0`. By symmetry all balls of radius `r` in `(V_n,d_n)` have the same mass `m_n(r)`. Choose `b ∈ T` and `y_n` with `Φ_n(y_n) -> b`. Since `Φ_n(V)` has law `η_n -> η`, `liminf m_n(r) ≥ η(ball of radius r/2 around b) > 0`. Let `a ∈ T'` and `Φ_n(x_n) -> a`. Then `η(closed ball of radius 2r around a) ≥ limsup m_n(r) > 0`. So `a ∈ T`.

## 2. The group

`Γ_n` acts on `(V_n,d_n)` by isometries. For `γ ∈ Γ_n` let `gr(γ)` be the set of all `(Φ_n(x), Φ_n(γx))` in `Π × Π`. The set `{gr(γ) : γ ∈ Γ_n}` is a finite set of compact subsets of `Π × Π`. Pass to a subsequence for which these sets converge, in the Hausdorff metric that belongs to the Hausdorff metric on compact subsets of `Π × Π`. Let `G` be the limit.

Let `gr(γ_n)` converge along a subsequence. By section 1 the `γ_n` are isometries for distances that converge uniformly, so the limit is the graph of an isometry `γ` of `T`, and `x_n -> a` implies `γ_n x_n -> γa`. So `G` is a set of isometries of `T`. It is compact, and closed under products and inverses, because the `Γ_n` are groups. By (2) `G` preserves all `q_t`, and it preserves `η` because `Γ_n` preserves `π_n`. It is transitive: for `a, b ∈ T` choose `Φ_n(x_n) -> a`, `Φ_n(y_n) -> b` and `γ_n ∈ Γ_n` with `γ_n x_n = y_n`, and take a limit.

**`G°` is commutative.** (Turing, Gelander.) There are maps `f_n: Γ_n -> G` and `δ_n -> 0` such that `f_n(γγ')` is `δ_n`-close to `f_n(γ)f_n(γ')` for all `γ, γ'`, uniformly on `T`, and `f_n(Γ_n)` is `δ_n`-dense in `G`. Let `ρ: G -> U(m)` be a continuous representation. Then `ρ∘f_n` is multiplicative up to an error that tends to 0. By the theorem of Grove, Karcher and Ruh (1974) and Kazhdan (*On ε-representations*, Israel J. Math. 43, 1982) there are homomorphisms `σ_n: Γ_n -> U(m)` with `sup ‖σ_n - ρ∘f_n‖ -> 0`. So the finite groups `σ_n(Γ_n)` converge to `ρ(G)`. By Jordan's theorem `σ_n(Γ_n)` has a commutative subgroup of index at most `J(m)`. In the limit `ρ(G)` has a closed commutative subgroup of finite index, which contains the identity component of `ρ(G)` and so `ρ(G°)`. The representations `ρ` separate the points of `G` by the theorem of Peter and Weyl. So `G°` is commutative.

*Remark.* The proof of Theorem 39 in L. Lovász, B. Szegedy, *The automorphism group of a graphon* (arXiv:1406.4958), needs no theorem on almost-representations: `Γ_n` acts by orthogonal matrices on the span of finitely many eigenfunctions, and Jordan's theorem can be applied to these matrices before the limit is taken.

**The components of `T`.** Let `H` be the stabilizer of a point, so `T = G/H`. The space of orbits of `G°` on `T` is `G/(G°H)`, a quotient of the profinite group `G/G°` by a closed subgroup, so it is totally disconnected. The orbits of `G°` are connected. So they are the components of `T`. A transitive action of a commutative group is free after dividing by its kernel, so each component is a copy of a quotient of `G°`, a compact connected commutative group. By Pontryagin duality such a group is an inverse limit of tori.

## 3. The process

By [C, section 1] the limit semigroup `(P_t)_(t ≥ 0)` on `L^2(T,η)` is strongly continuous, and `P_t` has the kernel `q_t` for `t > θ`. `G` commutes with `P_t` for `t > θ`, so for all `t`, by the spectral theorem.

*Feller property at all times.* Let `f ∈ C(T)`, `t > 0`. For `γ ∈ G` we have `‖(P_t f)∘γ - P_t f‖_∞ = ‖P_t(f∘γ - f)‖_∞ ≤ ‖f∘γ - f‖_∞`, which tends to 0 as `γ -> 1`. A bounded function on a homogeneous space `G/H` that is translated continuously in the norm of `L^∞` is almost everywhere equal to a continuous function (average it over small neighbourhoods of 1 in `G`; the averages are continuous and converge uniformly). So `P_t` maps `C(T)` to `C(T)`, and the functions `P_t f`, `0 ≤ t ≤ 1`, are equicontinuous. Since `P_t f -> f` in `L^2(η)` for `t -> 0` and `η` has full support, `P_t f -> f` uniformly. So `(P_t)` is a strongly continuous semigroup on `C(T)`.

*Connected `T`.* Then `T` is one orbit of `G°`, and we may identify `T` with a compact connected commutative group `A` that acts on itself by translations. A Feller semigroup on `C(A)` that commutes with translations is convolution with probability measures `ν_t`, `ν_s * ν_t = ν_(s+t)`, `ν_t -> δ_0`; symmetry of `P_t` means that `ν_t` is symmetric. This is a symmetric Lévy process. The characters `χ` of `A` are eigenfunctions with rates `ψ(χ)`, so the trace of `P_t` is `Σ_χ e^(-tψ(χ)) = lim G_n(t) ≤ 2` for `t > 1`, and `≤ 2` for `t = 1` by monotone convergence. QED

**Status (2026-12-16).** Written by an AI agent. Refereed by a second AI agent, who found no gap. No human expert has looked at it yet.
