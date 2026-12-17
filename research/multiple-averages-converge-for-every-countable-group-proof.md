---
rg: 2
id: multiple-averages-converge-for-every-countable-group-proof
kind: route
title: Van der Corput along a random walk, and a limit system in which one action less occurs
target: multiple-averages-converge-for-every-countable-group
requires: []
---

This proves Theorems A, B, C and D of the claim. The first half (Sections 1 to 3) has much in common with the proof of Lemma 3.5 in S. Farhangi's paper (hexagonmath.org, 2612.01756v2), see the claim page.

## 0. Conventions

`Γ` is a countable group. `(X, μ)` is any probability space, `A = L^∞(X, μ)`, `τ(f) = ∫ f dμ`, and `‖·‖_2` is the norm of `L²(X, μ)`. An *action* `T` of `Γ` is a homomorphism `g -> T^g` into the group of `*`-automorphisms of `A` that preserve `τ`; a measure-preserving action on `X` gives one by `T^g f = f ∘ g^{-1}`. Each `T^g` extends to a unitary operator of `L²(X, μ)`. Actions `T_1, ..., T_k` *commute* if `T_i^g T_j^h = T_j^h T_i^g` for all `i ≠ j` and all `g, h ∈ Γ`. The operators of one action need not commute with each other. For commuting actions and `0 <= i < j <= k` put

    T_(i;j]^g = T_{i+1}^g T_{i+2}^g ... T_j^g,        S_j^g = T_(0;j]^g.

These are actions again. For `f_1, ..., f_k ∈ A` put `u(g) = Π_{j=1}^k S_j^g f_j`, a bounded function from `Γ` to `L²(X, μ)`. We call it the *`k`-fold product* of `f_1, ..., f_k` for `(T_1, ..., T_k)`. For `k = 0` it is the constant 1.

`Prob(Γ)` is the set of probability measures on `Γ`, `(α*β)(x) = Σ_{ab=x} α(a)β(b)`. For a bounded function `u` on `Γ` with values in a Hilbert space and `ν ∈ Prob(Γ)` let

    (R_ν u)(h) = Σ_g ν(g) u(hg).        Then R_α R_β = R_{α*β}.

**Averaging nets.** We fix a net `(ν_i)` in `Prob(Γ)` and a set `B ⊂ Prob(Γ)` such that

- (N1) `‖ν_i*β - ν_i‖_1 -> 0` for every `β ∈ B`;
- (N2) for every unitary representation `π` of `Γ` on a Hilbert space and every vector `v`, the infimum of `‖π(β)v‖` over `β ∈ B` is at most `‖Pv‖`. Here `π(β) = Σ_b β(b)π(b)`, and `P` is the projection onto the invariant vectors.

*Example 1, random walks, every countable group.* Let `κ ∈ Prob(Γ)` have a support that generates `Γ` as a group. Let `ν_N = N^{-1}(κ + κ^{*2} + ... + κ^{*N})` and `B = {ν_1, ν_2, ...}`. (N1): `‖ν_N*κ^{*m} - ν_N‖_1 <= 2m/N`. (N2): by the mean ergodic theorem for the contraction `π(κ)`, `π(ν_N)v` tends to the projection of `v` onto the vectors `w` with `π(κ)w = w`. For such `w` we have `Σ_g κ(g) ‖π(g)w - w‖² = 2‖w‖² - 2 Re⟨π(κ)w, w⟩ = 0`. So `w` is fixed by the support of `κ`, hence by `Γ`.

*Example 2, amenable groups.* Let `ν_i` be the uniform measure on `F_i`, where `|F_i b Δ F_i|/|F_i| -> 0` for all `b`, and let `B` be all finitely supported measures. (N2) holds because the closed convex hull of the orbit of `v` has a unique vector of least norm, which is invariant and equal to `Pv`.

**Theorem A.** For every `k`, every probability space, all commuting actions `T_1, ..., T_k` and all `f_1, ..., f_k ∈ A` there is an `F ∈ L²(X, μ)` with `sup_{h ∈ Γ} ‖(R_{ν_i}u)(h) - F‖_2 -> 0`.

The proof is by induction on `k`. For `k = 0` there is nothing to prove. Let `k >= 1`, and assume the theorem for `k-1`, for *all* systems. We fix a system with `k` actions as above.

## 1. The mean of a correlation, computed from both sides

For `p_1, ..., p_k ∈ A` let `φ(g) = τ(Π_{j=1}^k S_j^g p_j)`.

**Lemma 1.** There is a number `Λ(p_1, ..., p_k)` such that, uniformly in `h ∈ Γ`,

    Σ_g ν_i(g)φ(hg) -> Λ(p_1, ..., p_k)      and      Σ_g ν_i(g)φ(g^{-1}h) -> Λ(p_1, ..., p_k).

Moreover `Λ(S_1^b p_1, ..., S_k^b p_k) = Λ(p_1, ..., p_k)` for all `b ∈ Γ`.

*Proof.* The inverse of `S_1^g = T_1^g` preserves `τ`, so `φ(g) = τ(p_1 Π_{j=2}^k T_(1;j]^g p_j)`. This is `p_1` integrated against a `(k-1)`-fold product for `(T_2, ..., T_k)`. By induction the first limit exists, uniformly in `h`; call it `c`. Next, `S_k^g S_j^{g^{-1}} = T_(j;k]^g`, because different actions commute. So

    φ(g^{-1}) = τ(p_k Π_{j<k} T_(j;k]^g p_j).                                 (1)

This is `p_k` integrated against a `(k-1)`-fold product for `(T_k, T_{k-1}, ..., T_2)`, with the functions `p_{k-1}, ..., p_1` in this order. By induction `Σ_g ν_i(g)φ(g^{-1}h^{-1})` has a limit `c'`, uniformly in `h`. Now compute `Σ_{g,g'} ν_i(g)ν_i(g')φ(g^{-1}g')` in two ways. The sum over `g'` first gives a value close to `c`, the sum over `g` first gives a value close to `c'`. So `c = c'`. The last claim: `τ(Π S_j^g S_j^b p_j) = φ(gb)`, and `Σ_g ν_i(g)φ(g^{-1}b) -> c'`. ∎

## 2. The limit algebra

Let `M` be the algebra of all bounded functions `Φ: Γ -> A`. Choose an ultrafilter `ω` on the index set that contains all its tails, and put

    θ(Φ) = lim_ω Σ_b ν_i(b) τ(Φ(b)).

`M` is a commutative C*-algebra and `θ` is a state. Let `L²(θ)` be the Hilbert space that we get from `M` with `⟨Φ, Ψ⟩ = θ(ΦΨ*)`. By the theorems of Gelfand and Riesz, `M = C(Z)` for a compact space `Z`, `θ` is a Radon probability measure on `Z`, and `L²(θ)` is its `L²`-space. For `p ∈ A` and `1 <= j <= k` let

    ι_j(p) ∈ M,   ι_j(p)(b) = S_j^{b^{-1}}p.

Each `ι_j` is a `*`-homomorphism. By Lemma 1 with `h = 1`,

    θ(ι_1(p_1) ... ι_k(p_k)) = Λ(p_1, ..., p_k).                             (2)

Let `D ⊂ M` be the linear span of all products `ι_1(p_1) ... ι_k(p_k)`. It is a `*`-algebra. Let `H` be its closure in `L²(θ)`. For `g ∈ Γ` let `(ρ^gΦ)(b) = Φ(g^{-1}b)`. Then `ρ^g ι_j(p) = ι_j(S_j^g p)`. So `ρ^g` maps `D` to `D`, is multiplicative, and preserves `θ` on `D` by (2) and the last part of Lemma 1. Hence `ρ` is a unitary representation of `Γ` on `H`. Let `P` be the projection of `H` onto the subspace `H^ρ` of invariant vectors.

By (2) with all other functions equal to 1, `‖ι_k(p)‖_{L²(θ)} = ‖p‖_2`. So for `r_1, ..., r_{k-1} ∈ A` the map `p -> ι_1(r_1)...ι_{k-1}(r_{k-1})ι_k(p)` extends to a bounded map `L²(X, μ) -> H` of norm at most `Π‖r_j‖_∞`. We use the same notation for `p ∈ L²(X, μ)`.

## 3. The estimate

**Lemma 2.** For `f_1, ..., f_k ∈ A` with `k`-fold product `u` and `ζ = ι_1(f_1)...ι_k(f_k)`,

    limsup_i sup_h ‖(R_{ν_i}u)(h)‖_2 <= ‖Pζ‖.

*Proof.* Let `β ∈ B`. By (N1), `R_{ν_i}u - R_{ν_i}R_βu` tends to 0 uniformly. By the Cauchy-Schwarz inequality

    ‖(R_{ν_i}R_βu)(h)‖² <= Σ_a ν_i(a)‖(R_βu)(ha)‖² = Σ_{b,b'} β(b)β(b') Σ_a ν_i(a)⟨u(hab), u(hab')⟩.

Here `⟨u(gb), u(gb')⟩ = τ(Π_j S_j^g(S_j^b f_j · (S_j^{b'} f_j)*))`. By Lemma 1 the inner sum tends to `Λ` of these `k` functions, uniformly in `h`. The terms are bounded, so we may sum over `b, b'`. By (2) the limit of the right side is

    Σ_{b,b'} β(b)β(b') θ(ρ^bζ · (ρ^{b'}ζ)*) = ‖ρ(β)ζ‖².

Take the infimum over `β ∈ B` and use (N2). ∎

## 4. The good functions

Let `G` be the set of all `f ∈ L²(X, μ)` such that for all `q_1, ..., q_{k-1} ∈ A` the averages `R_{ν_i}w` of

    w(g) = Π_{j<k} S_j^g q_j · S_k^g f        (norm at most Π‖q_j‖_∞ ‖f‖_2)

converge in `L²(X, μ)`, uniformly in `h`, to a constant function of `h`. `G` is a linear subspace. It is closed: if `f_n ∈ G` tends to `f`, the functions `w_n` tend to `w` uniformly on `Γ`, so the distances between the values `(R_{ν_i}w)(h)` and `(R_{ν_{i'}}w)(h')` tend to 0 uniformly in `h, h'`, and `L²(X, μ)` is complete. We show `G = L²(X, μ)`; this is the theorem for `k`.

For `η ∈ H^ρ` and `r = (r_1, ..., r_{k-1})`, `r_j ∈ A`, let `σ(r, η) ∈ L²(X, μ)` be the vector with

    τ(p σ(r, η)) = θ(ι_1(r_1)...ι_{k-1}(r_{k-1})ι_k(p) · η)      for all p ∈ L²(X, μ).      (3)

The right side is the inner product of `ι_1(r_1)...ι_k(p)` with `η*`, so `‖σ(r, η)‖_2 <= Π‖r_j‖_∞ ‖η‖`. We use (3) also for `η ∈ H` that are not invariant.

**4.1. Functions orthogonal to all `σ(r, η)` are good.** Let `f ∈ L²(X, μ)` with `τ(f σ(r, η)) = 0` for all `r` and all `η ∈ H^ρ`. Let `q_1, ..., q_{k-1} ∈ A`, `C = Π‖q_j‖_∞` and `ζ = ι_1(q_1)...ι_{k-1}(q_{k-1})ι_k(f) ∈ H`. By (3), `ζ` is orthogonal to `H^ρ` (this space is closed under `*`), so `Pζ = 0`. Choose `f_n ∈ A` with `‖f - f_n‖_2 -> 0`, and let `ζ_n`, `w_n` be made with `f_n` in place of `f`. By Lemma 2

    limsup_i sup_h ‖(R_{ν_i}w_n)(h)‖_2 <= ‖Pζ_n‖ = ‖P(ζ_n - ζ)‖ <= C‖f_n - f‖_2,

and `‖w(g) - w_n(g)‖_2 <= C‖f_n - f‖_2` for all `g`. So `R_{ν_i}w -> 0` uniformly.

**4.2. The functions `σ(r, η)`, `η ∈ H^ρ`, are good.** This is where the number of actions goes down.

*Equivariance.* Since `ρ^g` is unitary, multiplicative on `D`, and fixes `η`,

    τ(p · S_k^g σ(r, η)) = τ(S_k^{g^{-1}}p · σ(r, η)) = θ(Π_{j<k} ι_j(S_j^g r_j) · ι_k(p) · η).

So `S_k^g σ(r, η) = σ(S^g r, η)` with `S^g r = (S_1^g r_1, ..., S_{k-1}^g r_{k-1})`.

*Approximation.* Let `δ > 0`. Choose `η' = Σ_{t=1}^m ι_1(p_{t,1})...ι_k(p_{t,k}) ∈ D` with `‖η - η'‖ <= δ`. The functions `S_j^g r_j` have the same sup norm as `r_j`. So for **all** `g ∈ Γ` at once

    ‖S_k^g σ(r, η) - σ(S^g r, η')‖_2 <= δ Π‖r_j‖_∞.                          (4)

Let `q_1, ..., q_{k-1} ∈ A` and `w(g) = Π_{j<k} S_j^g q_j · S_k^g σ(r, η)`. By (4), `w` is uniformly within `δ Π‖q_j‖_∞‖r_j‖_∞` of `Σ_t w_t`, where

    w_t(g) = Π_{j<k} S_j^g q_j · σ(S^g r, ι_1(p_{t,1})...ι_k(p_{t,k})).

It is enough to show that each `R_{ν_i}w_t` converges uniformly to a constant. Then the distances between `(R_{ν_i}w)(h)` and `(R_{ν_{i'}}w)(h')` are in the limit at most a fixed multiple of `δ`, for every `δ > 0`, and `w` converges as in the proof that `G` is closed.

*The new system.* Fix `t` and write `p_j` for `p_{t,j}`. By (3), (2) and (1), for `p ∈ A`,

    τ(p · w_t(g)) = lim_ω Σ_b ν_i(b) τ( p · Π_{j<k} S_j^g q_j · p_k · Π_{j<k} T_(j;k]^b(p_j · S_j^g r_j) ).

`T_(j;k]^b` is made of `T_{j+1}, ..., T_k`, and `S_j^g` of `T_1, ..., T_j`. So they commute, and `T_(j;k]^b(S_j^g r_j) = S_j^g(T_(j;k]^b r_j)`. Define elements of `M` by

    m(b) = p_k Π_{j<k} T_(j;k]^b p_j,        Q_j(b) = q_j · T_(j;k]^b r_j     (1 <= j <= k-1),

and let `Γ` act on `M` by `(T̃_i^gΦ)(b) = T_i^g(Φ(b))`, `1 <= i <= k-1`. These are commuting actions on `M` that preserve `θ`. So they are commuting actions on the probability space `(Z, θ)`. Let `ṽ(g) = Π_{j<k} S̃_j^g Q_j` be the `(k-1)`-fold product of `Q_1, ..., Q_{k-1}`. The formula above says

    τ(p · w_t(g)) = θ(p · m · ṽ(g)),

where on the right `p` is the constant function with value `p`. Let `E: L²(θ) -> L²(X, μ)` be the adjoint of the isometry that sends `p` to this constant function. Then

    w_t(g) = E(m · ṽ(g))      for all g ∈ Γ.                                  (5)

By the theorem for `k-1` actions, applied to `(Z, θ)`, there is `F̃ ∈ L²(θ)` with `sup_h ‖(R_{ν_i}ṽ)(h) - F̃‖ -> 0`. `E` is a contraction and `m` is bounded. So `R_{ν_i}w_t` tends to `E(mF̃)`, uniformly in `h`. ∎

**4.3. End of the proof.** Let `V` be the closed linear span of all `σ(r, η)`, `η ∈ H^ρ`. By 4.2, `V ⊂ G`. The complex conjugate of `σ(r, η)` is `σ(r*, η*)`. So `V` is closed under conjugation, and by 4.1 its orthogonal complement is in `G`. Hence `G = L²(X, μ)`. ∎

## 5. The limit does not depend on the averaging net

Let `f_0 ∈ A` and `φ(g) = τ(f_0 u(g))`, a *`k`-fold correlation*. Let `(ν_i)` and `(ν'_l)` be two nets as in Section 0, with limits `F` and `F'`. As in (1), `φ(g^{-1})` is `f_k` integrated against a `k`-fold product for `(T_k, ..., T_1)` with the functions `f_{k-1}, ..., f_0`. By Theorem A for the net `(ν'_l)`, `Σ_g ν'_l(g)φ(g^{-1}h)` tends to a number `c'` uniformly in `h`. The two ways to compute `Σ ν'_l(g)ν_i(g')φ(g^{-1}g')` give `τ(f_0F) = c'`. For the same reason `τ(f_0F') = c'`. This holds for all `f_0 ∈ A`, so `F = F'`. ∎

## 6. Almost every path of a random walk

Let `κ` be as in Example 1, let `g_1, g_2, ...` be independent with law `κ`, and `X_n = g_1g_2...g_n`.

**Theorem B.** For all commuting actions and `f_1, ..., f_k ∈ A`, almost surely, for all `h ∈ Γ`, `N^{-1} Σ_{n=1}^N u(hX_n) -> F` in `L²(X, μ)`, with the `F` of Theorem A.

*Proof.* Fix `h` and `m`. The conditional expectation of `u(hX_{n+m})` given `g_1, ..., g_n` is `(R_{κ^{*m}}u)(hX_n)`. For `n` in one residue class mod `m` the differences `d_n = u(hX_{n+m}) - (R_{κ^{*m}}u)(hX_n)` are bounded martingale differences in a separable Hilbert space (`u` has countably many values). So `Σ_n d_n/n` converges almost surely, and by Kronecker's lemma `N^{-1}Σ_{n<=N} d_n -> 0`. A shift of `n` by `m` changes the averages by `O(m/N)`. Take the mean over `m = 1, ..., K`: almost surely

    ‖N^{-1}Σ_{n<=N} u(hX_n) - N^{-1}Σ_{n<=N} (R_{ν_K}u)(hX_n)‖_2 -> 0      for every K.

By Theorem A the second average is within `sup_x ‖(R_{ν_K}u)(x) - F‖_2` of `F`, and this tends to 0 for `K -> ∞`. There are countably many `h` and `K`. ∎

## 7. The algebra of all correlations and its only mean

Let `C_k(Γ)` be the set of all `k`-fold correlations `φ(g) = τ(f_0 Π_{j=1}^k S_j^g f_j)`, for all probability spaces, commuting actions and bounded functions.

**Theorem C.** `C_k(Γ)` is an algebra of bounded functions on `Γ`. It contains the constants and is closed under complex conjugation, inversion `g -> g^{-1}`, and left and right translations. `C_k(Γ) ⊂ C_{k+1}(Γ)`. On the uniform closure `C(Γ)` of the union of all `C_k(Γ)` there is exactly one left invariant mean and exactly one right invariant mean, and they are the same.

*Proof.* Products: take the product of the two spaces, the product actions, and the functions `f_j ⊗ f'_j`. Sums: take the disjoint union with weights 1/2, and `2f_0`, `2f'_0`. Inversion: (1). Right translations: replace `f_j` by `S_j^b f_j`. Left translations: use inversion and right translations. `C_k ⊂ C_{k+1}`: let `T_{k+1}` be trivial and `f_{k+1} = 1`. Let `φ ∈ C_k(Γ)` and `ν_i` as in Example 1. Then `Σ_g ν_i(g)φ(hg)` tends to a constant `c` uniformly in `h`. A right invariant mean has the same value on `φ` and on this average, so its value is `c`. In the same way a left invariant mean has the value `c' = lim Σ_g ν_i(g)φ(g^{-1}h)`, and `c = c'` as in Section 5. So `φ -> c` is linear, positive, and invariant from both sides. It extends to the closure by continuity. ∎

In other words, the spectrum of `C(Γ)` is a compact space in which the image of `Γ` is dense, on which `Γ` acts from the left and from the right, and which has only one probability measure that is invariant from the left, and only one that is invariant from the right; they are equal. For `k = 1` the uniform closure of `C_1(Γ)` contains the coefficients of all unitary representations, and the mean is the known one on weakly almost periodic functions.

*Uniform on one side only.* In general there is no `ν` with `Σ_g ν(g)φ(hgh')` close to a constant for all `h` and `h'` at once. Let `Γ` be the group of permutations of the natural numbers that move finitely many points, acting on `{0,1}^N` with the product of fair coins, and let `φ(g)` be the measure of `{x_1 = x_{g1} = 1}`. It is 1/2 if `g1 = 1` and 1/4 otherwise. For finitely supported `ν` choose `n > 1` outside the finitely many points moved by the support of `ν`, and `h' = h^{-1} = (1 n)`. Then `hgh'` fixes 1 for every `g` in the support, and the sum is 1/2. For the same `n`, `h = 1` and `h' = (1 n)`, the permutation `gh'` sends 1 to `n` for every `g` in the support, and the sum is 1/4. So both values occur for every finitely supported `ν`.

## 8. Weak mixing

An action is *weakly mixing* if its unitary representation on the functions with integral 0 has no invariant subspace of finite dimension except 0. The following is the version for averages of Theorem 5.1 of Bergelson and McCutcheon (2007).

**Theorem D.** Suppose that `T_(i;j]` is weakly mixing for all `0 <= i < j <= k`. Then `F = τ(f_1)τ(f_2)...τ(f_k)`.

*Proof.* Induction on `k`. For `f_k = 1` this is the claim for `(T_1, ..., T_{k-1})`. So let `τ(f_k) = 0`. The proof of Lemma 1 and the claim for `(T_2, ..., T_k)` give `Λ(p_1, ..., p_k) = Πτ(p_j)`. By (2), `H = L²(X, μ)^{⊗k}` and `ρ^g = S_1^g ⊗ ... ⊗ S_k^g`. The representation `S_k` on the functions with integral 0 is weakly mixing, so its tensor product with any other representation has no invariant vectors except 0. So `Pζ = 0`, and Lemma 2 gives `F = 0`. ∎
