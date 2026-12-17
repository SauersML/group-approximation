---
rg: 2
id: infinite-powers-reappear-in-almost-invariant-parts-proof
kind: route
title: Copies of a process are taken from fresh coordinates; certificates are found in each factor of an inverse limit; and a bad almost invariant part of a ground state could be replaced at a gain
target: infinite-powers-reappear-in-almost-invariant-parts
requires: [jewett-krieger-fails-for-free-groups, uniquely-ergodic-models-along-groups-with-gap]
---
Notation: `(gf)(x) = f(g^{-1}x)`; `E_A(f)` is the mean of `f` over a set `A` of positive measure. Sets `A_n` of positive measure are *asymptotically invariant* if `μ(gA_n Δ A_n)/μ(A_n) → 0` for every `g ∈ G`. For a map `ζ: X → Q` let `ζ^G(x) = (ζ(g^{-1}x))_g ∈ Q^G`, and for a continuous function `p` on `Q^G` let `p(ζ) = p∘ζ^G`. `X` reappears in its almost invariant parts if for every process `ζ` with values in a compact metric space `Q` and all asymptotically invariant `A_n` there are maps `γ_n: X → Q` with `E_{A_n}(p(γ_n)) → ∫p(ζ) dμ` for every continuous `p`. (The definition with finite partitions gives this if one divides `Q` into small pieces, because the continuous functions that depend on finitely many coordinates are dense.)

## 1. Theorem 1 and Corollary 2

**Proof of Theorem 1.** Let `A_n` be any sets of positive measure, and let `ζ` be a process. Since `σ_k` commutes with `G`, `p(ζ∘σ_k) = p(ζ)∘σ_k` for every continuous `p`. By assumption `E_{A_n}(h∘σ_k) → ∫h dμ` as `k → ∞`, for every fixed `n` and every `h ∈ L^∞(X)`. Let `p_1, p_2, ...` be dense in the space of continuous functions on `Q^G`. Choose `k(n)` with `|E_{A_n}(p_i(ζ)∘σ_{k(n)}) − ∫p_i(ζ) dμ| ≤ 1/n` for `i ≤ n`, and let `γ_n = ζ∘σ_{k(n)}`.

*Powers.* Let `X_0` be weakly mixing. Then all finite powers are ergodic, and so is `X = X_0^ℕ`, because the conditional expectation of an invariant function onto the first `r` coordinates is invariant. The maps `σ_k(x_1, x_2, ...) = (x_{k+1}, x_{k+2}, ...)` preserve the measure and commute with `G`. If `A` depends on the first `r` coordinates only, then `μ(A ∩ σ_k^{-1}B) = μ(A)μ(B)` for `k ≥ r`. Every set is a limit of such `A`.

*Commuting actions.* If a countable group `C` acts weakly mixingly, there are `c_k ∈ C` with `⟨c_kf, h⟩ → 0` for all `f, h ∈ L²(X)` with mean 0. Let `σ_k` be the action of `c_k^{-1}`. ∎

**Proof of Corollary 2.** Let `X_0` be a weakly mixing action of `G`. By Theorem 1 the ergodic action `X_0^ℕ` reappears. By the theorem of `uniquely-ergodic-models-along-groups-with-gap` it has a uniquely ergodic model. `X_0` is its factor, by the first coordinate.

For the example let `H = ∪ H_n` be the locally finite group in Section 6 of the proof page of `jewett-krieger-fails-for-free-groups`, acting on `X_0 = [0,1)`: `H_n` consists of all permutations of the `2^n` dyadic intervals of length `2^{-n}` that fix the first interval. It is shown there that `X_0` has no uniquely ergodic model. Every power `X_0^r` is ergodic: let `f ∈ L²(X_0^r)` be invariant, and let `f_n` be its conditional expectation onto the functions that are constant on products of `r` dyadic intervals of length `2^{-n}`. It is invariant under `H_n`. `H_n` permutes the `r`-tuples of different intervals, none of which is the first one, transitively. So `f_n` is constant on their union, whose measure tends to 1. Hence `f` is constant. So `X_0` is weakly mixing, and `X_0^ℕ` has a model. ∎

**The action `X_F` is weakly mixing.** Let `X_F = ∪ K_n` be the action of the free group on `a, b` in Section 8 of the same page. We show that every power `X_F^r` is ergodic. On each box `K_{n_1} × ... × K_{n_r}` the generator `a` acts by a matrix on a torus, and the argument (2) in that section, applied to vectors in `Z^{4r}`, shows that it is ergodic. So an invariant set is, up to null sets, a union of boxes. Let `n_1 ≥ 0`. In the box `K_{n_1+1} × K_{n_2} × ... × K_{n_r}` the set of points whose first coordinate lies in `Q_{n_1+1}` and whose other coordinates lie outside of the sets `P_n ∪ Q_n` has positive measure, because the arcs `J_n` are nonempty and disjoint. `T^b` maps it into `K_{n_1} × K_{n_2} × ... × K_{n_r}`. So the two boxes both belong to the invariant set or both do not. The same holds for the other coordinates. So the invariant set is null or conull.

## 2. Theorem 3

**Proof.** We regard `L^∞(X_i)` as a subalgebra of `L^∞(X)`. The union of these algebras is dense in `L²(X)`. Let `h ∈ L^∞(X_i)` be real. By the part *Certificates* in Section 5 of the proof page of `jewett-krieger-fails-for-free-groups`, applied to `X_i`, for every `n` there are finitely many real `k_q ∈ L^∞(X_i)` and `g_q ∈ G` with `||h − ∫h − Σ_q (k_q − g_qk_q)||_∞ ≤ 1/n`. As there, we find a countable set of real functions in `∪ L^∞(X_i)` that is dense in the real part of `L²(X)`, invariant under `G`, closed under polynomials with rational coefficients, and that contains such functions `k_q` for each of its elements `h` and each `n`. Its complex norm closure is a separable invariant C*-algebra `A = C(Y)`. An invariant probability measure `ν` on `Y` satisfies `ν(h) = ∫h` for all `h` in the countable set, so there is only one. As `A` is dense in `L²(X)`, `(Y,ν)` is isomorphic to `X`. ∎

**The example.** Let `F` be the free group on `a, b` and `|g|` the word length. For `0 < r < 1` the function `r^{|g|}` is positive definite (U. Haagerup, 1979). Let `1/2 ≤ r_1 < r_2 < ...` with `r_j → 1`, and let `π_j` be an orthogonal representation of `F` on a real Hilbert space with a cyclic unit vector `ξ_j` and `⟨gξ_j, ξ_j⟩ = r_j^{|g|}`. Let `X_n` be the Gaussian action given by `π_1 ⊕ ... ⊕ π_n`, and `X` the one given by the sum of all `π_j`. So `X` is the inverse limit of the `X_n`.

*`X_n` has spectral gap.* Let `D = (a + a^{-1} + b + b^{-1})/4`. The functions in `L²(X_n)` with mean 0 form a subrepresentation of the sum over `k ≥ 1` of the complex tensor powers of `π_1 ⊕ ... ⊕ π_n`. Let `v` be a linear combination of tensors `g_1ξ_{j_1} ⊗ ... ⊗ g_kξ_{j_k}` with `k ≥ 1`. Then `|⟨gv, v⟩| ≤ C r^{|g|}` with `r = r_n` and a number `C` that depends on `v`. So `⟨D^{2l}v, v⟩ ≤ C E(r^{|W_{2l}|})`, where `W_l` is the simple random walk on `F`. If `W_l ≠ 1`, then `|W_{l+1}| = |W_l| + 1` with probability 3/4, and `|W_{l+1}| = |W_l| − 1` otherwise. So `E(r^{|W_l|}) ≤ ρ^l`, where `ρ` is the larger one of `r` and `(3r + r^{-1})/4`. Both are less than 1, because `1/3 < r < 1`. So the spectral measure of `v` with respect to `D` lives on `[−ρ, ρ]`. Such `v` are dense, so `||Df|| ≤ ρ||f||` for all `f` with mean 0. This is spectral gap, and `X_n` is ergodic.

*`X` has no spectral gap,* because `ξ_j` is a function on `X` with mean 0 and norm 1, and `⟨sξ_j, ξ_j⟩ = r_j → 1` for each generator `s`.

*`X` is essentially free.* Let `g ≠ 1`. At a point that is fixed by `g^{-1}`, `gξ_1 − ξ_1 = 0`. This is a Gaussian variable with variance `2 − 2r_1^{|g|} > 0`, so it vanishes only on a null set. ∎

## 3. Theorem 4

**Proof of (a).** Let `M` be the set of invariant probability measures on `Q^G`. For an invariant mean `m` let `ζ(m) ∈ M` be the measure with `∫p dζ(m) = m(p(ζ))` for continuous `p`. So `ζ(μ) = λ_0`. We may subtract a constant from `φ` and assume `∫φ dλ_0 = 0`. Then `∫φ dλ > 0` for all other `λ ∈ M`.

Suppose that `ζ(m) ≠ λ_0`, so `c = m(φ(ζ)) > 0`. As in Step 3 of Section 7 of the proof page of `jewett-krieger-fails-for-free-groups` there are asymptotically invariant sets `A_n` with `E_{A_n}(φ(ζ)) ≥ c/2`. Since `X` reappears, there are `γ_n: X → Q` with `E_{A_n}(φ(γ_n)) → ∫φ(ζ) dμ = 0`. Let `η_n` be `γ_n` on `A_n` and `ζ` outside of `A_n`. The law of `η_n` under `μ` lies in `M`, so

`∫φ(η_n) dμ ≥ 0 = ∫φ(ζ) dμ`.  (1)

We compare the two sides. Let `φ = Σ_j p_j` with the sets `F_j`. Let `x ∈ X`. If all points `g^{-1}x`, `g ∈ F_j`, lie in `A_n`, then `p_j(η_n)(x) = p_j(γ_n)(x)`. If none of them lies in `A_n`, then `p_j(η_n)(x) = p_j(ζ)(x)`. The set `B_{j,n}` of all `x ∈ A_n` for which the first condition fails and all `x ∉ A_n` for which the second one fails is contained in the union of the sets `gA_n Δ A_n`, `g ∈ F_j`. So `μ(B_{j,n}) ≤ 2|F_j| μ(A_n)` for all `n`, and `μ(B_{j,n})/μ(A_n) → 0` for every `j`. Hence

`|∫φ(η_n) dμ − ∫φ(ζ) dμ − μ(A_n)(E_{A_n}(φ(γ_n)) − E_{A_n}(φ(ζ)))| ≤ Σ_j 2 ||p_j||_∞ μ(B_{j,n})`.

Divided by `μ(A_n)`, the right side is at most `Σ_j 4 |F_j| ||p_j||_∞ < ∞`, and every single term tends to 0. So the right side is `o(μ(A_n))`. With (1) we get `0 ≤ μ(A_n)(−c/2 + o(1))`, a contradiction. So `ζ(m) = λ_0`. ∎

**Proof of (b).** Let `Y` be a uniquely ergodic model with the measure `ν`, let `ζ: X → Y` be the isomorphism, and `Q = Y` with a metric `ρ ≤ 1`. The map `y ↦ (g^{-1}y)_g` is an equivariant homeomorphism of `Y` onto a closed invariant set `Z ⊂ Q^G`. So `Z` carries only one invariant probability measure, the law `λ_0` of `ζ`. Let `g_1, g_2, ...` be the elements of `G`, `d(q,q') = Σ_j 4^{-j} ρ(q_{g_j}, q'_{g_j})`, and let `φ(q)` be the distance `d` of `q` from `Z`. Then `∫φ dλ ≥ 0` for all `λ ∈ M`, with equality if and only if `λ(Z) = 1`, that is, `λ = λ_0`.

`φ` is regular: fix a point `y_0 ∈ Y`. Let `F_j = {g_1, ..., g_j}`, and let `φ_j(q)` be the value of `φ` at the point that is equal to `q` on `F_j` and to `y_0` at all other coordinates. Then `||φ − φ_j||_∞ ≤ 4^{-j}`. So `φ = φ_1 + Σ_{j ≥ 2} (φ_j − φ_{j−1})`, where `φ_j − φ_{j−1}` depends only on the coordinates in `F_j` and has norm at most `2 · 4^{-(j−1)}`. The sum of the numbers `2j · 4^{-(j−1)}` is finite. If `G` is finite, the claim is trivial. ∎
