---
rg: 2
id: uniquely-ergodic-models-along-groups-with-gap-proof
kind: route
title: Averages over the subgroups G_i are kept under control step by step, by a variational principle on the maps that already satisfy the earlier conditions
target: uniquely-ergodic-models-along-groups-with-gap
requires: [jewett-krieger-fails-for-free-groups]
---
Notation: `(gf)(x) = f(g^{-1}x)`; `E_A(f)` is the mean of `f` over a set `A` of positive measure; `||·||_1`, `||·||_∞` are norms on `X`. All functions are real. `E_i` is the conditional expectation onto the `G_i`-invariant functions. Sets `A_n` of positive measure are *asymptotically invariant* if `μ(gA_n Δ A_n)/μ(A_n) → 0` for every `g ∈ G`.

That a model implies reappearance is Theorem 2 of `jewett-krieger-fails-for-free-groups`, proved in Section 1 of its proof page for all countable groups. We prove the converse. Let `X` be ergodic with (1), and suppose that it reappears.

## 1. Four facts

**Fact 1.** `||f − E_i f||_1 ≤ C_i Σ_{s ∈ S_i} ||sf − f||_1` for all `f ∈ L¹(X)`, with `C_i = 2/c_i`.

*Proof.* Let `f = 1_A` and `p = E_i f`. The conditional expectations of `|1_A − p|` and `(1_A − p)²` are `2p(1−p)` and `p(1−p)`. So `||f − E_i f||_1 = 2||f − E_i f||²`, and (1) gives the claim, because `||sf − f||² = ||sf − f||_1` here. If `f ≥ 0`, integrate this over the sets `{f > t}`, `t > 0`. In general use the positive and the negative part of `f`, since `|sf − f| = |sf^+ − f^+| + |sf^- − f^-|`. ∎

**Fact 2.** If `A_n` are asymptotically invariant and `i` is fixed, there are `G_i`-invariant sets `A'_n` with `μ(A_n Δ A'_n)/μ(A_n) → 0`. They are asymptotically invariant too.

*Proof.* Let `A'_n = {E_i 1_{A_n} > 1/2}`. Then `|1_{A_n} − 1_{A'_n}| ≤ 2|1_{A_n} − E_i 1_{A_n}|`. Use Fact 1. ∎

**Fact 3.** Let `h ∈ L^∞(X)`, `c` a number and `|E_i h − c| ≤ ε`. Then there are functions `k_s`, `s ∈ S_i`, with `|k_s| ≤ C_i ||h − E_i h||_∞` and `|h − c − Σ_s (k_s − sk_s)| ≤ ε`. The same holds on a `G_i`-invariant subset of `X` in place of `X`.

*Proof.* Let `h_0 = h − E_i h`. For `f ∈ L¹(X)`, `|∫ f h_0| = |∫ (f − E_i f) h_0| ≤ ||h_0||_∞ C_i Σ_s ||s^{-1}f − f||_1`, by Fact 1 and `||s^{-1}f − f||_1 = ||sf − f||_1`. So `(s^{-1}f − f)_s ↦ −∫ f h_0` is a well-defined bounded functional on a subspace of `L¹(X)^{S_i}`. By the Hahn–Banach theorem there are `k_s` with the stated bound and `−∫ f h_0 = Σ_s ∫ (s^{-1}f − f) k_s = Σ_s ∫ f (sk_s − k_s)` for all `f`. So `h_0 = Σ_s (k_s − sk_s)`. On an invariant subset apply this to `h` times its indicator function. ∎

**Fact 4.** Let `h ∈ L^∞(X)`, and suppose that `|m(h) − c| < ε` for every invariant mean `m` on `L^∞(X)`. Then `|E_i h − c| < ε` almost everywhere for all large `i`.

*Proof.* Otherwise, up to a change of sign, `N_i = {E_i h ≥ c + ε}` has positive measure for infinitely many `i`. `N_i` is invariant under `G_i`, so these sets are asymptotically invariant. We have `E_{N_i}(h) ≥ c + ε`. A limit of the means `E_{N_i}` along an ultrafilter is an invariant mean with `m(h) ≥ c + ε`. ∎

## 2. Conditions that can be kept

A *process* is a measurable map `ζ = (ζ^1, ..., ζ^d): X → R^d` with values in a fixed bounded box. The distance of two processes is the sum of the `L¹` distances of the coordinates. A *polynomial* `p` is a real polynomial in finitely many of the functions `gζ^r`; the finite set of these `g` is its *window*. The value `p(ζ)` is a bounded function on `X`, and it depends continuously on `ζ` in `L¹`.

We will construct processes `ζ_0, ζ_1, ...` with more and more coordinates. In step `l ≥ 1` a *condition of level `l`* is added. It consists of an index `i_l`, with `i_1 < i_2 < ...`, a number `ε_l = 2^{-l}`, finitely many polynomials `p_1, ..., p_l` whose windows lie in `G_{i_l}`, numbers `c_{l,q}`, and new coordinates `k_{l,q,s}` for `q ≤ l` and `s ∈ S_{i_l}`, with values in `[−κ_l, κ_l]`. The polynomials `p_1, ..., p_l` do not use the new coordinates of level `l` or of later levels. For `θ > 0` the condition with factor `θ` is

`| p_q(ζ) − c_{l,q} − Σ_{s ∈ S_{i_l}} (k_{l,q,s} − sk_{l,q,s}) | ≤ θ ε_l`  almost everywhere, for `q ≤ l`.  (2)

It has three properties.
- *(Closed.)* It is preserved under limits of processes.
- *(Local.)* Whether it holds at `x` depends only on the values of `ζ` on `G_{i_l}x`. So if `A` is a set that is invariant under `G_{i_l}`, and two processes satisfy it, then so does the process that is equal to the first one on `A` and to the second one outside. For this it is enough that the first one is defined, and satisfies the condition, on `A`.
- *(Mean.)* It implies `|E_{i_l}(p_q(ζ)) − c_{l,q}| ≤ θ ε_l`.

The number `κ_l` is chosen with `κ_l ≥ C_{i_l} · 2 sup |p_q|` for `q ≤ l`, where the supremum is over all points of the box. So the functions `k_s` of Fact 3 for `h = p_q(ζ)` always have values in `[−κ_l, κ_l]`.

## 3. Copies that satisfy the conditions

**Lemma.** Let `ζ` be a process that satisfies the conditions of the levels `1, ..., j` with factor `θ`, and let `θ' > θ`. Let `A_n` be asymptotically invariant sets that are invariant under `G_{i_j}`. Then for all large `n` there are processes `γ_n` on `A_n` that satisfy these conditions with factor `θ'` on `A_n`, such that `E_{A_n}(p(γ_n)) → ∫ p(ζ) dμ` for every polynomial `p`.

*Proof.* Approximate `ζ` by processes with finitely many values. Since `X` reappears, there are processes `γ_n` on `A_n` with `E_{A_n}(p(γ_n)) → ∫ p(ζ)` for every polynomial `p`. (Put `γ_n = ζ` outside of `A_n`. This matters only for windows that leave `A_n`, on a share of `A_n` that tends to 0.) The same limit then holds for continuous functions of finitely many coordinates `gζ^r`. Let `v_l(ζ)` be the maximum over `q ≤ l` of the positive part of the left side of (2) minus `θε_l`. Then `E_{A_n}(v_l(γ_n)) → ∫ v_l(ζ) = 0` for `l ≤ j`.  (3)

We now change `γ_n` for `l = 1, 2, ..., j`, one level after the other, so that the mean change over `A_n` tends to 0. Then (3) and the limits for polynomials stay true. After step `l` the conditions of the levels `1, ..., l` hold on `A_n` with a factor `θ_l`, where `θ < θ_1 < ... < θ_j = θ'`. Let steps `1, ..., l−1` be done. The numbers `δ` and `σ` below are chosen first, and only the shares of the exceptional sets depend on `n`.

*First change.* Let `N_n = {x ∈ A_n : E_{i_l}(v_l(γ_n)) > δ}`. This set is invariant under `G_{i_l}`, and its share in `A_n` tends to 0 by (3). Replace `γ_n` by `ζ` on `N_n`. The levels below `l` are still satisfied, because `N_n` is invariant under their groups too. By (2), `|E_{i_l}(p_q(γ_n)) − c_{l,q}| ≤ θε_l + δ` now holds on all of `A_n`.

*Second change.* By Fact 3, on `A_n`, there are functions `k*_{q,s}` with values in `[−κ_l, κ_l]` for which (2) holds with the bound `θε_l + δ`, for the present `γ_n`. Let `N'_n` be the set of all `x ∈ A_n` with `v_l(γ_n)(x) > δ`. Its share in `A_n` tends to 0. Let `σ > 0` and `χ(x) = max(0, 1 − σ·dist(x, N'_n))`, where `dist` is the distance in the graph on `X` with the edges `{x, sx}`, `s ∈ S_{i_l}`. Then `χ = 1` on `N'_n`, `|χ − sχ| ≤ σ`, and `E_{A_n}(χ) → 0` for fixed `σ`, because every point has at most `(2|S_{i_l}| + 1)^{1/σ + 1}` points at distance at most `1/σ`. Replace the coordinates `k = k_{l,q,s}` of `γ_n` by `k' = k + χu` with `u = k*_{q,s} − k`. These values lie in `[−κ_l, κ_l]`. Since

`k' − sk' = (1 − χ)(k − sk) + χ(k* − sk*) + (χ − sχ) su`,

the left side of (2) is at most `(1 − χ)a + χb + 2κ_l |S_{i_l}| σ`, where `a` and `b` are the left sides for `k` and `k*`. We have `b ≤ θε_l + δ` everywhere and `a ≤ θε_l + δ` outside of `N'_n`, and `χ = 1` on `N'_n`. So (2) holds with the bound `θε_l + δ + 2κ_l|S_{i_l}|σ`. For small `δ` and `σ` this is at most `θ_l ε_l`. The levels below `l` do not contain the coordinates that were changed. ∎

## 4. One step

Let `ζ` be a process with `d` coordinates that satisfies the conditions of the levels `1, ..., j` with factor `θ`. Let `θ' > θ`, `ε > 0`, let `p_1, ..., p_{j+1}` be polynomials, and let `c_q = ∫ p_q(ζ) dμ`.

**Proposition.** There is a process `η` with distance at most `ε` from `ζ` that satisfies the conditions of the levels `1, ..., j` with factor `θ'`, such that `|m(p_q(η)) − c_q| < ε` for all `q ≤ j+1` and every invariant mean `m` on `L^∞(X)`.

*Proof.* We follow Section 7 of the proof page of `jewett-krieger-fails-for-free-groups`. Let `Ω = Q^G`, where `Q` is the box, and let `M` be the set of invariant probability measures on `Ω`. The law `λ_0` of `x ↦ (ζ(g^{-1}x))_g` is an extreme point of `M`, because `X` is ergodic. Let `U ⊂ M` be the set of all laws for which the integrals of `p_1, ..., p_{j+1}` differ from `c_1, ..., c_{j+1}` by less than `ε`. Let `D` be the largest side length of the box, and let `0 < τ ≤ 1/10` with `8dDτ ≤ ε`. By Step 1 there (which uses only that `λ_0` is extreme), and since continuous functions on `Ω` are uniform limits of polynomials, there is a polynomial `ψ` with `∫ψ dλ ≥ −τ` for `λ ∈ M`, `∫ψ dλ_0 ≤ τ`, and `∫ψ dλ ≥ 1 − τ` for `λ ∈ M \ U`.

Let `𝒟` be the set of all processes with `d` coordinates that satisfy the conditions of the levels `1, ..., j` with factor `θ'`. It is a complete metric space, and it contains `ζ`. The function `Ψ(η) = ∫ ψ(η) dμ` is continuous on it, `Ψ ≥ −τ` and `Ψ(ζ) ≤ τ`. By Ekeland's variational principle there is an `η ∈ 𝒟` with distance at most `8dDτ` from `ζ` and

`Ψ(η) ≤ Ψ(η') + dist(η, η')/(4dD)`  for all `η' ∈ 𝒟`.  (4)

Suppose that `m` is an invariant mean for which the conclusion fails. Then the law of `η` under `m` is in `M \ U`, so `m(ψ(η)) ≥ 1 − τ`. As in Step 3 there, we get asymptotically invariant sets `A_n` with `E_{A_n}(ψ(η)) ≥ 1 − 3τ`. By Fact 2 we may assume that they are invariant under `G_{i_j}`, with `1 − 4τ` in place of `1 − 3τ`. (For `j = 0` nothing is needed.) Let `γ_n` be the processes of the Lemma for `ζ`. Then `E_{A_n}(ψ(γ_n)) ≤ 2τ` for large `n`. Let `η'` be equal to `γ_n` on `A_n` and to `η` outside. Since `A_n` is invariant under `G_{i_1} ⊂ ... ⊂ G_{i_j}`, `η' ∈ 𝒟`. The functions `ψ(η')` and `ψ(γ_n)` or `ψ(η)` agree at all points whose window lies on one side of `A_n`. So

`Ψ(η') − Ψ(η) ≤ μ(A_n)(2τ − (1 − 4τ) + o(1))`,

while the distance of `η` and `η'` is at most `dD μ(A_n)`. So (4) gives `1 − 6τ ≤ 1/4 + o(1)`, which is false for `τ ≤ 1/10`. ∎

## 5. The construction

Choose a sequence `a_1, a_2, ...` of functions `X → [0,1]` that contains each member of a dense sequence infinitely often (dense in `L¹` among all such functions). List all polynomials with rational coefficients in the coordinates of the construction as `p_1, p_2, ...`; the list is made along the way, since the number of new coordinates of level `l` depends on `S_{i_l}`. We arrange it so that `p_l` uses only coordinates that exist before the coordinates of level `l` are added. Let `θ_0 = 1 < θ_1 < θ_2 < ... < 2`.

Let `ζ_{l−1}` be constructed, with the conditions of the levels `1, ..., l−1` and factor `θ_{l−1}`. Add the coordinate `a_l`. Apply the Proposition with `θ' = θ_l`, `ε = ε_l/2` and the polynomials `p_1, ..., p_l`. We get a process `η` and numbers `c_{l,q}`. By Fact 4 there is an `i_l > i_{l−1}` such that `G_{i_l}` contains the windows of `p_1, ..., p_l` and `|E_{i_l}(p_q(η)) − c_{l,q}| ≤ ε_l` for `q ≤ l`. By Fact 3 there are functions `k_{l,q,s}` with values in `[−κ_l, κ_l]` for which (2) holds with factor 1. Add them as new coordinates. This is `ζ_l`.

Each coordinate changes in step `l` by at most `ε_l/2` in `L¹`. So each coordinate converges. Let `ζ_∞` be the limit, a process with countably many coordinates. By closedness it satisfies the conditions of all levels with factor 2. The coordinate that started as `a_l` has distance at most `2^{-l}` from `a_l` in the limit. Since each member of the dense sequence occurs infinitely often, the coordinates of `ζ_∞` are dense in the set of all functions `X → [0,1]`, in `L¹`.

**The model.** Let `𝒜` be the norm closed algebra generated by 1 and all functions `gζ_∞^r` with complex coefficients. It is a separable `G`-invariant C*-algebra in `L^∞(X)`, and it is dense in `L²(X)`. So `𝒜 = C(Y)` for a compact metric space `Y` with a continuous action of `G`, and the integral gives an invariant measure `ν` such that `(Y,ν)` is isomorphic to `X`. The functions in (2) are in `𝒜`. So (2) holds on `Y` everywhere, because `ν` has full support. Let `ν'` be any invariant probability measure on `Y`. Integrating (2), we get `|∫ p_q dν' − c_{l,q}| ≤ 2ε_l` for all `l ≥ q`, and the same for `ν`. So `|∫ p_q dν' − ∫ p_q dν| ≤ 4ε_l` for all `l ≥ q`, hence these integrals are equal. The polynomials with rational coefficients are dense in the real part of `𝒜`. So `ν' = ν`. ∎

## 6. Property (T)

Let `G_i` have property (T), with a finite set `S_i ⊂ G_i` and `c_i > 0` such that `Σ_{s ∈ S_i} ||sξ − ξ||² ≥ c_i ||ξ||²` for every unitary representation of `G_i` without invariant vectors and every vector `ξ` in it. Apply this to the orthogonal complement of the `G_i`-invariant functions in `L²(X)`. This is (1). For a finite group one can take `S_i = G_i`. The groups `SL_n(Z[1/m])` with `n ≥ 3` have property (T), because they are lattices in products of groups `SL_n` over `R` and over the fields `Q_p` with `p` dividing `m` (Kazhdan).

## 7. Direct sums

**Proof of the Corollary.** We may pass to a subsequence of the `G_i`, so that the hypothesis holds for all `i`. Let `A_n` be asymptotically invariant, `α: X → K` with `K` finite, `F ⊂ G` finite and `ε > 0`. Choose `i` with `F ⊂ G_i`. By Fact 2 we may assume that every `A_n` is invariant under `G_i`. Let `π: X → X_i` be the factor given by the `G_i`-invariant sets, with measure `μ_i`. So `A_n = π^{-1}(B_n)`. The centralizer `C` of `G_i` acts on `X_i`, and since `G_i` acts trivially there and `G` is generated by `G_i` and `C`, this action of `C` is ergodic.

*First case: `X_i` has no atoms.* For `w ∈ K^F` let `Φ_w(ω)` be the conditional probability of `{α^F = w}` over `ω ∈ X_i`. Divide `X_i` into finitely many sets `D_1, ..., D_r` of positive measure on which all `Φ_w` vary by at most `ε/2`. Divide `B_n` into sets `B_{n,1}, ..., B_{n,r}` with `μ_i(B_{n,j}) = μ_i(D_j) μ_i(B_n)`. Since `C` is countable and ergodic, almost every orbit of `C` meets every `D_j`. So there is a measurable `c: B_n → C` with `c(ω)ω ∈ D_j` for almost all `ω ∈ B_{n,j}`. Let `γ(x) = α(c(π(x))x)` for `x ∈ A_n`. For `g ∈ G_i` we have `π(g^{-1}x) = π(x)`, and `c(π(x))` commutes with `g`. So `γ^F(x) = α^F(c(π(x))x)`. The element `c(ω)` maps the conditional measure over `ω` to the one over `c(ω)ω`. So the conditional probability of `{γ^F = w}` over `ω` is `Φ_w(c(ω)ω)`. For `ω ∈ B_{n,j}` it differs from the mean of `Φ_w` over `D_j` by at most `ε/2`. Hence the share of `{γ^F = w}` in `A_n` differs from `Σ_j ∫_{D_j} Φ_w dμ_i = μ{α^F = w}` by at most `ε/2`.

*Second case: `X_i` has an atom.* Since `C` is ergodic, `X_i` is finite up to measure zero. For `l ≥ i` the space `X_l` is a factor of `X_i`, so it is finite too, and a set that is invariant under all `G_l` is null or conull. Hence `X_l` is a single point for some `l`. So `G_l` is ergodic with (1), and by Fact 2 `μ(A_n) → 1`. Then `γ = α` has the required property for large `n`. ∎
