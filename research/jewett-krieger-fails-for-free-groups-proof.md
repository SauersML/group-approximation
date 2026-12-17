---
rg: 2
id: jewett-krieger-fails-for-free-groups-proof
kind: route
title: Copies of a Bernoulli shift, linked by very small changes, are ergodic without spectral gap, and a uniquely ergodic model would inherit the gap of the shift
target: jewett-krieger-fails-for-free-groups
requires: []
---
`G` is a countable group and `X` a standard space with a probability measure `μ` that `G` preserves. For a function `f` on `X` let `(gf)(x) = f(g^{-1}x)`. Norms without index are those of `L²`. For a set `A` of positive measure, `E_A(f) = μ(A)^{-1} ∫_A f dμ`.

Sets `A_n ⊂ X` of positive measure are *asymptotically invariant* if `μ(gA_n Δ A_n)/μ(A_n) → 0` for every `g ∈ G`.

## 1. What a uniquely ergodic model must do

**Lemma 1.** Let `A_n` be asymptotically invariant, and let `π: X → Y` be a factor map onto `(Y,ν)`, where `Y` is a compact Hausdorff space with a continuous action and `ν` is its only invariant regular Borel probability measure. Then `E_{A_n}(f∘π) → ∫ f dν` for every continuous `f` on `Y`. (If `Y` is not metrizable there may be no map `π`. Then `f∘π` means the image of `f` under the embedding of `C(Y)` in `L^∞(X)`, here and below.)

*Proof.* Let `ω` be a free ultrafilter on the natural numbers and `m(h) = lim_ω E_{A_n}(h)` for `h ∈ L^∞(X)`. This is a positive functional with `m(1) = 1`. We have `∫_{A} gh dμ = ∫_{g^{-1}A} h dμ`, so

`|E_{A_n}(gh) − E_{A_n}(h)| ≤ ||h||_∞ μ(g^{-1}A_n Δ A_n)/μ(A_n) → 0`,

and `m` is invariant. So `f ↦ m(f∘π)` is given by an invariant regular probability measure on `Y`, and this measure is `ν`. Hence `lim_ω E_{A_n}(f∘π) = ∫ f dν` for every `ω`. ∎

**Proof of Theorem 2.** Let `Y = X` as measure spaces, so that `C(Y)` is a dense subspace of `L¹(X)`. Let `α: X → K`, `F` and `ε` be given, let `P_i = {α = i}` for `i ∈ K`, and let `δ > 0`.

*Continuous functions near the partition.* There are continuous `f_i ≥ 0` with `Σ f_i = 1` and `||f_i − 1_{P_i}||_1 ≤ δ`. To see this, take continuous `u_i^{(j)}` with values in `[0,1]` and `u_i^{(j)} → 1_{P_i}` almost everywhere as `j → ∞`, and put `f_i = (u_i^{(j)} + 1/j) / Σ_l (u_l^{(j)} + 1/j)`. These functions converge to `1_{P_i}` almost everywhere and are bounded by 1.

*The new map.* Order `K`, and let `γ(x)` be the first `i` for which `f_i(x)` is the largest of these numbers. Where the largest value is `t` we have `|1_{γ = i} − f_i| ≤ 1 − t ≤ 1 − Σ_l f_l² = Σ_l (f_l − f_l²) =: d`, because `Σ f_l² ≤ t Σ f_l = t`. The function `d` is continuous. Since `|(x − x²) − (y − y²)| ≤ |x − y|` on `[0,1]`, `∫ d dμ ≤ |K| δ`.

*Comparison.* Let `w ∈ K^F`. The indicator function of `{γ^F = w}` is the product of the functions `g1_{γ = w(g)}` over `g ∈ F`. It differs from the continuous function `f_w = Π_g gf_{w(g)}` by at most `Σ_g gd`. By Lemma 1, for all large `n`, `E_{A_n}(Σ_g gd) ≤ 2|F||K|δ` and `|E_{A_n}(f_w) − ∫ f_w dμ| ≤ δ`. Finally `∫ f_w dμ` differs from `μ{α^F = w}` by at most `|F|δ`. For small `δ` the sum of these errors is less than `ε`. ∎

**Lemma 2** (transfer of the gap). Let `A_n` be asymptotically invariant, `S ⊂ G` finite and `c > 0`, such that for every `h ∈ L^∞(X)`

`c E_{A_n}(|h − E_{A_n}(h)|²) ≤ Σ_{s ∈ S} E_{A_n}(|sh − h|²) + o(1)`  as `n → ∞`.

Then every factor `(Y,ν)` of `X` as in Lemma 1 has spectral gap with `S` and `c`.

*Proof.* Let `f` be continuous on `Y` with `∫ f dν = 0`, and `h = f∘π`. By Lemma 1, applied to `f`, `|f|²` and `|sf − f|²`, the inequality becomes `c ||f||² ≤ Σ ||sf − f||²` in the limit. The continuous functions with integral 0 are dense in the functions in `L²(Y,ν)` with integral 0. ∎

## 2. The action for a free product

Let `G = G_1 * G_2` with `G_1` nontrivial and `G_2` infinite.

**Notation.** `V = {0,1}^G` with the fair product measure `λ`, and `x ↦ g·x` is the shift. Let `X = V_1 ⊔ V_2 ⊔ ...`, where `V_n` is a copy of `V` with the measure `2^{-n} λ`. We write `g·x` also for the shift on each `V_n`.

**The small sets.** Fix `g_0 ∈ G_1`, `g_0 ≠ 1`. It has no fixed points in `V` up to measure zero. So there is a measurable `D ⊂ V` with `g_0·D ∩ D = ∅` and `λ(D) ≥ 1/3`. (Take `D` maximal up to measure zero with the first property. Then `D`, `g_0·D` and `g_0^{-1}·D` cover `V`.) Let `q_0 = 0` and `q_n = 8^{-n-1}`. We have `q_n + q_{n-1} ≤ 9 · 8^{-n-1} ≤ 2^{-n}/3`. So there are disjoint sets `P_n, Q_n ⊂ V_n` inside of the copy of `D`, with `μ(P_n) = q_n` and `μ(Q_n) = q_{n-1}`. Let `D_n = P_n ∪ Q_n`. Then `g_0·D_n ∩ D_n = ∅` and `μ(D_n) ≤ 2 · 8^{-n}`.

**The links.** `P_n` and `Q_{n+1}` have the same measure. Let `θ: X → X` be an involution that preserves `μ`, exchanges `P_n` with `Q_{n+1}` for every `n ≥ 1`, and is the identity outside of the union of the `D_n`.

**The action.** Let `T^g x = g·x` for `g ∈ G_2`, and `T^g x = θ(g·θ(x))` for `g ∈ G_1`. These are actions of `G_1` and of `G_2` that preserve `μ`. Together they define an action `T` of the free product.

**(a) `T` is close to the shift on `V_n`.** For every `g ∈ G` there is a number `k(g)` with

`μ{x ∈ V_n : T^g x ≠ g·x} ≤ 4 k(g) 8^{-n}`  for all `n`.

*Proof.* For `g ∈ G_2` the set is empty. For `g ∈ G_1` it is contained in `D_n ∪ g^{-1}·D_n`, because for other `x ∈ V_n` neither `x` nor `g·x` is moved by `θ`. So its measure is at most `4 · 8^{-n}`. If `g = h_k ⋯ h_1` with factors in `G_1 ∪ G_2`, and `T^g x ≠ g·x` for some `x ∈ V_n`, then there is an `i` for which `y = h_{i-1}⋯h_1·x ∈ V_n` satisfies `T^{h_i} y ≠ h_i·y`. The shift preserves the measure on `V_n`, so the bounds add up. ∎

**(b) `T` is ergodic.** Let `B` be invariant under `T`. The infinite group `G_2` acts on each `V_n` by the restriction of the shift, which is mixing. So `B ∩ V_n` is null or conull in `V_n`. Let `x ∈ Q_{n+1}`. Then `θ(x) ∈ P_n`, and `g_0·θ(x)` lies in `V_n` but not in `D_n`, so `θ` fixes it. Hence `T^{g_0} x = g_0·θ(x) ∈ V_n`. So `T^{g_0}` maps the set `Q_{n+1} ⊂ V_{n+1}`, which has positive measure, into `V_n`. Hence `B` is conull in `V_n` if and only if it is conull in `V_{n+1}`. So `B` is null or conull in `X`. ∎

**A free action.** Let `W = {0,1}^G` be one more copy of the shift, and let `G` act on `X × W` by `T` and the shift. This action is essentially free, because `W` is. It is ergodic, because `T` is ergodic and `W` is mixing. Let `A_n = V_n × W`. Its measure is `2^{-n}`. By (a), at most `4k(g) 8^{-n}` of `A_n` leaves `A_n` under `g`, so

`μ(gA_n Δ A_n) ≤ 8 k(g) 8^{-n}`.  (1)

In particular the sets `A_n` are asymptotically invariant.

## 3. The gap inside of `A_n`

`G` contains a nonabelian free group, so it is not amenable. By the theorem of Kesten and Hulanicki there are a finite `S ⊂ G` and a `c > 0` with `Σ_{s ∈ S} ||sξ − ξ||² ≥ c ||ξ||²` for all `ξ ∈ ℓ²(G)`. The shift on `V × W = ({0,1}²)^G` is a Bernoulli shift. The functions on it with integral 0 form a direct sum of representations `ℓ²(G/K)` with finite subgroups `K`, and these are contained in `ℓ²(G)`. So

`c ||f||² ≤ Σ_{s ∈ S} ||s·f − f||²`  for all `f ∈ L²(V × W)` with `∫ f = 0`,  (2)

where `s·f` is defined by the shift.

Let `h ∈ L^∞(X × W)`. We identify `A_n` with its normalized measure with `V × W`, and let `f` be the restriction of `h` to it. By (2), `c E_{A_n}(|h − E_{A_n}(h)|²) ≤ Σ_s ||s·f − f||²`. By (a) the functions `s·f` and `sh` agree on `A_n` outside of a set whose share in `A_n` is at most `4k(s^{-1}) 4^{-n}`. So the right side differs from `Σ_s E_{A_n}(|sh − h|²)` by at most a constant times `||h||_∞² 4^{-n}`. This is the hypothesis of Lemma 2.

**Conclusion.** By Lemma 2 every factor of `X × W` with a uniquely ergodic model has spectral gap with `S` and `c`. But `X × W` has no spectral gap. Let `f = 1_{A_n} − 2^{-n}`. Then `||f||² = 2^{-n}(1 − 2^{-n}) ≥ 2^{-n-1}`, while `||gf − f||² = μ(gA_n Δ A_n) ≤ 8k(g) 8^{-n}` for every `g`, by (1). So `X × W` has no uniquely ergodic model. This proves Theorem 1 for free products with an infinite factor, for example for all free groups `F_r = Z * F_{r-1}` with `2 ≤ r ≤ ∞`. ∎

## 4. Quotients and subgroups of finite index

We say that `G` is *of type (E)* if it has an essentially free ergodic action `Z` with asymptotically invariant sets `A_n`, `μ(A_n) → 0`, and with `S` and `c` as in Lemma 2. By (1) and Section 3 the free products above are of type (E). A group of type (E) satisfies the conclusion of Theorem 1 for the action `Z`: Lemma 2 gives the first half, and the functions `1_{A_n} − μ(A_n)` show as before that `Z` has no spectral gap.

**Quotients.** Let `q: Γ → F` be a homomorphism onto `F = G_1 * G_2`, with `G_1` nontrivial and `G_2` infinite. *Then `Γ` is of type (E).* Let `X` and `V = {0,1}^F` with the action `T` of `F` be as in Section 2, and let `W' = {0,1}^Γ` with the shift of `Γ`. Let `Γ` act on `X × W'` by `T^{q(g)}` and the shift. This is essentially free and ergodic, for the same reasons. Let `A_n = V_n × W'`. By (a) these sets are asymptotically invariant, their measures tend to 0, and on `A_n` the action agrees with the action on `V × W'` by `q` and the shift, except on a share of at most `4k(q(g)) 4^{-n}`. As in Section 3 it is enough to find a finite `S ⊂ Γ` and a `c > 0` for `V × W'`. The functions with integral 0 are the orthogonal sum of two invariant subspaces, `L²_0(V)` and `L²(V) ⊗ L²_0(W')`, where the index 0 means integral 0.
- On `L²_0(V)` the group `Γ` acts through `F`. By Section 3 there is an inequality (2) for a finite subset of `F`, so also for a finite set `S_1 ⊂ Γ` that is mapped onto it.
- `L²_0(W')` is a direct sum of representations `ℓ²(Γ/K)` with finite `K`. The representation `L²(V) ⊗ ℓ²(Γ/K)` is induced from the restriction of `L²(V)` to `K`, and this is contained in a multiple of `ℓ²(K)`. So `L²(V) ⊗ L²_0(W')` is contained in a multiple of `ℓ²(Γ)`. Since `F` is not amenable, `Γ` is not amenable, and there is an inequality (2) for a finite `S_2 ⊂ Γ`.

So (2) holds on `V × W'` for `S = S_1 ∪ S_2` and the smaller one of the two constants.

**Finite index.** Let `Γ_0 ⊂ Γ` be a subgroup of finite index `k`, and let `Γ_0` be of type (E) with `Z`, `A_n`, `S`, `c`. *Then `Γ` is of type (E).* Let `t_1, ..., t_k` represent the cosets `tΓ_0`, and let `Y = Γ ×_{Γ_0} Z = t_1Z ⊔ ... ⊔ t_kZ` be the induced action, where each `t_iZ` has measure `1/k`. It is essentially free and ergodic. Let `A'_n = t_1A_n ⊔ ... ⊔ t_kA_n`. If `gt_i = t_jγ` with `γ ∈ Γ_0`, then `g t_iA_n = t_j γA_n`, so the sets `A'_n` are asymptotically invariant. Their measures are those of `A_n`.

Let `S' = {t_i s t_i^{-1}} ∪ {t_i t_j^{-1}}`, with `s ∈ S` and all `i, j`. Let `h ∈ L^∞(Y)` and `h_i(z) = h(t_iz)` for `z ∈ Z`. Then `(t_i s t_i^{-1} h)(t_iz) = h(t_i s^{-1}z) = (sh_i)(z)` and `(t_i t_j^{-1} h)(t_iz) = h(t_jz) = h_j(z)`. Let `N_n = Σ_{s' ∈ S'} E_{A'_n}(|s'h − h|²)`. Since `E_{A'_n}` is the mean of the `k` values on the sets `t_iA_n`, we get for all `i, j`

`Σ_{s ∈ S} E_{A_n}(|sh_i − h_i|²) ≤ k |S| N_n`  and  `E_{A_n}(|h_j − h_i|²) ≤ k N_n`.

By the hypothesis on `Z`, `c E_{A_n}(|h_i − E_{A_n}(h_i)|²) ≤ k|S| N_n + o(1)`, and `|E_{A_n}(h_i) − E_{A_n}(h_j)|² ≤ k N_n`. The variance of `h` on `A'_n` is the mean of the variances of the `h_i` on `A_n` plus the variance of the `k` numbers `E_{A_n}(h_i)`. So it is at most `(k|S|/c + k) N_n + o(1)`. ∎

**End of the proof of Theorem 1.** Let `Γ_0 ⊂ Γ` have finite index, and let `q: Γ_0 → G_1 * G_2` be onto, where `G_1` and `G_2` are nontrivial and do not both have order 2. If one of them is infinite, `Γ_0` is of type (E) by the first part. If both are finite, the kernel of the map from `G_1 * G_2` onto `G_1 × G_2` is a free group of rank `(|G_1| − 1)(|G_2| − 1) ≥ 2`, and it has finite index. We replace `Γ_0` by the preimage of this kernel, which also has finite index in `Γ` and maps onto `Z * F_{r-1}`. So `Γ_0` is again of type (E). By the second part `Γ` is of type (E). ∎

## 5. Spectral gap gives a model

**Proof of Theorem 3.** Let `X` be ergodic with spectral gap, with `S` and `c`.

*The invariant mean on `L^∞(X)` is unique* (Rosenblatt 1981, Schmidt 1981). We recall the proof. Let `m` be an invariant mean. By the Hahn–Banach argument of Day and Namioka there are `φ_i ≥ 0` in `L¹(X)` with `∫ φ_i = 1`, `||sφ_i − φ_i||_1 → 0` for `s ∈ S`, and `∫ φ_i h → m(h)` for all `h`. Let `ξ_i = φ_i^{1/2}`. Then `||sξ_i − ξ_i||² ≤ ||sφ_i − φ_i||_1 → 0`. By the spectral gap `ξ_i − ∫ξ_i` tends to 0 in `L²`. Since `||ξ_i|| = 1` and `ξ_i ≥ 0`, `ξ_i → 1` in `L²`, so `φ_i → 1` in `L¹`, and `m(h) = ∫ h`.

*Certificates.* Let `h ∈ L^∞(X)` be real. Then `h − ∫h` lies in the norm closure of the span `N` of the functions `k − gk` with `k ∈ L^∞(X)` real and `g ∈ G`. Otherwise there is a bounded functional `ℓ` that vanishes on `N` and not on `h − ∫h`. It is invariant. So its positive and negative parts are invariant, and by uniqueness they are multiples of the integral. So `ℓ(h − ∫h) = 0`, a contradiction.

*The algebra.* Start with a countable set in the real part of `L^∞(X)` that is dense in `L²`. Close it, in countably many steps, under the action of `G`, under polynomials with rational coefficients, and under the following operation: for each `h` in the set and each `n` add finitely many functions `k_1, ..., k_r` such that `||h − ∫h − Σ (k_i − g_ik_i)||_∞ ≤ 1/n` for some `g_i ∈ G`. The result is a countable set. Let `A` be its complex norm closure, a separable invariant C*-algebra. If `ν` is an invariant state on `A`, then `ν(h) = ∫h` for all `h` in the countable set, so for all `h ∈ A`.

*The model.* `A = C(Y)` with a compact metric space `Y` and a continuous action of `G`. It has exactly one invariant probability measure `ν`, the one given by the integral. Since `A` is dense in `L²(X)`, `(Y,ν)` is isomorphic to `X`. ∎

For a group with property (T) every ergodic action has spectral gap.

## 6. Actions that are not free

**Lemma 3.** Let `A_n` be asymptotically invariant sets in `X`, and let `g ∈ G` with `μ{x ∈ A_n : gx ≠ x}/μ(A_n) → 0`. Then `g` acts trivially on every factor of `X` that has a uniquely ergodic model.

*Proof.* Let `(Y,ν)` be the model of the factor, `f` continuous on `Y` and `h = f∘π`. If `gx = x` then `(gh)(x) = h(x)`. So `E_{A_n}(|gh − h|) → 0`. By Lemma 1, applied to `|gf − f|`, `∫ |gf − f| dν = 0`. This holds for all continuous `f`. ∎

**Proof of Proposition 5.** For `n ≥ 1` choose an arc `I_n` of length `ℓ_n ≤ 4^{-n}/n` that is so short that the arcs `I_n, I_n + θ, ..., I_n + (n−1)θ` are disjoint. Let `A_n` be their union. Then `μ(A_n) = nℓ_n ≤ 4^{-n}`, and the union `U` of all `A_n` has measure at most 1/3. Let `E` be the set of all `x` with `x ∉ U` and `x + 1/2 ∉ U`. Its measure is at least 1/3, and `E + 1/2 = E`. So `S` is an involution that preserves the measure, and it is not trivial.

The action is ergodic, because `T` is. We have `μ(TA_n Δ A_n) ≤ 2ℓ_n = 2μ(A_n)/n`. Every point of `A_n` is fixed by `S`, because `A_n ∩ E = ∅`. So the sets `A_n` are asymptotically invariant under both generators and hence under the free group. By Lemma 3 the generator `a` acts trivially on every factor with a uniquely ergodic model. It does not act trivially on the circle. ∎

**A locally finite group.** Let `X = [0,1)` with Lebesgue measure. Let `H_n` be the group of all permutations of the `2^n` dyadic intervals of length `2^{-n}` that fix the first interval; it acts on `X` by translations on these intervals. Then `H_n ⊂ H_{n+1}`. The union `H` is a locally finite group.

*The action is ergodic.* Let `B` be invariant. For each `n` the set `B` has the same share in all dyadic intervals of length `2^{-n}` except possibly the first one. By Lebesgue's density theorem this share tends to 0 or 1 at almost every point, along the intervals that contain the point. So the common share tends to 0 or to 1, and `B` is null or conull.

*There are no models.* Let `A_n = [0, 2^{-n})`. Every element of `H` acts trivially on `A_n` for all large `n`. By Lemma 3 the group `H` acts trivially on every factor with a uniquely ergodic model. Since the factor is ergodic, it is a single point up to measure zero. ∎

## 7. The theorem up to `ε`

**Proof of Theorem 4, from 2 to 3.** Let `β` be as in part 2 for a number `ε' < ε`, and let `h_w = 1_{β^F = w}`. Let `N` be the span of the functions `k − gk` with `k ∈ L^∞(X)` real and `g ∈ G`. By the Hahn–Banach theorem the distance of `h_w − ∫h_w` from `N` is the largest value of `|ℓ(h_w − ∫h_w)|` over all real functionals `ℓ` of norm at most 1 that vanish on `N`. Such an `ℓ` is invariant, and so are its positive and negative parts. So `ℓ = am_1 − bm_2` with invariant means `m_1, m_2` and `a, b ≥ 0`, `a + b ≤ 1`. Hence the distance is at most `ε'`, and there are finitely many `k_i ∈ L^∞(X)` and `g_i ∈ G` with

`|h_w − ∫h_w − Σ (k_i − g_ik_i)| < ε`  almost everywhere, with a bound less than `ε`.

Let `A ⊂ L^∞(X)` be a separable invariant C*-algebra with unit that is dense in `L²(X)` and contains the functions `1_{β = i}` for `i ∈ K` and the functions `k_i` for all `w ∈ K^F`. Then `A = C(Y)` with a compact metric space `Y`, `β` is a continuous map on `Y`, and the integral gives a measure `ν` with `(Y,ν)` isomorphic to `X`. The displayed inequality holds everywhere on `Y`, because the functions in it are continuous and `ν` has full support. Integrate it with an invariant measure `ν'`. The sum over `i` disappears, and `|ν'(h_w) − ∫h_w| < ε`.

**From 3 to 1.** Let `A_n` be asymptotically invariant, and let `α`, `F` and `ε` be given. Take `Y` and `β` from part 3 for `α`, `F` and a number `ε'`. For every free ultrafilter `ω` the functional `f ↦ lim_ω E_{A_n}(f)` on `C(Y)` is given by an invariant measure, as in the proof of Lemma 1. So for all large `n` the share of `{β^F = w}` in `A_n` differs from `μ{β^F = w}` by at most `2ε'`, and this differs from `μ{α^F = w}` by at most `|F|ε'`. So `γ = β` has the required property if `(2 + |F|)ε' < ε`.

**From 1 to 2.** Let `Ω = K^G` with the shift, and let `M` be the set of invariant probability measures on `Ω`, a compact convex set. For `β: X → K` let `β^G(x) = (β(g^{-1}x))_g ∈ Ω`. This map commutes with `G`. For an invariant mean `m` let `β(m) ∈ M` be the measure with `∫ ψ dβ(m) = m(ψ∘β^G)` for all functions `ψ` on `Ω` that depend on finitely many coordinates.

Let `λ_0 = α(μ)`. Since `X` is ergodic, `λ_0` is an extreme point of `M`. Let `U ⊂ M` be the open set of all `λ` with `|λ{ω : ω|_F = w} − λ_0{ω : ω|_F = w}| < ε/2` for all `w ∈ K^F`. Let `0 < τ ≤ 1/10` with `8τ < ε`.

*Step 1. There is a function `ψ` on `Ω`, depending on finitely many coordinates, with `∫ψ dλ ≥ −τ` for all `λ ∈ M`, `∫ψ dλ_0 ≤ τ`, and `∫ψ dλ ≥ 1 − τ` for all `λ ∈ M \ U`.*

Let `C = M \ U`. We first find a continuous affine function `f ≥ 0` on `M` with `f ≥ 1` on `C` and `f(λ_0) < τ/2`. For continuous `u` on `M` let `q(u)` be the infimum of `f(λ_0)` over all continuous affine `f ≥ u`. Choose `u` continuous with values in `[0,1]`, `u = 1` on `C` and `u(λ_0) = 0`. The function `q` is sublinear. By the Hahn–Banach theorem there is a linear functional `ρ ≤ q` on `C(M)` with `ρ(u) = q(u)`. If `v ≤ 0` then `ρ(v) ≤ q(v) ≤ 0`, so `ρ` is positive. For affine `v` we get `ρ(v) ≤ v(λ_0)` and the same for `−v`, so `ρ(v) = v(λ_0)`. So `ρ` is a probability measure on `M` with barycenter `λ_0`. Since `λ_0` is extreme, `ρ` is the point mass at `λ_0`. Hence `q(u) = u(λ_0) = 0`, and `f` exists. Now `f` is a uniform limit of functions `λ ↦ ∫ψ dλ` with continuous `ψ` (the constants are among them), and each continuous `ψ` is a uniform limit of functions that depend on finitely many coordinates.

*Step 2. The choice of `β`.* Let `E ⊂ G` be finite with `1 ∈ E`, such that `ψ` depends only on the coordinates in `E`. The set of measurable maps `X → K`, up to null sets, is a complete metric space with `d(β,β') = μ{β ≠ β'}`. The function `Ψ(β) = ∫ ψ∘β^G dμ` on it is continuous, because `|Ψ(β) − Ψ(β')| ≤ 2 ||ψ||_∞ |E| d(β,β')`. We have `Ψ ≥ −τ` and `Ψ(α) ≤ τ`. By Ekeland's variational principle (I. Ekeland, 1974) there is a `β` with `d(α,β) ≤ 8τ < ε` and

`Ψ(β) ≤ Ψ(β') + d(β,β')/4`  for all measurable `β': X → K`.  (3)

*Step 3. `β(m) ∈ U` for every invariant mean `m`.* This proves part 2, also for `m = μ`, by the triangle inequality. Suppose that `β(m) ∉ U`. Let `h = ψ∘β^G ∈ L^∞(X)`. Then `m(h) ≥ 1 − τ`.

By the argument of Day and Namioka there are for every finite `S ⊂ G` and `δ > 0` a function `φ ≥ 0` with `∫φ = 1`, `Σ_{s ∈ S} ||sφ − φ||_1 ≤ δ²` and `∫ φh dμ ≥ 1 − 2τ`. For `t > 0` let `A(t) = {φ > t}`. Then

`∫_0^∞ μ(A(t)) dt = 1`,  `∫_0^∞ Σ_s μ(sA(t) Δ A(t)) dt = Σ_s ||sφ − φ||_1`,  `∫_0^∞ μ(A(t)) E_{A(t)}(h) dt = ∫ φh dμ`.

So `μ(A(t)) dt` is a probability measure on the set of `t` with `μ(A(t)) > 0`. For this measure the function `Σ_s μ(sA(t) Δ A(t))/μ(A(t))` has mean at most `δ²`, so it is larger than `δ` with probability at most `δ`. If `δ ||h||_∞` is small enough, there is a `t` for which this function is at most `δ` and `E_{A(t)}(h) ≥ 1 − 3τ`. If `S` grows to `G` and `δ` tends to 0, we get asymptotically invariant sets `A_n` with `E_{A_n}(h) ≥ 1 − 3τ`.

By part 1, applied to `α`, `E` and the error `τ/(1 + ||ψ||_∞ |K|^{|E|})`, there is for every large `n` a map `γ: X → K` with `E_{A_n}(ψ∘γ^G) ≤ ∫ψ dλ_0 + τ ≤ 2τ`. Let `β'` be equal to `γ` on `A_n` and to `β` outside of `A_n`. Let `B_n` be the union of the sets `gA_n Δ A_n` with `g ∈ E`. If `x ∉ B_n`, then either all points `g^{-1}x` with `g ∈ E` lie in `A_n`, or none. So outside of `B_n` the function `ψ∘β'^G` is equal to `ψ∘γ^G` on `A_n` and to `h` outside of `A_n`. Hence

`Ψ(β') − Ψ(β) ≤ μ(A_n) (E_{A_n}(ψ∘γ^G) − E_{A_n}(h)) + 4 ||ψ||_∞ μ(B_n) ≤ μ(A_n) (5τ − 1 + o(1))`.

On the other hand, `Ψ(β') − Ψ(β) ≥ −d(β,β')/4 ≥ −μ(A_n)/4` by (3). So `1 − 5τ ≤ 1/4 + o(1)`, which is false because `τ ≤ 1/10`. ∎

## 8. A second example for the free group on two generators, on tori

Found by `fm-domino`, an AI agent, for the Lean proof. It replaces the Bernoulli shift by a torus. The gap comes from a count of integer vectors, and the theorem of Kesten and Hulanicki is not needed.

**The matrices.** Let `u = (1 3; 0 1)`, `v = (1 0; 3 1)`, `a = uv = (10 3; 3 1)` and `b = v` in `SL_2(Z)`. On the nonzero vectors in `Z²` let `X_u = {|x| > |y|, xy ≥ 0}`, `Y_u = {|x| > |y|, xy < 0}`, and let `X_v`, `Y_v` be the same with `x` and `y` exchanged. Then `u` maps the complement of `Y_u` into `X_u`, and `u^{-1}` maps the complement of `X_u` into `Y_u`; the same holds for `v`. By the ping-pong lemma `u, v` are free generators of a free group `F`, and so are `a, b`.

**The torus.** Let `K = (R/Z)² × (R/Z)²` with Haar measure `λ`. A matrix acts on both factors in the same way. The characters of `K` are the pairs `(k,l)` of vectors in `Z²`. For `f ∈ L²(K)` with Fourier coefficients `c`, the coefficients of `f∘g` are `c∘g'`, where `g'` is the transpose of `g^{-1}`, acting on `k` and on `l`.

**(1) Gap.** *`λ(C)(1 − λ(C)) ≤ 64 (λ(a^{-1}C Δ C) + λ(b^{-1}C Δ C))` for every measurable `C ⊂ K`.*

*Proof.* Let `c` be the coefficients of `1_C`, with `c(0)` replaced by `0`. Then `V = Σ|c|² = λ(C) − λ(C)²`, and `η_g = Σ|c∘g' − c|² = λ(g^{-1}C Δ C)`. For a pair `(k,l) ≠ 0` let `p(k,l)` be `k` if `k ≠ 0`, and `l` otherwise. This map commutes with `SL_2(Z)`. Let `P` be the set of pairs with `xy ≤ 0` for `(x,y) = p(k,l)`, and `Q` the set of pairs with `xy ≥ 0`. We have `u'(x,y) = (x, y − 3x)` and `v'(x,y) = (x − 3y, y)`. So `u'P` lies in `P` and in `|y| ≥ 3|x|`, and `v'P` lies in `P` and in `|x| ≥ 3|y|`. Hence `u'P` and `v'P` are disjoint subsets of `P`. In the same way the inverses of `u'` and `v'` map `Q` onto disjoint subsets of `Q`.

Let `m(A) = Σ_{A}|c|²`. From `| |s|² − |t|² | ≤ 8|s − t|² + (|s|² + |t|²)/16` we get `|m(g'A) − m(A)| ≤ 8η_g + V/8` for every set `A` and `g = u, v, u^{-1}, v^{-1}`. So `2m(P) − 8(η_u + η_v) − V/4 ≤ m(u'P) + m(v'P) ≤ m(P)`, and the same holds for `Q`. Hence `V ≤ m(P) + m(Q) ≤ 16(η_u + η_v) + V/2`, so `V ≤ 32(η_u + η_v)`. Since `u = ab^{-1}`, `η_u ≤ η_a + η_b`. ∎

**(2) `a` is ergodic on `K`.** Let `C` be invariant under `a`. Then `c∘a' = c`. For `n ≠ 0` in `Z⁴` let `e_k = |a'^k n|²`. As `a` is symmetric with determinant 1 and trace 11, `e_{k+1} + e_{k−1} = 119 e_k`. So `e_k` is strictly monotone for `k ≥ 1` or for `k ≤ −1`, and the orbit of `n` is infinite. Since `Σ|c|² < ∞`, `c(n) = 0`. So `V = 0`.

**The space and the links.** Let `X` be the union of copies `K_0, K_1, ...` of `K`, where `K_n` has the measure `2^{-n-1}λ`. Let `J_0, J_1, ...` be nonempty disjoint open arcs in `R/Z`. Write a point of `K` as `z = (x_1, x_2, w)` with `w ∈ (R/Z)²`. Let `θ: X → X` be the involution that exchanges

`P_n = {z ∈ K_n : x_1 ∈ [0,1/2), x_2 ∈ J_n}`  with  `Q_{n+1} = {z ∈ K_{n+1} : x_2 ∈ J_n}`

by `x_1 ↦ 2x_1`, for all `n ≥ 0`, and fixes all other points. `P_n` and `Q_n` are disjoint, because `J_n` and `J_{n−1}` are. Doubling maps `[0,1/2)` onto `R/Z` and doubles lengths, and the weight of `K_{n+1}` is half of that of `K_n`. So `θ` preserves the measure `μ` of `X`.

**The action.** Let `T^a` be `a` on each `K_n`, and `T^b = b∘θ`. This defines an action `T` of the free group.

- *`T` is close to the matrices on `K_n`.* Let `δ_n(g)` be the measure `λ` of the set of `z ∈ K_n` with `T^g z ≠ gz`. Then `δ_n(gh) ≤ δ_n(h) + δ_n(g)` and `δ_n(g^{-1}) = δ_n(g)`. Also `δ_n(a) = 0` and `δ_n(b) ≤ |J_n| + |J_{n−1}| → 0`. So `δ_n(g) → 0` for every `g`. In particular the sets `K_n` are asymptotically invariant: `μ(gK_n Δ K_n) ≤ 2δ_n(g) μ(K_n)`.
- *`T` is ergodic.* Let `B` be invariant. By (2), `B ∩ K_n` is null or conull in `K_n`. `T^b` maps `Q_{n+1}`, a set of positive measure in `K_{n+1}`, into `K_n`. So the answer is the same for all `n`.
- *`T` is essentially free.* `θ` does not change `w`, so `T^g` acts on `w` by the matrix of `g`. If `g ≠ 1`, the matrix is not 1, and `{w : gw = w}` is the kernel of a homomorphism that is not trivial, so a proper closed subgroup of a connected group. So it is null.

**No model.** Suppose that `X` has a uniquely ergodic model. By Theorem 2 it reappears in the sets `K_n`. Apply this to the indicator function of `K_m`, to `F = {1, a^{-1}, b^{-1}}` and to a small `ε`. For large `n` this gives `C ⊂ K` such that `λ(C)`, `λ(a^{-1}C Δ C)` and `λ(b^{-1}C Δ C)` are, up to `ε` and `δ_n(a) + δ_n(b)`, equal to `μ(K_m)`, `μ(a^{-1}K_m Δ K_m)` and `μ(b^{-1}K_m Δ K_m)` (under `T`). With (1) this gives, for `ε → 0` and `n → ∞`,

`μ(K_m)(1 − μ(K_m)) ≤ 64 · 2(δ_m(a) + δ_m(b)) μ(K_m)`.

Since `μ(K_m) ≤ 1/2`, we get `1/2 ≤ 128 (δ_m(a) + δ_m(b))`, which is false for large `m`. ∎
