---
rg: 2
id: locally-compact-joining-rules-hide-a-compact-group-proof
kind: route
title: "The law of the rules returns to itself under time; so it charges a coset of a group that is compact up to a Lie group, and there bounded time and weak mixing leave a compact group"
target: locally-compact-joining-rules-hide-a-compact-group
requires: []
---

The setting is that of the claim page. All groups are locally compact and second countable. A *Lie group* may have countably many components. `T` is weakly mixing, `σ(g) = TgT^(-1)` for `g ∈ G`, and `G` contains `φ_xφ_(x')^(-1)` for almost all `(x, x')`. We look for a compact subgroup `K` of `G` with `σ(K) = K` that is transitive on `Y`. *Transitive* means: there is an orbit of full measure.

## Step 0. Heavy subgroups

`σ` is a Borel automorphism of a Polish group, so it is a homeomorphism. By a theorem of Mackey `G` acts on `Y` by a Borel action on points. As `λ` is invariant and `x, z` are independent, `φ_(Tx) = Tφ_xT^(-1)` for almost every `x`.

**The law of the rules.** Let `m` be the law on `G` of `g = φ_xφ_(x')^(-1)`, for independent `x, x'` with the law `μ`. Then `σ` preserves `m`. Let `u ∈ Y` be independent of `(x, x')`, with the law `ν`. For given `x'` the point `z = φ_(x')^(-1)(u)` has the law `ζ` and is independent of `x`. So `(x, φ_x(z), z)` has the law `λ`, and `gu = φ_x(z)` is independent of `z`, hence of `u`:

**(0.1)** If `g, u` are independent with the laws `m, ν`, then `(u, gu)` has the law `ν × ν`.

Call a closed subgroup `S` of `G` *heavy* if `σ(S) = S` and `m(gS) > 0` for some `g ∈ G`. The group `G` is heavy.

**(0.2)** *A heavy subgroup `S` is transitive.* Proof. By (0.1) the set of the pairs `(u, v)` with `v ∈ gSu` has measure at least `m(gS) > 0`. So `ν(Su) = ν(gSu) > 0` for a set of points `u` of positive measure. There are countably many orbits of `S` with positive measure. Up to null sets `T` permutes them, since `σ(S) = S`. An orbit of largest measure returns to itself, so some power `T^p` maps it to itself. `T^p` is ergodic, so this orbit has full measure.

**(0.3)** *Let `S` be heavy. Then there are a `p ≥ 1` and a probability measure `m'` on `S`, invariant under `σ^p`, with this property: if `R ⊂ S` is a closed subgroup with `σ(R) = R` and `m'(sR) > 0` for some `s ∈ S`, then `R` is heavy.* Proof. `σ` permutes the cosets `gS` and preserves `m`. Only finitely many cosets have the largest mass. So there are a coset `gS` with `m(gS) > 0` and a `p` with `σ^p(gS) = gS`. Let `a, b` be independent, both with the law `m` conditioned on `gS`. This law is invariant under `σ^p`. Let `m'` be the law of `a^(-1)b ∈ S`. If `m'(sR) > 0`, then for some `a` the event `b ∈ asR` has positive probability, so `m(asR) > 0`.

## Step 1. A heavy subgroup that is compact up to its identity component

Let `G^0` be the identity component of `G`, and `D = G/G^0`, a totally disconnected group. `σ` acts on `D`. For a compact open subgroup `V` of `D` let

`V_+ = ⋂_(n ≥ 0) σ^n(V)`, `V_- = ⋂_(n ≥ 0) σ^(-n)(V)`, `V_0 = V_+ ∩ V_-`, `V_(++) = ⋃_(n ≥ 0) σ^n(V_+)`, `V_(--) = ⋃_(n ≥ 0) σ^(-n)(V_-)`.

By G. A. Willis (Math. Ann. 300 (1994); J. Algebra 237 (2001); see arXiv:1112.4239, Theorem 2.2) one can choose `V` so that `V = V_+V_-`, that `V_(++)` and `V_(--)` are closed, and that `[σ(V) : σ(V) ∩ V] = [σ(V_+) : V_+] = s` is the smallest value of `[σ(V') : σ(V') ∩ V']` for compact open `V'`. The first two properties don't change when `σ` is replaced by `σ^(-1)` and `V_+`, `V_-` are exchanged. By the same theorem they imply the third one, so it holds for `σ^(-1)` too, with another number `s`.

**(1.1)** `V ∩ V_(++) = V_+` and `V ∩ V_(--) = V_-`. Proof. By Baire `V_+` is open in the closed group `V_(++)`. So `σ` multiplies the Haar measure of `V_(++)` by `s`. Let `U = V ∩ V_(++)`, a compact open subgroup of `V_(++)`. Then `[σ(U) : σ(U) ∩ U] = s [U : σ(U) ∩ U]`. The left side is at most `[σ(V) : σ(V) ∩ V] = s`. So `U ⊂ σ(U)`. Hence `σ^(-n)(U) ⊂ U ⊂ V` for all `n ≥ 0`, and `U ⊂ V_+`. For the second statement exchange `σ` and `σ^(-1)`.

**(1.2)** *If `v ∈ V`, and `σ^n(v) ∈ V` for infinitely many `n > 0` and for infinitely many `n < 0`, then `v ∈ V_0`.* Proof. Let `v = v_+v_-` with `v_+ ∈ V_+` and `v_- ∈ V_-`. For `n ≥ 0` we have `σ^n(v_-) ∈ V`. So `σ^n(v_+) ∈ V ∩ V_(++) = V_+` for infinitely many `n > 0`. Then `σ^(n-i)(v_+) ∈ V` for all these `n` and all `i ≥ 0`. So the whole orbit of `v_+` lies in `V`, and `v_+ ∈ V_0`. Hence `v ∈ V_-`. In the same way, with `V = V_-V_+` and negative `n`, we get `v ∈ V_+`.

**(1.3)** *Let `S_1` be the preimage of `V_0` in `G`. Then `S_1` is heavy, and `S_1/G^0` is compact.* Proof. Let `m_D` be the image of `m` on `D`. `D/V` is countable, so `m_D(dV) > 0` for some `d`. Let `a, b` be independent with the law `m_D`. The map `(a, b) ↦ (σ(a), σ(b))` preserves the law of the pair. By Poincaré's theorem almost every pair in `dV × dV` returns to `dV × dV` infinitely often, in the future and in the past. When it returns, `σ^n(a^(-1)b) ∈ V`. So `a^(-1)b ∈ V_0` by (1.2), for almost all `a, b ∈ dV`. For one of these `a` this says `m_D(aV_0) = m_D(dV) > 0`. And `σ(V_0) = V_0`.

## Step 2. The smallest Lie group

If `S/S^0` is compact, then `S` has a largest compact normal subgroup `C(S)`, and `S/C(S)` is a Lie group with finitely many components (Gleason, Yamabe). If `σ(S) = S`, then `σ(C(S)) = C(S)`. By (1.3) there are heavy subgroups `S` with compact `S/S^0`. **Choose one for which the dimension of `S/C(S)` is as small as possible.**

Let `C = C(S)` and `H = S/C`. The identity component of `H` has finite index, so its preimage in `S` is heavy by (0.3). The largest compact normal subgroup of `H^0` is normal in `H`, so it is trivial. So we may replace `S` by the preimage of `H^0`, with the same `C`. *Now `H` is a connected Lie group whose only compact normal subgroup is the trivial one.* `σ` acts on `H`. Take `p` and `m'` from (0.3) for `S`. We denote the image of `m'` on `H` again by `m'`.

**(2.1)** *If `R` is a closed subgroup of `H` with `σ(R) = R` and `m'(R) = 1`, then `R = H`.* Proof. `R` has countably many components, so `m'(rR^0) > 0` for some `r`. By (0.3) the preimage `P` of `R^0` in `S` is heavy. `P/C` is connected and `C` is compact, so `P = P^0C`, and `P/P^0` is compact. Also `C ⊂ C(P)`. So the dimension of `P/C(P)` is at most that of `R^0`. By the choice of `S` the groups `R^0` and `H` have the same dimension, so `R^0 = H`.

**We show that `C` is transitive on `Y`.** Then `K = C` is the group we look for. By (0.2) `S` is transitive on `Y`. So `H` is transitive on `Y_1 = C\Y`, the space of the orbits of `C`, a factor of `(Y, T)`. We have to show that `Y_1` is a point.

**`T` on `Y_1` is a homeomorphism.** We have `T(hy) = σ(h)T(y)` for every `h ∈ H` and almost every `y ∈ Y_1`. Choose a `y_0` with an orbit of full measure for which this holds for almost every `h`, and for which `w = T(y_0)` lies in the same orbit. Let `Λ` be the stabiliser of `y_0`. So `Y_1 = H/Λ`, with an `H`-invariant probability measure. For `γ ∈ Λ` we get `σ(h)σ(γ)w = σ(h)w` for almost every `h`, so `σ(γ)w = w`. So `hy_0 ↦ σ(h)w` is a well defined continuous open map of `Y_1` onto itself, and it agrees with `T` almost everywhere. If `σ(γ)w = w`, then `T(hγy_0) = T(hy_0)` for almost every `h`, so `hγy_0 = hy_0` and `γ ∈ Λ`. So the map is injective. We take it for `T`. Now `T(hy) = σ(h)T(y)` for all `h` and `y`.

## Step 3. Two tools

**(3.1)** *Let `B` be an invertible linear map of a real vector space `E` of finite dimension that preserves a probability measure `q`. Then `q` is concentrated on the space `E_b` of the vectors `v` for which `{B^nv : n ∈ Z}` is bounded.* Proof. `E` is the sum of the generalised eigenspaces of `B`, collected by the absolute value `r` of the eigenvalue. Let `v_r` be the component of `v`. For `r > 1` and `v_r ≠ 0` we have `|B^nv_r| → ∞` for `n → ∞`. But `q(|v_r| ≤ t) = q(|B^nv_r| ≤ t)`, and for `n → ∞` the right side tends to `q(v_r = 0)`. So `v_r = 0` almost surely. For `r < 1` take `n → -∞`. For `r = 1` we have `B = MU` with commuting `M` and `U`, where the powers of `M` are bounded and `U` is unipotent. If `Uv_1 ≠ v_1`, then `|B^nv_1| → ∞`. The set of these `v` is mapped onto itself by `B`, so in the same way it has measure 0. If `Uv_1 = v_1`, the orbit is bounded.

**(3.2)** *Let a connected Lie group `J` act transitively and continuously on a space `W = J/Δ` with an invariant probability measure. Let `T` be a homeomorphism of `W` that preserves the measure and is weakly mixing, with `T(jw) = α(j)T(w)` for an automorphism `α` of `J`. If every sequence of powers of `α` has a subsequence that converges to an automorphism, uniformly on compact sets, then `W` is a point.* Proof. Let `Q ⊂ W` be compact with measure above 1/2, and let `n_j` be a sequence for which `α^(n_j)` converges to `β`. For each `j` there is a `z_j ∈ Q` with `T^(n_j)z_j ∈ Q`. Pass to a subsequence with `z_j → z` and `T^(n_j)z_j → w`. Let `y = gz`. As `J → W`, `h ↦ hz`, is open, `z_j = h_jz` with `h_j → 1`. So `T^(n_j)y = α^(n_j)(gh_j^(-1))T^(n_j)z_j → β(g)w`. So `f∘T^(n_j)` converges at every point, and then in `L²`, for every continuous `f` with compact support. Hence the orbit of every `f ∈ L²(W)` under `T` is relatively compact, and `L²(W)` is spanned by eigenfunctions. As `T` is weakly mixing, `W` is a point.

## Step 4. `Y_1` is a point

Let `𝔥` be the Lie algebra of `H`, `𝔷` its centre, and `A` the action of `σ` on `𝔥`.

**(4.1)** *The powers of the map that `A` induces on `𝔥/𝔷` are bounded.* Proof. `σ^p` preserves `m'`. So the linear map `M ↦ A^pMA^(-p)` of `End(𝔥)` preserves the law of `Ad(h)`, where `h` has the law `m'`. Let `E_b` be the space of the `M ∈ End(𝔥)` for which `{A^nMA^(-n) : n ∈ Z}` is bounded. It is the same space for `A^p` as for `A`. By (3.1) `Ad(h) ∈ E_b` almost surely. `E_b` is an algebra, and it contains the inverse of `Ad(h)` too, which is a polynomial in `Ad(h)`. So `R = {h ∈ H : Ad(h) ∈ E_b}` is a closed subgroup with `σ(R) = R` and `m'(R) = 1`. By (2.1) `R = H`. Taking derivatives, `ad(𝔥) ⊂ E_b`. And `ad(𝔥) ≅ 𝔥/𝔷`, where `ad(Aξ) = A ad(ξ)A^(-1)`.

**(4.2)** *`Y_1 = H/Λ` is a compact connected abelian group, that is, `Λ` is normal and contains all commutators.* Proof. Let `Z` be the centre of `H`, and `Y_2 = H/cl(ZΛ)`, a factor of `Y_1`. The simply connected Lie group `J` with the Lie algebra `𝔥/𝔷` acts transitively on `Y_2`, since `Z` acts trivially there. By (4.1) every sequence of powers of the automorphism that `σ` induces on `J` has a subsequence that converges, first on the Lie algebra, and then uniformly on compact sets of `J`. By (3.2) `Y_2` is a point. So `ZΛ` is dense in `H`. Let `h = lim z_iλ_i` and `h' = lim z_i'λ_i'` with `z_i, z_i' ∈ Z` and `λ_i, λ_i' ∈ Λ`. The commutator of `h` and `h'` is the limit of those of `λ_i` and `λ_i'`, so it lies in `Λ`. So `Λ` is normal, and `H/Λ` is abelian. It has an invariant probability measure, so it is compact.

**(4.3)** *A torus of `H` is transitive on `Y_1`.* Proof. Let `N` be the closure of the commutator group of `H`. It is connected. `H/N` is a connected abelian Lie group, `R^c × Q` with a torus `Q`, its largest compact subgroup. By (4.2) `Y_1` is a quotient of `H/N`. `σ` acts on `H/N`, on `Q`, and as a linear map on `(H/N)/Q = R^c`. By (3.1) the image of `m'` on `R^c` is concentrated on the space of the vectors with bounded orbits under `σ^p`. Its preimage in `H` is a closed subgroup that `σ` maps onto itself. By (2.1) it is `H`, and the powers of `σ` on `R^c` are bounded. The group `R^c` acts transitively on the quotient of `Y_1` by the image of `Q`. By (3.2) this quotient is a point. So `Q` maps onto `Y_1`.

Let `T_1` be a maximal torus of `H`. The map of fundamental groups from `T_1` to `H` is surjective, and so is that from `H` to `H/N`, since `N` is connected. So `T_1` maps onto `Q`, and onto `Y_1`.

**(4.4)** *`Y_1` is a point.* Proof. `σ(T_1)` is a maximal torus, so `σ(T_1) = hT_1h^(-1)` for some `h ∈ H`. Let `σ'(g) = h^(-1)σ(g)h`. Then `σ'(T_1) = T_1`, and on the abelian group `Y_1 = H/Λ` the automorphisms `σ` and `σ'` agree. (`σ` acts on `H/Λ`: from `σ(γ)w = w` for `γ ∈ Λ` and since `Λ` is normal, `σ(Λ) = Λ`.) The weights of `T_1` on the complexification of `𝔥` form a finite set of characters of `T_1`, and `σ'` permutes them. Their common kernel is `T_1 ∩ Z`. This is a compact normal subgroup of `H`, so it is trivial. So the weights generate the group of all characters of `T_1`. Hence some power of `σ'` is the identity on `T_1`, and the same power `σ^r` is the identity on `Y_1`. So `T^r(hw) = σ^r(h)T^r(w)` says that `T^r` commutes with all translations of the compact abelian group `Y_1`. So `T^r` is itself a translation. It is weakly mixing, so `Y_1` is a point. ∎

This proves the first part of the theorem, with `K = C`. By the argument for `Y_1` in Step 2, applied to `K` and `Y`, we may take `Y = K/M`, with `T` continuous and `T(ky) = σ(k)T(y)` for all `k` and `y`.

## Step 5. Completely positive entropy

This step is contained in a theorem of R. K. Thomas (1971), see the claim page. Here is a short proof for a transitive group.

Let `K` be a compact group that is transitive on `Y`, with `σ(K) = K`, and let `T` be weakly mixing. The closed subgroups of `K` that are transitive and that `σ` maps onto themselves have a minimal element, since the intersection of a chain of them is again transitive, by compactness. We may assume that `K` itself is minimal.

**(5.1)** *`σ` is ergodic for the Haar measure of `K`.* Proof. Let `Π` be the set of the irreducible representations of `K`, up to equivalence, that have a finite orbit under `σ`, and `N` their common kernel. `N` is a closed normal subgroup with `σ(N) = N`. On `K/N` there is a metric that is invariant under translations from both sides and under `σ`: a sum of the distances `‖π(g) - π(g')‖` over `π ∈ Π` in the Hilbert-Schmidt norm, with positive weights that are constant on the orbits of `σ` and small enough. So `T` acts by an isometry on the compact space `N\Y`, with the quotient metric. The isometries of a compact metric space form a compact group, so `L²(N\Y)` is spanned by eigenfunctions of `T`. As `T` is weakly mixing, `N\Y` is a point, and `N` is transitive. As `K` is minimal, `N = K`. So only the trivial representation has a finite orbit under `σ`. By the theorem of Peter and Weyl `σ` is ergodic.

**(5.2)** *`T` has completely positive entropy, or `Y` is a point.* Proof. An ergodic automorphism of a compact group has completely positive entropy (Rokhlin 1964 for abelian groups, S. A. Juzvinskii 1965 for all; D. Lind, Israel J. Math. 28 (1977), 205-248, shows that it is a Bernoulli shift). Let `f` be a bounded function on `Y` that is measurable for the largest factor of `T` with entropy zero. The map `(k, y) ↦ ky` carries `σ × T` on `K × Y` to `T`. So `f(ky)` is measurable for the largest factor of `σ × T` with entropy zero. This factor is a factor of `Y`, since `σ` has completely positive entropy. So `f(ky) = F(y)` almost everywhere. But for given `y` the law of `ky` is `ν`. So `f` is constant almost everywhere. ∎

## The converse

Let `Y = K/M` with a compact group `K` that acts faithfully, and `T(ky) = σ(k)T(y)`. Let `X = K` with its Haar measure and the transformation `σ`, let `Z = Y`, let `x` and `z` be independent, and `y = xz`. Then `T(xz) = σ(x)T(z)`, so the law of `(x, y, z)` is invariant. For given `z`, and for given `x`, the law of `y` is `ν`. So any two of the three are independent. The rule `φ_x` is the translation by `x`, and it lies in `K`.

## Rules with symmetry

This section stands alone, and the letters `G, K, H, m, p, g, h` have a new meaning. The steps (6.1) and (6.2) are the proof of Theorem 2.2 in the paper of del Junco and Rudolph that the claim page names, in the present setting.

Let `Aut(Y)` be the group of automorphisms of the probability space `Y`, a Polish group. For almost every `x_0` the maps `g_x = φ_xφ_(x_0)^(-1)` lie in `G` for almost every `x`, and they generate a dense subgroup of `G`, since `φ_xφ_(x')^(-1) = g_xg_(x')^(-1)`. Fix such an `x_0`, identify `Z` with `Y` by `φ_(x_0)`, and let `m` be the law of `g_x`. Then `y = g_xz`, and `g_x, z` are independent, and so are `z` and `g_xz`. The group of the automorphisms that commute with `G` is a Polish group; let `K` be a countable dense subgroup. It acts ergodically as well.

**(6.1)** *Let `p, p'` be probability measures on `Aut(Y)` such that almost every `g` commutes with `K`, and that `u` and `gu` are independent if `(g, u)` has the law `p × ν`, and the same for `p'`. Then `p = p'`.* Proof. For an automorphism `g` that commutes with `K` let `ν_g` be the law of `(u, gu)`, where `u` has the law `ν`. The map `u ↦ (u, gu)` carries the action of `K` on `Y` to the action `k(u, v) = (ku, kv)` on `Y × Y`. So `ν_g` is invariant and ergodic under `K`. By assumption `∫ν_g dp(g) = ν × ν = ∫ν_g dp'(g)`. A probability measure that is invariant under a countable group is a mean of ergodic ones in only one way, and `ν_g` determines `g`. Hence `p = p'`.

**(6.2)** *`G` is compact, and `m` is its Haar measure.* Proof. Let `h` be one of the maps `g_x`, and `p` the law of `gh`, where `g` has the law `m`. All `gh` commute with `K`. If `u` has the law `ν` and is independent of `g`, then so is `hu`, and `ghu` is independent of `hu`, so of `u`. By (6.1) `p = m`, for almost every `h`. The elements `h` of `G` with this property form a closed subgroup. So it is `G`, and `m` is invariant under multiplication from the right by all of `G`. Let `Q ⊂ G` be compact with `m(Q) > 1/2`. For every `h ∈ G` the sets `Q` and `Qh` meet, so `G = Q^(-1)Q` is compact.

**End.** `G` is ergodic on `Y`: if `f` is invariant, then `f(z) = f(g_xz)` is independent of itself. So `Y = G/H` with a closed subgroup `H`. The automorphisms of `Y` that commute with `G` form the group `N(H)/H`. It is compact and ergodic, so it is transitive, and `N(H) = G`. So `H` is normal, and it is trivial, because `G` acts faithfully. Hence `Y = G`, and `G` acts by left translations.

If the maps `φ_xφ_(x')^(-1)` commute with each other, `G` is abelian and commutes with itself, and it is ergodic, as we have just seen. So the statement applies. If there is also a time `T` as in the setting of the claim page, and `T` is weakly mixing, then `T` normalizes `G`, a compact group that is transitive on `Y`. So by Step 5 `T` has completely positive entropy, or `Y` is a point.

## Where the assumptions are used in the theorem

- *The invariant law `m`* is used in (0.2), (0.3), (1.3), (4.1) and (4.3), in the last two through `m'`. That `y` and `z` are independent is used only for (0.1).
- *Weak mixing* is used in (0.2), (3.2), (4.4) and (5.1).
- Entropy isn't used before (5.2).
