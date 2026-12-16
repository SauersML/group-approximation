---
rg: 2
id: amenable-hopfian-cohopfian-borel-pi2-complete-proof
kind: route
title: Two dense disjoint families in one closed set, from residually finite covers of the lamplighter group and from the quotients of one matrix group in characteristic 3 by subspaces of its corner
target: amenable-hopfian-cohopfian-groups-are-borel-pi2-complete
requires: []
---

Notation as in the claim. Write `I` for the set of `x` in `2^ω` with infinitely many ones; it is a standard `Π^0_2`-complete set. So a `G_δ` set `P` is `Π^0_2`-complete as soon as `I` is a continuous preimage of it.

**From 2 to n generators.** The map `(G; x_1, x_2) -> (G; x_1, x_2, 1, ..., 1)` from `𝒢_2` to `𝒢_n` is continuous and does not change the group. So it is enough to prove the upper bounds (`G_δ` for parts 1 to 3, `Π^0_3` for part 4) in every `𝒢_n`, and to construct the reductions in `𝒢_2`.

## Step 0. A reduction lemma

**Lemma.** Let `Y` be a compact zero-dimensional metric space, `P_0` a `G_δ` subset, `𝒜 ⊆ P_0` and `𝒰 ⊆ Y` nonempty with `𝒜 ⊆ cl(𝒰)` and `𝒰 ⊆ cl(𝒜)`. Then there is a continuous `f : 2^ω -> Y` with `f(x)` in `P_0` for `x` in `I` and `f(x)` in `𝒰` for `x` not in `I`.

*Proof.* Let `P_0` be the intersection of open sets `O_0 ⊇ O_1 ⊇ ...`. For every finite 0-1 word `w` choose a point `u_w` in `𝒰` and a clopen set `C_w` containing it, as follows. `C_∅ = Y`, `u_∅` arbitrary. For `w` of length `k`, given `u_w` and `C_w`:
put `u_{w0} = u_w`, and let `C_{w0} ⊆ C_w` be a clopen neighbourhood of `u_w` of diameter at most `2^-k`. Since `u_w` is in `cl(𝒜)`, there is `a` in `𝒜 ∩ C_w`; then `C_w ∩ O_k` is an open neighbourhood of `a`, so it contains a point `u_{w1}` of `𝒰`; let `C_{w1} ⊆ C_w ∩ O_k` be a clopen neighbourhood of `u_{w1}` of diameter at most `2^-k`.
Let `f(x)` be the only point in the intersection of the `C_w`, `w` an initial segment of `x`. This is continuous. If `x` has infinitely many ones, `f(x)` is in `O_k` for infinitely many `k`, so in `P_0`. If not, `u_w` is the same for all long initial segments `w`, and `f(x)` is this point. ∎

If `P` is any set with `P_0 ⊆ P` and `P ∩ 𝒰 = ∅`, then `f^-1(P) = I`, so `P` is `Π^0_2`-hard.

## Step 1. Amenable groups

By Følner's condition the amenable groups form a `G_δ` set (Benli and Kaya, p. 12-13). The groups without nonabelian free subgroups form a `G_δ` set as well: for every pair of words there is a nontrivial reduced word in two letters that vanishes on it.

Let `F` be free on `a, t`. Let `L_k` be the normal closure of `a^2` and `[a, t^i a t^-i]`, `1 <= i <= k`, and `L` the union of the `L_k`, `k >= 1`. So `F/L` is the lamplighter group `Z/2 ≀ Z`, and `F/L_k` is the HNN extension of `(Z/2)^{k+1} = <a_0, ..., a_k>` with stable letter `t`, `t a_i t^-1 = a_{i+1}` for `0 <= i < k`.
As an HNN extension of a finite group, `F/L_k` is virtually free (Karrass, Pietrowski, Solitar), so residually finite; its Euler characteristic is `2^-(k+1) - 2^-k < 0`, so a free subgroup of finite index is not abelian.

Let `𝒜` be the set of all `L ∩ J`, and `𝒰` the set of all `L_k ∩ J`, `k >= 1`, where `J` runs over the normal subgroups of finite index in `F`.
- `F/(L ∩ J)` embeds in `F/L × F/J`, so it is amenable.
- `F/(L_k ∩ J)` embeds in `F/L_k × F/J` and maps onto `F/L_k`, so it is virtually a nonabelian free group.
- `L_k ∩ J -> L ∩ J` for `k -> ∞`, because the `L_k` increase to `L`. So `𝒜 ⊆ cl(𝒰)`.
- Given `L_k ∩ J`, residual finiteness of `F/L_k` gives normal subgroups `J_1 ⊇ J_2 ⊇ ...` of finite index in `F` with intersection `L_k`. Then `L ∩ (J ∩ J_i) -> L ∩ J ∩ L_k = L_k ∩ J`. So `𝒰 ⊆ cl(𝒜)`.

The Lemma with `P_0` the set of amenable groups gives part 1 and the addition to it.

## Step 2. Hopfian and co-Hopfian groups form `G_δ` sets

For an `n`-tuple `w = (w_1, ..., w_n)` in `F_n` and `r` in `F_n` let `r(w)` be the result of substituting `w_i` for the `i`-th generator `γ_i`. Consider the sets of `N` in `𝒢_n`
- `A_w`: `r(w)` is in `N` for all `r` in `N`. This is closed. It says that `γ_i -> w_i` defines an endomorphism `φ_w` of `F_n/N`; every endomorphism is of this form.
- `B_w`: there are `v_1, ..., v_n` in `F_n` with `v_i(w) γ_i^-1` in `N` for all `i`. This is open. For `N` in `A_w` it says that `φ_w` is surjective.
- `C_w`: every `r` with `r(w)` in `N` is in `N`. This is closed. For `N` in `A_w` it says that `φ_w` is injective.

The set of Hopfian groups is the intersection over `w` of `(complement of A_w) ∪ (complement of B_w) ∪ C_w`, the union of an open and a closed set, and such a union is `G_δ`. So the set of Hopfian groups is `G_δ`. The set of co-Hopfian groups is the intersection over `w` of `(complement of A_w) ∪ (complement of C_w) ∪ B_w`, which is open.

## Step 3. The group `G` and its quotients

`K = F_3[s, 1/s]`. For `x, y, z` in `K` put `E_12(x) = 1 + x e_12`, `E_23(y) = 1 + y e_23`, `E_13(z) = 1 + z e_13`, let `H` be the group of all upper unitriangular matrices, `σ = diag(-1, 1, 1)`, `d = diag(1, s, 1)`, and `G = H ⋊ (<σ> × <d>)`. Then

    [E_12(x), E_23(y)] = E_13(xy),
    d E_12(x) d^-1 = E_12(s^-1 x),   d E_23(y) d^-1 = E_23(s y),   d E_13(z) d^-1 = E_13(z),
    σ E_12(x) σ^-1 = E_12(-x),       σ E_23(y) σ^-1 = E_23(y),     σ E_13(z) σ^-1 = E_13(-z).

*Two generators.* `g_1 = E_23(1) σ` and `g_2 = E_12(1) d` generate `G`. The factors of `g_1` commute and have orders 3 and 2, so they are powers of `g_1`. Next, `σ g_2 σ^-1 g_2^-1 = E_12(-1) d d^-1 E_12(-1) = E_12(-2) = E_12(1)`, so `E_12(1)` and `d` are in the subgroup. Conjugation by `d` and commutators give the rest.

*Quotients.* `E_13(K)` is centralized by `H` and `d` and inverted by `σ`. So for every `F_3`-subspace `N` of `K` the group `E_13(N)` is normal in `G`. Put `Γ_N = G/E_13(N)`, marked by `g_1, g_2`. It is soluble of derived length at most 3. The set `S(K)` of all subspaces is closed in `2^K`. The map `N -> Γ_N` from `S(K)` to `𝒢_2` is continuous: a word in
`g_1, g_2` is trivial in `Γ_N` iff its value in `G` is `E_13(z)` with `z` in `N`.

*Windows.* Let `K_m` be the span of the `s^i` with `|i| <= m`, and `j = 2m + 1`. The sets `{N' : N' ∩ K_m = N ∩ K_m}`, `m >= 1`, form a neighbourhood basis of `N` in `S(K)`. As a vector space `K` is the direct sum of the `s^{ij} K_m`, `i` in `Z`, and also `K = K_m ⊕ (s^j - 1)K`.

## Step 4. Hopfian groups

Let `N` be a subspace, `m >= 1`, `j = 2m + 1`, `W = N ∩ K_m`.

*A non-Hopfian group nearby.* Let `N' = W ⊕ ⊕_{i>=1} s^{-ij} K_m`. Then `N' ∩ K_m = W`. Moreover `s^j N' = s^j W ⊕ K_m ⊕ ⊕_{i>=1} s^{-ij} K_m` contains `N'`, and properly: equality would give `W = K_m` and `s^j W = 0`. Conjugation by `diag(s^j, 1, 1)` is an automorphism `α` of `G` with `α(E_13(z)) = E_13(s^j z)`. It induces an isomorphism from `Γ_{N'}` to `Γ_{s^j N'}`.
The composition of the quotient map `Γ_{N'} -> Γ_{s^j N'}` with the inverse of this isomorphism is a surjective endomorphism of `Γ_{N'}` with nontrivial kernel.

*A Hopfian group nearby.* Let `N' = W ⊕ (s^j - 1)K`. Then `N' ∩ K_m = W`. We show that `Γ_{N'}` is residually finite; since it is finitely generated, it is Hopfian (Malcev). For `M >= 1` let `K_(M) = K/(s^M - 1)K`, a finite ring, and `ρ_M : G -> GL_3(K_(M))` the reduction; its image is finite. Let `g` in `G` be outside `E_13(N')`.
- If `g = E_13(z)`, then `z` is not in `N'`, and `N'` contains the kernel `(s^j - 1)K` of `K -> K_(j)`. So `ρ_j(g)` is not in `ρ_j(E_13(N'))`, which is normal in `ρ_j(G)`.
- If `g` is not in `E_13(K)`, then for some `M` the matrix `ρ_M(g)` is not in the group of all `1 + z e_13`: if an entry of `g` at (1,2) or (2,3) is not 0, take `M` larger than the difference of the degrees that occur in it; otherwise the diagonal is `(±1, s^l, 1)`, not `(1,1,1)`, and we take `M > |l|`. So `ρ_M(g)` is not in `ρ_M(E_13(N'))`.

So in the closed set `Y` of all `Γ_N` both kinds are dense. The Lemma, with this `Y`, `P_0` the set of Hopfian groups, `𝒜` the Hopfian `Γ_N` and `𝒰` the non-Hopfian ones, gives part 2.

## Step 5. Co-Hopfian groups

Let `Y` be the compact space of all linear maps `f : K -> F_3`, that is, `F_3^Z`. The map `f -> Γ_{ker f}` is continuous.

**Not co-Hopfian for a dense set of `f`.** Given `f_0` and `m >= 1`, let `j = 2m + 1` and let `f` agree with `f_0` on `K_m` and vanish on `(s^j - 1)K`. Let `N = ker f` and `p = 1 + s(s^j - 1)`. This has three terms, so it is not a unit of `K`. Conjugation by `diag(p, 1, 1)` over the field of fractions of `K` maps `G` injectively to `G`; call this map `θ`.
It fixes `σ`, `d` and `E_23(y)`, and `θ(E_12(x)) = E_12(px)`, `θ(E_13(z)) = E_13(pz)`. Since `pz - z` is in `(s^j - 1)K ⊆ N`, we have `pz` in `N` iff `z` in `N`. So `θ` induces an endomorphism of `Γ_N`. It is injective: if `θ(g)` is in `E_13(N)`, then `g = E_13(z)` with `pz` in `N`, so `z` in `N`.
It is not surjective: every matrix in `θ(G) E_13(K)` with diagonal `(1,1,1)` has its (1,2) entry in `pK`, which does not contain 1.

**Co-Hopfian for a dense set of `f`.** Let `f ≠ 0`, `N = ker f`, and let `φ` be an injective endomorphism of `Γ = Γ_N`. Let `H̄` be the image of `H` in `Γ` and `Z` the image of `E_13(K)`, of order 3 and identified with `F_3` by `f`. Then `Γ/H̄ = <σ> × <d>`, `H̄/Z = K ⊕ K`, and the commutator of elements of `H̄` over `(x, y)` and `(x', y')` is `f(xy' - x'y)`.

(a) `H̄` has exponent 3, because `(1 + u)^3 = 1 + u^3 = 1` for strictly upper triangular `u`. Since `Γ/H̄` has no element of order 3, `H̄` contains all elements of order 3. So `φ(H̄) ⊆ H̄`. Since `f ≠ 0`, `[H̄, H̄] = Z`. So `φ(Z) ⊆ Z`, hence `φ(Z) = Z`, and `φ` acts on `Z` as multiplication by some `λ = ±1`. Therefore `φ` induces an injective linear map `ψ` of `K ⊕ K`.

(b) `φ(σ)` has order 2, and `H̄` has no element of order 2, so `φ(σ)` is in `H̄σ`. Elements of `H̄` act trivially on `H̄/Z`, so `ψ` commutes with the action `(x, y) -> (-x, y)` of `σ`. Hence `ψ(1, 0) = (p, 0)` and `ψ(0, 1) = (0, q)` with `p, q ≠ 0`.

(c) Let `φ(d)` be in `H̄ σ^ε d^μ`, `ε` in `{0, 1}`, `μ` in `Z`. The element `d` acts on `K ⊕ K` by `(x, y) -> (s^-1 x, s y)`. So `ψ(s^-i, 0) = ((-1)^{εi} s^{-μi} p, 0)` and `ψ(0, s^k) = (0, s^{μk} q)` for all `i, k` in `Z`. Comparing commutators,

    (-1)^{εi} f(s^{μ(k-i)} r) = λ f(s^{k-i})   for all i, k in Z,   where r = pq ≠ 0.

If `ε = 1`, take `i` even and `i` odd with the same `k - i`: then `f(s^l) = 0` for all `l`, which is excluded. So `ε = 0`, and

    (*)   f(s^{μl} r - λ s^l) = 0   for all l in Z.

(d) For `μ` in `Z`, `0 ≠ r` in `K` and `λ = ±1` with `(μ, r) ≠ (1, λ)`, the elements `s^{μl} r - λ s^l`, `l` in `Z`, span a space of infinite dimension. If `μ = 1`, it is `(r - λ)K`. If `μ ≠ 1`, let the degrees in `r` lie in `[b, c]`; for `|l|` large, `l` is not in `[μl + b, μl + c]`, so `s^l` occurs in the `l`-th element with coefficient `-λ`. So arbitrarily large degrees occur.
Hence the set `D(μ, r, λ)` of all `f` with (*) is closed with empty interior: a nonempty open set of `f` contains all `f` with given values on some `K_m`; some `s^{μl} r - λ s^l` is not in `K_m`, so its value under such an `f` is not determined.

(e) There are countably many triples `(μ, r, λ)`. By Baire's theorem the `f ≠ 0` that lie in no `D(μ, r, λ)` with `(μ, r) ≠ (1, λ)` are dense in `Y`. Let `f` be one of them. Then every injective `φ` has `μ = 1` and `pq = λ`, so `p` is a unit, and so is `q`. Now `ψ(s^-i, 0) = (s^-i p, 0)` and `ψ(0, s^k) = (0, s^k q)`, so `ψ` is surjective. With `φ(Z) = Z` this gives `φ(H̄) = H̄`. Since `φ(σ)` is in `H̄σ` and `φ(d)` in `H̄d`, `φ` is surjective.
So `Γ_{ker f}` is co-Hopfian.

The Lemma, for the closed set of all `Γ_{ker f}`, with `P_0` the set of co-Hopfian groups, `𝒜` the co-Hopfian `Γ_{ker f}` and `𝒰` the others, gives part 3.

## Step 6. Residually finite groups

*Upper bound.* `F_n/N` is residually finite iff for every `r` in `F_n` either `r` is in `N` or there is a normal subgroup `J` of finite index in `F_n` with `r` not in `J` and `N ⊆ J`. There are countably many `J`, and `N ⊆ J` is a closed condition on `N`. So the set is `Π^0_3`.

*Criterion.* `Γ_N` is residually finite iff for every `z` in `K` outside `N` there is `M >= 1` with `z` not in `N + (s^M - 1)K`.
- If the condition holds, let `g` in `G` be outside `E_13(N)`. If `g = E_13(z)`, take `M` for `z`; then `ρ_M(g)` is not in `ρ_M(E_13(N))`. If `g` is not in `E_13(K)`, argue as in Step 4. So `Γ_N` is residually finite.
- Conversely let `Γ_N` be residually finite and `z` not in `N`. There is a normal subgroup `Δ` of finite index in `G` that contains `E_13(N)` and not `E_13(z)`. Some `d^M`, `M >= 1`, is in `Δ`. Then `Δ` contains `[E_12(x), d^M] = E_12((1 - s^-M)x)` for all `x` in `K`, and the commutators of these with `E_23(1)`, so all of `E_13((s^M - 1)K)`. So `z` is not in `N + (s^M - 1)K`.

*Rows.* For `m >= 0` let `R_m` be the set of integers `i ≠ 0` that are divisible by `2^m` and not by `2^{m+1}`. These sets partition `Z \ {0}`, and `R_m` is the class of `2^m` modulo `2^{m+1}`. Let `C_m` be the compact space of all functions `h : R_m -> F_3` with `h(2^m) = 1`, and `Q_m` the set of those that are periodic, that is, `h(i + M) = h(i)` for all `i` in `R_m`, for some `M >= 1` divisible by
`2^{m+1}`. `Q_m` is countable. It is dense in `C_m`: the values on `R_m ∩ [-R, R]` extend to a function of period `2^e` if `2^e > 2R + 1` and `e > m`. `C_m` has no isolated points and `Q_m` is countable, so by Baire's theorem the complement of `Q_m` is a dense `G_δ` set. By the Lemma, with `Y = C_m`, `P_0 = 𝒜 = C_m \ Q_m` and `𝒰 = Q_m`, there is a continuous `q_m : 2^ω -> C_m` such that `q_m(x)` is in `Q_m` iff `x` has only finitely many ones.

For `h = (h_m)` in the product of the `C_m` let `N_h` be the set of all `v = Σ v_i s^i` in `K` with `Σ_{i in R_m} v_i h_m(i) = 0` for all `m`. Whether `v` is in `N_h` depends on finitely many values of `h`, so `h -> N_h -> Γ_{N_h}` is continuous.

*Claim:* `Γ_{N_h}` is residually finite iff `h_m` is in `Q_m` for every `m`.
- Let all `h_m` be periodic and `z` not in `N_h`. Then `Σ_{i in R_m} z_i h_m(i) ≠ 0` for some `m`. The functional `v -> Σ_{i in R_m} v_i h_m(i)` vanishes on `N_h` and, if `M` is a period of `h_m` divisible by `2^{m+1}`, on `(s^M - 1)K`. So `z` is not in `N_h + (s^M - 1)K`.
- Let `Γ_{N_h}` be residually finite, `m >= 0`, and `z = s^{2^m}`, which is not in `N_h`. By the criterion there are `M >= 1` and a linear map `g : K -> F_3` that vanishes on `N_h` and on `(s^M - 1)K` with `g(z) ≠ 0`. We may replace `M` by a multiple, so let `2^{m+1}` divide `M`. The elements of `N_h` in the span of the `s^i`, `i` in `R_m`, are those on which `h_m` vanishes. So `g(s^i) = c h_m(i)` for `i`
  in `R_m`, with a constant `c`, and `c = g(z) ≠ 0`. Since `g(s^{i+M}) = g(s^i)`, `h_m` has period `M`.

So the continuous map `(x_m) -> Γ_{N_h}`, `h_m = q_m(x_m)`, from `(2^ω)^ω` to `𝒢_2` is a reduction of the set of all `(x_m)` in which every `x_m` has only finitely many ones to the set of residually finite groups. This set is `Π^0_3`-complete: if `S` is the intersection of `F_σ` sets `S_m` in a zero-dimensional Polish space, choose continuous maps `a_m` to `2^ω` such that `a_m(y)` has only finitely many ones iff `y` is in `S_m`; then `y -> (a_m(y))` reduces `S` to it. This proves part 4. ∎
