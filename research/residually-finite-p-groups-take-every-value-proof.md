---
rg: 2
id: residually-finite-p-groups-take-every-value-proof
kind: route
title: Residually-p quotients of finitely presented groups, one relation at a time with a finite p-quotient kept, and a virtually abelian witness that shows that infinitely many relations (u^i g)^q leave u of infinite order
target: residually-finite-p-groups-take-every-value
requires: []
---

Fix a prime `p`. The elementary facts (E1), (E2), (E3) below are Lemmas 1(a), 1(b) and 2 of the page `torsion-groups-have-every-first-l2-betti-number-proof`; the short proofs are repeated here. All groups are marked with `d` generators, that is, quotients of `F_d`; maps respect the marking, and `K_j -> K` means convergence of marked groups. For a group `Λ` and a quotient map `G -> Λ` let `Z(G; ℓ²Λ)` be the space of 1-cocycles of `G` with values in `ℓ²Λ`, and

    z(G; Λ) = dim_Λ Z(G; ℓ²Λ).

So `z(Λ; Λ) = 1 + β(Λ)` for infinite `Λ`. If `G` is finitely presented with relators `R`, then `Z(G; ℓ²Λ)` is the kernel of a matrix `D_R` with entries in `Z[F_d]`, acting on `(ℓ²Λ)^d`. For a set `E` of words `Z(Λ; E)` is the space of cocycles of `Λ` with values in `ℓ²Λ` that vanish on `E`. `dim` without index is the von Neumann dimension over the group in question.

A *`p`-quotient* of `G` is a finite quotient that is a `p`-group. `D(G)` is the intersection of the kernels of all `p`-quotients, and `Ĝ = G/D(G)`. This is the largest residually-`p` quotient of `G`. A quotient `K` of `Γ` *keeps* a `p`-quotient `Q` of `Γ` if `Γ -> Q` factors through `K`.

**Imported.**

- (J1) *Approximation by finite sets* (Lück; in this generality Farber, Math. Ann. 311, 1998, 335-375; Theorem 9.2 in the version arXiv:dg-ga/9703014). Let `G` be finitely presented, `Λ` a quotient of `G`, and `X_i` finite transitive `G`-sets such that the share of fixed points in `X_i` of every `g ∈ G` tends to 1 if `g = 1` in `Λ` and to 0 otherwise. Then `dim_C Z(G; C[X_i])/|X_i| -> z(G; Λ)`. (Reason: `D_R` acts on `C[X_i]^d` by integer matrices. The normalized spectral measures of `D_R^* D_R` converge weakly, because their moments are shares of fixed points. The product of the nonzero eigenvalues is a positive integer, and so no mass can move to 0.)
- (J2) *Approximation by groups* (Lück; for limits of sofic groups Osin and Thom, arXiv:1108.2411, Section 5). If `K_j -> K` and all `K_j` are residually finite quotients of the finitely presented group `G`, then `z(G; K_j) -> z(G; K)`.
- (J3) *Lück and Osin* (arXiv:1011.4739, Theorem 1.1). If `Γ` is finitely generated and `N_1 ⊇ N_2 ⊇ ...` are normal subgroups of finite index with trivial intersection, then `limsup b_1(N_i)/[Γ : N_i] ≤ β(Γ)`.
- (J4) If `F` is a finite normal subgroup of `G`, then `β(G/F) = |F| β(G)`. (Let `e` be the projection of `ℓ²G` onto the `F`-invariant vectors. Then `H^1(G; (1 - e)ℓ²G) = 0`, `H^1(G; eℓ²G) = H^1(G/F; ℓ²(G/F))`, and `dim_G = dim_(G/F)/|F|` on the latter.)

**Elementary facts.**

- (E1) *If `u ∈ Λ` has infinite order, then `dim Z(Λ; {u}) = β(Λ)`.* The map `b ↦ b(u)` from `Z(Λ; ℓ²Λ)` to `ℓ²Λ` has dense image, since the image contains `(u - 1)ℓ²Λ`. So its kernel has dimension `1 + β(Λ) - 1`.
- (E2) *If `K_j -> K` and `E` is a finite set of words, then `limsup dim Z(K_j; E) ≤ dim Z(K; E)`. In particular `limsup β(K_j) ≤ β(K)` if all groups are infinite* (Pichot). Let `r_1, r_2, ...` be the words that are trivial in `K`, and let `D_m` be the matrix whose kernel in `(ℓ²Λ)^d` consists of the maps `b` with the cocycle rule that vanish at `r_1, ..., r_m` and on `E`. The spaces `ker D_m(K)` decrease to `Z(K; E)`, so for given `ε > 0` there is `m` with `dim ker D_m(K) < dim Z(K; E) + ε`. For large `j` the words `r_1, ..., r_m` are trivial in `K_j`, so `Z(K_j; E) ⊆ ker D_m(K_j)`. The spectral measures of `D_m^* D_m` over `K_j` converge weakly to the one over `K`, and the mass at 0 is upper semicontinuous.
- (E3) *Let `u, g ∈ Λ`, `q ≥ 2`, and let `(u^i g)^q = 1` for all `i` in an infinite set `I`. For `1 ≤ k < q` let the elements `(g u^i)^k`, `i ∈ I`, be pairwise different. If `b ∈ Z(Λ; ℓ²Λ)` and `b(u) = 0`, then `b(g) = 0`.* Let `ξ = b(g)`. Then `b(u^i g) = u^i ξ` and `0 = b((u^i g)^q) = Σ_(k<q) (u^i g)^k u^i ξ = u^i Σ_(k<q) (g u^i)^k ξ`. So `||ξ||² = -Σ_(k=1)^(q-1) ⟨(g u^i)^k ξ, ξ⟩` for all `i ∈ I`. For every `k` the elements `(g u^i)^k` leave every finite set, so the right side tends to 0.

If `Λ_0` is the stabilizer of a point of a finite transitive `G`-set `X`, then `H^1(G; C[X]) = H^1(Λ_0; C)`, and the coboundaries have dimension `|X| - 1`. So

(1)  `dim_C Z(G; C[X]) = b_1(Λ_0) + |X| - 1`.

**Remark 0.** Let `Λ_0 ⊆ G` be the preimage of a subgroup of a `p`-quotient of `G`. Then `D(G) ⊆ Λ_0`, and `b_1(Λ_0) = b_1(Λ_0/D(G))`. *Proof.* Let `φ : Λ_0 -> Z` be a homomorphism and `t ≥ 1`. The kernel of `φ` mod `p^t` is subnormal in `G` of index a power of `p`, since all subgroups of finite `p`-groups are subnormal. A subnormal subgroup of `p`-power index contains a normal subgroup of `p`-power index of `G`, so it contains `D(G)`. So `φ(D(G)) ⊆ p^t Z` for all `t`, and `φ(D(G)) = 0`. ∎

## Step 1. The value is seen by the relators

**Lemma 1.** Let `G` be finitely presented and `Γ = Ĝ`.

(a) If `Γ` is infinite, then `z(G; Γ) = 1 + β(Γ)`. If `N_1 ⊇ N_2 ⊇ ...` are kernels of `p`-quotients of `Γ` with trivial intersection, then `b_1(N_i)/[Γ : N_i] -> β(Γ)`.

(b) If `Γ` is finite, then `z(G; Γ) = 1 - 1/|Γ|`.

The second statement in (a) is a theorem of Ershov and Lück (arXiv:1206.0474, Theorem 1.7); we give the short argument because we need the first statement too.

*Proof.* (a) Such chains exist. Let `Ñ_i` be the preimage of `N_i` in `G`. By (J1) for `X_i = G/Ñ_i`, by (1) and Remark 0, `b_1(N_i)/[Γ : N_i] -> z(G; Γ) - 1`. By (J3) this limit is at most `β(Γ)`. On the other hand cocycles of `Γ` are cocycles of `G`, so `1 + β(Γ) ≤ z(G; Γ)`.
(b) `D = D(G)` has index `|Γ|`, a power of `p`. A homomorphism of `D` onto a group of order `p` would give, as in Remark 0, a normal subgroup of `G` of `p`-power index that does not contain `D`. So `b_1(D) = 0`, and (1) with `X = Γ` gives the claim. ∎

## Step 2. One relation

Let `𝒫` be the class of the marked groups `Γ` such that `Γ = Ĝ` for a finitely presented `G`, `Γ` is infinite, `β(Γ) > 0`, and `Γ` has no nontrivial finite normal subgroup. `F_d ∈ 𝒫` for `d ≥ 2`.

**Lemma 2.** Let `Γ = Ĝ ∈ 𝒫` with `G` finitely presented. Let `w_j` be words and `n_j` powers of `p`, `j = 1, 2, ...`, such that for every `p`-quotient `Q` of `Γ` the relation `w_j^(n_j) = 1` holds in `Q` for all large `j`. Let `G_j = G/⟨⟨w_j^(n_j)⟩⟩` and `Γ_j = Ĝ_j`, let `o_j` be the order of `w_j` in `Γ_j`, and suppose `limsup 1/o_j < β(Γ)/2`. Then `Γ_j` is a quotient of `Γ`, every given `p`-quotient of `Γ` is kept by `Γ_j` for large `j`, and `Γ_j -> Γ`. For every `ε > 0` and all large `j` we have `Γ_j ∈ 𝒫` and `β(Γ_j) > β(Γ) - 1/o_j - ε`.

*Proof.* `Γ_j` is a residually-`p` quotient of `G`, so a quotient of `Γ`. A `p`-quotient of `Γ` in which `w_j^(n_j) = 1` is a `p`-quotient of `G_j`, so of `Γ_j`. As `Γ` is residually-`p`, `Γ_j -> Γ` follows.

*Value.* `Z(G_j; ℓ²Γ_j)` consists of the `b ∈ Z(G; ℓ²Γ_j)` with `b(w_j^(n_j)) = 0`. Now `b(w_j^(n_j)) = Σ_(k < n_j) w_j^k b(w_j)` is invariant under `w_j`, since `w_j^(n_j) = 1` in `Γ_j`. The space of `w_j`-invariant vectors of `ℓ²Γ_j` has dimension `1/o_j`. So `z(G_j; Γ_j) ≥ z(G; Γ_j) - 1/o_j`. By (J2) and Lemma 1, `z(G; Γ_j) -> z(G; Γ) = 1 + β(Γ)`. So `z(G_j; Γ_j) > 1 + β(Γ) - 1/o_j - ε` for large `j`. For small `ε` this is more than 1. So `Γ_j` is infinite by Lemma 1(b), and `z(G_j; Γ_j) = 1 + β(Γ_j)` by Lemma 1(a). In particular there is `δ > 0` with `β(Γ_j) ≥ β(Γ)/2 + δ` for all large `j`.

*No finite normal subgroups.* Suppose that for infinitely many `j` the group `Γ_j` has a finite normal subgroup `F ≠ 1`. There is a `p`-quotient of `Γ_j` that is injective on `F`. So `F` is a `p`-group, and `Γ_j` acts on it by conjugation through a finite `p`-group. So `F` contains an element `z_j` of order `p` that is central in `Γ_j`. If for infinitely many `j` some nontrivial power of `z_j` is given by the same word `y`, then `y` is not 1, has order `p` and commutes with the generators in these `Γ_j`, and so also in `Γ`. This contradicts `Γ ∈ 𝒫`. Otherwise the length of the shortest nontrivial power of `z_j` tends to infinity. Then also `Γ_j/⟨z_j⟩ -> Γ`. By (J4) and (E2) `limsup p β(Γ_j) ≤ β(Γ)`. But `p β(Γ_j) ≥ 2(β(Γ)/2 + δ) > β(Γ)`, a contradiction. ∎

We use two kinds of relations.

**(2a)** `w_j = w` has infinite order in `Γ`, and `n_j = p^j`. In every `p`-quotient `w^(p^j) = 1` for large `j`. Moreover `o_j = p^j`. Indeed, there is a `p`-quotient `P` of `Γ` in which `w` has order at least `p^j`. Divide `P` step by step by central subgroups of order `p`. Each time the order of `w` drops by a factor at most `p`, so in some quotient `P'` of `P` it is exactly `p^j`. Then `P'` is a quotient of `Γ_j`, and `o_j ≥ p^j`. So `o_j -> ∞`, and the relation costs at most `1/n_j + ε`.

**(2b)** `w_j = u^(p^j) g`, where `g ∈ Γ` has finite order `q > 1`, and `n_j = q`. (`q` is a power of `p`.) Let `2/q < β(Γ)`. In every `p`-quotient `Q` we have `u^(p^j) = 1` for large `j`, and then `w_j^q = g^q = 1`. If `Q` is injective on `⟨g⟩`, then `w_j` has order `q` in `Q`. So `o_j = q` for large `j`.

In both cases Lemma 2 applies. If moreover `E` is a residually-`p` quotient of `Γ` in which the relation `w_j^(n_j) = 1` holds, then `E` is also a quotient of `Γ_j`.

## Step 3. Generators of large order

**Lemma 3.** Let `Γ ∈ 𝒫`, and let its generators `s_1, ..., s_d` have finite order. There is `h ∈ Γ` such that `h, h s_1, ..., h s_d` have infinite order. They generate `Γ`.

*Proof.* Let `N_1 ⊇ N_2 ⊇ ...` be as in Lemma 1(a) and `P_i = Γ/N_i`. Let `s = s_l ≠ 1`, of order `o`. We show that for large `i` the map `ν_s = 1 + s + ... + s^(o-1)` is not zero on `H_1(N_i; Q)`, where `Γ` acts by conjugation.

Let `Λ_i = N_i⟨s⟩` and `X_i = Γ/Λ_i = P_i/⟨s⟩`. *Every `γ ≠ 1` in `Γ` fixes a share of points of `X_i` that tends to 0.* This share is the number of `y ∈ P_i` with `y^(-1) γ y ∈ ⟨s⟩`, divided by `|P_i|`. It is at most `o` divided by the size of the conjugacy class of `γ` in `P_i`. If the conjugacy class of `γ` in `Γ` is infinite, this tends to 0. If it is finite and the share is not 0 for infinitely many `i`, then for some `k` the elements `γ` and `s^k` are conjugate in `P_i` for infinitely many `i`. So the classes of `s^k` in these `P_i` have bounded size, and the class of `s^k` in `Γ` is finite. Elements of finite order with finite conjugacy class generate, together with their conjugates, a finite normal subgroup (Dietzmann). So `s^k = 1`, and `γ = 1` in infinitely many `P_i`, so `γ = 1`.

So (J1) applies to the sets `X_i`, with `Λ = Γ`. With (1), Remark 0 and Lemma 1 we get `b_1(Λ_i)/|X_i| -> β(Γ) > 0`. So `b_1(Λ_i) > 0` for large `i`. As `N_i` has finite index in `Λ_i` and `Λ_i/N_i` is generated by `s`, `H_1(Λ_i; Q)` is the space of coinvariants of `s` on `H_1(N_i; Q)`, and it has the same dimension as the image of `ν_s`. So `ν_s ≠ 0`.

Let `i` be so large that this holds for all `s_l ≠ 1` and that `P_i` is injective on all `⟨s_l⟩`. Put `N = N_i`, and let `M` be the image of `N` in `H_1(N; Q)`. It spans this space. So there is `m ∈ M` that lies in none of the proper subspaces `0` and `ker ν_(s_l)`, `s_l ≠ 1`. Let `h ∈ N` have the class `m`. Then `h` has infinite order. For `s_l ≠ 1` of order `o` the element `(h s_l)^o = Π_(r=0)^(o-1) s_l^r h s_l^(-r)` of `N` has the class `ν_(s_l)(m) ≠ 0`, so `h s_l` has infinite order. ∎

## Step 4. The witness

**Lemma 4.** Let `Γ ∈ 𝒫` and let `g_0, ..., g_d ∈ Γ` have finite orders `q_0, ..., q_d > 1`. There are `u ∈ Γ` and residually-`p` quotients `E_0, ..., E_d` of `Γ` such that for every `l`, with `g = g_l` and `q = q_l`:

1. `(u^i g)^q = 1` in `E_l` for all integers `i`;
2. for `1 ≤ k < q` the elements `(g u^i)^k`, `i ∈ Z`, are pairwise different in `E_l`. (For `k = 1`: `u` has infinite order in `E_l`.)

*Proof.* Let `V` be an irreducible representation over `Q` of some `p`-quotient of `Γ`. For every kernel `N` of a `p`-quotient `P` of `Γ` that acts trivially on `V`, `Hom_P(H_1(N; Q), V) = H^1(N; V)^P = H^1(Γ; V)`. So the multiplicity of `V` in `H_1(N; Q)` does not depend on `N`. We say that `V` *occurs* if it is not 0.

*For every `l` infinitely many `V` occur on which `t = g_l^(q_l/p)` does not act trivially.* `t` has order `p`, and its normal closure `C` in `Γ` is infinite, since `Γ ∈ 𝒫`. Let `N_i, P_i` be as in Lemma 1(a), and `C_i` the image of `C` in `P_i`; so `|C_i| -> ∞`. The sum of all irreducible subrepresentations of `H_1(N_i; Q)` on which `t` acts trivially is the space of `C_i`-invariants. It is isomorphic to `H_1(N_i C; Q)`. The subgroup `N_i C` has index `|P_i|/|C_i|` in `Γ`, so it has at most `d |P_i|/|C_i|` generators, and this is a bound for the dimension. But `dim H_1(N_i; Q)/|P_i| -> β(Γ) > 0`. So the part on which `t` acts nontrivially has a dimension that tends to infinity. As every `V` has a fixed multiplicity, infinitely many `V` are needed.

So we can choose pairwise non-isomorphic `V_0, ..., V_d` that occur, such that `t_l = g_l^(q_l/p)` acts nontrivially on `V_l`. Let `N` be the kernel of a `p`-quotient `P` of `Γ` that acts trivially on all `V_l`. Let `W_l ≠ 0` be the `V_l`-isotypic part of `H_1(N; Q)`; it is a direct summand, and `(t_l - 1)W_l ≠ 0`. Choose `0 ≠ v_l ∈ (t_l - 1)W_l`. Let `M` be the image of `N` in `H_1(N; Q)`. It is a lattice in this space, so it contains a positive multiple of `v_0 + ... + v_d`; replace all `v_l` by this multiple. Let `u ∈ N` have the class `v_0 + ... + v_d`.

Let `M_l` be the image of `M` under the projection to `W_l`. It is a free abelian group of finite rank, invariant under `P`. Let `E_l = Γ/ker(N -> M_l)`. So `E_l` is an extension of `P` by `M_l`, and `u` is `v_l ∈ M_l` in it. `E_l` is residually-`p`: the quotients `E_l/p^r M_l` are finite `p`-groups.

Fix `l`, put `g = g_l`, `q = q_l`, `t = t_l = g^(q/p)`, and write `M_l` additively. In `E_l`

    (g u^i)^k = Π_(r=1)^k g^r u^i g^(-r) · g^k = (i w_k) · g^k,   w_k = Σ_(r=1)^k g^r v_l.

1. As `v_l = (t - 1)w` with `w ∈ W_l` and `t ∈ ⟨g⟩`, `w_q = Σ_(r=1)^q g^r (t - 1) w = 0`. As `g^q = 1`, `(g u^i)^q = 1`, and `(u^i g)^q` is conjugate to it.

2. It is enough that `w_k ≠ 0` for `1 ≤ k < q`. We have `(g - 1)w_k = g(g^k - 1)v_l`. The space `(t - 1)W_l` is invariant under `g`, and `t` has no nonzero fixed vector in it, because `W_l = W_l^t ⊕ (t - 1)W_l`. The nontrivial subgroup `⟨g^k⟩` of the cyclic `p`-group `⟨g⟩` contains `t`, because `⟨t⟩` is the only subgroup of order `p`. So a vector fixed by `g^k` is fixed by `t`, and `g^k` has no nonzero fixed vector in `(t - 1)W_l`. So `(g^k - 1)v_l ≠ 0` and `w_k ≠ 0`. ∎

## Step 5. One round

Put `c = 1/(d + 1)`.

**Proposition 5.** Let `Γ ∈ 𝒫`, let its generators have finite order, let `Q_0` be a `p`-quotient of `Γ`, and let `0 < η ≤ c β(Γ)/8`. There are finitely many quotients `Γ = Γ^0 -> Γ^1 -> ... -> Γ^J` in `𝒫` that all keep `Q_0`, such that `β(Γ^(j+1)) > β(Γ^j) - η` for all `j`, and `β(Γ^J) < (1 - c/2) β(Γ)`.

*Proof.* Write `β = β(Γ)`. We stop as soon as we reach a value below `(1 - c/2)β`. So until then all values are at least `(1 - c/2)β > β/2`.

*Large orders.* Let `h` be as in Lemma 3, `g_0 = h`, `g_l = h s_l`. Choose `B` with `1/B < η/2` and `2/B < β/2`. By (E2) there is a `p`-quotient `Q_1` of `Γ`, which we may take larger than `Q_0`, such that every infinite quotient `K` of `Γ` that keeps `Q_1` has `β(K) < β + η`. We may also assume that all `g_l` have order at least `B` in `Q_1`. (If no such `Q_1` existed, there would be quotients that keep larger and larger `p`-quotients and violate the bound. They converge to `Γ`, against (E2).) For `l = 0, ..., d` in turn: if `g_l` has infinite order in the group that we have, add a relation of type (2a) for `w = g_l`, with a large exponent, so that `Q_1` is kept, so that the finite orders of `g_0, ..., g_(l-1)` do not change (keep a `p`-quotient that is injective on these finite cyclic groups), and so that the value falls by less than `η`. After these at most `d + 1` steps we have `Γ' ∈ 𝒫`, generated by `g_0, ..., g_d` of finite orders `q_l ≥ B`, with `β' = β(Γ') < β + η`.

*The witness and the choice of `l`.* Take `u` and `E_0, ..., E_d` from Lemma 4 for `Γ'`. `u` has infinite order, so `dim Z(Γ'; {u}) = β'` by (E1). As the `g_l` generate `Γ'`, the map `b ↦ (b(g_l))_l` is injective on `Z(Γ'; {u})`. So for some `l` the closure of `{b(g_l) : b ∈ Z(Γ'; {u})}` has dimension at least `c β'`. Fix this `l`, and put `g = g_l`, `q = q_l`, `E = E_l`. Then `dim Z(Γ'; {u, g}) ≤ (1 - c)β'`. By (E2), as before, there is a `p`-quotient `Q_2` of `Γ'`, larger than `Q_0`, such that every quotient `K` of `Γ'` that keeps `Q_2` has `dim Z(K; {u, g}) < (1 - c)β' + η`.

*Many relations with the same exponent.* Starting with `Γ'`, add relations of type (2b), `(u^i g)^q = 1` with powers `i = i_1 < i_2 < ...` of `p`, each `i_j` so large that `Q_2` is kept, that `g` keeps its order `q`, and that the value falls by less than `1/q + η/2 < η`. This is possible as long as the values are above `β/2`, since `2/q ≤ 2/B < β/2`. By Lemma 4, part 1, `E` remains a quotient of all these groups.

*It stops.* Suppose that the value never falls below `(1 - c/2)β`. Let `L` be the limit of the infinite sequence of groups. `E` is a quotient of `L`, so `L` is infinite and `u` has infinite order in it. In `L` we have `(u^i g)^q = 1` for infinitely many `i`, and for `1 ≤ k < q` the elements `(g u^i)^k` for these `i` are pairwise different, since they are so in `E`. By (E3) every cocycle `b` of `L` with values in `ℓ²L` and `b(u) = 0` has `b(g) = 0`. So, with (E1), `β(L) = dim Z(L; {u}) = dim Z(L; {u, g}) < (1 - c)β' + η`, as `L` keeps `Q_2`. With `β' < β + η` this is less than `(1 - c)β + 2η`. By (E2) the values in the sequence are finally below `(1 - c)β + 3η < (1 - c/2)β`, a contradiction. ∎

## Step 6. The theorem

Let `0 ≤ x < d - 1`. Let `f_1, f_2, ...` be the elements of `F_d`, beginning with the generators `s_1, ..., s_d`. We construct quotients `F_d = Γ_0 -> Γ_1 -> Γ_2 -> ...` in `𝒫` with `β(Γ_m) > x`, and `β(Γ_m) ≤ x + 2^(-m)` for `m ≥ d`, and for every `m` a `p`-quotient `Q_m` of `Γ_m` such that

- no nontrivial element of `Γ_m` of length at most `m` dies in `Q_m`;
- every infinite quotient `K` of `Γ_m` that keeps `Q_m` has `β(K) < β(Γ_m) + 2^(-m)`. (It exists by (E2), as in Step 5.)

All later groups keep `Q_0, ..., Q_m`. This is no more than to keep one `p`-quotient of `Γ_m`, the image of `Γ_m` in the product.

*From `Γ_m` to `Γ_(m+1)`.* If `f_(m+1)` has infinite order in `Γ_m`, add a relation of type (2a) for it, with an exponent so large that the value stays above `x` and `Q_0, ..., Q_m` are kept. If `m + 1 < d`, this is `Γ_(m+1)`. If `m + 1 ≥ d`, all generators have finite order now. Apply Proposition 5 again and again, with `η = c 2^(-m-1)/8`, always keeping `Q_0, ..., Q_m`, and stop at the first group with value at most `x + 2^(-m-1)`. (Until then the values are above `2^(-m-1)`, so this `η` is allowed in every round.) As each round multiplies the value by less than `1 - c/2`, and each step lowers it by less than `η`, this happens after finitely many steps, and the value is above `x`. (If the value is already at most `x + 2^(-m-1)`, do nothing.) This group is `Γ_(m+1)`.

*The limit.* Let `T` be the direct limit of the `Γ_m`. It has `d` generators.

- `T` is a `p`-group: every `f_m` has finite order in `Γ_m`, and in a residually-`p` group finite orders are powers of `p`.
- `T` is infinite: a finite group is finitely presented, so if `T` were finite, `Γ_m = T` for large `m`, but `Γ_m` is infinite.
- `T` is residually finite: let `t ≠ 1` be given by a word of length `r`. It is not 1 in `Γ_r`, so not 1 in `Q_r`, and `Q_r` is a quotient of `T`.
- `β(T) = x`: by (E2) `β(T) ≥ limsup β(Γ_m) ≥ x`. As `T` keeps `Q_m`, `β(T) < β(Γ_m) + 2^(-m) ≤ x + 2^(1-m)` for all `m ≥ d`. ∎
