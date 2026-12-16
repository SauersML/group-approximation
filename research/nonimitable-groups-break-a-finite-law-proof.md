---
rg: 2
id: nonimitable-groups-break-a-finite-law-proof
kind: route
title: Approximate the group by finitely presented groups and divide each by everything that dies in all imitable quotients
target: nonimitable-groups-break-a-finite-law
requires:
  - lamp-rooms-group-has-no-matrix-imitation
  - fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three
  - sofic-non-mf-witness
---

**Closure properties used.** Each class `𝒞` is closed under subgroups and finite direct products, and under *local embeddings*: if for every finite `F ⊆ G` there are `Γ ∈ 𝒞` and an injective map `φ : F -> Γ` with `φ(gh) = φ(g)φ(h)` whenever `g, h, gh ∈ F`, then `G ∈ 𝒞`. For LEF this is the definition. For sofic and hyperlinear groups it is standard (Elek--Szabó).
For MF groups the one point to check is that the distance of a nontrivial element from `1` can be made at least `1`: if a unitary `u` has an eigenvalue `e^(iθ)` with `0 < |θ| ≤ π`, some tensor power `u^(⊗k)` with `1 ≤ k ≤ π/|θ|` has distance at least `1` from the identity. Let `F` be finite. For `g ∈ F`, `g ≠ 1`, there are `δ_g > 0` and infinitely many `n` with `‖u_n(g) - 1‖ ≥ δ_g`; the power needed is at most `π/δ_g`, so one power `k_g` serves infinitely many of these `n`. The direct sum over `g` of the `k_g`-th tensor powers, each along its own subsequence, is an asymptotic representation in which every `g ∈ F`, `g ≠ 1`, has distance at least `1` from the identity. A diagonal argument over the finite sets `F` gives the claim.

**1.** If `G ∈ 𝒞`, it breaks no law, by definition. Let `G` be countable, `F_∞ -> G` a surjection from the free group on `x_1, x_2, ...`, and `n_1, n_2, ...` the elements of its kernel `N`. Put `R_k = {n_1, ..., n_k}` and `G_k = F_∞/⟨⟨R_k⟩⟩`. Let `Q_k` be the quotient of `G_k` by the intersection of the kernels of all homomorphisms from `G_k` to groups in `𝒞`.
Then `Q_k ∈ 𝒞`: for a finite set `F` in `Q_k`, finitely many homomorphisms separate its elements, and their product is a homomorphism to a group in `𝒞` that is injective on `F`.

*Case A: some word `w ∉ N` is trivial in some `Q_k`.* Then every solution of `R_k = 1` in a group of `𝒞` satisfies `w = 1`, so `(R_k, w)` is a law, and `G` breaks it.

*Case B: every word `w ∉ N` is nontrivial in every `Q_k`.* Let `F ⊆ G` be finite and choose words `w_g` for `g ∈ F`. For large `k` the finitely many words `w_g w_h w_(gh)^(-1)`, with `g, h, gh ∈ F`, are in `R_k`, so `g ↦ w_g` respects these products in `Q_k`; and it is injective, because `w_g w_h^(-1) ∉ N` for `g ≠ h`. So `G ∈ 𝒞`.

**2.** Let `𝒞` be the sofic, hyperlinear or MF groups. All countable amenable groups are in `𝒞` (for MF: Tikuisis--White--Winter). Let `G = ⟨x | R⟩` be a finitely presented solvable group with undecidable word problem (Kharlampovich). As `G ∈ 𝒞`, the pair `(R, w)` is a law if and only if `w = 1` in `G`. So laws cannot be recognized.

For LEF groups `(R, w)` is a law if and only if `R = 1` implies `w = 1` in all finite groups, since `R` and `w` are finite. The pairs that are not laws can be listed, by searching finite groups. If the laws could be listed too, they would be decidable. Then the universal theory of finite groups would be decidable: a universal sentence is a conjunction of sentences "`R = 1` implies `w_1 = 1` or ... or `w_r = 1`", and such a sentence holds in all finite groups if and only if one of the `(R, w_i)` is a law, because counterexamples for the single `w_i` combine to one in the direct product. (For `r = 0` it is false in the trivial group.) This contradicts Slobodskoi's theorem (Algebra i Logika 20, 1981).

**3.** The group `BS(2,3) = ⟨a, t | t a^2 t^(-1) = a^3⟩` is finitely presented and not residually finite, so it is not LEF, and by 1 it breaks a law of kind LEF. Its second derived group is free, so it is residually solvable, hence locally embeddable into amenable groups; so it is sofic and MF. The group of `sofic-non-mf-witness` is sofic and not MF, and by 1 it breaks a law of kind MF.

**4.** Let `G` be the group of `lamp-rooms-group-has-no-matrix-imitation`, with its central element `c`, `c^2 = 1 ≠ c`. No model of `G` has `ĉ = -1`; by Detail A of the paper named there, every homomorphism from `G` to a hyperlinear group kills `c`. In the notation of 1, for this `G`, the element `c` is trivial in some `Q_k`. For `R_k ⊆ R_(k+1)` gives surjections `Q_k -> Q_(k+1)`. Let `Q` be the direct limit, that is, `F_∞` divided by the words that are trivial in `Q_k` for some `k` (and then for all larger ones). Every element of `N` is among them, so `Q` is a quotient of `G`. It is hyperlinear: words that represent the elements of a finite set `F ⊆ Q` respect its products in `Q_k` for large `k`, and they are different in every `Q_k`; so `Q` is locally embeddable into the `Q_k`.
If `c` were nontrivial in every `Q_k`, it would be nontrivial in `Q`, and `G -> Q` would be a homomorphism to a hyperlinear group that does not kill `c`. Now increase `k` until `R_k` contains `c^2`. So `(R_k, c)` is a law for some `R_k` that contains `c^2`, and `G` breaks it.
Every torsion-free group obeys it, since `c` has finite order in every solution. Let `T` be a torsion-free group that is not hyperlinear (`fp-torsion-free-nonhyperlinear-group-of-cd-at-most-three`). By 1 it breaks some law of kind hyperlinear. ∎
