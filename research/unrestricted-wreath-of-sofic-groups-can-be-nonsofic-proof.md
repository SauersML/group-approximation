---
rg: 2
id: unrestricted-wreath-of-sofic-groups-can-be-nonsofic-proof
kind: route
title: Functions constant on the cosets of a subgroup form the coset wreath product inside the full wreath product
target: unrestricted-wreath-of-sofic-groups-can-be-nonsofic
requires:
  - kun-thom-nonsofic-wreath
  - kazhdan-compression-pairs-normalize-all-tracial-models
---
**Input.** `Γ < G` is a pair as in Theorem E of Kun and Thom. `G` and `Γ` are finitely generated and have property (T), `G` is residually finite, `Γ` is not normal in `G`, and `G` is generated as a group by
the semigroup `{t ∈ G : tΓt^{-1} ⊆ Γ}`, which contains `Γ`. Since `G` is finitely generated, `G = ⟨Γ, t_1, ..., t_s⟩` for finitely many such `t_i`.

**Conventions.** Brude and Sasyk let `G` act by `f(x) ↦ f(xh)`; the substitution `x ↦ x^{-1}` turns this into the action used here. The product used by Arzhantseva, Berlai, Finn-Sell and Glebsky is isomorphic to ours by `(g, h) ↦ (h·g, h)`.

**Step 1: the coset wreath product sits inside.** Let `C` be a subgroup of `A`. For a coset `gΓ` and `c ∈ C` let `c_{gΓ} ∈ A^G` be the function with value `c` on `gΓ` and `1` elsewhere. For `h ∈ G`,
`(h·c_{gΓ})(x) = c_{gΓ}(h^{-1}x)`, which is `c` iff `h^{-1}x ∈ gΓ`, that is iff `x ∈ hgΓ`. So `h·c_{gΓ} = c_{hgΓ}`. For different cosets these functions have disjoint supports and commute.
Hence they generate a copy of `⊕_{G/Γ} C` in `A^G`, invariant under `G`, and together with `G` a copy of `W_C = (⊕_{G/Γ} C) ⋊ G`.

**Step 2: `A` has an element of order 2.** Take `C = Z/2`. By Kun and Thom, Theorem A, `W_C` is not sofic. So `A ≀≀ G` is not sofic. This uses only the first prerequisite.

**Step 3: any nontrivial `A`.** Take a cyclic subgroup `C = ⟨c⟩ ≠ 1` of `A`. The group `A ≀≀ G` is uncountable, but soficity and hyperlinearity are local and pass to subgroups, so it is enough to treat the countable group `W_C`. Suppose that `W_C` is hyperlinear. Then there is an injective homomorphism `σ : W_C -> U(M)` for a tracial
ultraproduct `M` of matrix algebras. The element `c_Γ` commutes with `Γ`, because `γΓ = Γ` for `γ ∈ Γ`. So `σ(c_Γ) ∈ σ(Γ)' ∩ M`. By the second prerequisite, applied to `σ|G`, the group `σ(G)` normalizes
`σ(Γ)' ∩ M`. Hence `σ(c_{gΓ}) = σ(g) σ(c_Γ) σ(g)^{-1}` commutes with `σ(Γ)` for every `g ∈ G`. For `γ ∈ Γ` this gives `σ(c_{γgΓ}) = σ(γ)σ(c_{gΓ})σ(γ)^{-1} = σ(c_{gΓ})`, and since `σ` is injective,
`γgΓ = gΓ`. So `g^{-1}Γg ⊆ Γ` for every `g ∈ G`, and `Γ` is normal, a contradiction. So `W_C`, and with it `A ≀≀ G`, is not hyperlinear. Sofic groups are hyperlinear, so it is not sofic.

**Step 4: subgroups in both places.** Let `A_0 <= A` and `B_0 <= B`. Choose `T ⊆ B` such that every `b ∈ B` is `b = b_0 t` for unique `b_0 ∈ B_0`, `t ∈ T`. For `f : B_0 -> A_0` let `F(b_0 t) = f(b_0)`. The map
`(f, b) ↦ (F, b)` is an injective homomorphism `A_0 ≀≀ B_0 -> A ≀≀ B`: it is multiplicative in `f`, and for `b_1 ∈ B_0` we have `F(b_1^{-1} b_0 t) = f(b_1^{-1} b_0)`.

**Step 5: item 2.** `H = ⊕_{n>=0} G` is a direct sum of residually finite groups, so it is residually finite, hence sofic. `L = G ≀ Z` is an extension of the sofic group `⊕_Z G` by the amenable group `Z`, so it is sofic
(Elek and Szabó). By Step 4 with `A_0 = G`, one summand of `H`, and `B_0 = G`, one lamp group of `L`, the group `H ≀≀ L` contains `G ≀≀ G`. This is not hyperlinear by Step 3. It is not sofic already by Step 2, because
`G` contains `SL_r(F_q)`, `r >= 3`, which has even order. ∎

**Search, 2026-12-15.** Queries: "unrestricted wreath products sofic groups arXiv 2026"; "normal sofic subgroups product radical of a group sofic hyperlinear permanence". Among about 185 source files of papers on sofic and related groups that we
searched for "unrestricted wreath", only the two papers quoted in the claim treat the question, and Alekseev and Bradford (arXiv:2601.18742v1) mention unrestricted wreath products once, for a finite quotient. We found no earlier answer.
