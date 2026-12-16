---
rg: 2
id: decidable-groups-lie-in-fp-two-transitive-groups-proof
kind: route
title: The mapping torus of a kernel-killing endomorphism of an affine Steinberg group acts two-transitively on the direct limit module
target: decidable-groups-lie-in-fp-two-transitive-groups
requires:
  - fp-algebra-mapping-into-its-simple-subalgebra
  - affine-steinberg-groups-over-cyclic-modules-are-fp
  - split-coefficient-maps-kill-steinberg-kernels
---

`[a,b] = aba^(-1)b^(-1)`, `k = F_2`, tensor products are over `k`.

**1. Making the input a group of commutators.** Let `G` be finitely generated with solvable word problem, and

    Ĝ = ⟨ G × G, s | s (g,g) s^(-1) = (1,g)  (g ∈ G) ⟩,

an HNN extension with associated subgroups the diagonal and `1 × G`. By Britton's lemma `G × G` embeds. Membership of
`(a,b)` in the diagonal (`a = b`?) and in `1 × G` (`a = 1`?) is decidable, and the associated isomorphisms are computable
on words. So Britton reduction is effective, and `Ĝ` is finitely generated with solvable word problem. Moreover

    [(g,g), s] = (g,g) · s (g^(-1),g^(-1)) s^(-1) = (g,g)(1,g^(-1)) = (g,1).          (1)

**2. Data.** Apply `fp-algebra-mapping-into-its-simple-subalgebra` to `Ĝ`. We get `B, A, e, φ, p, s_i, t_i, b*`,
`R = B ⊗ B^op`, `ψ = φ ⊗ φ^op`, and an injective homomorphism `ι : Ĝ -> A^×`. Here `ψ` is additive, multiplicative and
injective. For `r ∈ R` and `m ∈ B`

    φ(r·m) = ψ(r)·φ(m).                                                              (2)

**3. The finitely presented group `Γ_0`.** By the corollary in `affine-steinberg-groups-over-cyclic-modules-are-fp` with
`n = 6`, `Γ_0 = B^6 ⋊ St_6(R)` is finitely presented. Let `π : St_6(R) -> E_6(R)` be the matrix map. Put
`θ(x_ij(r)) = x_ij(ψ(r))` and `Θ(m, h) = (φ(m), θ(h))`, with `φ` applied to each coordinate. By (2),
`φ((I + r e_ij)m) = (I + ψ(r)e_ij) φ(m)`. So `Θ` is an endomorphism of `Γ_0`. Put
`F(g) = I + ψ(g - I)` for `g ∈ E_6(R)`, entrywise. Since `gh - I = (g-I)+(h-I)+(g-I)(h-I)`, `F` is an endomorphism of
`E_6(R)`, with `πθ = Fπ` and `φ(gm) = F(g)φ(m)`. It is injective because `ψ` is.

**4. `θ` kills `ker π`.** Put `P = ψ(1) = p ⊗ p^op`, `U_i = s_i ⊗ p^op`, `V_i = t_i ⊗ p^op`. These satisfy the hypotheses of
`split-coefficient-maps-kill-steinberg-kernels`. They lie in `PRP`. They commute with `ψ(R)`, because `s_i, t_i` commute
with `φ(B)` and `p` is the identity of `φ(B)`. And `V_iU_j = δ_ij P`, `U_0V_0 + U_1V_1 = P`. So `θ(ker π) = 1`.

**5. The mapping torus.** Let `Γ = ⟨Γ_0, t | t^(-1) g t = Θ(g) (g ∈ Γ_0)⟩`. It is enough to impose these relations for `g` in a
finite generating set of `Γ_0`, so `Γ` is finitely presented. The map `Γ_0 -> Γ` need not be injective, and it is not used as
if it were: `G` is embedded in step 7 through `E`.

Let `L = lim(Γ_0, Θ)`, with elements `[g,j]`, `j >= 0`, `[g,j] = [Θ(g), j+1]`. The map `α([g,j]) = [g, j+1]` is well defined
and is an automorphism, with inverse `[g,j] ↦ [Θ(g), j]`. Then `Γ ≅ L ⋊_α Z`, where `t` acts as `α`. In one direction send
`g ↦ [g,0]`, `t ↦ t`; the relation holds as `α^(-1)[g,0] = [Θ(g),0]`. In the other send `[g,j] ↦ t^j g t^(-j)`, which is
compatible with `[g,j] = [Θ(g),j+1]` because `t^(j+1)Θ(g)t^(-j-1) = t^j g t^(-j)`. The two maps are mutually inverse.

Let `M = lim(B, φ)` and `E = lim(E_6(R), F)`, both with injective transition maps. By `φ(gm) = F(g)φ(m)`, `E` acts on `M^6`.
The maps `(m,h) ↦ (m, π(h))` give a surjective homomorphism `L -> M^6 ⋊ E`. It is injective: if `[(m,h), j]` maps to `1`, then
`m = 0` and `π(h) = I` by injectivity of the transitions, and `Θ(m,h) = (0, θ(h)) = 1` by step 4. So

    Γ ≅ (M^6 ⋊ E) ⋊ ⟨t⟩,                                                             (3)

with `t` raising the stage by one on `M^6` and on `E`.

**6. The action.** Let `Γ` act on `X = M^6`: `M^6` by translations, `E` linearly, and `t` by `[v,j] ↦ [v,j+1]`. This is
compatible with (3).

Let `M_j = {[b,j] : b ∈ B}` and `X_j = M_j^6`. Then `X_0 ⊆ X_1 ⊆ …` with union `X`. The inclusions are strict: an element
`φ(b)` satisfies `pφ(b) = φ(b)`, and `p·1 = p ≠ 1`, so `1 ∉ φ(B)`. Hence `[1,j+1] ∉ M_j`. As `B` is countable, `X` is countably
infinite.

*Two-transitive.* By translations it is enough that the stabilizer of `0` is transitive on `X \ {0}`. We show that `E` is. Two
nonzero vectors have representatives at a common stage `j`. Apply the transition once more, so that all coordinates lie in
`φ(B) ⊆ A`, at stage `j+1`. Let `0 ≠ v ∈ A^6`, say `v_a ≠ 0`. As `A` is simple with identity `e`, `A v_a A = A`. So for
each `d ∈ A` there is `r = Σ x_ν ⊗ y_ν^op ∈ R`, with `x_ν, y_ν ∈ A`, such that `r·v_a = d`. So for every `b ≠ a`, an
elementary matrix `I + r e_ba` changes the coordinate `v_b` to any prescribed element of `A` and changes nothing else. If
`a ≠ 6`, make the coordinate 6 equal to `e`. If `a = 6`, first make coordinate 1 equal to `e`, then use it to make coordinate 6
equal to `e`. Finally use coordinate 6 to make all others `0`. So every nonzero vector of `A^6` is moved to `(0,0,0,0,0,e)` by
`E_6(R)` at stage `j+1`.

*Faithful.* First, `E` acts faithfully. Let `1 ≠ [g,j] ∈ E`, and let `r ≠ 0` be the `(a,b)` entry of `g - I`. At stage `j+1` the
element is `F(g)`. Let `v` have `b*` in coordinate `b` and `0` elsewhere. The `a`-coordinate of `F(g)v - v` is `ψ(r)·b* ≠ 0`. So `[g,j]`
moves `[v,j+1]`. Second, `M^6 ⋊ E` acts faithfully: an element acting trivially fixes `0`, so it lies in `E`. Third, let
`x t^n` act trivially, `x ∈ M^6 ⋊ E`. For all large `j`, `x` and `x^(-1)` have representatives at stage `j`, so `x(X_j) = X_j`. But
`t^n(X_j) = X_(j+n)` for `j, j+n >= 0`. So `X_(j+n) = X_j`, and `n = 0` as the inclusions are strict. Then `x = 1`.

*Stabilizers.* `Stab_Γ(0) = E ⋊ ⟨t⟩ ≅ Γ/M^6` is a quotient of the finitely generated group `Γ`, so it is finitely generated. The
other point stabilizers are conjugate to it.

*Affine form.* Put `S = M^6` and `W = E ⋊ ⟨t⟩`. By (3), `Γ = S ⋊ W`, and `S` is an `F_2`-vector space, infinite by the above. `W`
acts on `S` by automorphisms, faithfully because `Γ` acts faithfully. It is finitely generated, being `Stab_Γ(0)`, and it is
transitive on `S \ {0}` because `E` is. This is the addendum.

**7. `G` embeds in `Γ`.** For `h ∈ Ĝ` put `ν(h) = 1 - e + ι(h) ∈ B`. Since `1 - e` annihilates `A` on both sides, `ν` is an injective
homomorphism `Ĝ -> B^×`. Composing with the injective unital map `b ↦ b ⊗ 1`, we get an injective homomorphism `ν̄ : Ĝ -> R^×`. For
a unit `u` of `R` and `i ≠ j`, the diagonal matrix `D_ij(u)`, with entries `u, u^(-1)` at `i, j` and `1` elsewhere, lies in
`E_6(R)`, because `[[0,u],[-u^(-1),0]] = [[1,u],[0,1]] [[1,0],[-u^(-1),1]] [[1,u],[0,1]]` and
`diag(u,u^(-1)) = [[0,u],[-u^(-1),0]] · [[0,-1],[1,0]]`. For `g ∈ G` put `a_g = ν̄((g,g))`, `b = ν̄(s)`. By (1)

    [D_12(a_g), D_13(b)] = diag([a_g, b], 1, 1, 1, 1, 1) = diag(ν̄((g,1)), 1, 1, 1, 1, 1).

So `g ↦ diag(ν̄((g,1)), 1, …, 1)` is an injective homomorphism `G -> E_6(R)`. As `F` is injective, `E_6(R)` embeds in `E`, and `E`
embeds in `Γ` by (3). ∎

**Credit.** The argument is that of the source cited in the claim, rewritten here with every step checked.
