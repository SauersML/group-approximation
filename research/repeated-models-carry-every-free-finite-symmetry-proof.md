---
rg: 2
id: repeated-models-carry-every-free-finite-symmetry-proof
kind: route
title: "The difference of the two bundles is a torsion class in K-theory, and enough copies of torsion are nothing"
target: repeated-models-carry-every-free-finite-symmetry
requires: []
---

Let `Y = X/Γ`, a finite CW complex, and `p : X → Y` the covering. Let `E = X ×_Γ C^n` with `Γ` acting on `C^n` through `α`, and `F` the same with `β`. These are complex vector bundles of rank `n` on `Y`. A map `f` as in the theorem, for a given `N`, is the same thing as a unitary isomorphism from `N` copies of `F` to `N` copies of `E`.

**1. The difference dies upstairs.** Let `ξ = [E] - [F]` in `K^0(Y)`. The bundles `p*E` and `p*F` are both `X × C^n`. So `p*ξ = 0`.

**2. Push down.** For a bundle `V` on `X` let `p_!V` be the bundle on `Y` with the fibre `⊕ V_x` over the points `x` above `y`. For a bundle `V` on `Y` the fibre of `p_!p*V` at `y` is `V_y ⊗ C[p^-1(y)]`, so `p_!p*V = V ⊗ R` with `R = X ×_Γ C[Γ]`. Hence `R ξ = p_!p*ξ = 0`.

**3. The class is torsion.** `R` has rank `|Γ|` everywhere. Write `R = |Γ| + v` in `K^0(Y)`; then `v` has rank 0 everywhere. Such a class is nilpotent. For `Y` is homotopy equivalent to a finite simplicial complex, and we may replace it by this complex. It is the union of its closed simplices, finitely many, say `k`, contractible subcomplexes. On each of them `v` is 0, because its rank is 0. So `v` comes from the relative group of `Y` modulo this simplex, and the product of the `k` lifts lies in the group of `Y` modulo `Y`, which is 0. So `v^k = 0`. From `|Γ| ξ = -v ξ` we get `|Γ|^k ξ = (-v)^k ξ = 0`.

**4. From K-theory to bundles.** Let `N` be a multiple of `|Γ|^k` with `2nN ≥ dim Y`. As `N[E] = N[F]`, and as every bundle on a finite complex is a summand of a trivial one, `NE ⊕ θ` and `NF ⊕ θ` are isomorphic for some trivial bundle `θ`. The next lemma, used once for each dimension of `θ`, gives `NE ≅ NF`; the ranks that occur are at least `nN`, so the bound on `dim Y` holds each time.

*Lemma* (the usual stability of complex bundles, with a proof for convenience). Let `A, B` be complex bundles of rank `r` on a finite complex `Y` with `dim Y ≤ 2r`, and `ε` the trivial line bundle. If `A ⊕ ε ≅ B ⊕ ε`, then `A ≅ B`.

*Proof.* Choose hermitian metrics and a unitary isomorphism `φ : B ⊕ ε → A ⊕ ε`. Then `s_0 = (0,1)` and `s_1 = φ(0,1)` are sections of length 1 of `A ⊕ ε`. The unit vectors in a fibre form a sphere of dimension `2r+1`, and all its homotopy groups up to dimension `2r` vanish. As `Y × [0,1]` has dimension at most `2r+1`, the section that is `s_0` on `Y × 0` and `s_1` on `Y × 1` extends to a section of length 1 on `Y × [0,1]`. Its orthogonal complement is a bundle on `Y × [0,1]` that restricts to `A` at one end and to `φ(B) ≅ B` at the other end. So `A ≅ B`. QED

**5. Unitary.** Pull the isomorphism `NF → NE` back to `X`. It becomes a continuous map `h : X → GL(nN, C)` with `h(gx) = (α(g) ⊗ 1) h(x) (β(g) ⊗ 1)^-1`. As `α` and `β` are unitary, the unitary part `f = h (h*h)^(-1/2)` obeys the same rule. QED
