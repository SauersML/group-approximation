---
rg: 2
id: closure-of-the-novikov-conjecture-proof
kind: route
title: "Defects live on compact manifolds, transfer to finite covers, and lift along Leary's version of the Kan-Thurston theorem"
target: closure-of-the-novikov-conjecture
requires: []
---

All homology is rational unless a coefficient module is written.

**The defect class.** Let `f: M → N` be an orientation preserving homotopy equivalence of closed oriented smooth manifolds and `v: N → BG` a map. Put

    δ(f, v) = v_*( f_*(L(M) ∩ [M]) − L(N) ∩ [N] ) ∈ H_*(BG).

For `x ∈ H^*(BG)` the difference of the higher signatures is `⟨x, δ(f, v)⟩`, and cohomology is the dual of homology. So `G` has (Nov) if and only if `δ(f, v) = 0` for all `f, v`. For a homomorphism `h: G → G'` we have `δ(f, Bh∘v) = h_* δ(f, v)`. Manifolds need not be connected: the class is the sum over the components of `N`.

## 1. Directed colimits

Let `G = colim G_i`, and let `f: M → N`, `v: N → BG` be given with `N` connected. `π_1(N)` is finitely presented, because `N` is compact. So the homomorphism `π_1(N) → G` factors through some `G_i`: the finitely many generators lift to some stage, and the finitely many relations hold at a later one. Hence `v` is homotopic to a composite `N → BG_i → BG`, and `δ(f, v)` is the image of a defect class of `G_i`, which is zero.

## 2. Homology-injective maps

`h_* δ(f, v) = δ(f, Bh∘v) = 0`, and `h_*` is injective.

## 3. Up from finite index

Let `H ≤ G` have index `m`, and let `p: BH → BG` be the covering with `m` sheets. The transfer `p^!: H_*(BG) → H_*(BH)` satisfies `p_* p^! = m`. Pull the covering back to `q: N' → N` along `v` and to `M' → M` along `v∘f`. Then `f` lifts to an orientation preserving homotopy equivalence `f': M' → N'`, and `v` lifts to `v': N' → BH`. Transfer commutes with the maps of pullback squares, `L(N') = q^*L(N)`, and `[N'] = q^![N]`; the same for `M`. So

    p^! δ(f, v) = δ(f', v') = 0,   hence   m δ(f, v) = p_* p^! δ(f, v) = 0.

**Remark.** Let `H` be normal. Then `H_*(BG)` is the space of coinvariants of `G/H` on `H_*(BH)`, and by the formula above the defects of `G` span the image of the span of the defects of `H`. So `G` has (Nov) if and only if every defect of `H` becomes zero in the coinvariants.

## 4. The criterion for extensions by Z

**Two quoted facts.** Write `L_n(G)` for `L_n(ZG) ⊗ Q`. Rationally the decorations do not matter.

- *The span of the defects is the kernel of assembly.* After rescaling each degree by a non-zero number, which depends on conventions, the span of the defects of manifolds of dimension `n` modulo 4 is the kernel of `A: H_n(G) → L_n(G)`. In particular, `G` has (Nov) if and only if `A` is injective for all `n`. This is standard surgery theory. Sources, not opened by us: Kaminker and Miller, *A comment on the Novikov conjecture*, Proc. AMS 83 (1981), 656--658, of which we know the abstract only; Ranicki, *Algebraic L-theory and topological manifolds*, Proposition 24.5, named in a search excerpt. If a source states it for finitely presented groups only, the general case follows, because the defects (part 1) and the kernel of `A` both commute with directed colimits.
- *Wang sequences.* For the semidirect product `G` of `K` with `Z` along `t`, homology and L-theory have long exact sequences with the map `1 − t`, and assembly maps one to the other. For L-theory: Ranicki, *Algebraic L-theory III: twisted Laurent extensions*, not opened by us.

The sequences give, with coinvariants on the left and invariants on the right,

    0 → H_n(K)_t → H_n(G) → H_{n-1}(K)^t → 0
    0 → L_n(K)_t → L_n(G) → L_{n-1}(K)^t → 0.

`K` has (Nov), so `A` is injective on `H_{n-1}(K)`, hence on its invariants. By the snake lemma the kernel of `A` on `H_n(G)` is the kernel of `H_n(K)_t → L_n(K)_t`, that is,

    { h ∈ H_n(K) : A(h) = x − t x for some x ∈ L_n(K) } / { h' − t h' }.

This is the criterion.

**Consequences.** The product `K × Z` has (Nov): for `t = 1` the numerator is the kernel of `A`. The semidirect product also has (Nov) if a positive power of `t` is inner (use part 3 and the case `t = 1`), or if `A` has a rational left inverse that commutes with `t`: apply it to `A(h) = x − t x`.

## 5. Quotients by acyclic normal subgroups

**Leary's theorem** (arXiv:1009.1540, Theorem A and its construction). For every simplicial complex `X` there are a locally CAT(0) cubical complex `T_X` and a map `T_X → X` that is an isomorphism on homology for all local coefficients on `X`. If `X` is finite, so is `T_X`. An inclusion `X ⊆ Y` embeds `T_X` in `T_Y` as a totally geodesic subcomplex, compatible with the maps to `X` and `Y`.

Let `G` be any group. Take `BG` to be a simplicial complex with a base vertex, and let `X_i` run through its finite connected subcomplexes that contain this vertex. Let `T_∞` be the directed union of the complexes `T_{X_i}`, with a base point over the vertex, and let `T = π_1(T_∞)`.

- *`T_∞` is a `BT`.* Every `T_{X_i}` is aspherical and connected, and spheres are compact.
- *Homology.* It commutes with directed unions, so `BT → BG` is an isomorphism on homology for every `G`-module as coefficients.
- *Onto.* `H_0(BT; Z[G]) = H_0(BG; Z[G]) = Z`, so the covering of `BT` pulled back from the universal covering of `BG` is connected. This means that `T → G` is onto.
- *Acyclic kernel.* That covering is `BP` for the kernel `P`, and `H_n(P; Z) = H_n(BT; Z[G]) = H_n(BG; Z[G]) = 0` for `n > 0`.
- *`T` has (Nov).* `T` is the directed colimit of the groups `π_1(T_{X_i})`. Each of them acts properly and cocompactly on a finite dimensional CAT(0) space. So it satisfies the L-theoretic Farrell--Jones conjecture (Bartels and Lück, *The Borel conjecture for hyperbolic and CAT(0)-groups*, 2012), and this implies (Nov) (Lück and Schick, arXiv:2612.09636, Section 5). Now use part 1.

So `G = T/P` as claimed. If (Nov) passes to all such quotients, then `G` has (Nov). The converse is trivial. ∎
