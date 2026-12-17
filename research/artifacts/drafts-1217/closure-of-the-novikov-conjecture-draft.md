# Closure properties of the Novikov conjecture: draft of a proof

**Status:** nobody but its author has read this. Claim: `closure-of-the-novikov-conjecture`.

All homology is rational unless a coefficient module is written.

## The defect class

Let `f: M → N` be an orientation preserving homotopy equivalence of closed oriented smooth manifolds and `v: N → BG` a map. Put

    δ(f, v) = v_*( f_*(L(M) ∩ [M]) − L(N) ∩ [N] ) ∈ H_*(BG).

`G` satisfies N if and only if `δ(f, v) = 0` for all `f, v` (see `one-fp-group-tests-the-novikov-conjecture-proof`). For a homomorphism `h: G → G'` we have `δ(f, Bh∘v) = h_* δ(f, v)`. Manifolds need not be connected: the class is the sum over the components.

## 1. Directed colimits

Let `G = colim G_i` and let `f: M → N`, `v: N → BG` be given with `N` connected. `π = π_1(N)` is finitely presented, because `N` is compact. So the homomorphism `π → G` induced by `v` factors through some `G_i`: finitely many generators lift to some stage, and the finitely many relations hold at a later one. Hence `v` is homotopic to `N → BG_i → BG`, and `δ(f, v)` is the image of a defect class of `G_i`, which is zero.

## 2. Homology-injective maps

`h_* δ(f, v) = δ(f, Bh∘v) = 0`, and `h_*` is injective.

## 3. Up from finite index

Let `H ≤ G` have index `m`, and let `p: BH → BG` be the covering with `m` sheets. The transfer `p^!: H_*(BG) → H_*(BH)` satisfies `p_* p^! = m`. Pull the covering back to `q: N' → N` along `v` and to `M' → M` along `v∘f`. Then `f` lifts to an orientation preserving homotopy equivalence `f': M' → N'`, and `v` lifts to `v': N' → BH`. Transfer commutes with maps of pullback squares, `L(N')` is the pullback of `L(N)`, and `[N']` is the transfer of `[N]`; the same for `M`. So

    p^! δ(f, v) = δ(f', v') = 0,   hence   m δ(f, v) = p_* p^! δ(f, v) = 0.

**Remark.** Let `H` be normal. Then `H_*(BG)` is the space of coinvariants of `G/H` on `H_*(BH)`. By the formula above the defects of `G` span the image of the span of the defects of `H`. So `G` satisfies N if and only if every defect of `H` becomes zero in the coinvariants. This is weaker than N for `H`, as far as we can see.

## 4. Extensions by Z

**Quoted.** Write `H_n(G)` for the sum of all `H_{n-4i}(BG)` and `L_n(G)` for `L_n(ZG) ⊗ Q`; decorations do not matter rationally. After rescaling each degree by a non-zero number, the span of the defects in dimensions `n` modulo 4 is the kernel of the assembly map `A: H_n(G) → L_n(G)`. This is standard surgery theory (Wall; Ranicki; Kreck and Lück). We quote it from memory and have not reopened the sources.

Let `G` be the semidirect product of `N` with `Z` along `t`. Homology and L-theory have Wang sequences (Shaneson; Ranicki for twisted Laurent extensions), and assembly maps one to the other. They give

    0 → H_n(N)_t → H_n(G) → H_{n-1}(N)^t → 0
    0 → L_n(N)_t → L_n(G) → L_{n-1}(N)^t → 0

with coinvariants on the left and invariants on the right. `N` satisfies N, so `A` is injective on `H_{n-1}(N)`, hence on its invariants. By the snake lemma the kernel of `A` on `H_n(G)` is the kernel of `H_n(N)_t → L_n(N)_t`, that is,

    { h ∈ H_n(N) : A(h) = x − t x for some x ∈ L_n(N) } / { h' − t h' }.

**Consequences.** The product `N × Z` satisfies N. So does the semidirect product if a positive power of `t` is inner (also by part 3), or if `A` has a rational left inverse that commutes with `t`: apply it to `A(h) = x − t x`.

## 5. Quotients by acyclic normal subgroups

One direction is trivial. For the other, assume that N passes to such quotients, and let `G` be any group. We construct a group `T` that satisfies N and an acyclic normal subgroup `P` with `T/P = G`.

**Leary's theorem** (arXiv:1009.1540, Theorem A). For every simplicial complex `X` there are a locally CAT(0) cubical complex `T_X` and a map `T_X → X` that is an isomorphism on homology for all local coefficients on `X`. If `X` is finite, so is `T_X`. An inclusion `X ⊆ Y` gives an embedding of `T_X` in `T_Y` as a totally geodesic subcomplex, compatible with the maps to `X` and `Y`.

Take `BG` to be a simplicial complex, and let `X_i` run through its finite connected subcomplexes. Let `T_∞` be the directed union of the complexes `T_{X_i}`, and `T = π_1(T_∞)`.

- *`T_∞` is aspherical*, because every `T_{X_i}` is and spheres are compact. So `T_∞ = BT`.
- *Homology.* It commutes with directed unions, so `BT → BG` is an isomorphism on homology for every `G`-module as coefficients.
- *Surjective.* `H_0(BT; Z[G]) = H_0(BG; Z[G]) = Z`, so the covering of `BT` pulled back from the universal covering of `BG` is connected. This means that `T → G` is onto.
- *Acyclic kernel.* That covering is `BP` for the kernel `P`, and `H_n(P; Z) = H_n(BT; Z[G]) = H_n(BG; Z[G]) = 0` for `n > 0`.
- *`T` satisfies N.* `T` is the directed colimit of the groups `π_1(T_{X_i})`. Each of them acts properly and cocompactly on a finite dimensional CAT(0) space, so it satisfies the L-theoretic Farrell--Jones conjecture (Bartels and Lück, *The Borel conjecture for hyperbolic and CAT(0)-groups*, 2012), and this implies N (Lück and Schick, arXiv:2612.09636, Section 5). Now use part 1.

By assumption `G = T/P` satisfies N. ∎

## What could be wrong

- The quoted identification in part 4, including the rescaling, should be checked in the sources.
- The Wang sequence for L-theory of twisted Laurent rings is used rationally only; the decorations should be checked once.
- In part 5 the functoriality in Leary's theorem is used for inclusions only.
- The section number of Lück and Schick is counted from the source file and should be compared with the printed paper.
