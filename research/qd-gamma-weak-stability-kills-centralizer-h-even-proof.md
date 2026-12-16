---
rg: 2
id: qd-gamma-weak-stability-kills-centralizer-h-even-proof
kind: route
title: Pull a gamma-class back to a manifold times the cyclic group of g, where stability makes it flat and the Chern character makes it non-flat
target: qd-gamma-weak-stability-kills-centralizer-h-even
requires: []
---
**Notation.** `𝒬` is the universal UHF algebra, so `K_0(𝒬) = Q`. `𝒦` is the compact operators. For a proper
`G`-space `X` and a trivial `G`-algebra `B`, write `RKK_G(X; B)` for Kasparov's `RKK_G(X; C_0(X), C_0(X) ⊗ B)`, and
`p_X^* : KK^G(C, B) -> RKK_G(X; B)` for pullback along `X -> pt`. `[D]` is Dadarlat, arXiv:2007.12655v2.

## Results cited

- **(C1)** [D, Theorem 4.1], due to Kasparov. If `G` has a gamma-element, then `p^* : KK^G(C, B) -> RKK_G(E̲G; B)` is
  split surjective with kernel `(1 − γ)KK^G(C, B)`. Here `E̲G` is a locally compact model.
- **(C2)** [D, Theorem 4.6]. If `G` is quasidiagonal with a gamma-element and `B` is separable, nuclear and unital,
  then `γKK(C*(G), B) ⊂ KK(C*(G), B)_qd`. By [D, Definition 4.4], `x` lies in the `qd` part iff `x` is given by a
  Cuntz pair `φ, ψ : C*(G) -> M(𝒦 ⊗ B)`, `φ(a) − ψ(a) ∈ 𝒦 ⊗ B`, such that some approximate unit of projections `p_n`
  of `𝒦` satisfies `‖[ψ(a), p_n ⊗ 1]‖ -> 0` for all `a`.
- **(C3)** Baum-Connes; Lück-Oliver. For a finite proper `G`-CW complex `Y`, `K_G^0(Y)` is the Grothendieck group of
  `G`-vector bundles, and `⊕_(h) ch_h : K_G^0(Y) ⊗ C -> ⊕_(h) H^ev(Y^h / Z_G(h); C)` is a natural isomorphism. The
  sum is over conjugacy classes of finite-order `h`, and `ch_h(E) = Σ_ω ω·ch(E_ω)`, where `E_ω` is the
  `ω`-eigenbundle of `h` on `E|Y^h`. (Quoted as Theorem 5.1 in arXiv:2610.17196.)
- **(C4)** For finite proper `Y`, `RKK_G(Y; B) = K_0((C_0(Y) ⋊ G) ⊗ B)`, naturally. So
  `RKK_G(Y; C) = K_G^0(Y)`, and by continuity of K-theory `RKK_G(Y; 𝒬) = K_G^0(Y) ⊗ Q`.
- **(C5)** Kasparov's Lemma 6.2, as used in [D, proof of Theorem 1.2]. Let `M` be a finite CW complex with a map to
  `BΛ` and associated cover `M̃`. Then `p_M̃^* : KK(C*(Λ), B) -> RKK_Λ(M̃; B) = K_0(C(M) ⊗ B)` is the Kasparov product
  with the class of the projection `P_M = Σ e_ij ⊗ χ_iχ_j ⊗ s_ij ∈ M_r ⊗ C(M) ⊗ C[Λ]`. Here `(χ_i^2)` is a partition
  of unity over a finite trivializing cover with connected intersections, and the `s_ij ∈ Λ` are the transition
  elements. [D] takes `M ⊂ BΛ`. When `Λ = π_1(M)`, build `BΛ` from `M` by attaching cells of dimension at least 3.
  For a Cuntz pair `(φ, ψ)`, the product with the class of a projection `P` over `C(M) ⊗ C*(Λ)` is the class of the
  pair of projections `(φ(P), ψ(P))`.
- **(C6)** Thom. For any group `Z`, every class in `H_j(BZ; Q)` has a nonzero integer multiple of the form `f_*[M]`,
  for a closed oriented `j`-manifold `M` and a map `f : M -> BZ`.

## Step 0. The test object

Suppose `0 ≠ c ∈ H^(2k)(Z_G(g); Q)` with `k ≥ 1`. Write `Z = Z_G(g)`.
- `c` is nonzero on some rational homology class. By (C6) there are a closed oriented `2k`-manifold `M` and
  `f : M -> BZ` with `⟨f^*c, [M]⟩ ≠ 0`. Replace `M` by one component on which this holds, so `M` is connected.
- Let `Λ = π_1(M)`, `C = ⟨g⟩`, `L = Λ × C`, and `θ : L -> G`, `θ(λ, g^j) = f_*(λ) g^j`. This is a homomorphism because
  `f_*(Λ)` centralizes `g`.
- `L` acts on the universal cover `M̃` through `Λ`, so `C` acts trivially. Splitting into `C`-isotypic parts gives
  `RKK_L(M̃; B) = ⊕_χ RKK_Λ(M̃; B) = ⊕_χ K_0(C(M) ⊗ B)`, over the characters `χ` of `C`. For `B = 𝒬` this is
  `⊕_χ K^0(M) ⊗ Q`.
- Define `Φ : ⊕_χ K^0(M) ⊗ Q -> C` by `Φ((E_χ)_χ) = Σ_χ χ(g) ⟨ch_k(E_χ), [M]⟩`.

## Step 1. Stability forces Φ to vanish on quasidiagonal classes

**Claim.** Under (W) or (U), `Φ(p_M̃^* res_θ x) = 0` for every `x ∈ KK(C*(G), 𝒬)_qd`.

*The projections.* Let `p_χ = |C|^(-1) Σ_j χ(g)^(-j) g^j ∈ C[C]` and `R_χ = (id ⊗ θ)(P_M ⊗ p_χ) ∈ M_r ⊗ C(M) ⊗ C[G]`.
It is a finite sum `Σ a_j ⊗ s_j` with `s_j ∈ G`. If `π : G -> U(N)` is a homomorphism, then `(id ⊗ π)(R_χ)` is the
projection onto the sections of the flat unitary bundle `M̃ ×_Λ V_χ`, where `V_χ` is the `χ`-eigenspace of `π(g)` and
`Λ` acts by `π ∘ f_*`. So all its Chern classes of positive degree vanish rationally.

*The class.* Let `(φ, ψ, p_n)` be as in (C2) for `x`.
- We may take `φ, ψ` unital. Otherwise replace `φ(s)` by `φ(s) + (1 − φ(1))` and `ψ(s)` by `ψ(s) + (1 − ψ(1))` for
  `s ∈ G`. The new pair still has differences in `𝒦 ⊗ 𝒬` and still almost commutes with `p_n ⊗ 1`. Its class differs
  from `x` by a multiple of the trivial representation, with coefficient in `K_0(𝒬)`. That multiple pulls back to
  constant classes on `M`, on which `Φ = 0`.
- `‖[φ(a), p_n ⊗ 1]‖ -> 0` too, since `φ(a) − ψ(a) ∈ 𝒦 ⊗ 𝒬` and `p_n ⊗ 1` is an approximate unit there.
- For projections `a, b` over `M(C(M) ⊗ 𝒦 ⊗ 𝒬)` with `a − b` over the ideal, let `D(a, b) ∈ K_0(C(M) ⊗ 𝒬)` be the
  difference class. It is additive on orthogonal sums and constant along norm-continuous paths of such pairs. It is
  `[a] − [b]` when `a, b` lie over the ideal, and `0` when `‖a − b‖ < 1`.
- The `χ`-component of `p_M̃^* res_θ x` is `D(a, b)` with `a = φ(R_χ)`, `b = ψ(R_χ)`. To see this, average the operator of
  the cycle `res_θ x` over the finite group `C`, which is central in `L`. The cycle then splits over the characters of `C`.
  Its `χ`-part is the pullback of `x` along the homomorphism `C*(Λ) -> C*(G)`, `λ ↦ θ(λ)θ(p_χ)`. Apply (C5) to that part.

*Cutting down.* Let `q_n = 1 ⊗ p_n ⊗ 1`. Since `R_χ` is a finite sum over `G`, `‖[q_n, a]‖ -> 0` and `‖[q_n, b]‖ -> 0`.
- So `a' = q_n a q_n + (1 − q_n) a (1 − q_n)` is close to `a`, and `1_[1/2,∞)(a') = a_n + a_n^⊥` with `a_n ≤ q_n` and
  `a_n^⊥ ≤ 1 − q_n`. Do the same for `b`. All differences stay over the ideal.
- The straight paths from `a` to `a'` and from `b` to `b'`, followed by functional calculus, give
  `D(a, b) = [a_n] − [b_n] + D(a_n^⊥, b_n^⊥)` for large `n`.
- `‖(1 − q_n)(a − b)(1 − q_n)‖ -> 0`, because `a − b` lies over the ideal. So `‖a_n^⊥ − b_n^⊥‖ -> 0`, and the last term
  is `0` for large `n`.

*Matrix models.* Write `𝒬` as the closure of an increasing chain of matrix algebras `𝒬_1 ⊂ 𝒬_2 ⊂ …`, where `𝒬_j` has size
`d_j = j!`. Let `E_j : 𝒬 -> 𝒬_j` be the trace-preserving conditional expectation. It is ucp, and `E_j -> id` pointwise. As `G` is countable, we can pick `j_n`
so that the ucp maps `φ_n = (id ⊗ E_(j_n))(p_n φ(·) p_n)` satisfy `‖φ_n(s) − p_n φ(s) p_n‖ -> 0` for every `s ∈ G`.
Then `φ_n` maps `C*(G)` to matrices, is asymptotically multiplicative on `G`, and is asymptotically unitary on `G`. For
(U), replace `φ_n(s)` by the unitary part of its polar decomposition when it is within `1/2` of a unitary, and by `1`
otherwise. For each `s` this changes `φ_n(s)` by `o(1)`.
- Now `(id ⊗ φ_n)(R_χ) = Σ a_j ⊗ φ_n(s_j)` is within `o(1)` of `q_n a q_n`, hence of `a_n`.
- By (W) or (U), `φ_n ⊕ σ_n` is pointwise within `o(1)` of `π_n`, with `σ_n, π_n` homomorphisms. The inclusion
  `𝒬_(j_n) ⊂ 𝒬` divides classes by `d = d_(j_n)`. So for large `n`,
  `d·[a_n] + [(id ⊗ σ_n)(R_χ)] = [(id ⊗ π_n)(R_χ)]` in `K^0(M) ⊗ Q`.
- The `σ_n` and `π_n` terms are flat unitary bundles, so `ch_k([a_n]) = 0` for `k ≥ 1`. The same holds for `b_n`,
  using `ψ`.

So every `χ`-component of `p_M̃^* res_θ x` has `ch_k = 0`, and `Φ` vanishes on it. This proves the claim.

## Step 2. The Chern character makes Φ nonzero

*Models.* Fix a proper left-invariant metric on `G`. Let `Y_0 ⊂ Y_1 ⊂ …` be Rips complexes of `G` at scales going to
infinity, barycentrically subdivided. Each is a locally finite, `G`-finite, proper `G`-CW complex, and the union `Y` is a
model of `E̲G`. The telescope `T = ∪_i Y_i × [i, i+1]` is a locally compact model of `E̲G`: it is a locally finite proper
`G`-CW complex, and for finite `H ≤ G` its fixed set is the telescope of the `Y_i^H`, which is contractible because `Y^H` is.
- `Y^g` is a contractible proper `Z`-CW complex, so `H^*(Y^g/Z; Q) = H^*(Z; Q)`. Let `c_i ∈ H^(2k)(Y_i^g/Z; Q)` be the
  restriction of `c`.
- Neither `θ` nor `F` below needs to be injective or proper: `RKK` pulls back along any homomorphism and any equivariant
  map, and (C4) is used only for the `Y_i` and for `M̃`.
- `Λ` acts freely on `M̃` and `Y^g` is contractible, so there is a `Λ`-map `F : M̃ -> Y^g`, where `Λ` acts on `Y^g`
  through `f_*`. It is an `L`-map to `θ^*Y`, since `C` fixes `Y^g`. `M` is compact, so we may assume `F(M̃) ⊂ Y_0`.
- Let `F̄ : M -> Y_0^g/Z` be the induced map. The maps `Y^g/Z <- (EZ × Y^g)/Z -> BZ` are a rational cohomology
  isomorphism and a homotopy equivalence. `M` maps compatibly to all three, so `F̄^*c_0 = f^*c`.

*Pairing.* The identification in (C4) sends a bundle to its module of sections, so it is compatible with `F^* res_θ`.
For `E ∈ K_G^0(Y_0)`, the `χ`-component of `F^*E` is the pullback of the `χ(g)`-eigenbundle of `g` on
`E|Y_0^g`. So `Φ(F^*E) = ⟨F̄^* ch_g(E), [M]⟩`, where only the degree `2k` part counts. (If one's convention for `ch_h` uses
`h^(-1)`, replace `g` by `g^(-1)`, which has the same centralizer.)

*A compatible family.* Let `V_i = K_G^0(Y_i) ⊗ Q`. By (C3) it is finite-dimensional.
- Let `e_i ∈ V_i ⊗ C` have `ch_g(e_i) = c_i` and all other components `0`. By naturality `e_(i+1)` restricts to `e_i`.
- Let `W ⊂ V_0` be the image of `V_i` for large `i`, where the decreasing images have become constant. By
  Mittag-Leffler for finite-dimensional spaces, `W` is the image of `lim V_i -> V_0`. Tensoring with `C` is exact, so
  `e_0 ∈ W ⊗ C`.
- `Φ(F^*e_0) = ⟨f^*c, [M]⟩ ≠ 0` after extending scalars. So `Φ ∘ F^*` is not zero on `W`, and there is
  `v = (v_i) ∈ lim V_i` with `Φ(F^*v_0) ≠ 0`.

*Lifting to the telescope.* `v` lifts to some `w ∈ RKK_G(T; 𝒬)` with `w|_(Y_i × {i}) = v_i`. Write `T = A ∪ B`, where `A`
and `B` are the disjoint unions of the pieces `Y_i × [i, i+1]` with `i` even and with `i` odd. Then `A ∩ B` is the disjoint
union of the `Y_(i−1) × {i}`, `i ≥ 1`. On `A` and on `B` the group is a product, and `(v_i)` gives an element of each. They
agree on `A ∩ B` because `v_i|Y_(i−1) = v_(i−1)`. Cycles over `A` and `B` can be glued along a collar of `A ∩ B` by a
homotopy between their restrictions, so they come from some `w`. For coefficients `C` this is the surjectivity in the
equivariant Milnor sequence, Emerson-Meyer (4.6), used in the same way in Weinberger-Wu-Yu, arXiv:2610.17196, Lemma 10.7.

## Step 3. Contradiction

By (C1), `w = p_T^*(x)` for some `x ∈ KK^G(C, 𝒬) = KK(C*(G), 𝒬)`. The kernel is `(1 − γ)KK^G(C, 𝒬)`, so we may replace `x` by
`γx`. By (C2), `x` is then quasidiagonal. Restriction and pullback commute, so
`p_M̃^* res_θ x = F^* res_θ p_T^* x = F^*(w|_(Y_0)) = F^*v_0`.
Step 1 gives `Φ(F^*v_0) = 0`. Step 2 gives `Φ(F^*v_0) ≠ 0`. So no such `c` exists. ∎

**Remark (cocompact case).** If `E̲G` has a cocompact model, as for arithmetic groups, take all `Y_i` equal to it. Then the
inverse limit, the telescope and the Mittag-Leffler step are not needed.

**Relation to the earlier attempt.** The attempt recorded in `weak-matricial-stability-kills-centralizer-even-cohomology`
stopped at (P3), the realization of a quasidiagonal class on a cocompact piece of `E̲G` through a cutoff projection. That
step is not used. The class is first restricted to `L = Λ × C`, where `Λ` acts freely on `M̃`, and there Dadarlat's own
formula (C5) suffices.
