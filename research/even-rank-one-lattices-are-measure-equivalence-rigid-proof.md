---
rg: 2
id: even-rank-one-lattices-are-measure-equivalence-rigid-proof
kind: route
title: "The natural map of a coupling multiplies the pairing on L² harmonic forms of the middle degree by its degree, and it hits all of the middle L² cohomology; so the degree is not 0, and the map is an isometry"
target: even-rank-one-lattices-are-measure-equivalence-rigid
requires:
  - quaternionic-lattices-are-measure-equivalence-rigid
artifacts: []
---

[R] is the page `quaternionic-lattices-are-measure-equivalence-rigid-proof`. We use its Sections 1 to 4 and the general part of its Section 8, not its Theorem 2, and nothing there that needs integrability or property (T).

## The reason

By [R], every coupling of a lattice with itself has natural maps `F_ω: H -> H`. They do not increase volume, their minors of order at least 3 are bounded, and they have a degree `d`, one integer. If `d ≠ 0`, there is no room for anything but isometries. In [R] integrability was used only to see that `d ≠ 0`.

Let `N = 2k` be the dimension of `H`. In the middle degree the L² harmonic forms carry the pairing `∫ a ∧ b`, which is not degenerate. A map of degree `d` multiplies it by `d`. But L² cohomology is so soft that maps without any bound still act on it, and so rigid that a coupling induces an isomorphism. An isomorphism cannot carry a nondegenerate pairing to 0. So `d ≠ 0`.

*Where to look for an error first:* Step 4, (ii) to (iv).

## Theorem

**Theorem A.** *Let `H` be one of: the real hyperbolic space of even dimension `N >= 6`; the complex hyperbolic space of complex dimension at least 3; the quaternionic hyperbolic space of quaternionic dimension at least 2; the Cayley plane. Then `Isom(H)` is taut, without any integrability. Hence every countable group that is measure equivalent to a lattice in `Isom(H)` is, up to a finite normal subgroup, a lattice in `Isom(H)`.*

## Setting

Notation of [R], Sections 0 to 4. `Γ` is a torsion-free cocompact lattice in the identity component of `Isom(H)` (Borel, Selberg), `Γ_1 = Γ_2 = Γ`, `v = vol(Γ\H)`. The coupling `(Ω,m)` is ergodic; `X = Γ_2\Ω`, `Y = Γ_1\Ω`. We have `F_((g,h)ω)(gy) = hF_ω(y)`, `F_ω` is smooth, and `|Λ^j dF_ω| <= C` for `j >= 3`. `N = 2k`, `k >= 3`. `C` is a constant that may change from line to line and does not depend on `ω` or on points; `C_i` may depend on `i`.

`M = L^∞(Y) ⋊ Γ_2`, a finite von Neumann algebra with trace. `𝒰` is the ring of operators affiliated with `M`. `M` acts on `L²(Ω)`: `L^∞(Y)` by multiplication, `Γ_2` by translation. We also regard `X` as a fundamental domain for `Γ_2` in `Ω`. Cutting `X` into countably many pieces on which `Ω -> Y` is injective, with images `Y_j`, gives `L²(Ω) = ⊕ L²(M)1_(Y_j)`, of dimension `m(X)/m(Y)`. Multiplication by a `Γ_2`-invariant function commutes with `M`.

`𝓗` = the L² harmonic `k`-forms on `H`, with complex values. `𝓗 ≠ 0`, and there are no L² harmonic forms in other degrees (Borel; Dodziuk for real hyperbolic spaces). By elliptic estimates

    |a(z)|^2 <= C ∫_(ball of radius 1 around z) |a|^2     for a in 𝓗.                                         (1)

*Forms.* `A^j` = the `Γ_1`-invariant measurable families `α = (α_ω)` of `j`-forms on `H`, square integrable over `(Ω x H)/Γ_1`. It is an `M`-module. For almost every `ω`, `α_ω` is an L² form on the complete manifold `H`. So `A^k ∩ ker d = 𝓗_A ⊕ closure(dA^(k-1))`, `𝓗_A` = the families of harmonic forms; `P` is the projection to `𝓗_A`. For invariant families let `‖α‖_♯^2 = sup_y ∫_Ω |α_ω(y)|^2 dm(ω)`. As `Γ` is cocompact, `‖α‖ <= C‖α‖_♯`.

*Cochains.* Fix a `Γ`-invariant smooth triangulation of `H` with a `Γ`-invariant order of the vertices of each simplex, and a finite *list* of simplices, one from each orbit. `K^j` = the `Γ_1`-invariant functions `c(ω,σ)`, `σ` a `j`-simplex, square integrable over `(Ω x simplices)/Γ_1`. By restriction to the list `K^j` is a finite sum of copies of `L²(Ω)`. `K'^j = L²(Y) ⊗ C^j_(2)(H)`, with `Γ_2` acting diagonally, is a finite sum of copies of `L²(M)`. For a Hilbert `M`-module `K` of finite dimension `𝒰(K)` is its extension to `𝒰`, the completion in the measure topology. `H^j_𝒰`, `H'^j_𝒰` are the cohomologies of `𝒰(K^*)`, `𝒰(K'^*)`.

*Functions as elements of `𝒰(K^j)`.* Let `u` be a `Γ_1`-invariant measurable function on `Ω x {j-simplices}`, and suppose there are `Γ_2`-invariant subsets of `Ω`, increasing to `Ω`, with indicators `e_i`, such that `e_iu`, restricted to the list, is square integrable for each `i`. Then `[u] = lim e_iu` exists in `𝒰(K^j)`, since `(e_l - e_i)u` lies in a submodule whose dimension tends to 0. It does not depend on the choice of the `e_i` (use products). And `δ[u] = [δu]`: for `σ` in the list let `g_lσ_l` be its faces, `σ_l` in the list, and let `e'_i` be the indicator of the set of `ω` such that `g_l^(-1)ω` is in the i-th set for all `l` and `σ`. It is `Γ_2`-invariant, increases to 1, and `e'_iδ(e_iu) = e'_iδu`.

## Step 1. The pairing

For closed `α, β in A^k`:   `∫ α ∧ β = ∫ Pα ∧ Pβ`. Indeed `∫ du ∧ β = 0` for `u` with compact support along `H`, and such `du` are dense in `closure(dA^(k-1))`, since `H` is complete. On `𝓗_A` we have `∫ α ∧ β = ± <α, *β̄>`, and `*` is an `M`-linear isometry of `𝓗_A`, because `N = 2k`.

## Step 2. `F^*` is bounded on harmonic forms

For `a in 𝓗` and `f in L^∞(Y)` let `T(f,a)_ω = f(ω) F_ω^* a`. The family is `Γ_1`-invariant, since `F_(gω)(gy) = F_ω(y)`. For every fixed `y`

    ∫_Ω |a(F_ω(y))|^2 dm(ω) = ∫_X Σ_(h in Γ_2) |a(hF_ω(y))|^2 dm(ω) <= C m(X) ‖a‖^2,                             (2)

by (1): the balls of radius 1 around the points `hz`, `h in Γ_2`, cover each point at most `C` times, uniformly in `z`, as `Γ_2` is cocompact. As `|Λ^k dF| <= C` (here `k >= 3` is needed), `‖T(f,a)‖_♯ <= C ‖f‖_∞ ‖a‖`. So `T(f,a)` is in `A^k`; it is smooth and closed along `H`.

## Step 3. If `d = 0`, the image is isotropic

By Lemma 4 of [R], for almost every `ω` the number of solutions of `F_ω(y) = z`, counted with sign, is `d` for almost every `z`. The lemma needs that the minors of order `N-1` and `N` are integrable over the quotient; they are bounded. By (2) and the inequality of Cauchy and Schwarz `F_ω^*(a ∧ b)` is absolutely integrable over `H` for almost every `ω`. So the area formula gives `∫_H F_ω^*(a ∧ b) = d ∫_H a ∧ b`, and

    ∫ T(f,a) ∧ T(g,b) = d · ∫_Y fg · ∫_H a ∧ b.

Let `W` be the closure of the span of all `PT(f,a)` in `𝓗_A`. It is invariant under `L^∞(Y)` and under `Γ_2`, since `h T(f,a) = T(f∘h^(-1), (h^(-1))^* a)`; so it is an `M`-module. It is also invariant under complex conjugation. Suppose `d = 0`. By Step 1 `∫ α ∧ β = 0` for all `α, β in W`. So

    W ⊥ *W.                                                                                                        (3)

## Step 4. The image is everything

**(i) From forms to cochains.** For a smooth invariant family `α` with `‖α‖_♯ < ∞` let `I(α)(ω,σ) = ∫_σ α_ω`. By Cauchy and Schwarz `I(α)` is in `K^j`, with norm at most `C‖α‖_♯`. *If `α` is closed, then `I(α) - I(Pα)` is in `closure(δK^(k-1))`.*

Let `P_t = e^(-tΔ)` along `H`, computed for almost every `ω` in `L²(H)`. The integrals of the kernels of `P_t` and `d^*P_t` over `H` are at most `C(t)` and `C(t)t^(-1/2)`, uniformly in the point. By Minkowski's inequality `‖P_tα‖_♯ <= C(t)‖α‖_♯` and `‖d^*P_tα‖_♯ <= C(t)t^(-1/2)‖α‖_♯`, with `C(t)` bounded on bounded intervals. Let `u = ∫_0^t d^*P_sα ds`. Then `‖u‖_♯ < ∞`. Integrating from `ε` to `t` and letting `ε -> 0` gives `du = α - P_tα`, as `d` is closed. Since also `d^*u = 0`, `Δu` is smooth, so `u` is smooth. By Stokes `I(α) - I(P_tα) = δI(u)`. Finally `‖P_1β‖_♯ <= C‖β‖` for invariant `β`, since the sums `Σ_(g in Γ) |p_1(y,gy')|` over the heat kernel are bounded. So `‖P_tα - Pα‖_♯ <= C‖P_(t-1)α - Pα‖`, and this tends to 0 for `t -> ∞` by the spectral theorem.

By Dodziuk's theorem in each fibre `I` induces an isomorphism from `𝓗_A` to the reduced cohomology `ker δ / closure(δK^(k-1))`. An injective bounded `M`-linear map with dense image between Hilbert modules of finite dimension becomes an isomorphism over `𝒰`. So image and closure of the image of `δ` have the same extension, and `𝒰(𝓗_A) = H^k_𝒰`. In the same way `𝒰(L²(Y) ⊗ 𝓗) = H'^k_𝒰`, with `f ⊗ a` going to the class of `f ⊗ I(a)`.

**(ii) Maps without bounds.** *Let `ψ_ω: C_*(H) -> C_*(H)` be a measurable family of chain maps with `ψ_((g,h)ω)(gσ) = hψ_ω(σ)`. The values are finite chains; no common bound is assumed. Then `(ψ^*c)(ω,σ) = c([ω], ψ_ω(σ))` defines an `M`-linear map `ψ^*: 𝒰(K'^*) -> 𝒰(K^*)` that commutes with `δ`.*

Let `X_i ⊂ X` be increasing sets with union `X` such that `X_i -> Y` is at most `i`-to-one, and such that for `ω in X_i` and `σ` in the list `ψ_ω(σ)` has at most `i` simplices, coefficients at most `i`, and lies in the ball `B(o,i)`. They exist, because `X -> Y` is countable-to-one. Let `e_i` be the indicator of `Γ_2X_i`. *`e_iψ^*` is bounded:* its square norm at `c` is at most

    i^3 Σ_σ ∫_(X_i) Σ_(h in Γ_2) Σ_(τ in ψ_ω(σ)) |c([hω], hτ)|^2 dm(ω).

A pair `(y,τ')` in `Y x {simplices}` is hit by `(ω,h,τ)` only if `hτ = τ'` with `τ` in `B(o,i)`, which leaves at most `C_i` elements `h`, and for each of them at most `i` points `ω in X_i` over `h^(-1)y`. So the sum over `h` and `τ` is at most `C_i i‖c‖^2` for each `σ`. The range of `(e_l - e_i)ψ^*` lies in a submodule whose dimension tends to 0. So the `e_iψ^*` converge in the measure topology, and the limit is `ψ^*`, with values as in the paragraph on functions above; by that paragraph it commutes with `δ`.

*The other direction.* Let `φ_ω: C_*(H) -> C_*(H)` be a measurable family of chain maps with `φ_((g,h)ω)(hτ) = gφ_ω(τ)`. It gives `(φ^*c)([ω],τ) = c(ω, φ_ω(τ))`, a map `𝒰(K^*) -> 𝒰(K'^*)`. Here let `D` be a fundamental domain for `Γ_1` in `Ω` and `D_i ⊂ D` increasing sets with union `D` such that `D_i -> X` is at most `i`-to-one and, for `ω in D_i` and `τ` in the list, `φ_ω(τ)` has at most `i` simplices, coefficients at most `i`, and lies in `B(o,i)`. We cut off by the function `(y,hτ) -> 1_(D_i)(h^(-1)y)`, `τ` in the list, where `D` is identified with `Y`. It is `Γ_2`-invariant, so it commutes with `M`. For each of the at most `C_i` simplices `gσ` in `B(o,i)` the map `(ω,h) -> g^(-1)hω` from `D_i x Γ_2` to `Ω` is at most `i`-to-one, and the bound follows as before.

*Homotopies and compositions.* The same holds for measurable equivariant families of chain homotopies, on either side; there only the size of the values matters. And `(ψφ)^* = φ^*ψ^*`, `(φψ)^* = ψ^*φ^*`, because both sides agree after multiplication by cut-offs that tend to 1.

**(iii) They exist.** `Γ_1 x Γ_2` acts freely on `Ω x {simplices}` by `(g,h)(ω,σ) = ((g,h)ω, gσ)`, with the fundamental domain `X x` list. So one can choose `ψ_ω(σ)` there, by induction on the dimension, filling cycles in the contractible space `H`. The choice is measurable, since there are only countably many chains with integer coefficients. In the same way one gets `φ`, and, as both preserve the augmentation, homotopies from both compositions to the identity. So `ψ^*: H'^j_𝒰 -> H^j_𝒰` is an isomorphism for all `j`.

**(iv) `[I(T(f,a))] = f ψ^*[I(a)]`.** We need Lipschitz chains `c_ω(σ)` in `H`, measurable in `ω`, with

    ∂c_ω(σ) + c_ω(∂σ) = F_ω(σ) - ψ_ω(σ),          c_((g,h)ω)(gσ) = h c_ω(σ).

By induction on the dimension let `c_ω(σ)` be the geodesic cone over the cycle `F_ω(σ) - ψ_ω(σ) - c_ω(∂σ)` from the point `F_ω(v)`, `v` the first vertex of `σ`. (In dimension 0 this is a chain of augmentation 0.) Let `b(ω,σ') = ∫_(c_ω(σ')) a` for simplices of dimension `k-1`. As `a` is closed, Stokes gives, as functions of `ω` and `σ`,

    I(T(f,a)) - f ψ^*I(a) = δ(f b).

`fb` is in `𝒰(K^(k-1))`: choose the `X_i` so that also, for `ω in X_i` and `σ'` in the list, `c_ω(σ')` lies in `B(o,i)` and has mass at most `i`. Then `‖e_i b‖^2 <= Σ_(σ') ∫_(X_i) Σ_h i^2 sup_(hB(o,i)) |a|^2 dm <= C_i ‖a‖^2`, by (1).

**(v) Conclusion.** By (i) and (iii) `ψ^*` gives an isomorphism `J: 𝒰(L²(Y) ⊗ 𝓗) -> 𝒰(𝓗_A)`. By (iv) and (i) `J(f ⊗ a) = PT(f,a)`, and this is in `W`. Let `q` be the projection of `𝓗_A` to the orthogonal complement of `W`; it is `M`-linear. So `qJ` is `M`-linear, continuous in the measure topology, and 0 on the span of the `f ⊗ a`. This span is dense in the norm, hence also in the measure topology. So `qJ = 0`. As `J` is onto, `q = 0`, that is,

    W = 𝓗_A.                                                                                                       (4)

`𝓗_A ≠ 0`, because `𝓗 ≠ 0`. If `d = 0`, then (3) and (4) give `W ⊥ *W = W = 𝓗_A`, a contradiction. So `d ≠ 0`.

## Step 5. End

*The two sides have the same size.* Let `n_j` be the number of `j`-simplices in the list and `χ = Σ (-1)^j n_j` the Euler characteristic of `Γ\H`. By (iii) the alternating sums of the dimensions of `K^j` and `K'^j` agree: `χ m(X)/m(Y) = χ`. The second one is, by (i), applied in every degree, `±dim_M (L²(Y) ⊗ 𝓗) ≠ 0`. So `χ ≠ 0` and `m(X) = m(Y)`.

*The map is an isometry.* By Lemma 3 and Lemma 4 of [R]

    m(X) v >= E_1(|Jac F|) >= |d| m(Y) v >= m(X) v.

So `|Jac F_ω| = 1` almost everywhere, and by continuity everywhere, for almost every `ω`. By Lemma 3 of [R] `F_ω` is a local isometry of the complete, simply connected space `H`, hence an isometry. `Θ(ω) = F_ω` is the equivariant map. The map in the other direction is not needed.

*From `Γ` to all statements.* This is due to Bader, Furman and Sauer ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193)), as in Section 8 of [R]. `Isom(H)` acts faithfully on the boundary `B`, and `Γ` acts on it minimally and strongly proximally; so by their Lemma 2.4 `Isom(H)` is strongly ICC relative to `Γ`, and by Lemma A.8 there is at most one map `Θ`. Lemma A.5 treats couplings that are not ergodic. By Proposition 2.9 `Isom(H)` is taut. By Theorem 2.1 a countable group that is measure equivalent to a lattice in `Isom(H)` has a homomorphism to `Isom(H)` with finite kernel whose image is closed and has finite covolume; it is countable, hence discrete, hence a lattice. None of this needs that `Isom(H)` is connected. []

## Tests

- *`N = 2`.* Minors of order 1 are not bounded, so Step 2 fails, and so does the volume bound. This fits: surface groups are not rigid.
- *`N = 4`* (`SO(4,1)`, `SU(2,1)`). Minors of order 2 are bounded only by `C κ^(-1/2)`, `κ` as in Lemma 2 of [R], so `T(f,a)` need not be square integrable. Not treated here.
- *Odd `N`.* There are no L² harmonic forms. Not treated here.
- *Three hyperbolic planes*, `N = 6`. The minors of order 3 are not bounded. The method gives nothing, as it should.
- *Twisting along a splitting.* If `Γ = A *_C B` and `θ: Y -> A` is `C`-equivariant for conjugation, one can twist the action of `B` by `θ` and gets a new coupling of `Γ` with itself, in general not integrable. The image of the measure of `Y` is a finite `C`-invariant measure on the countable set `A`, so almost every value of `θ` commutes with a subgroup of finite index in `C`. If `C` is the group of a totally geodesic hypersurface, this forces `θ = 1`. So the construction gives no counterexample. For `N = 2` and `C` cyclic it gives new couplings.
- *A homomorphism of degree 0* gives no coupling, there is no `φ`, and `ψ^*` need not be onto. Steps 1 to 3 remain true.

## References for the older results

- *L² harmonic forms of symmetric spaces:* A. Borel, *The L²-cohomology of negatively curved Riemannian symmetric spaces*, Ann. Acad. Sci. Fenn. Ser. A I Math. 10 (1985), 95-105; J. Dodziuk, *L² harmonic forms on rotationally symmetric Riemannian manifolds*, Proc. Amer. Math. Soc. 77 (1979), 395-400. We know the statement from M. Olbrich, *L²-invariants of locally symmetric spaces*, Doc. Math. 7 (2002), 219-237 ([arXiv:math/0009039](https://arxiv.org/abs/math/0009039)), Theorem 1.1 (a).
- *De Rham's theorem for L² cohomology:* J. Dodziuk, *de Rham-Hodge theory for L²-cohomology of infinite coverings*, Topology 16 (1977), 157-165; known to us from quotations.
- *L² cohomology under measure equivalence:* D. Gaboriau, *Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHES 95 (2002), 93-150, showed that the L² Betti numbers of measure equivalent groups are proportional (known to us from quotations); R. Sauer, *L²-Betti numbers of discrete measured groupoids* ([arXiv:math/0312411](https://arxiv.org/abs/math/0312411)), gave a proof by homological algebra. Here we need more than equal dimensions, namely that one particular map is an isomorphism; (ii) and (iii) prove this directly.
- *Dimension and affiliated operators:* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Springer 2002, Chapters 6 and 8; not opened by us. What is used is proved above.
