---
rg: 2
id: even-rank-one-lattices-are-measure-equivalence-rigid-proof
kind: route
title: "The middle L² pairing detects the degree of the natural map of a coupling"
target: even-rank-one-lattices-are-measure-equivalence-rigid
requires:
  - quaternionic-lattices-are-measure-equivalence-rigid
artifacts: []
---

[R] denotes the [companion proof](quaternionic-lattices-are-measure-equivalence-rigid-proof.md). We use its notation and Lemmas 1–4, all proved without integrability or property (T). The [statement and literature discussion](even-rank-one-lattices-are-measure-equivalence-rigid.md) give the context.

## The argument

Start with an ergodic self-coupling of a torsion-free cocompact lattice. The natural maps of [R] have a common integer degree `d` almost surely. Their Jacobians have absolute value at most one, with equality only at isometric differentials. Once we know that the fundamental domains have equal measure, a nonzero degree will force equality.

Put `N = 2k`. Pullback multiplies the integral pairing of harmonic `k`-forms by `d`. The bound on minors of order `k >= 3` makes these pullbacks square integrable in the coupling. The key point is that their harmonic projections, with bounded coefficients from the base, span a dense subspace. Step 4 proves this by comparing the natural maps with simplicial chain maps in both directions. A zero degree would make the nondegenerate middle pairing vanish identically.

## Theorem

**Theorem A.** *Let `H` be real hyperbolic space of even dimension `N >= 6`, complex hyperbolic space of complex dimension at least 3, quaternionic hyperbolic space of quaternionic dimension at least 2, or the Cayley hyperbolic plane. Then `Isom(H)` is taut, without any integrability. Hence every countable group that is measure equivalent to a lattice in `Isom(H)` is, up to a finite normal subgroup, a lattice in `Isom(H)`.*

## Setting

Use the notation of [R], Sections 0 to 4, except that `M` below denotes an algebra. `Γ` is a torsion-free cocompact lattice in the identity component of `Isom(H)` (Borel, Selberg), `Γ_1 = Γ_2 = Γ`, `v = vol(Γ\H)`. The commuting measure preserving actions on the standard coupling space `(Ω,m)` are jointly ergodic, with finite positive measure fundamental domains. `X = Γ_2\Ω`, `Y = Γ_1\Ω`. We have `F_((g,h)ω)(gy) = hF_ω(y)`, `F_ω` is smooth, and `|Λ^j dF_ω| <= C` for `j >= 3`. `N = 2k`, `k >= 3`. `C` is a constant that may change from line to line and does not depend on `ω` or on points; `C_i` may depend on `i`.

`M = L^∞(Y) ⋊ Γ_2`, a finite von Neumann algebra with its trace normalized using `m/m(Y)` on `Y`. `M` acts on `L²(Ω)`: `L^∞(Y)` by multiplication, `Γ_2` by translation. We also regard `X` as a fundamental domain for `Γ_2` in `Ω`. Cutting `X` into countably many pieces on which `Ω -> Y` is injective, with images `Y_j`, gives `L²(Ω) = ⊕ L²(M)1_(Y_j)`, of dimension `m(X)/m(Y)`. In fact a piece with image `Y_j` and its translates have coordinates `(hx,h)` in the regular representation, where `x in Y_j` and `h in Γ_2`. The action on `Y` need not be free. Multiplication by a bounded `Γ_2`-invariant function commutes with `M`.

`𝓗` = the L² harmonic `k`-forms on `H`, with complex values. `𝓗 ≠ 0`, and there are no L² harmonic forms in other degrees. Indeed the complex ranks of the isometry algebra and its maximal compact subalgebra agree in each case (respectively `k, k, n+1, 4` for the four families, with `n` the quaternionic dimension), so Olbrich’s Theorem 1.1(a) applies. By elliptic estimates

    |a(z)|^2 <= C ∫_(ball of radius 1 around z) |a|^2     for a in 𝓗.                                         (1)

*Forms.* `A^j` = the `Γ_1`-invariant measurable families `α = (α_ω)` of `j`-forms on `H`, square integrable over `(Ω x H)/Γ_1`. It is an `M`-module. For almost every `ω`, `α_ω` is an L² form on the complete manifold `H`. So `A^k ∩ ker d = 𝓗_A ⊕ closure(dA^(k-1))`, `𝓗_A` = the families of harmonic forms; `P` is the projection to `𝓗_A`. For invariant families let `‖α‖_♯^2 = sup_y ∫_Ω |α_ω(y)|^2 dm(ω)`. As `Γ` is cocompact, `‖α‖ <= C‖α‖_♯`.

*Cochains.* Fix a `Γ`-invariant smooth triangulation of `H` with a `Γ`-invariant order of the vertices compatible on faces (lift an ordered triangulation of the quotient), and a finite *list* of simplices, one from each orbit. `K^j` = the `Γ_1`-invariant functions `c(ω,σ)`, `σ` a `j`-simplex, square integrable over `(Ω x simplices)/Γ_1`. By restriction to the list `K^j` is a finite sum of copies of `L²(Ω)`. `K'^j = L²(Y) ⊗ C^j_(2)(H)`, with `Γ_2` acting diagonally, is a finite sum of copies of `L²(M)`. Write `δ,δ'` for the two bounded simplicial coboundaries. In the first complex the differential is taken at fixed `ω`, before restricting to the list.

## Step 1. The pairing

Integrate over `(Ω × H)/Γ_1`, or equivalently over `D × H` for a fundamental domain `D` of `Γ_1`. For closed `α, β in A^k` we have `∫ α ∧ β = ∫ Pα ∧ Pβ`. Indeed `∫ du ∧ β = 0` for `u` with compact support along `H`, and such `du` are dense in `closure(dA^(k-1))`, since `H` is complete. On `𝓗_A` we have `∫ α ∧ β = ± <α, *β̄>`, and `*` is an `M`-linear isometry of `𝓗_A`, because `N = 2k`.

## Step 2. The pullbacks are square integrable

For `a in 𝓗` and `f in L^∞(Y)` let `T(f,a)_ω = f(ω) F_ω^* a`. The family is `Γ_1`-invariant, since `F_(gω)(gy) = F_ω(y)`. For every fixed `y`

    ∫_Ω |a(F_ω(y))|^2 dm(ω) = ∫_X Σ_(h in Γ_2) |a(hF_ω(y))|^2 dm(ω) <= C m(X) ‖a‖^2,                             (2)

by (1): the balls of radius 1 around the points `hz`, `h in Γ_2`, cover each point at most `C` times, uniformly in `z`, as `Γ_2` is cocompact. As `|Λ^k dF| <= C` (here `k >= 3` is needed), `‖T(f,a)‖_♯ <= C ‖f‖_∞ ‖a‖`. So `T(f,a)` is in `A^k`; it is smooth and closed along `H`.

## Step 3. If `d = 0`, the image is isotropic

By Lemma 4 of [R], for almost every `ω` the number of solutions of `F_ω(y) = z`, counted with sign, is `d` for almost every `z`. The lemma needs that the minors of order `N-1` and `N` are integrable over the quotient; they are bounded. Taking `f = 1` in Step 2 and integrating over `D × H` gives fibrewise L² pullbacks almost everywhere. Thus `F_ω^*(a ∧ b)` is absolutely integrable over `H` by Cauchy–Schwarz. So the area formula gives `∫_H F_ω^*(a ∧ b) = d ∫_H a ∧ b`, and

    ∫ T(f,a) ∧ T(g,b) = d · ∫_Y fg · ∫_H a ∧ b.

Let `W` be the closure of the span of all `PT(f,a)` in `𝓗_A`. It is invariant under `L^∞(Y)` and under `Γ_2`, since `h T(f,a) = T(f∘h^(-1), (h^(-1))^* a)`; so it is an `M`-module. It is also invariant under complex conjugation. Suppose `d = 0`. By Step 1 `∫ α ∧ β = 0` for all `α, β in W`. So

    W ⊥ *W.                                                                                                        (3)

## Step 4. The projected pullbacks span a dense subspace

The difficulty is that the coupling gives chain maps with finite values but no common bound. We cut them off, keeping track of the von Neumann dimension of the error. All operators between Hilbert spaces in this argument are bounded for each fixed cutoff. Their norms can grow arbitrarily fast.

### (i) Integration on simplices

Write `R` and `R'` for the orthogonal projections onto the reduced cohomology spaces of `K` and `K'`, realized as `ker δ ∩ (im δ)^⊥` in each degree (use `δ'` on `K'`). In particular they kill the closures of the coboundaries. For smooth families write `I(α)(ω,σ) = ∫_σ α_ω`. Cauchy–Schwarz on the finite list gives `‖I(α)‖ <= C‖α‖_♯`. Harmonic families satisfy `‖α‖_♯ <= C‖α‖` by (1), integrated over `Ω` and using bounded overlap of translates of unit balls.

By Dodziuk's L² de Rham theorem for a covering of a compact triangulated manifold, integration followed by projection induces a bounded isomorphism from harmonic forms to reduced simplicial cohomology. This applies fibre by fibre. Indeed, choosing a fundamental domain `D` for `Γ_1` identifies the complexes on the first side with the complexes on `H` tensored with `L²(D)`. The second side uses `L²(Y)`. The isomorphisms are `M`-linear by naturality under deck transformations. Thus in degree `k`

    RI : 𝓗_A → ran R,                  R'I : L²(Y) ⊗ 𝓗 → ran R'

are isomorphisms. On the second side `I(f ⊗ a) = f ⊗ I(a)`.

We also need the following fact for smooth closed families with `‖α‖_♯ < ∞`:

    RI(α) = RI(Pα).                                                                              (4)

Here one cannot simply restrict an L² limit to a simplex. Choose finitely many smooth vector fields spanning every tangent space of the compact quotient, and lift them. Let `L_t` be the composition of their flows for times `t_1,...,t_l`. Average `I(L_t^*α)` against a smooth probability density supported sufficiently near `t = 0`, and call the result `Jα`. These flows commute with deck transformations. For each `y`, the map `t ↦ L_t y` is a submersion at 0 and throughout a common small parameter box by compactness. Its pushforward of the density has uniformly bounded density on a fixed-radius ball about `y`, by submersion charts on a finite cover modulo `Γ`. The spatial derivatives of the flows are uniformly bounded there. Consequently

    |(Jα)(ω,σ)|² <= C ∫_(fixed neighbourhood of σ) |α_ω|².

The neighbourhoods have bounded overlap, so `J` is bounded from L² forms to L² cochains. It carries smooth compactly supported exact forms with compactly supported primitives to coboundaries by Stokes. Such differentials are dense in the closure of the exact forms by completeness, also after tensoring with `L²(D)`. Hence `RJα = RJPα`.

For closed `α`, Stokes on the prisms `(s,y) ↦ L_(st)y`, `0 <= s <= 1`, gives `Jα - I(α) = δu`, where `u` integrates `α` over the averaged prisms on faces. Indeed `‖u‖ <= C‖α‖_♯` by Cauchy–Schwarz on the bounded parameter domains and the finite list, since the prism derivatives are uniformly bounded. This works also for `Pα` and proves (4).

### (ii) A cutoff estimate

For a bounded `M`-linear operator `S` write `r(S) = dim_M closure(im S)`. By polar decomposition this equals the dimension of `(ker S)^⊥`. Thus

    r(S + T) <= r(S) + r(T),             r(ST) <= min(r(S),r(T)).

The first inequality follows by using the addition map on the closures of the two images. Dimension is faithful and additive on orthogonal sums. Concretely, in sums of copies of `L²(M)` it is the sum of the traces of the diagonal entries of the range projection in the commutant. We write `S_i ≃ T_i` if `r(S_i - T_i) → 0`. Either side of such a relation can be composed with any sequence of bounded module maps, with no uniform norm estimate.

Here are the coordinates for applying this observation. Write `Σ_j` for the oriented simplices with the chosen order and `ℒ_j` for the orbit list. The row spaces for the two cochain modules, with their respective `Γ_2` fundamental domains, are

    Z_j  = (Ω × Σ_j)/Γ_1,                X × ℒ_j,
    Z'_j = Y × Σ_j,                      Y × ℒ_j.

Both have a free `Γ_2` action and a projection to `Y`, denoted by `π`. The modules are the L² spaces of these rows. In the first line a row represented by `(ω,gσ)` has list coordinates `(g^(-1)ω,σ)`. On each fundamental domain we can partition into countably many measurable pieces on which `π` is injective and measure preserving onto its image, as in the decomposition of `X` above. Hence an invariant set of rows meeting its fundamental domain in measure `b` supports a submodule of dimension `b/m(Y)`.

Consider a formal rule from either cochain space to either one, of the form

    (Sc)(z) = Σ_w s(z,w)c(w),

with measurable, equivariant finite rows, and `π(w) = π(z)` for each term. Equivariance means simultaneous `Γ_2` translation leaves the coefficients unchanged. There are invariant sets of output rows increasing to all rows on which this formula, extended by zero elsewhere, gives bounded `M`-linear operators `S_i`.

To see this, partition the pairs `(z,w)` into countably many invariant pieces. First take `z` in its fundamental domain. Specify its injectivity piece, the element `h in Γ_2` putting `h^(-1)w` in the input fundamental domain, and the injectivity piece there. Then `π(h^(-1)w) = h^(-1)π(z)` determines the input row uniquely, and conversely. This is a measure preserving partial bijection. Translating by `Γ_2` extends it to an equivariant partial bijection, since both actions on rows are free with the indicated fundamental domains. Enumerate the pieces. Keep a whole row if all its terms belong to the first `i` pieces and all coefficients have modulus at most `i`. The operator is a sum of at most `i` weighted partial bijections, hence bounded. It commutes with multiplication by functions on `Y` and with translation, as required.

Any identity between finite sums and compositions of such rules holds with `≃` after cutoff. For each output row only finitely many rows are consulted in the whole calculation. Eventually they are all retained. The exceptional output rows form invariant sets meeting the finite fundamental domain in measure tending to zero, by dominated convergence. The difference has range supported there. The partial bijections also show that null sets of input rows cause no problem. This proves the estimate for compositions, including those that cross from one complex to the other and back.

### (iii) The coupling on reduced cohomology

Choose measurable augmentation-preserving simplicial chain maps (with finite integral chains as values)

    ψ_((g,h)ω)(gσ) = hψ_ω(σ),             φ_((g,h)ω)(hτ) = gφ_ω(τ)

from the first copy of `H` to the second and back. On `Ω × Σ_j` the joint action for the first formula has fundamental domain `X × ℒ_j`, and for the second `D × ℒ_j`. Choose vertices there, then fill the already prescribed boundaries inductively. Contractibility gives the fillings, and choosing the first in an enumeration of integral chains ensures measurability. The same induction on the two sides supplies equivariant chain homotopies of the two composites to the identities.

The pullback rules are

    (Ac)(ω,σ) = c([ω],ψ_ω(σ)),           (Bc)([ω],τ) = c(ω,φ_ω(τ)),

where `[ω] in Y` and evaluation on chains is linear. They are well defined on rows by the displayed equivariance. They and the two homotopies satisfy (ii). With `A_i : K' → K`, `B_i : K → K'` their cutoffs and `U_i` the cutoff of the first cochain homotopy, we get

    δ A_i ≃ A_i δ',       δ' B_i ≃ B_i δ,       A_i B_i ≃ 1 + δ U_i + U_i δ,

and the analogous identity for `B_i A_i`. In every degree we claim

    R A_i R' B_i R ≃ R,                       R' B_i R A_i R' ≃ R'.                            (5)

Indeed, `R A_i B_i R ≃ R` by the homotopy. Decompose `1 - R' = E' + C'` into the projections onto `closure(im δ')` and `(ker δ')^⊥` in this degree. We have

    r(R A_i E') = r(R A_i δ') → 0,          r(C' B_i R) = r(δ' B_i R) → 0.

The first equality uses density and boundedness for each fixed `i`. The second holds because the two maps have identical kernels. Both limits follow from the cochain identities and `Rδ = δR = 0` in the relevant degrees. This proves the first half of (5), and interchanging the two complexes gives the second. In particular the two reduced cohomologies have equal dimension, since the first product factors through `ran R'` and the second through `ran R`. No closed range assumption on a coboundary operator was needed.

### (iv) Comparison with the natural map

Let `Q` be the orthogonal projection in `K^k` onto the complement of `RI(W)` **inside** `ran R`. This is a module projection since `RI` is a bounded module isomorphism on harmonic families and `W` is closed and invariant. Thus `QR = Q`, `Qδ = 0`, and `QI(T(f,a)) = 0` by (4). We will show `Q A_i R' ≃ 0`.

Regard simplicial chains as Lipschitz singular chains using the compatible vertex orders. There are measurable Lipschitz chains `c_ω(σ)` satisfying

    ∂c_ω(σ) + c_ω(∂σ) = F_ω(σ) - ψ_ω(σ),          c_((g,h)ω)(gσ) = h c_ω(σ).

Inductively cone the cycle `F_ω(σ) - ψ_ω(σ) - c_ω(∂σ)` from `F_ω(v)`, with `v` the first vertex. In degree zero the cycle has augmentation zero. Geodesic coning preserves Lipschitz regularity by convexity of distance, is measurable and commutes with isometries. For `a in 𝓗` put `b_a(ω,σ') = ∫_(c_ω(σ')) a` on the `(k-1)`-simplices. Stokes gives the pointwise identity

    I(T(f,a)) - A(f ⊗ I(a)) = δ(f b_a).                                                        (6)

We do not yet know that the primitive `f b_a` is square integrable. On `X × ℒ_(k-1)` retain the rows where the chain lies in `B(o,i)` and has mass at most `i`, extend this cutoff by `Γ_2`, and set the other values to zero. Call the result `b_(a,i)`. It belongs to `K^(k-1)`, since

    ‖b_(a,i)‖² <= |ℒ_(k-1)| m(X) i² Σ_(h in Γ_2) sup_(hB(o,i)) |a|² <= C_i ‖a‖²

by (1) and bounded overlap for each fixed radius. The sets increase to all rows and are independent of `f,a`.

Replace `A,b_a` in (6) by `A_i,b_(a,i)`. The identity holds except on the discarded rows of `A_i` and rows with a discarded face. These sets are invariant and decrease to the empty set up to null sets. Thus the error lies in a **single** closed submodule `V_i` of dimension tending to zero, simultaneously for all `f,a`. Applying `Q` gives

    Q A_i(f ⊗ I(a)) in closure(Q V_i).

Moreover `Q A_i E' ≃ 0` by (iii). Since `f ⊗ I(a)` is closed, subtracting its `E'` component gives its `R'` component. Those components `R'(f ⊗ I(a))` span a dense subspace of `ran R'` by (i). Boundedness at fixed `i` and the dimension bound for a sum therefore give

    r(Q A_i R') <= dim_M V_i + r(Q A_i E') → 0.

### (v) Nonvanishing of the degree

Multiplying (5) by `Q` yields `Q ≃ Q A_i R' B_i R ≃ 0`. Thus the fixed projection `Q` has dimension zero and vanishes. By (i), `W = 𝓗_A`. This space is nonzero, since it identifies over `D` with `L²(D) ⊗ 𝓗`. If `d = 0`, (3) would make the whole space orthogonal to itself, as the Hodge star maps it onto itself. Hence `d ≠ 0`.

## Step 5. From nonzero degree to tautness

*The two sides have the same size.* Let `n_j` be the number of `j`-simplices in the list and `χ = Σ (-1)^j n_j` the Euler characteristic of `Γ\H`. For either complex, the alternating sum of module dimensions equals the alternating sum for reduced cohomology. Indeed, polar decomposition identifies `(ker δ)^⊥` in one degree with the closure of the coboundaries in the next, so their dimensions cancel. By (5) and the list descriptions of the two complexes,

    χ m(X)/m(Y) = χ.

By the de Rham isomorphism of Step 4(i) in every degree and the concentration of L² harmonic forms in degree `k`, the right side is `(-1)^k dim_M (L²(Y) ⊗ 𝓗) ≠ 0`. Hence `m(X) = m(Y)`.

*The map is an isometry.* By Lemma 3 and Lemma 4 of [R]

    m(X) v >= E_1(|Jac F|) >= |d| m(Y) v >= m(X) v.

So `|Jac F_ω| = 1` almost everywhere, and by continuity everywhere, for almost every `ω`. By Lemma 3 of [R] `F_ω` is a local isometry of the complete, simply connected space `H`, hence an isometry. `Θ(ω) = F_ω` is the equivariant map. Measurability follows by evaluation on a countable dense set. With the order of the two actions used by Bader, Furman and Sauer, the tautening map is `Θ^(-1)`.

*From `Γ` to all statements.* This is due to Bader, Furman and Sauer ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193)), as in Section 8 of [R]. `Isom(H)` acts faithfully on the boundary `B`, and `Γ` acts on it minimally and strongly proximally; so by their Lemma 2.4 `Isom(H)` is strongly ICC relative to `Γ`, and by Lemma A.8 there is at most one map `Θ`. Lemma A.5 treats couplings that are not ergodic. By Proposition 2.9 `Isom(H)` is taut. By Theorem 2.1 a countable group that is measure equivalent to a lattice in `Isom(H)`, hence to `Isom(H)` itself by transitivity, has a homomorphism to `Isom(H)` with finite kernel whose image is closed and has finite covolume. This countable closed subgroup is discrete by the Baire category theorem, hence a lattice. The full group `Isom(H)` is unimodular and second countable, as required, even when disconnected. ∎

## Dimension restrictions

- For real dimension 2 there is no uniform first derivative estimate and the volume argument fails. Surface groups do not have the asserted rigidity.
- For real dimension 4, including the complex hyperbolic plane, the bound in Lemma 2 of [R] for order 2 contains `κ^(-1/2)`. It does not supply the uniform estimate used in Step 2.
- In odd real dimension the L² harmonic space used in Step 4 is absent.

## References for the older results

- *L² harmonic forms of symmetric spaces:* A. Borel, *The L²-cohomology of negatively curved Riemannian symmetric spaces*, Ann. Acad. Sci. Fenn. Ser. A I Math. 10 (1985), 95-105; J. Dodziuk, *L² harmonic forms on rotationally symmetric Riemannian manifolds*, Proc. Amer. Math. Soc. 77 (1979), 395-400. We know the statement from M. Olbrich, *L²-invariants of locally symmetric spaces*, Doc. Math. 7 (2002), 219-237 ([arXiv:math/0009039](https://arxiv.org/abs/math/0009039)), Theorem 1.1 (a).
- *De Rham's theorem for L² cohomology:* J. Dodziuk, *de Rham-Hodge theory for L²-cohomology of infinite coverings*, Topology 16 (1977), 157–165. See also A. Carey, M. Farber and V. Mathai, [*Determinant lines, von Neumann algebras and L² torsion*](https://arxiv.org/pdf/dg-ga/9610002#page=22), equation (61), for the statement with integration on simplices.
- *L² cohomology under measure equivalence.* D. Gaboriau, [*Invariants ℓ² de relations d’équivalence et de groupes*](https://www.numdam.org/item/PMIHES_2002__95__93_0/), Publ. Math. IHES 95 (2002), 93–150. See §4.3, especially Lemma 4.12, for approximating measurable chain maps and homotopies, and Theorem 6.3 for proportionality. R. Sauer, [*L²-Betti numbers of discrete measured groupoids*](https://arxiv.org/abs/math/0312411), gives a homological approach. Step 4 needs the comparison with a specified geometric pullback in addition to equality of dimensions.
- *Dimension.* W. Lück, *L²-Invariants: Theory and Applications to Geometry and K-Theory*, Springer, 2002, Chapters 1 and 6. Step 4(ii) spells out the range dimension estimates used here.
