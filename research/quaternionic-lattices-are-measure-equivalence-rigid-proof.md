---
rg: 2
id: quaternionic-lattices-are-measure-equivalence-rigid-proof
kind: route
title: "The natural maps of a coupling have bounded minors of order at least 3, so in real dimension at least 4 they have a degree, one integer; it is computed by deforming measures on the boundary, is not 0, and leaves no room for anything but isometries"
target: quaternionic-lattices-are-measure-equivalence-rigid
requires:
  - kazhdan-cocycles-are-integrable
artifacts: []
---

## The reason

An integer does not change when you deform. That is the heart of the proof; the rest is to find the integer, a deformation that keeps it finite, and a volume bound that turns it into an isometry.

A coupling of a lattice with itself is a family of dictionaries between two copies of the same geometry `H`, one for each point `ω`. Each dictionary has a trace at infinity, a map `Φ_ω` of the boundary to itself. This needs no integrability. Besson, Courtois and Gallot turn a map of the boundary into a map `F_ω: H -> H` inside: send `y` to the barycentre of the image of the visual measure of `y`. In dimension at least 3 such a map never increases volume, and where it preserves volume its derivative is an isometry. There is such a map in each direction. If both cover `H`, then the volume of each side is at least that of the other. So the volumes are equal, nothing is lost, and both maps are isometries. Then `ω -> F_ω` is the equivariant map to the isometry group that we want.

"Covers" means that the degree is not 0. On average over `ω` a degree makes sense if the minors of `F_ω` of order `N-1` and `N` are integrable. For the derivative itself we have no bound in advance: when the image measure is close to two atoms, the barycentre slides easily along the geodesic between them. But it slides *only* along that geodesic. One direction is bad and all others are good, and so good that every minor of order at least 3 is bounded. For `N >= 4` this is enough, and the degree is one integer for almost all `ω` and almost all points.

To see that it is not 0, go to the other copy and come back, and deform this round trip to the identity. The deformation is the simplest one: mix the two measures on the boundary, `(1-t)` of one and `t` of the other, and take the barycentre. The bounds are the same for all `t`, so the degree stays 1. One leg of the round trip has to be a map with integrable minors. This is the only place where integrability is used, and for cocompact lattices with property (T) it comes for free.

*Where to look for an error first:* Lemma 4 (the degree is one integer), because everything rests on it; then the uniform bound in Section 6; for Theorem 2 also the page `kazhdan-cocycles-are-integrable`.

## Results

`H` is a symmetric space of rank one of non-compact type, `N` its real dimension, with curvature between -4 and -1 (or constant -1). `G` is the identity component of its isometry group, `Γ` a torsion-free cocompact lattice in `G`. A *coupling* is a standard space `(Ω,m)` with commuting measure preserving actions of `Γ_1 = Γ` and `Γ_2 = Γ`, each with a fundamental domain of finite measure; we take it ergodic. We write `(g,h)ω`, `g in Γ_1`, `h in Γ_2`.

**Theorem 1.** *Let `N >= 4`. If the coupling is integrable, that is, if both cocycles are integrable for suitable fundamental domains, then there is a measurable `Θ: Ω -> Isom(H)` with `Θ((g,h)ω) = h Θ(ω) g^(-1)`. Hence `Isom(H)` is 1-taut in the sense of Bader, Furman and Sauer.*

For real hyperbolic spaces this is their Theorem B, which also covers `N = 3`. For complex hyperbolic spaces of complex dimension `n >= 2` they write (p. 10) that the question of rigidity, also with integrability, "remains open".

**Theorem 2.** *Let `H` be the quaternionic hyperbolic space of quaternionic dimension `n >= 2`, or the Cayley plane. Then the conclusion of Theorem 1 holds for every coupling, without any integrability. Hence `Sp(n,1)/±1` and `F_4(-20)` are taut, and every countable group that is measure equivalent to a lattice in one of them is, up to a finite normal subgroup, itself a lattice in the same group.*

The coupling is arbitrary. In the proof the fundamental domains are chosen so that both cocycles are integrable; for these lattices this is always possible, though it fails for badly chosen domains.

The natural maps are due to G. Besson, G. Courtois and S. Gallot. Their use for measurable cocycles is due to A. Savini, *Natural maps for measurable cocycles of compact hyperbolic manifolds* ([arXiv:1909.07712](https://arxiv.org/abs/1909.07712), J. Inst. Math. Jussieu 22 (2023), 421-448). Theorem 1 for complex hyperbolic spaces was announced by A. Savini, *Integrable tautness of isometries of complex hyperbolic spaces*, arXiv:2003.05237 (2020). The paper was withdrawn by its author in 2022; the note on arXiv names an issue in the proof of Lemma 3.7. The plan of the proof of Theorem 1 is from there: natural maps for couplings and bounded minors of order `N-1`, following S. Kim and I. Kim ([arXiv:1205.4787](https://arxiv.org/abs/1205.4787), Math. Z. 276 (2014), 1189-1213), who treat representations in groups of rank one. Lemma 3.7 compares the volume form pulled back by the natural maps with the bounded volume class. The proof here makes no such comparison and uses no bounded cohomology. It shows that the natural maps have a degree, one integer for almost all `ω` (Lemma 4). It finds that this is not 0 by going to the other side with a map whose minors are integrable (Lemma 5) and back with the natural map, and deforming this round trip to the identity: the measures on the boundary are mixed, with bounds that are the same at all times (Section 6). No statement from the withdrawn paper is used.

## 0. Notation

`B` is the boundary of `H`, `o in H` a base point, `β_b` the Busemann function with `β_b(o) = 0`. `ν_y` is the probability measure on `B` invariant under the stabilizer of `y`; `dν_y = e^(-hβ_b(y)) dν_o`, where `h` is the volume entropy. Let `δ = 1, 2, 4, 8` for the real, complex, quaternionic and Cayley spaces; so `N > δ` and `h = N + δ - 2`. We have

    Hess β_b >= I - dβ_b ⊗ dβ_b,          ∫ dβ_b(v)^2 dν_y(b) = |v|^2/N  for v in T_y H.              (0.1)

More exactly, let `u` be the unit vector dual to `dβ_b` and `P_u` the orthogonal projection to the `δ`-dimensional line over the complex numbers, quaternions or octonions that contains `u`. Then `Hess β_b = (I - uu^T) + (P_u - uu^T)`, with trace `h`.

For a probability measure `μ` on `B` without atoms, `z -> ∫ β_b(z) dμ(b)` is proper and strictly convex. Its minimum is `bar(μ)`. It does not depend on `o`, and `bar(gμ) = g bar(μ)`, `bar(ν_y) = y`.

`X = Γ_2\Ω`, `Y = Γ_1\Ω`, both with finite measure and ergodic for the other group. `M = Γ\H`, `v = vol(M)`.

`|Λ^k A|` is the norm of the k-th exterior power, `|Λ^0 A| = 1`. All constants `C` depend only on `H`, `Γ` and choices made for them.

*Two kinds of quotients.* Let `E_1(f)` be the integral of a function `f` on `Ω x H` that is invariant under `(g,h)(ω,y) = ((g,h)ω, gy)`, over the quotient by this action. This quotient is `X x_Γ H`, of measure `m(X)v`. `E_2(f)` is the same for the action `((g,h)ω, hz)`; the quotient has measure `m(Y)v`.

## 1. Boundary maps, without integrability

**Lemma 1.** *There is a measurable `Φ: Ω x B -> B` with `Φ_((g,h)ω)(gb) = hΦ_ω(b)` almost everywhere. For almost all `ω` the measure `Φ_ω ν_o` has no atoms.* By symmetry there is `Φ'` with `Φ'_((g,h)ω)(hb) = gΦ'_ω(b)`.

*Proof.* We use: `Γ_1` acts amenably on `(B,ν_o)`, and `Γ_1` is ergodic on `X x B x B` (Howe and Moore, for the diagonal group acting on `(G x X)/Γ_1`). Also `Γ_2` has no invariant probability measure on `B`. A measurable map `f` on `Ω x B^k` is called *equivariant* if `f((g,h)ω, gb) = h f(ω,b)`.

(i) *There is no equivariant map from `Ω` to `Γ_2` or to the sets of one or two points of `B`.* It would be a `Γ_2`-equivariant map on `Y`. The image of the finite measure of `Y` would be a finite invariant measure on `Γ_2`, or, with half of the mass at each of two points, an invariant probability measure on `B`.

(ii) By amenability there is an equivariant `p: Ω x B -> Prob(B)`. Suppose `p` has no atoms of mass `>= 1/2` on a set of positive measure, hence almost everywhere. Then `f = bar(p)` is an equivariant map to `H` (the barycentre exists and is unique if all atoms have mass less than 1/2, since such a measure does not sit on two points). By ergodicity its values lie in one orbit `Γ_2 z_0`, which is countable. So `f(ω,b) = f(ω,b')` on a set of positive measure of `(ω,b,b')`, hence almost everywhere, and `f` depends only on `ω`. This contradicts (i), as `Γ_2 z_0 = Γ_2`.

(iii) So the set `A(ω,b)` of atoms of mass `>= 1/2` has one or two elements, the same number almost everywhere. Suppose it has two. By ergodicity the number of common points of `A(ω,b)` and `A(ω,b')` is constant.
*Two:* `A` depends only on `ω`; this contradicts (i).
*One:* fix `ω` and `b_1, b_2` with `A = {p,q}` and `{p,r}`. Almost every `A(ω,b)` meets both in one point, so it contains `p` or is `{q,r}`. The second happens only on a null set of `b`, since two such sets would be equal. So `p` depends only on `ω`; this contradicts (i).
*None:* `(A(ω,b), A(ω,b'))` is in the space of pairs of disjoint two-point sets. `Γ_2` acts properly on it, because the barycentre of the four points with equal weights is a continuous equivariant map to `H`. By ergodicity its values lie in one orbit. So `A` takes countably many values, and `A(ω,b) = A(ω,b')` on a set of positive measure; a contradiction.
So `A(ω,b)` is one point `Φ_ω(b)`.

(iv) If `Φ_ω ν_o` has atoms for a set of `ω` of positive measure, then `Φ_ω(b) = Φ_ω(b')` on a set of positive measure, hence almost everywhere, and `Φ` depends only on `ω`; this contradicts (i). []

## 2. Barycentres and their derivatives

A bound of this kind for `k >= 3` is due to Besson, Courtois and Gallot, Acta Math. 183 (1999), 145-169 (we know it as quoted by Kim and Kim).

**Lemma 2.** *Let `μ` be a probability measure on `B` without atoms, `q = bar(μ)`, `H_μ = ∫ dβ_b ⊗ dβ_b dμ` and `K_μ = ∫ Hess β_b dμ` at `q`. Then for `k >= 1`, with `κ = 1 -` the largest eigenvalue of `H_μ`,*

    |Λ^k (K_μ^(-1) H_μ^(1/2))|  <=  2^(k-1) κ^((k-3)/2).

*For `k >= 3` this is at most `2^(k-1)`.*

*Proof.* `H_μ` has trace 1; let `λ_1 >= λ_2 >= ...` be its eigenvalues. `κ > 0`, since `μ` has no atoms. For `i >= 2` we have `λ_i <= κ` and `λ_i <= 1/2`. So `|Λ^k H_μ^(1/2)| = (λ_1 ... λ_k)^(1/2) <= κ^((k-1)/2)`. By (0.1) `K_μ >= I - H_μ`. So the i-th smallest eigenvalue of `K_μ` is at least `1 - λ_i`, that is, at least `κ` for `i = 1` and at least 1/2 for `i >= 2`. Hence `|Λ^k K_μ^(-1)| <= 2^(k-1)/κ`. []

**The natural maps.** `F_ω(y) = bar(Φ_ω ν_y)` and `F'_ω(z) = bar(Φ'_ω ν_z)`. They are smooth, and

    F_((g,h)ω)(gy) = h F_ω(y),          F'_((g,h)ω)(hz) = g F'_ω(z).

*The derivative.* `F_ω(y)` is the point `q` with `∫ dβ_(Φ_ω(b))(w) e^(-hβ_b(y)) dν_o(b) = 0` for all `w in T_q H`. Differentiate in the direction `v in T_y H`. With `μ = Φ_ω ν_y`:

    <K_μ dF_ω(v), w> = h ∫ dβ_(Φ_ω(b))(w) dβ_b(v) dν_y(b).                                             (2.1)

**Lemma 3** (Besson, Courtois and Gallot; Ruan for the Cayley plane). *Let `N >= 3`. Then `|Jac F_ω| <= 1`. If `|Jac F_ω(y)| = 1`, then the derivative of `F_ω` at `y` is an isometry.*

*Proof.* We first show, for every `μ` without atoms and at every point,

    det(H_μ)^(1/2) / det(K_μ) <= (√N/h)^N,   with equality only if H_μ = I/N.                           (2.2)

This inequality is known, with the case of equality: Besson, Courtois and Gallot, Geom. Funct. Anal. 5 (1995), 731-799, Appendix B; and for the Cayley plane, where their proof had a gap, Y. Ruan, Math. Z. 306 (2024), Paper No. 4, Corollary 4.9 ([arXiv:2203.14418](https://arxiv.org/abs/2203.14418)). The following proof treats all cases at once. The concavity of `log det` and the maximum over the eigenvalues are from Besson, Courtois and Gallot, whose paper we know through Ruan's. For the Cayley plane the map `T` below takes the place of the complex structures. That `det T(H) >= det H` follows from a theorem of S. Nayak, *The Hadamard determinant inequality - extensions to operators on a Hilbert space*, J. Funct. Anal. 274 (2018), 2978-3002 ([arXiv:1704.05421](https://arxiv.org/abs/1704.05421), Corollary 4.16): a positive linear map that preserves the identity and the trace does not lower the determinant. For matrices there is a short argument by majorization, given below; the first reader found it before we knew that theorem. Ruan proves the inequality there by another way and leaves undecided whether this step holds (arXiv version, (15) and p. 13).

*`K_μ` is a linear function of `H_μ`.* For `δ >= 2` there is a linear map `T` on symmetric matrices with `T(uu^T) = (P_u - uu^T)/(δ-1)` for all unit vectors `u`. For the complex and quaternionic spaces `T(A)` is the mean of `J A J^T` over the `δ-1` complex structures `J`. For the Cayley plane let `S_1, ..., S_9` be the symmetric anticommuting involutions of `R^16` that define `Spin(9)`. Then `P_u = (I + Σ_i <S_i u,u> S_i)/2` for unit vectors `u`. This is linear in `uu^T`, if one reads `I` as `tr(uu^T) I`. So `K_μ = (I - H) + (δ-1)T(H)` with `H = H_μ`.

*`T` does not lower the determinant.* `T` maps positive matrices to positive ones, `T(I) = I`, and `T` preserves the trace. So the eigenvalues of `T(H)` are majorized by those of `H`, and `det T(H) >= det H`.

*Reduction to eigenvalues.* We may assume `det H > 0`. `log det` is concave. We write `K_μ` as the mean of `h(I-H)/(N-1)` and `hT(H)` with the weights `(N-1)/h` and `(δ-1)/h`. This gives

    log( det(H)^(1/2)/det(K_μ) )  <=  const + ((N-1)/h) Σ_j f(λ_j),     f(x) = α log x - log(1-x),   α = (N-δ)/(2(N-1)),

where `λ_j` are the eigenvalues of `H`, with equality for `H = I/N`, since then both matrices are `(h/N)I`. (For `δ = 1` the second one is absent.) It remains to show that `Σ_j f(λ_j)`, for `λ_j > 0` with sum 1, is largest exactly when all `λ_j = 1/N`.

*The maximum.* `f` is strictly concave on an interval `(0,x_0)` and strictly convex on `(x_0,1)`. At a maximum in the interior `f'` has the same value at all `λ_j`. So those in `(0,x_0)` are equal, and those in `[x_0,1)` are equal. Two of them in `(x_0,1)` are impossible, since moving them apart increases the sum. If one is `x_0`, where `f'` is smallest, then all are `x_0`, and there is nothing to show. So at most one is above `x_0`. So the `λ_j` are `x, y, ..., y` with `y = (1-x)/(N-1)`, and the sum is a function `φ(x)` with

    x φ'(x) = α - c x/(1-x) - (N-1)x/(N-2+x),          c = (N-δ)/2 - 1 >= 0.

The right side is strictly decreasing and is 0 at `x = 1/N`. So `φ` has its only maximum there. *At the boundary:* if some `λ_j` tends to 0 and none tends to 1, the sum tends to `-∞`. If one tends to 1 and `s` is the sum of the others, then by concavity of the logarithm the sum is at most its value for equal others, `φ(1-s)`, up to an error that tends to 0 with `s`; and the limit of `φ` at 1 is smaller than `φ(1/N)`. This proves (2.2). (`c >= 0` holds for `N >= 3` in the real case, and for `N >= 4`, 8, 16 in the others.)

*Remark (a smaller exponent; not used below, and added after the two readings of this page).* The same proof gives, for `N >= 3`,

    det(H_μ)^(δ/h) / det(K_μ) <= (N^((N-2)/h)/h)^N,   with equality only if H_μ = I/N,

for the real, complex, quaternionic and Cayley spaces at once. In the reduction to eigenvalues `α` becomes `1/(N-1)`, and in the formula for `x φ'(x)` the number `c` becomes 0. The limit of `φ` at 1 is then `-log(N-1)`; it is still smaller than `φ(1/N)`, since `φ` decreases on `(1/N,1)`. Everything else stays. As `det(H_μ) <= N^(-N)`, and `δ/h <= 1/2` whenever `N >= δ+2`, this contains (2.2). For `δ = 1, 2, 4` it is the exponent of Besson, Courtois and Gallot, as Ruan reports it (arXiv version, p. 25, (2)). For the Cayley plane it is 8/22; Ruan gets `1/2 - ε` for some small `ε > 0`, and suspects that the stronger inequality needs stronger estimates or new ideas. We don't know whether 8/22 is best possible. For an exponent below 9/121 the left side is not largest at `H_μ = I/16`: take `H_μ = I/16 + tS_1` with small `t`, then `K_μ = (22/16)I + 6tS_1`. The remark was found by an AI agent that works on the Lean version of this proof, after a suggestion of the agent that read the Lean statements, and was checked by the author of this page.

*The Jacobian.* By (2.1), the inequality of Cauchy and Schwarz for determinants, and (0.1), `det(K_μ)|Jac F_ω| <= h^N det(H_μ)^(1/2) N^(-N/2)`. With (2.2) this gives `|Jac F_ω| <= 1`. Suppose equality. Then `H_μ = I/N` and `det K_μ = (h/N)^N`, by the equality in (2.2). The trace of `K_μ` is `h` (the trace of every `Hess β_b`), so `K_μ = (h/N)I` by the inequality of the means. Now (2.1) gives `(h/N)|<dF_ω(v),w>| <= h |v||w|/N`. So `|dF_ω| <= 1`, and as the determinant is `±1`, `dF_ω` is an isometry. []

Moreover `|Λ^k dF_ω| <= C` for `k >= 3`. Indeed, the right side of (2.1) is at most `h |v| <H_μ w, w>^(1/2)` in absolute value. So `dF_ω = K_μ^(-1) H_μ^(1/2) U` with `|U| <= h`, and Lemma 2 applies.

## 3. The degree is one integer

Let `Q: Ω x H -> H` be measurable, `Q_ω` locally Lipschitz for almost all `ω`, and

    Q_((g,h)ω)(gy) = h Q_ω(y)     (from the first side to the second).                                  (3.1)

**Lemma 4.** *Let `E_1(|Λ^(N-1) dQ| + |Λ^N dQ|) < ∞`. Then there is an integer `d` such that for almost all `(ω,z)` the number of the `y` with `Q_ω(y) = z`, counted with the sign of `Jac Q_ω(y)`, is `d`. For every bounded measurable `q` with `q((g,h)ω, hz) = q(ω,z)`*

    E_1( Jac Q_ω(y) · q(ω, Q_ω(y)) ) = d · E_2(q).

*In particular `E_1(Jac Q) = d m(Y) v`.*

*The same holds for maps with `Q_((g,h)ω)(gy) = g Q_ω(y)` ("from the first side to itself"), with `E_1` on both sides, and `E_1(Jac Q) = d m(X) v`. And it holds with the two sides exchanged.*

*Proof.* The map `(ω,y) -> (ω,Q_ω(y))` is equivariant from the first action to the second and gives a map of the quotients. The points over the class of `(ω,z)` correspond to the `y` with `Q_ω(y) = z`: if `(g,h)` fixes `ω` and `z`, then `h = e`, as `Γ` acts freely on `H`, and then `g = e`, as `Γ_1` acts freely on `Ω`. So the area formula gives, with `n(ω,z)` the number of solutions `y` and `D(ω,z)` the number with signs (points where `Q_ω` is not differentiable, or `Jac = 0`, have an image of measure 0),

    E_2(n) = E_1(|Jac Q|) < ∞,          E_1( Jac Q · q(ω,Q_ω) ) = E_2(D q).                             (3.2)

So `D` is finite, an integer and invariant under the second action. We show that `D(ω,·)` is constant for almost every `ω`.

Let `ξ` be a smooth form of degree `N-1` on `H` with compact support, and let `a >= 0` be a bounded measurable function on `Y`, that is, a `Γ_1`-invariant function on `Ω`. Put `ξ_ω = Σ_(h in Γ_2) a(h^(-1)ω) h_*ξ`. The sum is locally finite, `ξ_ω` and `dξ_ω` are bounded, uniformly in `ω`, and `ξ_((g,h)ω) = h_* ξ_ω`. Let `θ_ω = Q_ω^* ξ_ω`. This is a form on `H` with bounded coefficients on compact sets, `θ_((g,h)ω) = g_* θ_ω`, `|θ| <= C|Λ^(N-1) dQ|`, and `dθ_ω = Q_ω^* dξ_ω` in the weak sense, since `Q_ω` is locally Lipschitz; `|dθ| <= C|Λ^N dQ|`.

*Stokes.* Let `χ` be a smooth function with compact support on `H` and `Σ_(g in Γ) χ(gy) = 1`. Then

    E_1(dθ) = ∫_X ∫_H χ dθ_ω = - ∫_X ∫_H dχ ∧ θ_ω = - ∫_X ∫_(Γ\H) Σ_g g^*(dχ) ∧ θ_ω = 0.

All integrals converge absolutely, because `|dχ||θ|` has an integral of at most `C E_1(|θ|)`.

So by (3.2) `0 = E_1(Q^* dξ_ω) = E_2(D dξ_ω) = ∫_Y a(ω) ∫_H D(ω,z) dξ(z) dm(ω)`. As `a` was arbitrary, `∫_H D(ω,·) dξ = 0` for almost all `ω`, for all `ξ` in a countable set that is dense, in the `C^1` topology, among the forms with support in each fixed ball. `D(ω,·)` is locally integrable for almost all `ω`, since `E_2(n) < ∞`. So `D(ω,·)` is constant almost everywhere. The constant is an invariant function of `ω`, so by ergodicity it is one integer `d`. The formula is (3.2). For maps to the same side take `a` on `X` and `ξ_ω = Σ_g a(g^(-1)ω) g_*ξ`. []

**Consequence.** For `N >= 4`, `F` and `F'` satisfy the assumption, by the bounds in Section 2. Let `d`, `d'` be their degrees:

    E_1(Jac F) = d m(Y) v,          E_2(Jac F') = d' m(X) v.                                            (3.3)

This needs no integrability.

## 4. It is enough that d and d' are not 0

By Lemma 3 `|d| m(Y) v <= E_1(|Jac F|) <= m(X) v` and `|d'| m(X) v <= m(Y) v`. If `d` and `d'` are not 0, then `m(X) = m(Y)` and `|Jac F_ω| = 1` almost everywhere. As `F_ω` is smooth, this holds for almost all `ω` at all points. By Lemma 3 `F_ω` is a local isometry of the complete, simply connected space `H`, so it is an isometry. `Θ(ω) = F_ω` has the property wanted in Theorem 1. (That a cocycle of largest volume is standard is Theorem 1.2 of Savini, arXiv:1909.07712.)

We show `d' ≠ 0`. For `d` exchange the two sides.

## 5. One map with integrable minors

**Lemma 5.** *Let the cocycle `Γ_1 x X -> Γ_2` be integrable. There is `S: Ω x H -> H` with (3.1), locally Lipschitz in `y`, with `E_1(|Λ^j dS|) < ∞` for `j = 1, ..., N`.*

*Proof.* Integrability means: there is a measurable `z: Ω -> H` with `z(hω) = h z(ω)` for `h in Γ_2`, such that `d(z(g^(-1)ω), z(ω))` is integrable over `X` for each `g in Γ_1`. Take a triangulation of `M` by smooth simplices, lift it to `H`, and choose vertices `v_1, ..., v_m`, one in each orbit. Let `S_ω(g v_i) = z(g^(-1)ω)`. This satisfies (3.1) on the vertices.

Order the vertices of each simplex, invariantly under `Γ`. An edge goes to the geodesic between the images of its vertices, with constant speed. Extend `S` by induction to the simplices `Δ` of dimension `k >= 2`: let `c` be the centre of `Δ` and `p` the image of its first vertex, and let `S` map the segment from `c` to `θ in ∂Δ` to the geodesic from `p` to `S(θ)`, with constant speed. `S` is Lipschitz on each simplex, since in a space of negative curvature geodesics from `p` satisfy `d(γ(r),γ'(r)) <= r d(γ(1),γ'(1))`. Equivariance is clear. We write `rθ`, `0 <= r <= 1`, for the point of the segment at the fraction `r` from `c`.

Let `D(Δ)` be the sum of the lengths of the images of the edges of `Δ`. *Claim:* `∫_Δ |Λ^j dS| <= C(1 + D(Δ))` for `1 <= j <= dim Δ`. For `k = 1` this is clear. Let `k >= 2`, and let `L(θ) = d(p,S(θ))`; it is at most `D(Δ)`, since `S(Δ)` lies in every ball around `p` that contains the images of the vertices. At the point `rθ` the derivative of `S` in the radial direction has length `L`. For the directions along `∂Δ`, only the part orthogonal to the geodesic counts in a minor that contains the radial direction; by comparison with curvature -1 it is the image of `dS(θ)` under a linear map of norm at most `sinh(rL)/sinh(L) <= r`, and this has to be divided by `r`, because the sphere of radius `r` is smaller. The full derivative along `∂Δ` is at most `|dS(θ)|` in the same sense. So

- minors without the radial direction: at most `C|Λ^j dS(θ)|`;
- minors with it: at most `C L (sinh(rL)/sinh(L))^(j-1) r^(-(j-1)) |Λ^(j-1) dS(θ)|`.

The volume element is `C r^(k-1) dr dθ`, and `j <= k`. For `j >= 2` we have `∫_0^1 L sinh(rL)/sinh(L) dr = (cosh L - 1)/sinh L <= 1`. So

    ∫_Δ |Λ^j dS| <= C ∫_∂Δ ( |Λ^j dS| + |Λ^(j-1) dS| )   for j >= 2,       ∫_Δ |dS| <= C ∫_∂Δ ( |dS| + L ).

(For `j = k` the first term is missing.) By induction this proves the claim. Now take the integral over `X` and the sum over the finitely many simplices of `M`. []

## 6. The deformation

Let `S` be the map of Lemma 5. For `0 <= t <= 1` let

    m_t(ω,y) = (1-t) ν_y + t Φ'_ω ν_(S_ω(y)),          Q^t_ω(y) = bar( m_t(ω,y) ).

`m_t` has no atoms. Since `Φ'_((g,h)ω) ν_(S_((g,h)ω)(gy)) = Φ'_((g,h)ω) h ν_(S_ω(y)) = g Φ'_ω ν_(S_ω(y))`, the maps `Q^t` go from the first side to itself. `Q^0_ω(y) = y` and `Q^1_ω = F'_ω ∘ S_ω`.

*Derivative.* `Q^t_ω(y) = q(t, y, S_ω(y))`, where `q(t,y,s) = bar((1-t)ν_y + tΦ'_ω ν_s)` is smooth in all variables, by the implicit function theorem. Let `H_t`, `K_t` belong to `m_t(ω,y)`. As in Section 2,

    <K_t ∂_y q(v), w> = (1-t) h ∫ dβ_b(w) dβ_b(v) dν_y(b),
    <K_t ∂_s q(ζ), w> =   t   h ∫ dβ_(Φ'_ω(b))(w) dβ_b(ζ) dν_s(b).

By the inequality of Cauchy and Schwarz both are at most `h |v| <H_t w,w>^(1/2)` and `h |ζ| <H_t w,w>^(1/2)`, because `(1-t)∫ dβ_b(w)^2 dν_y` and `t∫ dβ_(Φ'_ω(b))(w)^2 dν_s` are at most `<H_t w,w>`, and `(1-t)`, `t` are at most their square roots. So

    dQ^t = K_t^(-1) H_t^(1/2) ( U_1 + U_2 dS ),          |U_1|, |U_2| <= h.

By Lemma 2, for `k = N-1 >= 3` and `k = N`:

    |Λ^k dQ^t|  <=  C Σ_(j=0..k) |Λ^j dS|,     with the same C for all t, ω, y.                         (6.1)

*The degree.* By (6.1) and Lemma 5, Lemma 4 applies to every `Q^t`. It gives integers `d_t` with `E_1(Jac Q^t) = d_t m(X) v`. For almost all `(ω,y)`, `Jac Q^t_ω(y)` is continuous in `t`, and by (6.1) it is bounded by one integrable function. So `d_t` is continuous in `t`, hence constant. As `Q^0` is the identity, `d_t = 1` for all `t`.

*Conclusion.* `Jac Q^1_ω(y) = Jac F'_ω(S_ω(y)) · Jac S_ω(y)`. Lemma 4 for `S`, with degree `d_S` and the bounded function `q(ω,z) = Jac F'_ω(z)`, which is invariant since `Γ` preserves the orientation, gives with (3.3)

    m(X) v = E_1(Jac Q^1) = d_S · E_2(Jac F') = d_S d' m(X) v.

So `d_S d' = 1` and `d' ≠ 0`. With Section 4 this gives the map `Θ` of Theorem 1; that `Isom(H)` is 1-taut follows in Section 8. []

## 7. Where integrability is used

Only in Lemma 5: the lengths of the images of the edges have to be integrable. Sections 1 to 4 hold for every coupling.

## 8. Theorem 2

`Γ` has property (T) and is hyperbolic. By `kazhdan-cocycles-are-integrable` every cocycle of `Γ` over an ergodic probability measure preserving action with values in `Γ` is cohomologous to one in `L^p`, for some `p > 1`. A change of the cocycle is a change of the fundamental domain. This applies to both cocycles, and the two domains may be chosen independently of each other: Lemma 5 uses one of them for `S` from the first side to the second and the other one for the map back. So Theorem 1 holds for every ergodic coupling of `Γ` with itself; `N = 4n >= 8` or `N = 16`.

*From `Γ` to the statement.* The rest is due to Bader, Furman and Sauer, *Integrable measure equivalence and rigidity of hyperbolic lattices* ([arXiv:1006.5193](https://arxiv.org/abs/1006.5193)); we have read the statements and their proofs there.

- *Uniqueness.* `Γ` acts minimally and strongly proximally on `B`, as every lattice does. By their Lemma 2.4 the group of homeomorphisms of `B`, and with it `Isom(H)`, is strongly ICC relative to `Γ`. By Lemma A.8 there is at most one map `Θ`.
- *Couplings that are not ergodic:* Lemma A.5.
- *From `Γ` to `Isom(H)`:* Proposition 2.9. So `Isom(H)` is taut. In the situation of Theorem 1 it is 1-taut, because a cocompact lattice is integrable.
- *Every other group:* Theorem 2.1. Let `Λ` be a countable group that is measure equivalent to a lattice in the taut group `Isom(H)`. Then `Λ` is measure equivalent to `Isom(H)`, and there is a homomorphism of `Λ` to `Isom(H)` with finite kernel whose image is closed and has finite covolume. A countable closed subgroup is discrete, so the image is a lattice. []

For the two families of Theorem 2, `Isom(H)` is connected: it is `Sp(n,1)/±1` and `F_4(-20)`. Torsion-free cocompact lattices exist by theorems of Borel and Selberg.

## 9. Tests

- *`N = 2`.* Lemma 3 fails: `det(H_μ)^(1/2)/det(I-H_μ)` is unbounded for `N = 2`. The proof of Lemma 4 for `F` does not apply either, since minors of order 1 are not bounded. This fits: surface groups are not rigid.
- *`N = 3`.* Minors of order 2 are of size `κ^(-1/2)`. The method needs one more estimate there. Theorem 1 is known in this case (Bader, Furman and Sauer).
- *Real hyperbolic spaces.* Theorem 1 agrees with Theorem B of Bader, Furman and Sauer, which has another proof.
- *Theorem 2 needs property (T) of `Γ` only through integrability.* For `SO(n,1)` and `SU(n,1)` the question without integrability stays open here.
- *A cocycle that does not come from a coupling,* for example from a homomorphism of `Γ` to another lattice that has degree 0. Then there is no boundary map `Φ'` back, and Section 6 does not start.
