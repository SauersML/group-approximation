# Draft: neighbourhoods of the set of curvature tensors in dimension 4

*Status, 17 December 2026: a proof with two open inputs, (I1) and (I2) below, read by nobody but its author. The statement is OPEN. Question page: `research/curvature-identifies-closed-manifolds.md`.*

**Statement wanted.** *Every closed 4-manifold `M` has a metric `g` and an `ε > 0` such that every closed 4-manifold `N` with a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

Notation as in `curvature-set-identifies-closed-4-manifolds-proof` ("the exact text"): `C` = curvature tensors, dimension 20; `Λ_ξ = {ξ^2∧H}`, dimension 6; `T = so·R + S(V)` = tangent space of `A = A(g)`, dimension 10; `Du = β(∂u)`, a system with constant coefficients on `R^4`, whose symbol at `ζ` has the kernel `Λ_ζ`. Only real `ζ` matter here, because we use Fourier transforms.

**The two open inputs.**
- **(I1)** *The set of all `R` for which a map from flat `R^4` into the orbit `O(4)·R` can satisfy the Bianchi identity without being constant has codimension at least 5.* Section 4 reduces this to the rank of one explicit matrix with 360 columns that is linear in `R`; the rank is 360 for a generic `R`, but the codimension is not known, and the obvious certificate for it is too large to compute.
- **(I2)** *The self-crossings of `A` are harmless.* `A` crosses itself over the finitely many points of `M` where `R` is fixed by an involution `γ` with two eigenvalues -1. Section 2, case 4 gives a sufficient condition, an inequality for the 1-jet of the curvature at these points. It fails for all 900 random 1-jets that were tried, and it holds for the special ones constructed there. What is missing is a metric that has such 1-jets at all its crossings.

## 0. The metric

`g` is generic near a metric for which `Pf(R)` and `p_1(R)` have no common zero (Proposition 6 of the exact text). For generic `g`, by counting (jets of the curvature are free):
- `Σ_0`, the points where the stabilizer of `R` is larger than `{1,-1}`, is finite.
- `so·R ∩ Λ_ξ = 0` for all real `ξ ≠ 0` and all points of `M` (codimension at least 5; Lemma 3 of the exact text with `ξ` not null).
- `Σ`, the points where `T` meets some real `Λ_ξ`, is a closed surface, disjoint from `Σ_0`. The intersection is a line `R w_0` in one `Λ_ξ`, except at finitely many *double points*, where there are two such pairs `(ξ,w_0)`, `(ξ',w_0')`. Let `A_Σ` be the part of `A` over `Σ`, of dimension 8. It is given by two equations `p_4 = p_5 = 0` with independent differentials.
- `w_0` is tangent to `A_Σ` only over finitely many *exceptional points* of `Σ`, which are not double points, and there the contact is of first order only.

*Where the equations come from.* Let `a` be in `A_Σ`. Near `ξ` the spaces `{y in Λ_ζ^⊥ : y ⊥ T'}` for a complement `T'` of `w_0` in `T` form a vector bundle of rank 5, and `y -> <y,w_0>` maps it onto the functions that vanish at `[ξ]`, which has codimension 3. So there are sections `e_1, e_2, e_3` with `<e_i,w_0>` = local coordinates at `[ξ]`, and two sections `e_4, e_5` orthogonal to `T`. By Serre's theorem there are, for some degree `q`, polynomials `y_4(ζ), y_5(ζ)` of degree `q` with values in `Λ_ζ^⊥ ∩ T^⊥` and `y_i(ξ) = e_i`. They give differential operators `y_i(∂)` with

    <y_i(∂), t> = 0 for functions t with values in T,       <y_i(∂), u> = 0 whenever Du = 0.          (1)

(`y_i(ζ)` is of the form `β_ζ^* P_i(ζ)`.) They depend smoothly on `a` in `A_Σ`. For the points `b` of `A` near `a` let `p_i(b)` be the pairing of `e_i` with the vector of `T_bA` near `w_0`.

## 1. One blow-up

Fix `α` with `1/3 < α < 1/2`. For a metric `h` on `N` with `A(h)` in the `ε`-neighbourhood of `A`, let `φ(s)` be the largest oscillation of the curvature on balls of radius at most `s`, in frames that are parallel along radii, as in the proof for `n >= 5`.

**Proposition 1.** *There are `C` and `s_0`, depending on `g` only, with `φ(s) <= C( s^α + ε^(1/3) )` for `s <= s_0`.*

*Proof, first part.* Suppose not. For a sequence `h_j`, `ε_j`, let `s_j` maximize `(φ_j(s) - jε_j^(1/3)) / s^α` over `(0,s_0]`; the maximum `m_j` tends to infinity, and it is attained, because `φ_j(s) = O(s)` for the fixed smooth metric `h_j`. So `s_j -> 0`, and with `φ_j = φ_j(s_j)`

    φ_j(s) <= 2 (s/s_j)^α φ_j  for all s_j <= s <= s_0,  and for s <= s_j up to a term jε_j^(1/3) <= φ_j;     φ_j >= m_j s_j^α.    (2)

*A detail:* the term `jε_j^(1/3)` may be as large as `φ_j` itself. Take the maximum of `φ_j(s)/s^α` over all `s` with `φ_j(s) >= jε_j^(1/3)` instead; below `s_j` one then has `φ_j(s) <= max( (s/s_j)^α φ_j, jε_j^(1/3) )`. If `jε_j^(1/3)/φ_j` does not tend to 0, replace `j` by a sequence that tends to infinity more slowly. So we may assume `ε_j = o(φ_j^3)`, and the limits below satisfy the bound for all scales.

Rescale by `s_j` around the centre of a ball where the oscillation `φ_j` is attained. The rescaled functions `u_j`, on balls of radius `ρ_j = s_0/s_j -> ∞`, satisfy `Du_j = O(s_j^2)` with at most polynomial growth. A subsequence converges locally uniformly in the sense of (2).

*If `φ_j -> δ > 0`:* the limit `u : R^4 -> A` is Hölder continuous, not constant, and `Du = 0`. Section 3 and Section 4 exclude this.

*If `φ_j -> 0`:* choose `a_j` in `A` within `O(ε_j)` of the value at the centre, `a_j -> a`, `W_j = (u_j - a_j)/φ_j`. The limit `W : R^4 -> C` satisfies `DW = 0`,

    osc of W on balls of radius r is at most r^α for ALL r > 0, and equal to 1 for one ball of radius 1,          (3)

up to a constant, and its values are tangent to `A` at `a`. Section 2 shows that `W` is constant, a contradiction. []

## 2. The linear limits

**Case 1: `a` is not over `Σ` or `Σ_0`.** The values of `W` are in `T`, and `T ∩ Λ_ζ = 0` for all real `ζ ≠ 0`. So the Fourier transform of `W` has the support `{0}`, `W` is a polynomial, and by (3) constant.

**Case 2: `a` is over a point of `Σ` that is neither exceptional nor double.** The Fourier transform of `W` is supported on the line `Rξ`. So `W` is a polynomial in the coordinates other than `x_1 = <ξ,x>`, with coefficients that are distributions in `x_1`; by (3) `W = f(x_1)`, and `ξ⊗f'` is in the kernel of `β`. So `W = f(x_1) w_0` up to a constant, with a Hölder continuous function `f`. Say `<e_4, k(w_0,w_0)> ≠ 0`, where `k` is the second fundamental form of `A` at `a`; this is the derivative of `p_4` along `w_0`, up to a factor. Let `a'_j` be the point of `A_Σ` next to `a_j`, `d_j` its distance.
- *`d_j = O(φ_j)`.* Use `a'_j` as base point; this adds a bounded constant to `W_j`. Write `A` near `a'_j` as a graph `a'_j + t + k_j(t,t)/2 + O(|t|^3)`. By (1), with the operator that belongs to `a'_j`, the linear term `t` drops out, and `y_4(∂)·( φ_j^2 k_j(W_j,W_j)/2 + O(φ_j^3) + O(ε_j) ) = O(s_j^2)`. Divide by `φ_j^2`. As `s_j <= φ_j^(1/α)` and `1/α > 2`, the limit is `∂_1^q ( <e_4,k(w_0,w_0)> (f+c)^2 ) = 0`. So `(f+c)^2` is a polynomial of growth `2α < 1`, hence constant, and `f` is constant.
- *`φ_j = o(d_j)`.* Now the linear term of `A` at `a_j`, seen from `a'_j`, gives `y_i(∂)·( <N_j, W_j> φ_j )` with `N_j = O(d_j)`, and the quadratic term is `O(φ_j^2) = o(d_jφ_j)`. Divide by `d_jφ_j`: the limit is `∂_1^q( c_i f ) = 0` with `c_i = lim p_i(a_j)/d_j`, and `(c_4,c_5) ≠ 0`. So `f` is constant.

**Case 2', double points.** `W = f(x_1)w_0 + f'(x_1')w_0'` with `x_1' = <ξ',x>`. The same computation gives `c_1∂_1^q f^2 + c_2 ∂_1'^q f'^2 + P(∂)(f f') = 0` with a form `P` in two variables that is not 0 for generic `g`, and `c_1, c_2 ≠ 0`. Differentiating by `x_1` and `x_1'` one sees that the Fourier transform of `f f'` lies on finitely many lines. So one of `f, f'` is constant, which leads back to case 2, or both are trigonometric polynomials with `P(∂)(ff')` of frequencies different from those of `f^2`; then `∂_1^q f^2 = 0`. *To be written out.*

**Case 3: exceptional points.** Now `<e_i,k(w_0,w_0)> = 0` for `i = 4, 5` at `a`, and for one `i` the coefficient of third order is not 0. Here rates are needed.
- *The smooth part is negligible.* On the ball of radius `ρ_j` write `W_j` as a singular integral of the nonlinear terms, plus a solution of the linear equation. The second part is `F(x_1)w_0` plus a smooth function whose slope near the centre is `O(ρ_j^(α-1)) = O(s_j^(1-α))`. By (2) `s_j^α = o(φ_j)`, and `α < 1/2`, so `s_j^(1-α) = o(φ_j)`.
- *So* `W_j = f_j w_0 + φ_j G_j + o(φ_j)`, where `G_j` is an operator of order 0 applied to `k(W_j,W_j)`, and `∂_a f_j = φ_j ∂_1( c_a f_j^2 + O(φ_j) )` for the directions `a ≠ 1`. This is the equation of a plane wave whose direction turns with its phase.
- *The equation of third order.* Insert this into (1). All terms converge at once after division by `φ_j^3`, except `φ_j^(-1)∂_a(f_j^2)`.
- *A chain rule.* **Lemma 2.** *`φ_j^(-1)∂_a(f_j^2) - (4/3) c_a ∂_1(f_j^3) -> 0` as distributions.* *Proof.* Mollify with length `l_j`. For functions that are uniformly in `C^α` the commutators satisfy `(f^2)^l - (f^l)^2 = O(l^(2α))` and `∂f^l = O(l^(α-1))` (Constantin, E and Titi used this for the Euler equations). So `f^l∂_a f^l = φ_j( (2/3)c_a∂_1(f^l)^3 + O(l^(3α-1)) + O(φ_j l^(α-1)) )` in the sense of distributions, and the replacement of `f_j^2` by `(f_j^l)^2` on the left costs `O(l^(2α)/φ_j)`. All errors tend to 0 if `φ_j^(1/(1-α)) << l_j << φ_j^(1/(2α))`. This is possible because `1/(1-α) > 1/(2α)`, that is, `α > 1/3`. []
- *Conclusion.* The limit equation is `∂_1^q Q(f) = 0` with a polynomial `Q` of degree at most 3 that is not constant: divide by the largest of `|p(a_j)|φ_j`, `|<e,k_j(w_0,w_0)>|φ_j^2`, `φ_j^3`. So `Q(f)` is a polynomial of growth `3α`; if it is not constant, it is of first degree at least, and `f` grows at least like `r^(1/3)` and has a root singularity or is smooth of growth `>= 1`; compare with (3) for small and for large `r`. *To be written out:* `α > 1/3` excludes a growth or a singularity of exponent exactly 1/3 or 1/2 only by using both ends of (3).

**Case 4: self-crossings.** Let `a` be over a point of `Σ_0`, fixed by `γ`. Then `W` has values in `T ∪ γT`. Let `C = C_+ + C_-` be the eigenspaces of `γ`, of dimension 12 and 8, and `so = so_+ + so_-`. As `W = τR + S(v)` or `τR + γS(v)`,

    W_+ = τ_+R + S(v)_+,      W_- = τ_-R ± S(v)_- .

The sign may change where `v = 0`. Suppose

- **(I2)** for all real `ζ ≠ 0` the space `(Λ_ζ)_+` of the parts in `C_+` of all elements of `Λ_ζ` meets `T_+ = so_+·R + S(V)_+` only in 0.

`T_+` has dimension 6, and `(Λ_ζ)_+` has dimension at most 6. `W_+` has values in `T_+`, and `DW = 0`. So the Fourier transform of `W_+` is supported in `{0}`, and `W_+` is constant by (3). As `S(v)_+ + τ_+R` determines `v` (for generic `S`), `v` is constant. If `v ≠ 0`, the sign is constant too, by continuity. So `W` has values in `so·R` plus a constant, and `so·R ∩ Λ_ζ = 0`. So `W` is constant.
*1-jets with (I2).* Let `Π_1`, `Π_2` be the eigenplanes of `γ` for -1 and 1. An element of `C_+` consists of `A = R_1212`, `B = R_3434`, a form `q(x,y) = R(x,y,x,y)` of bidegree (2,2) on `Π_1 × Π_2`, and `R_1234`, which is 0 on `T_+`. Let `ζ = (p,r)` with `p, r ≠ 0`, `t = |r|^2/|p|^2`, and `p', r'` orthogonal to `p, r`. Then `(A,B,q)` is in `(Λ_ζ)_+` if and only if `q`, its two first derivatives and its mixed second derivative vanish at the point `(p',r')` of the torus `RP^1 × RP^1`, and `tA = β`, `B = tα`, where `α`, `β` are the coefficients of the two pure squares in the expansion of `q` at this point.
The elements of `K_1` with values in `C_+` are given by `c` in `S^3Π_1⊗S^2Π_2`, `c'` in `S^2Π_1⊗S^3Π_2` and two linear functions `l`, `l'`: `S(a) = (l(a), 0, D_a c)` for `a` in `Π_1`, `S(b) = (0, l'(b), D_b c')` for `b` in `Π_2`. Take bases `a_0, a_1` and `b_0, b_1` with `l(a_0) = l'(b_0) = 0`, `l(a_1) = l'(b_1) = L`.
Let `U = S^2_0Π_1 ⊗ S^2_0Π_2`, the forms that are traceless in both variables, of dimension 4. As `cos 2θ, sin 2θ` have a constant Wronskian, `q -> (q, q_x, q_y, q_xy)` is an isomorphism from `U` to `R^4` at every point of the torus. Suppose that the form of `R` is in `U` and not conformal; then the two rotations give two independent elements of `U`. Choose `c`, `c'` so that `D_{a_0}c` and `D_{b_0}c'` complete them to a basis of a space `U'` near `U`, and so that the traces are `tr_2 c = -x_1^3/3 - e x_0^2x_1`, `tr_1 c' = -y_1^3/3 - e y_0^2y_1` with a small `e > 0`. An element of `T_+` with the four conditions at `(p',r')` is determined by its values `A = xL`, `B = yL`, and `β = β_1x + β_2y`, `α = α_1x + α_2y` with bounded coefficients. So the condition on `(x,y)` has the determinant

    (tL - β_1)(L - tα_2) - tα_1β_2 = tL^2 - t^2Lα_2 - β_1L + tO(1).

As `U` has trace 0, and `D_{a_0}c` has the trace `-2e x_0x_1`, one gets `β_1 = -x_1^2 - e x_0^2 - 2ke x_0x_1` at `p' = (x_0,x_1)`, with a bounded function `k`. This is negative for small `e`, because `k^2e^2 < e`. In the same way `α_2 < 0`. So the determinant is positive for all `t > 0` if `L` is large. For `ζ` in `Π_1` an element of `(Λ_ζ)_+` has `q = <x,p>^2 h(y)`, of rank one in `x`, while the traces above are definite; so (I2) holds there too.
*A metric with such 1-jets.* The tensors fixed by an involution form an irreducible cone `F` of codimension 4. Only an open part `F_good` of it is covered by the construction. Formally the points of `Σ_0` can be moved along `F` into `F_good`. To realize this by a metric one needs convex integration for the condition that the curvature avoids `F - F_good` and the common zeros of `Pf` and `p_1`. This condition is ample if both sets meet the spaces `R + Λ_ξ` in codimension at least 2, for all `R` outside a set of codimension at least 5. For the second set this is clear, because `Pf` and `p_1` are affine on `R + Λ_ξ`. For the first there is only a count of dimensions. *To be written out.*

## 3. Entire solutions with values in A

**Proposition 3.** *Let `u : R^4 -> A` be continuous with `Du = 0`. Then the map `f : R^4 -> M` below `u` is constant.*

*Proof.* On the open set where `f` is not in `Σ` or `Σ_0`, `u = R∘F` is smooth (G2 holds there; proof for `n >= 5`, Section 7). Let `E` be the differential of `f` in frames. If `E ≠ 0` at a point where `F` is smooth: *`E` not a multiple of 1* is excluded by the jets of all orders, Section 4 of the exact text; the argument needs only that the part of degree `q` of `u` lies in `K_q`, up to terms that depend on lower degrees. *`E = t·1`, `t ≠ 0`:* then `f` is conformal on an open set of flat space, so the Weyl tensor of `g` vanishes at its image; but it has no zeros on `M`. So `E = 0`, `f` is constant on the components of the open set, and also on their closures. So either the open set is `R^4`, and we are done, or it is empty. In the second case `f` has values in `Σ` (or is a point of `Σ_0`). Now use `A_Σ` in place of `A`: outside the exceptional and the double points its tangent spaces do not meet `Λ`, so `u` is smooth there, and the same argument applies; the exceptional sets in Section 4 of the exact text have dimension smaller than the rank of `E`. So `f` is constant there too, or has values in a finite set. []

## 4. The constant map

Let `u : R^4 -> O(4)·R` with `Du = 0`. As `so·R ∩ Λ_ζ = 0`, `u` is smooth. Take the frame `e_a` that turns with `u`: the components of `R` in it are constant. Let `∇_a e_b = Γ_a^p_b e_p` with the flat connection, `Γ_a` in `so`. Then

    cyc_abc (Γ_a·R)_bcij = 0,      cyc_abc ( e_d(Γ_a)·R )_bcij = 0 for every d,
    e_d(Γ_a) - e_a(Γ_d) = -[Γ_d,Γ_a] + (Γ_d^c_a - Γ_a^c_d) Γ_c .

Take the products of two components of `Γ` (300) and the symmetric part of `e_d(Γ_a)` (60) as independent unknowns. The first equation times the components of `Γ`, and the second one, are linear in these 360 unknowns, with a matrix `𝓜(R)` that is linear in `R`. If `𝓜(R)` has rank 360, `Γ = 0` and `u` is constant. A computation modulo 251 found rank 360 for random `R`. So the set of all `R` with a smaller rank is a closed cone different from `C`, and (I1) holds if its codimension is at least 5.

*A certificate that is too large.* The cone has codimension at least 5 if it meets some 5-dimensional space of tensors only in 0, and Lemma 3 of `generic-bianchi-rigidity-in-dimensions-5-to-8-proof` turns this into the rank of one large matrix. But 190 of the relations between the rows are the trivial ones between products, what is left has rank 10 and degree 170, and a count shows that the degree in Lemma 3 has to be about 16 for a family with two parameters and about 70 for one with five. The last matrix has about `4·10^8` columns. For two parameters the degrees 4 and 12 were tried, and failed as they must.

*What is known about the solutions.* Let `u` be an entire solution that is not constant, and `r` the largest rank of `du`.
- `r = 1`: the levels of `u` are hyperplanes, and they are disjoint, so parallel. So `u = u(<ξ,x>)`, and `so·R ∩ Λ_ξ ≠ 0`. This has codimension 5, by a count over the elements of `so`.
- `r = 3`, if the 4-dimensional space of all `Γ` with the first equation has only finitely many lines of rank 3: along a level the kernel of `du` is constant, so the levels are complete lines; `du` changes by a factor along such a line, so the splitting tensor is a multiple `c` of the identity, and `1 + ct` has no zero, so `c = 0`. So `u` depends on three variables only.
- If `Γ` is constant in the turning frame, the frame is a flat left-invariant metric on a group, and by Milnor's description of these metrics `r = 1`.
- `r = 2` and `r = 4` are open.

## 5. The end

By Proposition 1 the curvatures of `N_i`, `ε_i -> 0`, are equicontinuous up to errors that tend to 0. So balls of a fixed radius `ρ` converge, for a subsequence, in `C^(1,α)` to balls with a metric `h_∞` with curvature in `A`, which is Hölder continuous.

**Lemma 4.** *The map `f_∞` below the curvature of `h_∞` is constant or a local isometry.*

*Proof.* As in Section 3, with Proposition 1 of the exact text in place of the flat case: on the open set where `f_∞` is not in `Σ ∪ Σ_0`, `E` is 0 or ±1. If it is 0 somewhere, or if the open set is empty, `f_∞` is constant. Otherwise the open set is dense, and `f_∞` is a local isometry on it. Let `y` be in `Σ`, `B` a small ball around `y`. A component `D` of the preimage of `B \ Σ` covers `B \ Σ`, because the limit of a lifted path whose image is not in `Σ` is in the open set. Its volume is finite, so it has finitely many sheets, `k`. Adding one point for each point of `Σ ∩ B` one gets an open set, a cover of `B` that is branched along `Σ`, by invariance of domain. The volume of small balls around the added points is `k` times that of balls in `M`, but `h_∞` is a continuous Riemannian metric, so `k = 1`. As in Proposition 5 of the exact text it follows that `f_∞` is a local isometry everywhere. The same proof works for `Σ_0`. []

The size of `f_i(B_ρ(x))` depends continuously on `x`, and for large `i` it is either close to 0 or at least `ρ/2`. As `N_i` is connected, one of the two holds on all of `N_i`.

*If it is at least `ρ/2` everywhere,* `N_i` is near every point close to a ball of `M`, in `C^(1,α)`, by maps close to `f_i`. Smoothing `f_i` one gets a local diffeomorphism, hence a finite covering.

*If it is close to 0 everywhere,* let `f̄_i` be a smooth map near `f_i` with `|df̄_i| <= η_i -> 0`, and use the frames given by the curvature to identify `TN_i` with `f̄_i^*TM`. Let `ω'` be the pulled back connection; its curvature is `O(η_i^2)`, and `ω_h - ω'` is bounded. For a smooth function `χ` on `M` the transgression formula gives

    ∫ χ(f̄_i) Pf(Ω_h) = ∫ χ(f̄_i) f̄_i^* Pf - ∫ d(χ∘f̄_i) ∧ (transgression form) = O(η_i) vol(N_i).

The left side is `∫ χ Pf(R) dν_i + o(1)` times `vol(N_i)`, where `ν_i` is the image of the normalized volume under `f_i`. So a limit `ν` of the `ν_i`, a probability measure on `M`, satisfies `Pf(R)ν = 0`, and in the same way `p_1(R)ν = 0` (with sections of the line bundle of orientations in place of `χ`). But `Pf(R)` and `p_1(R)` have no common zero on `M`. This is a contradiction. []

## 6. What has to be done

1. (I1): the codimension. The next step is to count how often `𝓜(R)` has a smaller rank over small finite fields, which suggests the codimension and shows the types, and then a proof for each type.
2. (I2): the convex integration in Section 2, case 4.
3. The places marked "to be written out", and the smoothing at the end of Section 5 near the points of `Σ_0`.
4. A reader for the analysis (Sections 1, 2, 5) and one for the algebra (Sections 0, 3, 4).
