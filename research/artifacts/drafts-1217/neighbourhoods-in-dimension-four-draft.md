# Draft: neighbourhoods of the set of curvature tensors in dimension 4

*Status, 17 December 2026: a plan with three open inputs, (I1), (I2) and (I3) below. The statement is OPEN. A second agent, who had worked on the same question, read case 3 and the 1-jets of case 4 in Section 2 by hand, found one missing choice in case 4, which is now in the text, and nothing else. Nobody but the author has read the rest. Question page: `research/curvature-identifies-closed-manifolds.md`.*

*Correction.* Earlier versions of this draft measured the oscillation of the curvature in the maximum norm, and claimed a rate for it. That claim was wrong. If the curvature is within `ε` of `A`, its part along `A` is a singular integral of the error, and such an integral of a bounded function can grow by `ε` at every scale without a bound. The proof for `n >= 5` is not affected: it uses the mean square oscillation, and averages the curvature before it constructs the covering. With the mean square oscillation the step near the surface `Σ` has a gap, which is now (I3).

**Statement wanted.** *Every closed 4-manifold `M` has a metric `g` and an `ε > 0` such that every closed 4-manifold `N` with a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

Notation as in `curvature-set-identifies-closed-4-manifolds-proof` ("the exact text"): `C` = curvature tensors, dimension 20; `Λ_ξ = {ξ^2∧H}`, dimension 6; `T = so·R + S(V)` = tangent space of `A = A(g)`, dimension 10; `Du = β(∂u)`, a system with constant coefficients on `R^4`, whose symbol at `ζ` has the kernel `Λ_ζ`. Only real `ζ` matter here, because we use Fourier transforms.

**The three open inputs.**
- **(I1)** *The set of all `R` for which a map from flat `R^4` into the orbit `O(4)·R` can satisfy the Bianchi identity without being constant has codimension at least 5.* Section 4 reduces this to the rank of one explicit matrix with 360 columns that is linear in `R`; the rank is 360 for a generic `R`, but small samples over three finite fields speak against codimension 5 for the set where it is smaller. So (I1) could only hold because `u` is defined on all of `R^4`, not because of this matrix.
- **(I2)** *The self-crossings of `A` are harmless.* `A` crosses itself over the finitely many points of `M` where `R` is fixed by an involution `γ` with two eigenvalues -1. Section 2, case 4 gives a sufficient condition, an inequality for the 1-jet of the curvature at these points. It fails for all 900 random 1-jets that were tried, and it holds for the special ones constructed there. What is missing is a metric that has such 1-jets at all its crossings.

- **(I3)** *Oscillation near `Σ` does not decay arbitrarily slowly.* Section 1 excludes that the oscillation decays like a power of the scale down to a size much larger than `ε^(1/2)`. It does not exclude a decay that is slower than every power, over a number of scales that tends to infinity with `1/ε`. Such a decay would come from two nearly constant values of the curvature, on both sides of a thin layer.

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

Let `0 < α < 1/2`. For a metric `h` on `N` with `A(h)` in the `ε`-neighbourhood of `A` let `φ(s)` be the largest mean square oscillation of the curvature on balls of radius at most `s`, as in the proof for `n >= 5`. What is wanted: *for every `δ > 0` there are `s_0` and `ε_0` with `φ(s) <= δ` for all `s <= s_0`, `ε <= ε_0`.*

Suppose not, for a sequence `h_j`, `ε_j -> 0`. Let `s_j` maximize `φ_j(s)/s^α` over all `s` in `(0,s_0]`. The maximum `m_j` is attained, because `φ_j(s) = O(s)` for the smooth metric `h_j`, and one may assume `m_j -> ∞`, so `s_j -> 0`. With `φ_j = φ_j(s_j)`

    φ_j(s) <= (s/s_j)^α φ_j  for all s <= s_0,      φ_j = m_j s_j^α.                                          (2)

**Lemma 1 (given (I1) and (I2)).** *It is impossible that `ε_j/φ_j^2 -> 0`.*

*Proof.* Rescale by `s_j` around the centre of a ball where `φ_j` is attained. The functions `u_j` live on balls of radius `ρ_j = s_0/s_j -> ∞`, with `Du_j = O(s_j^2)` up to polynomial growth. By (2) and Campanato's theorem `(u_j - const)/φ_j` is bounded in the Hölder space `C^α` on every ball, so it converges locally uniformly for a subsequence.
*If `φ_j -> δ' > 0`:* the limit `u : R^4 -> A` is Hölder continuous, not constant, and `Du = 0`. Sections 3 and 4 exclude this.
*If `φ_j -> 0`:* choose `a_j` in `A` within `O(ε_j)` of the value at the centre, `a_j -> a`, `W_j = (u_j - a_j)/φ_j`. The limit `W : R^4 -> C` satisfies `DW = 0`, is not constant, grows at most like `r^α`, and has values tangent to `A` at `a`. Section 2 shows that `W` is constant, a contradiction. []

**What is missing, (I3).** So the maximum of `φ_j(s)/s^α` is reached at a scale where `φ_j` is at most `Cε_j^(1/2)`, for every `α < 1/2`. At points away from `Σ` and `Σ_0` this is no problem: there the decay lemma of the proof for `n >= 5` holds, by a weak limit. Near `Σ` weak limits lose information. Let `W_j = f_jw_0 + ...` be a blow-up at a scale where `φ_j` decays slowly, near a point as in case 2 below. The equation of second order still gives `f_j^2 -> m` in `L^2`, with a constant `m`, and the mean square oscillation of `f_j` on a ball `B` is `m - (mean_B f_j)^2` in the limit. If it is largest, equal to 1, on the unit ball, then `m = 1` and the mean of `f_j` there is 0: for `m > 1` the means of `f_j` on all smaller balls would be away from 0, so `f_j` would have one sign by continuity, and `f_j` would converge to a constant. So the picture is `f = ±1`, two values with a layer between them. In the layer `f_j` passes through 0, where `f_j^2 = 0`. As `f_j^2 - 1` is only small in `BMO`, this is not a contradiction by itself. The mean of the jump over the layer is conserved from one scale to the next up to a small error, but the number of scales is not bounded. The signs of `f_j` may also be mixed finely, in many thin layers. *A quantity that is conserved without a loss, or an example where the jump dies out slowly, would settle (I3).*
*A quantity that is conserved.* For a graph `x_1 = g(x')`, periodic in `x'`, and `Du = 0`, the mean over `x'` of `β(N⊗u)` with `N = ξ - ∇g` is the same at every height above the graph. So a layer can dissolve only if its state `(N, β(N⊗X))` is in the convex hull of the states over `Σ`, where the jump is 0. Whether it is, is a question about 15 quadratic forms in 8 variables. This is a necessary condition for a layer to dissolve, not a sufficient one. Computed in floating point for 60 random jets of the curvature, with the first two terms of the jump: in 56 cases the state of a small jump is in the convex hull, so nothing is excluded; in three cases a form with the right sign separates it, and one case is unclear. So for a typical `g` this quantity does not exclude layers. No layer that dissolves has been constructed.
*A model.* Let `F(t,x)` be of class `C^1` with `|F_t + F_x^2| <= η` everywhere. Then `F_x` is close to a constant in the mean square, on long time intervals: for every path `F(t,x) <= min_y( F(0,y) + (x-y)^2/4t ) + ηt`, and along a solution of `X' = 2F_x(t,X)`, which exists because `F_x` is continuous, one gets the same bound from below. So `F` is nearly affine, `F_t` and `-F_x^2` have nearly the same mean, and the variance of `F_x` is small. In our case the error is a singular integral of a bounded function, so it is not small along a single curve, and the bound from below fails.

**Another way: a metric without `Σ`.** If `Σ` is empty, (I3) is not needed. The condition that `T = so·R + S(V)` has dimension 10 and meets no `Λ_ξ` is an open condition on `R` and `S`, that is, on the 3-jet of the metric. Its complement has codimension 2, and by a count it also has codimension 2 in every space `S + ζ⊗ζ^2∧H`, `H` variable, for generic `(R,S)`. So one can hope for convex integration, and then the question is whether a section with values in the good pairs `(R,S)` exists over `M`.
*The first obstruction vanishes for every `M`.* It is the class of `Σ` in `H^2(M; Z/2)`. On the bundle `P(V)` of lines `L = Rξ`, with `Q = V/L`, `Σ` comes from the set where the map `so(V) ⊕ V -> C/Λ_ξ` between bundles of rank 10 and 14 is not injective. So its class is the push-forward of `w_5(C/Λ - so(V) - V)`. Now `C/Λ = S^2(Λ^2Q) ⊕ L⊗ker(Q⊗Λ^2Q -> Λ^3Q)` and `so(V) = Λ^2Q ⊕ L⊗Q`. With `l = w_1(L)` and the roots of `Q` one gets

    w(C/Λ - so(V) - V) = (1 + w_1^2) w(L⊗V) / w(V),      w(L⊗V) = 1 + w_1 + w_2 + w_3 + (l + l^2)w_1,

where `w_i = w_i(V)` and the relation `l^4 = l^3w_1 + l^2w_2 + lw_3 + w_4` is used. There is no term with `l^3`, so the push-forward is 0. []
*Open:* the higher obstructions, and the codimension of the exceptional pairs `(R,S)`. (The question whether `Σ` can be empty was raised by a second agent, who also noticed that it is never empty for an Einstein metric.)

## 2. The linear limits

**Case 1: `a` is not over `Σ` or `Σ_0`.** The values of `W` are in `T`, and `T ∩ Λ_ζ = 0` for all real `ζ ≠ 0`. So the Fourier transform of `W` has the support `{0}`, `W` is a polynomial, and by the growth constant.

**Case 2: `a` is over a point of `Σ` that is neither exceptional nor double.** The Fourier transform of `W` is supported on the line `Rξ`. So `W` is a polynomial in the coordinates other than `x_1 = <ξ,x>`, with coefficients that are distributions in `x_1`; by the growth `W = f(x_1)`, and `ξ⊗f'` is in the kernel of `β`. So `W = f(x_1) w_0` up to a constant, with a Hölder continuous function `f`. Say `<e_4, k(w_0,w_0)> ≠ 0`, where `k` is the second fundamental form of `A` at `a`; this is the derivative of `p_4` along `w_0`, up to a factor. Let `a'_j` be the point of `A_Σ` next to `a_j`, `d_j` its distance.
- *`d_j = O(φ_j)`.* Use `a'_j` as base point; this adds a bounded constant to `W_j`. Write `A` near `a'_j` as a graph `a'_j + t + k_j(t,t)/2 + O(|t|^3)`. By (1), with the operator that belongs to `a'_j`, the linear term `t` drops out, and `y_4(∂)·( φ_j^2 k_j(W_j,W_j)/2 + O(φ_j^3) + O(ε_j) ) = O(s_j^2)`. Divide by `φ_j^2`. As `s_j <= φ_j^(1/α)` and `1/α > 2`, the limit is `∂_1^q ( <e_4,k(w_0,w_0)> (f+c)^2 ) = 0`. So `(f+c)^2` is a polynomial of growth `2α < 1`, hence constant, and `f` is constant.
- *`φ_j = o(d_j)`.* Now the linear term of `A` at `a_j`, seen from `a'_j`, gives `y_i(∂)·( <N_j, W_j> φ_j )` with `N_j = O(d_j)`, and the quadratic term is `O(φ_j^2) = o(d_jφ_j)`. Divide by `d_jφ_j`: the limit is `∂_1^q( c_i f ) = 0` with `c_i = lim p_i(a_j)/d_j`, and `(c_4,c_5) ≠ 0`. So `f` is constant.

**Case 2', double points.** `W = f(x_1)w_0 + h(x_1')w_0'` with `x_1' = <ξ',x>`. Let the base point be the double point, at a distance `O(φ_j)`. The Fourier transform of `k(W,W)` at a covector `ζ` off the lines `Rξ`, `Rξ'` comes only from the product `fh`, and it has to vanish on `(T + Λ_ζ)^⊥`. For generic `g`, `k(w_0,w_0')` is in no `T + Λ_ζ` with `ζ` in the plane of `ξ, ξ'`: these are four conditions for one parameter, at finitely many points. So the transform of `fh`, the product of those of `f` and `h`, lives on the two lines, and one of `f, h` is constant. This leads back to case 2. *If the double point is much farther away than `φ_j`,* at least one of the two sheets of `A_Σ` is too, and the linear equation of case 2 for this sheet shows that its function is constant.

**Case 3: exceptional points, or: the direction of a wave turns with its phase.** This argument works at every point of `Σ` where the vector `c = (c_2,c_3,c_4)` below is not 0. These are three conditions on a surface, so for generic `g` it is never 0. As in case 2 one may take the base point on `A_Σ`, at a distance `O(φ_j)` from `a_j`. Write `W_j = f_jw_0 + r_j + φ_jk(W_j,W_j)/2 + O(φ_j^2|W_j|^3)`, with `r_j` in a complement of `w_0` in `T`.
- *Where the tangent space meets the waves.* As `T` meets the spaces `Λ_ζ` only in `Rw_0` at `[ξ]`, and transversally, there are for large `q` operators of order `q` that annihilate the kernel of `D` and give `∂_a∂_1^(q-1)f` for `a = 2,3,4`, up to terms with `k`. This is Serre's theorem again. In the same way for `∂_b∂_1^(q-1)ρ(r)` with every `ρ` on `T` that vanishes at `w_0`.
- *Slow variables.* So `∂_af_j` and `∂_br_j` are `φ_j` times an operator of order 1 applied to `k(W_j,W_j)`, plus errors. After an average at scale 1 they are at most `Cφ_j(1 + |W_j|)`, because `2α < 1`. The errors are smaller than `φ_j`: they are `O(ε_j/φ_j)`, `O(s_j^2/φ_j)`, and the smooth part from the boundary of the large ball, `O(s_j^(1-α))`; here `α < 1/2` and `ε_j = o(φ_j^2)` are used. The cubic remainder and the errors that grow with the distance are cut at the radius `r_0 = φ_j^(-1/α)`, where `|u_j - a_j|` reaches size 1; inside and outside they give `O(φ_j^(1/α-1)) = o(φ_j)`. So `W_j(x_1, X/φ_j)`, `X` in `R^3`, converges locally uniformly to a continuous function `f(x_1,X)w_0 + r(X)`.
- *The limit* satisfies, for `a = 2,3,4`,

        ∂f/∂X_a = ∂/∂x_1 ( c_a f^2 + b_a(X) f ) + p_a(X),                                             (3)

  where `c_a` comes from `k(w_0,w_0)`. Polynomials in `x_1` of higher degree do not occur on the right, because both sides, averaged at scale 1, grow at most like `|x_1|^α`, uniformly for bounded `X`.
- *Characteristics.* Let `c_a ≠ 0`. A continuous solution of (3) changes along the curves `dx_1/dX_a = -2c_af - b_a` only by a function of `X` (Dafermos). Two such curves do not cross, for positive and for negative `X_a`. So `|f(x_1,0) - f(x_1',0)| <= |x_1 - x_1'| / (2|c_a|X_a)` for all `X_a > 0`, and `f` does not depend on `x_1`. So the limit `W = f(x_1,0)w_0 + r(0)` is constant. []

**Case 4: self-crossings.** Let `a` be over a point of `Σ_0`, fixed by `γ`. Then `W` has values in `T ∪ γT`. Let `C = C_+ + C_-` be the eigenspaces of `γ`, of dimension 12 and 8, and `so = so_+ + so_-`. As `W = τR + S(v)` or `τR + γS(v)`,

    W_+ = τ_+R + S(v)_+,      W_- = τ_-R ± S(v)_- .

The sign may change where `v = 0`. Suppose

- **(I2)** for all real `ζ ≠ 0` the space `(Λ_ζ)_+` of the parts in `C_+` of all elements of `Λ_ζ` meets `T_+ = so_+·R + S(V)_+` only in 0.

`T_+` has dimension 6, and `(Λ_ζ)_+` has dimension at most 6. `W_+` has values in `T_+`, and `DW = 0`. So the Fourier transform of `W_+` is supported in `Π_1 ∪ Π_2`; on these planes the symbol has a kernel inside `C_-`, so derivatives transversal to them have to be excluded. Near a covector `p ≠ 0` in `Π_1` such a part of `W` is a polynomial in the variables of `Π_2`, so by the growth it is constant in them, and then (I2) at `p` shows that it has no part in `C_+`. So the support is `{0}`, and `W_+` is constant by the growth. As `S(v)_+ + τ_+R` determines `v` (for generic `S`), `v` is constant. If `v ≠ 0`, the sign is constant too, by continuity. So `W` has values in `so·R` plus a constant, and `so·R ∩ Λ_ζ = 0`. So `W` is constant.
*1-jets with (I2).* Let `Π_1`, `Π_2` be the eigenplanes of `γ` for -1 and 1. An element of `C_+` consists of `A = R_1212`, `B = R_3434`, a form `q(x,y) = R(x,y,x,y)` of bidegree (2,2) on `Π_1 × Π_2`, and `R_1234`, which is 0 on `T_+`. Let `ζ = (p,r)` with `p, r ≠ 0`, `t = |r|^2/|p|^2`, and `p', r'` orthogonal to `p, r`. Then `(A,B,q)` is in `(Λ_ζ)_+` if and only if `q`, its two first derivatives and its mixed second derivative vanish at the point `(p',r')` of the torus `RP^1 × RP^1`, and `tA = β`, `B = tα`, where `α`, `β` are the coefficients of the two pure squares in the expansion of `q` at this point.
The elements of `K_1` with values in `C_+` are given by `c` in `S^3Π_1⊗S^2Π_2`, `c'` in `S^2Π_1⊗S^3Π_2` and two linear functions `l`, `l'`: `S(a) = (l(a), 0, D_a c)` for `a` in `Π_1`, `S(b) = (0, l'(b), D_b c')` for `b` in `Π_2`. Take bases `a_0, a_1` and `b_0, b_1` with `l(a_0) = l'(b_0) = 0`, `l(a_1) = l'(b_1) = L`.
Let `U = S^2_0Π_1 ⊗ S^2_0Π_2`, the forms that are traceless in both variables, of dimension 4. As `cos 2θ, sin 2θ` have a constant Wronskian, `q -> (q, q_x, q_y, q_xy)` is an isomorphism from `U` to `R^4` at every point of the torus. Suppose that the form of `R` is in `U` and, as a 2×2 matrix, not conformal with either orientation; then the two rotations give two independent elements of `U`. Let the bases be orthonormal, and choose `D_{a_0}c = u_3 - e x_0x_1|y|^2`, `D_{b_0}c' = u_4 - e y_0y_1|x|^2` with a small `e > 0` and `u_3, u_4` in `U`, so that these four span a space `U'` near `U`. The coefficients of `x_1^3` in `c` and of `y_1^3` in `c'` are still free; choose them so that `tr_2 c = -x_1^3/3 - e x_0^2x_1`, `tr_1 c' = -y_1^3/3 - e y_0^2y_1`. An element of `T_+` with the four conditions at `(p',r')` is determined by its values `A = xL`, `B = yL`, and `β = β_1x + β_2y`, `α = α_1x + α_2y` with bounded coefficients. So the condition on `(x,y)` has the determinant

    (tL - β_1)(L - tα_2) - tα_1β_2 = tL^2 - t^2Lα_2 - β_1L + tO(1).

As `U` has trace 0, `tr_2(D_{a_0}c) = -2e x_0x_1` and `tr_2(D_{b_0}c') = 0`, one gets `β_1 = -x_1^2 - e x_0^2 - 2ke x_0x_1` at `p' = (x_0,x_1)`, with a bounded function `k`. This is negative for small `e`, because `k^2e^2 < e`. In the same way `α_2 < 0`. So the determinant is positive for all `t > 0` if `L` is large. (Computed for four choices with `L >= 100` on a grid of 64000 covectors: one sign everywhere; for `L = 0` and `L = -100` both signs occur.) For `ζ` in `Π_1` an element of `(Λ_ζ)_+` has `q = <x,p>^2 h(y)`, of rank one in `x`, while the traces above are definite; so (I2) holds there too.
(I2) is an open condition for `(R,S)`: the spaces `(Λ_ζ)_+` jump at `Π_1` and `Π_2`, but the determinant stays away from 0 for `t -> 0`, and after division by `t^2` for `t -> ∞`, so all limits of these spaces are transversal to `T_+`. This is needed, because the special `S` has `S_- = 0`, so that the two sheets would have the same tangent space.
*A metric with such 1-jets.* The tensors fixed by an involution form an irreducible cone `F` of codimension 4. Only an open part `F_good` of it is covered by the construction. Formally the points of `Σ_0` can be moved along `F` into `F_good`. To realize this by a metric one needs convex integration for the condition that the curvature avoids `F - F_good` and the common zeros of `Pf` and `p_1`. This condition is ample if both sets meet the spaces `R + Λ_ξ` in codimension at least 2, for all `R` outside a set of codimension at least 5. For the second set this is clear, because `Pf` and `p_1` are affine on `R + Λ_ξ`. For the first there is only a count of dimensions. *To be written out.*

## 3. Entire solutions with values in A

**Proposition 3.** *Let `u : R^4 -> A` be continuous with `Du = 0`. Then the map `f : R^4 -> M` below `u` is constant.*

*Proof.* On the open set where `f` is not in `Σ` or `Σ_0`, `u = R∘F` is smooth (G2 holds there; proof for `n >= 5`, Section 7). Let `E` be the differential of `f` in frames. If `E ≠ 0` at a point where `F` is smooth: *`E` not a multiple of 1* is excluded by the jets of all orders, Section 4 of the exact text; the argument needs only that the part of degree `q` of `u` lies in `K_q`, up to terms that depend on lower degrees. *`E = t·1`, `t ≠ 0`:* then `f` is conformal on an open set of flat space, so the Weyl tensor of `g` vanishes at its image; but it has no zeros on `M`. So `E = 0`, `f` is constant on the components of the open set, and also on their closures. So either the open set is `R^4`, and we are done, or it is empty. In the second case `f` has values in `Σ` (or is a point of `Σ_0`). Now use `A_Σ` in place of `A`: outside the exceptional and the double points its tangent spaces do not meet `Λ`, so `u` is smooth there, and the same argument applies; the exceptional sets in Section 4 of the exact text have dimension smaller than the rank of `E`. So `f` is constant there too, or has values in a finite set. []

## 4. The constant map

Let `u : R^4 -> O(4)·R` with `Du = 0`. As `so·R ∩ Λ_ζ = 0`, `u` is smooth. Take the frame `e_a` that turns with `u`: the components of `R` in it are constant. Let `∇_a e_b = Γ_a^p_b e_p` with the flat connection, `Γ_a` in `so`. Then

    cyc_abc (Γ_a·R)_bcij = 0,      cyc_abc ( e_d(Γ_a)·R )_bcij = 0 for every d,
    e_d(Γ_a) - e_a(Γ_d) = -[Γ_d,Γ_a] + (Γ_d^c_a - Γ_a^c_d) Γ_c .

Take the products of two components of `Γ` (300) and the symmetric part of `e_d(Γ_a)` (60) as independent unknowns. The first equation times the components of `Γ`, and the second one, are linear in these 360 unknowns, with a matrix `𝓜(R)` that is linear in `R`. If `𝓜(R)` has rank 360, `Γ = 0` and `u` is constant. A computation modulo 251 found rank 360 for random `R`. So the set of all `R` with a smaller rank is a closed cone different from `C`, and (I1) holds if its codimension is at least 5.

*A certificate that is too large.* The cone has codimension at least 5 if it meets some 5-dimensional space of tensors only in 0, and Lemma 3 of `generic-bianchi-rigidity-in-dimensions-5-to-8-proof` turns this into the rank of one large matrix. But 190 of the relations between the rows are the trivial ones between products, what is left has rank 10 and degree 170, and a count shows that the degree in Lemma 3 has to be at least about 16 for a family with two parameters and about 70 for one with five. The last matrix has about `4·10^8` columns. For two parameters the degrees up to 40 were tried for one pair of tensors, and failed; the same program succeeds for a single tensor, as it must.

*A sample that speaks against codimension 5.* Of 3500 random tensors over each of the fields with 5, 7 and 11 elements 58, 9 and 4 have a solution of the two equations in which not all products are 0. A set of codimension 3 with one component would give about 28, 10 and 3, codimension 2 about 140, 71 and 29, codimension 5 about 1, 0 and 0. So codimension 3 fits best. This concerns only the equations of first and second order, over a finite field, and not entire real solutions. But it means that the matrix `𝓜(R)` alone will probably not give (I1).

*What is known about the solutions.* Let `u` be an entire solution that is not constant, and `r` the largest rank of `du`.
- `r = 1`: the levels of `u` are hyperplanes, and they are disjoint, so parallel. So `u = u(<ξ,x>)`, and `so·R ∩ Λ_ξ ≠ 0`. This has codimension 5, by a count over the elements of `so`.
- `r = 3`, if the 4-dimensional space of all `Γ` with the first equation has only finitely many lines of rank 3: along a level the kernel of `du` is constant, so the levels are complete lines; `du` changes by a factor along such a line, so the splitting tensor is a multiple `c` of the identity, and `1 + ct` has no zero, so `c = 0`. So `u` depends on three variables only.
- If `Γ` is constant in the turning frame, the frame is a flat left-invariant metric on a group, and by Milnor's description of these metrics `r = 1`.
- `r = 2` and `r = 4` are open.

## 5. The end

Suppose that the oscillation `φ(s)` of the curvatures of `N_i`, `ε_i -> 0`, is small for small `s`, uniformly in `i`, as wanted in Section 1. Then the curvatures are precompact in `L^2`, and balls of a fixed radius `ρ` converge, for a subsequence, in `C^(1,α)` to balls with a metric `h_∞` with curvature in `A`. *That this curvature is continuous has to be shown too.*

**Lemma 4.** *The map `f_∞` below the curvature of `h_∞` is constant or a local isometry.*

*Proof.* As in Section 3, with Proposition 1 of the exact text in place of the flat case: on the open set where `f_∞` is not in `Σ ∪ Σ_0`, `E` is 0 or ±1. If it is 0 somewhere, or if the open set is empty, `f_∞` is constant. Otherwise the open set is dense, and `f_∞` is a local isometry on it. Let `y` be in `Σ`, `B` a small ball around `y`. A component `D` of the preimage of `B \ Σ` covers `B \ Σ`, because the limit of a lifted path whose image is not in `Σ` is in the open set. Its volume is finite, so it has finitely many sheets, `k`. Adding one point for each point of `Σ ∩ B` one gets an open set, a cover of `B` that is branched along `Σ`, by invariance of domain. The volume of small balls around the added points is `k` times that of balls in `M`, but `h_∞` is a continuous Riemannian metric, so `k = 1`. As in Proposition 5 of the exact text it follows that `f_∞` is a local isometry everywhere. The same proof works for `Σ_0`. []

The size of `f_i(B_ρ(x))` depends continuously on `x`, and for large `i` it is either close to 0 or at least `ρ/2`. As `N_i` is connected, one of the two holds on all of `N_i`.

*If it is at least `ρ/2` everywhere,* `N_i` is near every point close to a ball of `M`, in `C^(1,α)`, by maps close to `f_i`. Smoothing `f_i` one gets a local diffeomorphism, hence a finite covering.

*If it is close to 0 everywhere,* let `f̄_i` be a smooth map near `f_i` with `|df̄_i| <= η_i -> 0`, and use the frames given by the curvature to identify `TN_i` with `f̄_i^*TM`. Let `ω'` be the pulled back connection; its curvature is `O(η_i^2)`, and `ω_h - ω'` is bounded. For a smooth function `χ` on `M` the transgression formula gives

    ∫ χ(f̄_i) Pf(Ω_h) = ∫ χ(f̄_i) f̄_i^* Pf - ∫ d(χ∘f̄_i) ∧ (transgression form) = O(η_i) vol(N_i).

The left side is `∫ χ Pf(R) dν_i + o(1)` times `vol(N_i)`, where `ν_i` is the image of the normalized volume under `f_i`. So a limit `ν` of the `ν_i`, a probability measure on `M`, satisfies `Pf(R)ν = 0`, and in the same way `p_1(R)ν = 0` (with sections of the line bundle of orientations in place of `χ`). But `Pf(R)` and `p_1(R)` have no common zero on `M`. This is a contradiction. []

## 6. What has to be done

1. (I1): the codimension. The rank of `𝓜(R)` will probably not be enough. A proof is not pursued at present.
2. (I2): the convex integration in Section 2, case 4.
3. (I3): the thin layers, or a metric with empty `Σ`.
4. The places marked "to be written out", and the smoothing at the end of Section 5 near the points of `Σ_0`.
5. A reader for the analysis (Sections 1, 2, 5) and one for the algebra (Sections 0, 3, 4).
