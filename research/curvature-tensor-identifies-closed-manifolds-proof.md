---
rg: 2
id: curvature-tensor-identifies-closed-manifolds-proof
kind: route
title: Proof that in dimension at least 5 the curvature tensor alone identifies every closed manifold up to finite covers
target: curvature-tensor-identifies-closed-manifolds
requires:
  - curvature-tensor-and-tangent-bundle
  - curvature-jets-identify-closed-manifolds
  - generic-bianchi-rigidity-in-dimensions-5-to-8
---
Written by an AI agent on 16 and 17 December 2026.

`V = R^n`, `d = n(n-1)/2`, `Curv(W)` = algebraic curvature tensors on `W`, `C_m = dim Curv(R^m) = m^2(m^2-1)/12`. All manifolds are closed, connected, smooth. `A(g)` = all curvature tensors of `g` in all orthonormal frames. For `T` in `V* ⊗ Curv(V)` let

    (βT)_(abc,ij) = T_(a|bcij) + T_(b|caij) + T_(c|abij),

so the second Bianchi identity is `β(∇R) = 0`. For `ξ` in `V*`, `ξ ≠ 0`, let `Λ_ξ = {Z in Curv(V) : β(ξ ⊗ Z) = 0}`. These are the products `ξ^2 ∧ H` with `H` symmetric (Kulkarni-Nomizu), `dim Λ_ξ = d`. `Λ` is the union of all `Λ_ξ`; its dimension is `d + n - 1`.

**Theorem.** *Let `n >= 5`. Every `n`-manifold `M` has a metric `g` and an `ε > 0` such that every `n`-manifold `N` with a metric `h` with `A(h)` in the `ε`-neighbourhood of `A(g)` is a finite cover of `M`.*

**Corollary.** *Let `n >= 5`. A class of closed `n`-manifolds, closed under diffeomorphisms, is given by an open `O(n)`-invariant condition on the curvature tensor if and only if it contains with `M` all finite covers of `M`.*

The analysis (Sections 2-5) works in every dimension in which some metric on `M` has the properties G1-G3 of Section 1. By Section 6 this is so for `n >= 6`. For `n = 5` a weaker form of G3 is enough (Section 7).

## 1. Three properties of a generic metric

Let `P = P(M)` be the orthonormal frame bundle, `θ` and `ω` its soldering and connection forms. The curvature and its derivative are functions `R : P -> Curv(V)`, `S = ∇R : P -> ker β`, and `dR = S(θ) - ω·R`.

- **G1.** `R` induces an embedding of `P/±1` in `Curv(V)`; its image is `A = A(g)`. All stabilizers of points of `A` in `O(n)` are `{1,-1}`. In particular `0` is not in `A`.
- **G2.** For every `a` in `A` the tangent space `T_a A` meets `Λ` only in 0.
- **G3.** For every point of `P`: if `E` in `End(V)` and `X` in `V* ⊗ so(n)` satisfy `β( v -> S(Ev) - X(v)·R ) = 0`, then `E = t·1` for a number `t`, and `X = 0`.

(`E = t·1`, `X = 0` is always a solution.) **Proposition 1.** *For `n >= 6` a generic metric has G1, G2 and G3. For `n = 5` it has G1 and G2.* Proof in Section 6.

Fix such a `g`. For `a` in `A` let `π_a` be the orthogonal projection of `Curv(V)` onto the complement of `T_a A`. As `A` is a compact submanifold, there is a constant `c` with

    |π_a(p - p')| <= c max(|p-a|, |p'-a|) |p - p'|      for p, p', a in A.        (1)

By G2 the first order system `(π_a w, β(∂w))` with constant coefficients is elliptic: `|Z| <= c( |π_a Z| + |β(ξ ⊗ Z)| )` for `|ξ| = 1`, uniformly in `a`, by compactness. Here and below `β` and `π_a` are also used for values in `Λ^2 V* ⊗ so(n)`, a space that contains `Curv(V)`: `β` is given by the same formula, and `π_a` is the orthogonal projection of the larger space along `T_a A`. The common kernel of `π_a` and `β(ξ ⊗ ·)` is still `T_a A ∩ Λ_ξ = 0`, so the estimate is the same. Hence, for functions `w` with values in `Λ^2 V* ⊗ so(n)` and compact support in a fixed ball,

    |w|_(L2) <= c( |π_a w|_(L2) + |β(∂w)|_(H^-1) + |w|_(H^-1) ).                  (2)

Solutions of `π_a w = 0`, `β(∂w) = 0` are smooth, with interior estimates that are uniform in `a`.

## 2. Oscillation decays

Let `N` have a metric with `A(h)` in the `ε`-neighbourhood of `A`, `ε <= 1`. All `|R_N|` are bounded by a constant. For `x` in `N` we use the ball of radius `s <= s_0` in `T_xN` with the metric `exp* h`, which exists below the conjugate radius; nothing is assumed about the injectivity radius. We take `s_0`, and later `ρ`, at most `c(n)/sqrt(K)`, where `K` bounds the sectional curvature; then small balls around the other points of this ball are embedded and convex too. In the frame that is parallel along radii the curvature is a function `u` on this ball. Let

    E(x,s) = ( mean over B_s of |u - mean u|^2 )^(1/2),     φ(s) = sup { E(x,s') : x in N, s' <= s }.

Since `R_N` is continuous and `N` is compact, `φ(s) -> 0` for `s -> 0`. *No rate is claimed.* Another choice of centre changes `u` on a ball of radius `s` by a constant rotation and an error `O(s^2)`. The ball changes too: a ball of radius `r` in the old coordinates lies in the ball of radius `r(1+Cs^2)` around the new centre, and the mean oscillation over a subset of almost full measure is at most `1+Cs^2` times that over the whole ball. So the mean oscillation of `u` over every ball inside, of radius at most `s(1-Cs^2)`, is at most `φ(s) + O(s^2)`.
The curvature forms satisfy `dΩ = Ω∧ω - ω∧Ω`, with `ω = O(s)` in this frame, and the coframe differs from `dx` by `O(s^2)`. So in the rescaled variable `x/s` the coefficients `ũ` of `Ω` satisfy

    ũ = u + O(s^2),     β(∂ũ) = O(s^2)     (uniformly).                             (3)

**Lemma 2.** *There are `κ` in `(0,1/2)`, `δ_0 > 0`, `c_0` and `s_0`, depending on `g` only, such that for `s <= s_0`: if `φ(s) <= δ_0`, then `φ(κs) <= max( φ(s)/2, c_0(ε + s^2) )`.*

*Proof.* Suppose not, for a fixed `κ` to be chosen. After decreasing `s` there are `N_j, x_j, s_j, ε_j` with `φ_j = φ(s_j) -> 0`, `(ε_j + s_j^2)/φ_j -> 0` and `E(x_j, κ s_j) > φ_j/2`. Rescale by `s_j`. On `B_1` all balls inside have mean oscillation at most `φ_j`, up to `O(s_j^2)`. By the lemma of John and Nirenberg [JN] on small cubes `|u_j - m_j|_(L4(B_(1/2))) <= cφ_j`, where `m_j` is the mean over `B_(1/2)`.
As `u_j` is within `ε_j` of `A`, there is `a_j` in `A` with `|m_j - a_j| <= cφ_j`. Put `w_j = (u_j - a_j)/φ_j`. It is bounded in `L4(B_(1/2))`. By (1) with `p' = a = a_j`: `|π_(a_j) w_j| <= cφ_j|w_j|^2 + cε_j/φ_j`, which tends to 0 in `L2`. By (3) `β(∂w_j)` tends to 0 in `H^-1`.
Pass to a subsequence with `a_j -> a` and `w_j -> w` weakly. Apply (2) to `χ(w_j - w)` with a cut-off function `χ`: commutator terms are bounded in `L2` and tend to 0 weakly, so they tend to 0 in `H^-1`. So `w_j -> w` strongly in `L2(B_(1/4))`, and `π_a w = 0`, `β(∂w) = 0`. The interior estimate gives `|w - w(0)| <= c_1 |x|` on `B_(1/4)`, with `c_1` depending on `g` only. If `κ` was chosen with `2c_1κ < 1/4`, this contradicts `E(x_j, κs_j) > φ_j/2` for large `j`. []

## 3. No oscillation at small scales

**Proposition 3.** *Let `N_i` have metrics `h_i` with `A(h_i)` in the `ε_i`-neighbourhood of `A`, `ε_i -> 0`. For every `δ > 0` there is an `r > 0` with `φ_i(r) <= δ` for all large `i`.*

*Proof.* We may assume `δ < δ_0`. If the claim fails, then for a subsequence the largest `r_i` with `φ_i(r_i) <= δ` tends to 0. By continuity `φ_i(r_i) = δ`.
By Lemma 2, `φ_i(κ^k r_i) <= max( 2^-k δ, c_0(ε_i + r_i^2) )` for all `k`. So `δ = E(x_i, s_i)` for some `x_i` and some `s_i` in `[κ r_i, r_i]`.
Rescale the balls around `x_i` by `r_i`. The metrics become flat, on balls whose radius tends to infinity, and the functions `u_i` have mean oscillation at most `2^-k δ + o(1)` on *all* balls of radius at most `κ^k`. So they are close in `L2` to their averages over small balls, uniformly in `i`, and a subsequence converges in `L2_loc(R^n)` to a function `u` with

- `u(x)` in `A` for almost all `x`; `β(∂u) = 0`;
- `u` is Hölder continuous (Campanato [C], from the bound `cδ s^α` for its oscillation on balls of radius `s <= 1`);
- `u` is not constant, because its mean oscillation on some ball around 0 of radius between `κ` and 1 is `δ`.

*`u` is in `W^(1,2)_loc`.* Let `v = u(· + τ) - u`. On a small ball around `x_0`, (1) with `a = u(x_0)` gives `|π_a v| <= η|v|` with `η` as small as we like, and `β(∂v) = 0`. By (2) applied to `χv`, `|χv|_(L2) <= c|v|_(H^-1)` on a slightly larger ball, and this is at most `c|τ|`.
*`u` is constant.* `R^n` is simply connected, so by G1 `u = R∘F` for a map `F : R^n -> P`, continuous and in `W^(1,2)_loc`. Write `F*θ = E`, `F*ω = X`. Then `∂_v u = S(Ev) - X(v)·R` at `F(x)`, and `β(∂u) = 0`. By G3 `F*θ = t dx` with a function `t` in `L2_loc`, and `F*ω = 0`.
Pulling back forms by `F` commutes with `d`. From `dθ = -ω∧θ` we get `d(t dx^a) = 0` for every `a`, so `t` is constant. From `dω = -ω∧ω + Ω` we get `0 = F*Ω`, that is, `t^2 R(F(x)) = 0`. As `0` is not in `A`, `t = 0`. So `dF = 0`, and `u` is constant, a contradiction. []

*In words:* curvature that is close to `A` at every point cannot begin to oscillate at a small scale. At the scale where the oscillation begins it would look like a map from flat space to `M` that respects frames and curvature, and flat space has no curvature.

## 4. Limits are locally isometric to M

Let `N_i` be as in Proposition 3, `x_i` in `N_i`, and `ρ` as small as in Section 2. Let `δ <= δ_0`, and let `r` be as in Proposition 3. Lemma 2, used `k` times, gives

    φ_i(κ^k r) <= max( 2^-k δ, c_0 ε_i + 2^(1-k) c_0 r^2 ),

because `κ^2 < 1/4`. So the functions `u_i` on `B_(2ρ)` in `T_(x_i)N_i` are precompact in `L2`. As the curvature is bounded, there are harmonic coordinates on a ball of uniform size around every point of `B_(2ρ)` (lift to the tangent space at that point), with uniform bounds for the metric in `C^(1,α)` for every `α < 1` [JK, J, P]. So a subsequence of the metrics converges in `C^(1,α)`, in these coordinates, to a metric `h_∞`. Normal and harmonic coordinates of `h_i` are uniformly bi-Lipschitz to each other, and the changes of coordinates converge uniformly; so `L2` convergence of the `u_i` means the same in both. As the curvatures also converge weakly to the curvature of `h_∞` in harmonic coordinates, the limit `u` of the `u_i` is the curvature of `h_∞`. It has values in `A`. By the inequality above with `ε_i -> 0`, its oscillation on balls of radius `s` is at most `cs^α` for some `α > 0`, so it is Hölder continuous.
Take harmonic coordinates near a point `x_0` and an orthonormal frame of class `C^1` in them. The coefficients of the curvature forms are `ũ = Mu` with a factor `M` of class `C^1`; we may assume `M(x_0) = 1`. We have `β(∂ũ) = q` with a bounded function `q`. Let `v = ũ(· + τ) - ũ` and `a = u(x_0)`. On a small ball around `x_0`, (1) gives `|π_a v| <= η|v| + c|τ|` with `η` as small as we like. As in Section 3 we get `|χv|_(L2) <= c( |v|_(H^-1) + |q(· + τ) - q|_(H^-1) + |τ| ) <= c|τ|`. So `u` is in `W^(1,2)`. The map `F` with `u = R∘F` is defined on the whole ball `B_(2ρ)`, as the lift of the continuous function `u`; it is continuous and of class `W^(1,2)`. What follows is local. Now the Bianchi identity holds with the connection `ω_∞` of `h_∞`, so G3 gives `F*θ = tθ_∞`, `F*ω = ω_∞`. As before `dt∧θ_∞ = 0`, so `t` is constant, and `F*Ω = Ω_∞` gives `t^2 u = u`, so `t = ±1`. Replacing `F` by `-F` we may take `t = 1`. So `F` covers a local isometry `f_∞ : (B_(2ρ), h_∞) -> (M,g)`.

## 5. The covering

For a metric and a small `ρ` define a smoothed curvature tensor at `x`, computed in the ball in `T_xN`:

    R̄(x) = ∫ χ(d(x,y)/ρ) P_(xy) R(y) dy / ∫ χ(d(x,y)/ρ) dy,

with parallel transport `P_(xy)` along the short geodesic, and a cut-off function `χ`. Its derivative `∇R̄` contains derivatives of `χ(d(x,y)/ρ)`, and the derivative of `P_(xy)` in `x`, which is an integral of the curvature along the geodesic. *It contains no derivative of the curvature.* So `R̄(x)` and `∇R̄(x)` are continuous with respect to `C^1` convergence of metrics together with `L2` convergence of bounded curvatures: geodesics and their unit tangents converge uniformly; for almost every `y` the curvature converges, for a subsequence, in `L1` along the geodesic from `x` to `y` (Fubini in polar coordinates at `x`), and with it the Jacobi fields and the integral that gives the derivative of `P_(xy)`; everything is bounded.
On `M`, for `ρ -> 0`, `(R̄, ∇R̄)` tends to `(R, ∇R)` uniformly.
Let `Q = {tensors with stabilizer {1,-1}} / O(n)`, a manifold. By G1 `M -> Q` is an embedding; let `π` be a smooth retraction of a neighbourhood onto `M`. For the projection `f = π[R̄]` the differential `df` is a continuous function `G(R̄, ∇R̄)`, as in Section 4 of `curvature-jets-identify-closed-manifolds-proof` ("the page on jets"). For `(M,g)` and `ρ -> 0` it tends to the identity. Fix `ρ` such that on `M` it differs from the identity by at most 1/4.
Now suppose the Theorem fails for `g`. Then there are `N_i` as in Proposition 3 that are not finite covers of `M`. By Section 4, near any `x_i` the pairs `(R̄, ∇R̄)` of `N_i` at `x_i` come arbitrarily close to pairs of `M` for a subsequence. So for large `i` the map `f_i = π[R̄] : N_i -> M` is defined everywhere and `|df_i(v)| >= |v|/2`. It is a local diffeomorphism, hence a finite covering. This is a contradiction, and the Theorem is proved. The Corollary follows from the Theorem in each dimension as on the page `curvature-identifies-closed-manifolds` ("The two conjectures are equivalent"). []

*Where compactness of `N` is used:* for `φ(s) -> 0`, for the supremum that is attained in Section 3, and for the last step, that a local diffeomorphism is a covering. We claim nothing for complete `N`.

## 6. Proof of Proposition 1

By changing the 3-jet of `g` at a point, `(R,S)` can be changed freely in `Curv(V) × ker β` (section 1 of the page on jets: normal jets are free. Those of degree 3 form, like `ker β`, the irreducible `GL(n)`-module `S_(3,2)`, and the linear map between them is equivariant and not 0, so it is onto.) So if a semialgebraic `O(n)`-invariant set in `Curv(V) × ker β` has codimension larger than `n`, a generic metric avoids it: for a generic metric its preimage in `P` has dimension less than `d`, but it consists of whole `O(n)`-orbits, of dimension `d`. For fixed `v ≠ 0` the map `ker β -> Curv(V)`, `S -> S(v)`, is onto. G1 is Lemma 2(a) of `curvature-tensor-and-tangent-bundle-proof` (`n >= 5`).

**G2.** `T_a A` consists of the tensors `S(v) - X·R`, `v` in `V`, `X` in `so(n)`.
*`v ≠ 0`:* we may take `|v| = 1`. For given `R`, `v`, `X` the condition `S(v)` in `X·R + Λ` has codimension `C_n - (d+n-1)`. The parameters `v, X` have dimension `n-1+d`. So the codimension is at least `C_n - 2(d+n-1) > n` for `n >= 5`.
*`v = 0`, `X ≠ 0`:* the condition is `X·R` in `Λ`. For this case and for the last one below we look at highest weights.

We work over the complex numbers; this can only make the bad sets larger, and the real points of a complex cone have at most its dimension. `G = SO(n,C)`, and `e_1, e_2, e_3` are linearly independent vectors with `<e_i,e_j> = 0`. An element `u∧w` of `so(n)` is the map `v -> <u,v>w - <w,v>u`.

**The principle.** Let `N` be a representation of `G`, and `Z ≠ 0` a closed `G`-invariant cone in it. By Borel's fixed point theorem `Z` contains a highest weight vector. We use it for sets `Z = {X : rank of L_X <= r}`, where `L_X` is a linear map on `Curv(V)` that depends linearly and equivariantly on `X`. So the least rank of `L_X`, `X ≠ 0`, is attained at a highest weight vector.

**Lemma 4.** *For `x = e_1∧e_2` the map `R -> x·R` on `Curv(V)` has rank `r(n) = (2n^3 - 12n^2 + 40n - 66)/3`. (28, 58, 104, 170 for `n` = 5, 6, 7, 8.)*

*Proof.* `x` has square 0 and rank 2. So it is the raising operator of an `sl_2` under which `V` is twice the representation of dimension 2 plus `k = n-4` times the trivial one. Let `m_j` be the dimension of the weight space `j` of a representation. It has `m_0 + m_1` irreducible parts, and this is the dimension of the kernel of the raising operator. So the rank is `m_1 + 2(m_2 + m_3 + ...)`. We have `Curv(V) = Sym^2(Λ^2 V) - Λ^4 V`. In `Λ^2 V` the weights 2, 1, 0 have multiplicities `1`, `2k`, `4 + k(k-1)/2`. So in `Curv(V)`

    m_4 = 1,   m_3 = 2k,   m_2 = 2k^2 + k + 4,   m_1 = 2k(4 + k(k-1)/2) - k(k-1)(k-2)/3,

and `m_1 + 2(m_2+m_3+m_4) = (2k^3 + 12k^2 + 40k + 30)/3 = r(n)`. []

*The case `v = 0`, `n >= 6`.* `so(n)` is irreducible with highest weight vector `x`. So `R -> X·R` has rank at least `r(n)` for all `X ≠ 0`. The preimage of a cone of dimension `m` under a linear map of rank `r` has codimension at least `r - m`, and `X` counts up to multiples. So the codimension is at least `r(n) - (d+n-1) - (d-1)`, and this is larger than `n`, because with `k = n-4`

    r(n) - (d+n-1) - (d-1) - n = (2k^3 + 9k^2 + 13k - 24)/3 > 0      for k >= 2.

*The case `v = 0`, `n = 5`.* If `X` is not nilpotent, the closure of its orbit contains its semisimple part, which is not 0. For semisimple `X` with eigenvalues `±α, ±β, 0` the kernel on `Curv(V)` has dimension 16 if one of `α, β` is 0, 14 if `α = ±β`, 8 if `α = ±2β` or `β = ±2α`, and 6 otherwise; so the rank is at least 34. The nilpotent orbits, in the order of their closures, are those of types (2,2,1), (3,1,1), (5); for (3,1,1) the rank is 34 (the weight 0 of its `sl_2` has multiplicity 16, and all weights are even). So the rank is 28 on the orbit of `x`, which has dimension 3 up to multiples, and at least 34 for all other `X`. The codimension is at least `min(28 - 14 - 3, 34 - 14 - 9) = 11 > 5`. []

**G3 for `n = 6, 7, 8`** is part (a) of `generic-bianchi-rigidity-in-dimensions-5-to-8`. From here on `n >= 9`.

**G3, `E` not a multiple of 1.** *For such `E` the map `r_E : ker β -> ..., S -> β(v -> S(Ev))` has rank at least `C_n - d`.* The rank depends only on `E` up to conjugation in `GL(V)`, multiples, and adding multiples of 1. There is `e_1` such that `e_2 = Ee_1` is not a multiple of `e_1`. Complete `e_1, e_2` to a basis, and let `λ_t` in `GL(V)` multiply `e_1` by `1/t`, `e_2` by `t`, and fix the other basis vectors. For `t -> ∞` the maps `t^-2 λ_t E λ_t^-1` converge to `E' = e_2 ⊗ e_1*`, and the rank can only drop in the limit. For `E'` one has `r_E'(S) = β(e_1* ⊗ S(e_2))`; here `S(e_2)` is arbitrary in `Curv(V)`, and the kernel of `Z -> β(e_1* ⊗ Z)` is `Λ_ξ` with `ξ = e_1*`, of dimension `d`.
So for given `R, E, X` the equation in G3 has codimension at least `C_n - d` in `S`. The parameters `(E,X)`, with `E` modulo multiples of 1 and all up to a common multiple, have dimension `n^2 + nd - 2`. The difference is larger than `n`.

**G3, `E = t·1`, `n >= 10`.** Then `β(X·R) = 0` with `X ≠ 0`, where `(X·R)(v) = X(v)·R`.

For `n >= 7`, `V* ⊗ so(n) = V ⊗ Λ^2 V` is the sum of three irreducible representations `V`, `Λ^3 V` and `T`, where `dim T = nd - n - n(n-1)(n-2)/6`. Their highest weights are different. A line fixed by a Borel subgroup has one weight, so it lies in one of the three. So up to multiples there are three highest weight vectors:

    X_T(v) = <e_1,v> e_1∧e_2,     X_3(v) = <e_1,v> e_2∧e_3 + <e_2,v> e_3∧e_1 + <e_3,v> e_1∧e_2,     X_V(v) = v∧e_1.

Let `ρ(X)` be the rank of `R -> β(X·R)`.

**Lemma 5.** *(a) `ρ(X_T) >= σ_T = r(n) - d`. (b) `ρ(X_3) >= σ_3 = m^3 + 4m^2 - 13m + 6` with `m = n-3`. (c) `ρ(X_V) >= σ_V = C_(n-1)`.*

*Proof.* (a) `β(X_T·R) = β(ξ⊗(x·R))` with `ξ = <e_1,·>`. It is 0 only if `x·R` is in `Λ_ξ`, which has dimension `d`.

(c) Let `a` be a vector with `<a,a> ≠ 0`, `<a,e_1> ≠ 0`, and `W` its orthogonal complement. Take `R` in `Curv(W)`, extended by `R(a,·,·,·) = 0`. For `b,c,i,j` in `W`, `β(X·R)(a,b,c;i,j)` is, up to the sign, the action on `R` of `X(a)` in all four places, with `X(b)a` subtracted in the place of `b` and `X(c)a` in that of `c`. Up to multiples of `a` we have `X_V(a)b = (a∧e_1)b = <a,b>e_1 = 0` and `X_V(b)a = (b∧e_1)a = <b,a>e_1 - <e_1,a>b = -<e_1,a>b`. So the result is `2<e_1,a>R(b,c,i,j)`, which is 0 only for `R = 0`.

(b) Choose `f_1, f_2, f_3` with `<e_i,f_j> = δ_ij`, `<f_i,f_j> = 0`, and let `T_0` be the orthogonal complement of all `e_i, f_i`. Let `E_0` be the span of the `e_i`, and `H = E_0 + T_0`, of dimension `m`. Put `y_1 = e_2∧e_3` and so on, so that `X(f_s) = y_s`, `X(H) = 0`, `y_s H = 0` and `y_s f_t = ε_stu e_u`. Let `β(X·R) = 0`. In the following `h, h', h''` are in `H`. We count conditions on four components of `R` that are independent of each other: `R` restricted to `H`, in `Curv(H)`; the three tensors `t_v(h,h';h'') = R(h,h';h'',f_v)`, each in the space `S_(2,1)H*` of tensors that are antisymmetric in `h,h'` with cyclic sum 0; and `R(h,h';f_s,f_t)`.

1. *Insert `(f_s,h,h'; f_t,h'')`:* `R(h,h';e_u,h'') = 0` for all `u`. So `R|_H` vanishes when a vector of `E_0` is inserted: `C_m - C_(m-3)` conditions.
2. *Insert `(f_s,h,h'; f_t,f_q)`:* one gets `R(h,h';f_s,e_u) = 0` for `u ≠ s`, and `R(h,h';e_u,f_u) + R(h,h';e_w,f_w) = 0` for `u ≠ w`, hence `R(h,h';e_u,f_u) = 0`. So `t_v(h,h';e_u) = 0` for all `u,v`. By the cyclic sum `t_v(h',e_u;h)` is then symmetric in `h,h'`, and 0 if one of them is in `E_0`. What is left of `t_v` is an element of `S_(2,1)T_0*` and three elements of `Sym^2 T_0*`. So these are `3·( (m^3-m)/3 - ((m-3)^3-(m-3))/3 - 3(m-3)(m-2)/2 )` conditions.
3. *Insert `(f_s,f_t,h; f_r,h')`.* Let `M_vu(h,h') = R(f_v,h;e_u,h')`; this is `t_v(h',e_u;h)`, one of the symmetric forms left in step 2. The condition is `2ε_stu M_ru + ε_srw M_tw - ε_trw M_sw = 0`. For `(s,t,u) = (1,2,3)` and `r = 1, 2, 3` it says `3M_13 = 0`, `3M_23 = 0`, `2M_33 = M_11 + M_22`. With the cyclic permutations: `M_vu = 0` for `v ≠ u`, and `M_11 = M_22 = M_33`. These are 8 conditions with values in `Sym^2 T_0*`, so `4(m-3)(m-2)`.
4. *Insert `(f_1,f_2,h; f_1,f_2)` with `h` in `T_0`.* This gives `2R(e_3,h;f_1,f_2) + R(f_2,h;f_1,e_3) + R(f_1,h;e_3,f_2) = 0`. By the first Bianchi identity the last two terms add up to `R(e_3,h;f_1,f_2)`. So `R(e_3,h;f_1,f_2) = 0`, and the same for the cyclic permutations: `3(m-3)` conditions.

The four numbers are `m^3 - 9m^2/2 + 17m/2 - 6`, `9m^2/2 - 9m/2 - 3`, `4m^2 - 20m + 24`, `3m - 9`. Their sum is `σ_3`. []

*Conclusion for `n >= 10`.* The sets `Z_r = {X : ρ(X) <= r}` are closed `G`-invariant cones.
- If `r < min(σ_3, σ_V)`, `Z_r` contains no highest weight vector of the subrepresentation `V + Λ^3 V`. So it meets it only in 0, and `dim Z_r <= dim T`.
- If `r < σ_V`, `Z_r` meets `V` only in 0, and `dim Z_r <= nd - n`.

A set of `X` of dimension `D` on which `ρ >= σ` contributes to the bad set a set of codimension at least `σ - (D-1)`. We need more than `n`. With `σ = min(σ_T,σ_3,σ_V)` for the `X` with `ρ(X) < min(σ_3,σ_V)`, `σ = min(σ_3,σ_V)` for the other `X` with `ρ(X) < σ_V`, and `σ_V` for the rest, it is enough that

    σ_T > dim T + n - 1,        σ_3 > nd - 1,        σ_V > nd + n - 1,

since `dim T + n - 1 < nd - 1 < nd + n - 1`. Now

- `σ_T - (dim T + n - 1) = (2n^3 - 27n^2 + 85n - 126)/6`, which is 4 for `n = 10` and increases from there;
- `σ_3 - (nd - 1) = (m^3 - 47m - 4)/2` with `m = n-3`, which is 5 for `n = 10` and increases;
- `σ_V - (nd + n - 1)` is `540 - 459 = 81` for `n = 10`, and increases. []

The first two of these numbers are negative for `n = 9`. There we use a computation.

**G3 for `n = 9`.** Let `V` have the basis `e_w`, `w = -4, ..., 4`, with `<e_w,e_-w> = 1` and all other products 0, and let `λ(z)e_w = z^w e_w`, a circle in `G`. A tensor has *weight* `μ` if its components are 0 unless the indices add up to `μ`.

**Lemma 6.** *Let `(R_1,S_1), ..., (R_c,S_c)` in `Curv(V) x ker β` have different weights, and let none of them be in the bad set `B` of G3. Then `B` has codimension at least `c`.*

*Proof.* `B` is the set of all `(R,S)` for which there is a pair `(E,X)`, not a multiple of `(1,0)`, with `β(v -> S(Ev) - X(v)·R) = 0`. As `β(S) = 0`, only `E` modulo multiples of 1 matters, so the pairs give points of a projective space. So `B` is a closed cone, as the image of a closed set under a projection along a projective space. Every component of it contains 0. If the codimension were smaller than `c`, `B` would meet the span `L` of the given elements outside 0. `B` and `L` are invariant under `λ`, so there would be a fixed point in the projective variety `P(B ∩ L)`. The fixed points in `P(L)` are the given lines. []

The map `e_w <-> e_-w` is in `O(9)` and changes the sign of the weight. So for codimension at least 10 it is enough to have elements with the weights 1, 2, 3, 4, 5.

**Computation.** For each of these weights take `R_bcij = U_bi,cj + U_cj,bi - U_bj,ci - U_ci,bj` and `S_a|bcij = T_abi,cj + T_acj,bi - T_abj,ci - T_aci,bj` with integers `U`, `T`. Here `U` is symmetric in its first two and in its last two indices, `T` in its first three and in its last two, and both are 0 unless the indices add up to the weight `μ`. So `R` is in `Curv(V)`, and `S` is in `ker β`: these are the linearised curvature of a quadratic metric and the derivative of that of a cubic one. The other entries are given by a formula: the first 8 bytes of the SHA-256 of the text `1 U 9 μ b i c j` or `1 T 9 μ a b i c j`, with the symmetric indices in increasing order, read as a number modulo `p = 2147483629`. The equation of G3 is a linear system with integer coefficients for `(E,X)`, which has `81 + 324 = 405` unknowns. Modulo the prime `p` its rank is 404 in all five cases. So it is 404 over the complex numbers, and the only solutions are `E = t·1`, `X = 0`. []

The program and its output are in `experiments/curvature-ranks-2026-12-17/` (`ranks_first.py`, `ranks_first.out`), with a check sum of the five pairs.

## 7. Dimension 5

For `n = 5` the equation in G3 has 75 equations and 74 unknowns, and we expect that G3 fails at some points of every `M`. The following is enough. For `r = 0, ..., 4` let `Z_r` be the set of points of `M` over which the equation

    β( v -> S(Ev) - X(v)·R ) = 0                                                (4)

has a solution `(E,X) ≠ 0` with `rank E <= r`.

- **G3'.** `Z_0` is empty, and for `r = 1, ..., 4` the set `Z_r` is a finite union of submanifolds of `M` of dimension at most `r - 1`.

`Z_4` is closed, and over a point outside `Z_4` the only solutions of (4) are `E = t·1`, `X = 0`. For if `(E,X)` is another solution and `s` a real eigenvalue of `E` (there is one, as 5 is odd), then `(E - s, X)` is a solution, not 0, and `E - s` has rank at most 4.

*A generic metric has G3'.* By `generic-bianchi-rigidity-in-dimensions-5-to-8` the pairs `(R,S)` with such a solution form a closed semialgebraic `O(5)`-invariant set of codimension at least `6 - r`. It is a finite union of invariant submanifolds. By the first paragraph of Section 6 and Thom's transversality theorem, for a generic metric the map `(R,S)` on `P` is transversal to all of them. Their preimages in `P`, of dimension 15, have dimension at most `9 + r`, and they consist of orbits of `O(5)`, of dimension 10.

**Proposition 7.** *Let `n = 5`, and let `g` have G1, G2 and G3'. Then the statements of Sections 3 and 4 hold.*

*Proof for Section 3.* Everything up to the map `F` is unchanged: `u = R∘F` on `R^5`, not constant, with `F : R^5 -> P` continuous and in `W^(1,2)_loc`, and `(E,X)` with `F*θ = E`, `F*ω = X` solves (4) at `F(x)`.

*`F` is smooth.* Let `z = ∂_s u` be a derivative of `u`. It is in `L2_loc`, `β(∂z) = 0`, and `z(x)` lies in the tangent space of `A` at `u(x)`. Near a point `x_0`, with `a = u(x_0)`, this gives `π_a z = Qz` with a continuous matrix function `Q` that is as small as we like. Let `χ` be a cut-off function near `x_0`, and `χ_1` another one that is 1 on the support of `χ`. For `w = χz` the ellipticity of `(π_a, β∂)` gives

    w = m_1(D)(χ_1 Q w) + m_2(D)( β(∂χ ⊗ z) )

with multipliers `m_1`, `m_2`, homogeneous of degree 0 and -1 and smooth outside 0. For a given `p` the first term is an operator on `L^p` of norm at most 1/2, if the support of `χ_1` is small. The second term gains one derivative. So `z` in `L^p_loc` implies `z` in `L^q_loc` with `1/q = 1/p - 1/5`, and after finitely many steps `z` is in `L^p_loc` for all `p`. So `u` is Hölder continuous, then `Q` is, then by the same formula in Hölder spaces `z` is, and by differentiating again and again `u` is smooth. As `R` is an embedding of `P/±1`, `F` is smooth.

Let `f : R^5 -> M` be the map below `F`. In frames its differential is `E`.

(a) *Suppose `f` meets `M - Z_4`.* On the open set `U = f^-1(M - Z_4)` we have `E = t·1`, `X = 0`, and as in Section 3 `t` is locally constant and `t^2 R = 0`, so `t = 0` and `dF = 0`. So `F` is constant on every component of `U`, also on its closure. So the closure of a component lies in `U`, and the component is open and closed. Hence `F` is constant.

(b) *Suppose `f(R^5)` lies in `Z_4`.* Let `r` be the largest rank of `E`; it is attained on an open set `U`. If `r = 5`, `f(U)` contains an open set, but `Z_4` has dimension at most 3. If `1 <= r <= 4`, `f` has constant rank `r` on `U`, so `f(U)` contains a submanifold of dimension `r`; but `f(U)` lies in `Z_r`, because of the solution `(E,X)` itself. This is impossible. So `E = 0` everywhere. As `Z_0` is empty, `X = 0`. So `F` is constant.

In both cases `u` is constant, a contradiction.

*Proof for Section 4.* Everything up to the map `F` is unchanged. The limit metric `h_∞` is of class `C^(1,α)` for all `α < 1`, `u` is Hölder continuous and in `W^(1,2)`, and `F` is continuous and in `W^(1,2)`.

*`h_∞` and `F` are smooth.* In harmonic coordinates the metric solves an elliptic equation with the Ricci tensor on the right-hand side, so it is of class `C^(2,α)`, and in an orthonormal frame the connection form `ω_∞` is of class `C^(1,α)`. The Bianchi identity is `β(e_a(u) + ω_∞(e_a)·u) = 0` with the frame `e_a`. Differentiate it in the direction `s`: `z = ∂_s u` solves the same kind of equation as before, with coefficients that are close to constant ones near `x_0`, and with a right-hand side that is a sum of products of bounded functions with `z`, with `∂u` and with 1. As before `z` is in `L^p_loc` for all `p`, and then `z` is Hölder continuous. So the Ricci tensor is of class `C^(1,α)`, the metric of class `C^(3,α)`, and so on.

By the Bianchi identity of `h_∞`, `F*θ = Eθ_∞` and `X = F*ω - ω_∞` solve (4) at `F(x)`. Suppose that `f` maps a nonempty connected open set `U` into `Z_4`. As in (b), `E = 0` and `X = 0` on `U`. So `F*θ = 0` and `F*ω = ω_∞`, and `Ω_∞ = F*Ω = 0`, because `Ω` is a quadratic expression in `θ`. So `u = 0` on `U`, but 0 is not in `A`. So the open set `f^-1(M - Z_4)` is dense. On it, `X = 0`, and `E = 1` or `E = -1` as in Section 4. As `E` and `X` are continuous, this holds on the whole ball, with one sign. The rest of Section 4 is unchanged. []

Section 5 uses G1 and the results of Sections 3 and 4 only. So the Theorem holds for `n = 5`.

## 8. Remarks

**The number 5.** For `n = 4` the method stops: `C_4 = 20`, the tangent spaces of `A` have dimension 10 and `Λ` has dimension 9, so by the count G2 should fail for a generic metric along a surface in `M`; and G3 has 20 equations for 40 unknowns, so it fails everywhere. The Theorem is open there.

**Where the method is silent, as it must be.** (a) *Curvature near -1* (Gromov-Thurston manifolds): there `A` is one point, G1 fails, so there is no contradiction. (b) *Dimension 3*: `T_a A` is all of `Curv` for a generic metric, so G2 fails. There the Theorem is false: `open-curvature-conditions-in-dimension-three`. (c) *Tartar's square* and similar sets of isolated values with fine mixtures: these are solutions that are close to the set only on average, not at every point; a continuous function that is close to isolated values at every point is nearly constant. A smooth metric has a first scale at which its curvature oscillates by `δ`, and this is where Section 3 excludes large jumps.

## References

- [C] S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 175-188, Teorema [I.2]. https://numdam.org/item/ASNSP_1963_3_17_1-2_175_0/
- [JN] F. John, L. Nirenberg, *On functions of bounded mean oscillation*, Comm. Pure Appl. Math. 14 (1961), 415-426. Used on a fixed cube, for the `L4` norm. We could not open this paper and know the lemma from later restatements, for example (1.2) in https://arxiv.org/abs/2207.06979.
- [JK] J. Jost, H. Karcher, *Geometrische Methoden zur Gewinnung von a-priori-Schranken für harmonische Abbildungen*, Manuscripta Math. 40 (1982), 27-77. We could not open this paper either; we use the next two.
- [J] J. Jost, *Harmonic mappings between Riemannian manifolds*, Proc. Centre Math. Anal. Austral. Nat. Univ. 4, Section 2.8: Lemma 2.8.2 with the paragraph after it, and Theorem 2.8.2. The bounds depend on the dimension, the injectivity radius at the centre and the curvature bound only.
- [P] S. Pigola, *Global Calderón-Zygmund inequalities on complete Riemannian manifolds*, https://arxiv.org/abs/2011.03220, Theorem 5.5 and Remark 5.6: the same on the ball in the tangent space with the metric `exp* h`, without a bound for the injectivity radius.
