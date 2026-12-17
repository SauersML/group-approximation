---
rg: 2
id: synchronous-reflected-brownian-motions-converge-proof
kind: route
title: "Cut the boundary into four sets, compare a harmonic map into Minkowski space with the disc, and turn the positive exponent into convergence by a supermartingale"
target: synchronous-reflected-brownian-motions-converge
requires: []
---

Notation as in the claim. `dx` is arc length; `K(A,A')` is the integral of `K` over `A × A'`. The excursion kernel `K` is symmetric, and for a function `u` that is harmonic in `D` with boundary values `f`, the inward normal derivative at `x` is `∫ (f(y) - f(x)) K(x,y) dy`. Energies and `K(x,y)dxdy` are conformally invariant, so all of this makes sense on a Riemann surface `S` with boundary.

# Part 1. The inequality (Theorems 2 and 3)

## 1.1 Theorem 3 gives Theorem 2

Orient the boundary with `D` on the left. The normal turns once forward along the outer curve and once backward along each hole. So `q = n^2` has degree `2` on the outer curve, `-2` on each hole, and total degree `m = 2(1-k)`. Also `∫ν dx = 2π(1-k) = πm`. With `E(q)` for the double integral, Theorem 3 gives `Λ = πm + E(q) ≥ π(m+|m|) ≥ 0`. For `k = 0` this is `4π`. For `k = 1`, `m = 0` and `E(q) > 0` because `q` is not constant. For `k ≥ 2` equality would need degrees of equal sign, but they are `2` and `-2`. So `Λ > 0`.

## 1.2 Four sets

Let `L(s) = -log cos(s/2)` on `[0,π)`. Then `L(0) = L'(0) = 0` and `L''(s) = 1/(4cos^2(s/2))`. Cut the circle at `t, t+θ, t+π, t+π+θ` (`0 < θ < π`) into successive arcs `I_1, I_2, I_3, I_4`. Put `A_i = q^{-1}(I_i)`, `K_13 = K(A_1,A_3)`, `K_24 = K(A_2,A_4)`, `p = sin^2(θ/2)`.

If the arguments of `q(x)` and `q(y)` differ by `s` in `[0,π]`, then for fixed `θ` the set of `t` with `x` in `A_1`, `y` in `A_3` has length `(s-π+θ)_+`, and `L(s) = ∫_0^π L''(π-θ)(s-π+θ)_+ dθ`. Do the same with `A_2, A_4` and average:

(1) `E(q) = (1/8) ∫_0^π dθ ∫_0^{2π} dt [(1-p)K_13 + pK_24] / (p(1-p))`.

By Sard's theorem almost every `(t,θ)` gives four regular values of `q`. Then the `A_i` are finite unions of arcs, neighbouring arcs have neighbouring numbers, and `A_1, A_3` (also `A_2, A_4`) have disjoint closures.

**Lemma 1.** For such `(t,θ)`: `(1-p)K_13 + pK_24 ≥ |m| H(p)/π`, where `H(p) = -p log p - (1-p) log(1-p)`.

For the disc and `q(z) = z` a direct integration gives `K_13 = -log(1-p)/π`, `K_24 = -log(p)/π`, so there Lemma 1 is an equality. And `E(z) = (1/4)∫_0^π H(p)/(p(1-p)) dθ = π`. So Lemma 1 and (1) give `E(q) ≥ π|m|`.

## 1.3 Proof of Lemma 1

Let `m ≠ 0`; then no `A_i` is empty. Let `u_i` be the harmonic measure of `A_i`. So `u_i > 0` inside and `u_1+u_2+u_3+u_4 = 1`. Put

`X = √(1-p) (u_1-u_3)`, `Y = √p (u_2-u_4)`, `T = u_1+u_3`.

Because the `du_i` add up to `0`,

(2) `|dX|^2 + |dY|^2 - |dT|^2 = -4[(1-p)<du_1,du_3> + p<du_2,du_4>]`.

This is integrable: `u_1` and `u_3` never jump at the same boundary point, nor do `u_2` and `u_4`. Green's formula gives `∫<du_1,du_3> = -K_13`, `∫<du_2,du_4> = -K_24`. So the left side of Lemma 1 is a quarter of the integral of (2), the energy of the harmonic map `(X,Y,T)` into `R^{2,1}`.

The corners, that is the values on `A_1,...,A_4`, are `w_1 = (√(1-p),0,1)`, `w_2 = (0,√p,0)`, `w_3 = (-√(1-p),0,1)`, `w_4 = (0,-√p,0)`. Successive corners differ by a light-like vector: `(1-p)+p-1 = 0`. Let `R` be the open rhombus in the `(X,Y)`-plane with these corners.

**The model.** Take the disc and `q(z) = z`, and write `(X_0,Y_0,T_0)`. By the version of the Radó-Kneser-Choquet theorem for step functions (P. Duren, *Harmonic Mappings in the Plane*; T. Sheil-Small), `(X_0,Y_0)` is a diffeomorphism of the open disc onto `R`. In a half-plane coordinate with cut points `x_1 < x_2 < x_3 < x_4`, the complex derivative of the harmonic measure of `(a,b)` is a constant times `(b-a)/((z-a)(z-b))`. So `(1-p)∂u_1∂u_3 + p∂u_2∂u_4` vanishes exactly if `(1-p)(x_2-x_1)(x_4-x_3) = p(x_3-x_2)(x_4-x_1)`. That is the cross-ratio of `t, t+θ, t+π, t+π+θ`. Hence `(X_0,Y_0,T_0)` is conformal: `dX_0^2+dY_0^2-dT_0^2 = λ|dz|^2`. At each point `dT_0` kills some vector `v ≠ 0`, and there `λ|v|^2 = |d(X_0,Y_0)v|^2 > 0`. So `λ > 0`, and the image is a graph `T = τ(X,Y)` over `R` with `|∇τ| < 1`. So `τ` is 1-Lipschitz, extends to the closed rhombus, and is linear on each edge, since each edge is light-like. Let `g = dX^2+dY^2-dτ^2`, a Riemannian metric on `R`; `(X_0,Y_0)` is conformal from the disc to `(R,g)`.

**Comparison.** On `S` put `W = τ(X,Y)`; the inside of `S` goes into `R`. `W` and `T` have the same boundary values and `T` is harmonic, so by Dirichlet's principle `∫(|dT|^2 - |dW|^2) ≤ 0`. Therefore

(3) `(1-p)K_13 + pK_24 = (1/4)∫(|dX|^2+|dY|^2-|dT|^2) ≥ (1/4)∫|d(X,Y)|_g^2 ≥ (1/2)|∫(X,Y)^*dA_g| = (1/2)|m| Area_g(R)`.

For the last step: each boundary arc goes to a corner, and at a jump from `A_i` to `A_{i±1}` the map runs along the edge between the two corners. So the boundary runs `m` times around `R`, and almost every point of `R` is covered `m` times, counted with sign. In the model all steps are equalities with `m = 1`, so `(1/2)Area_g(R) = H(p)/π`. This proves Lemma 1.

**The jumps.** The integrals of `|dT|^2` and `|dW|^2` diverge there. Remove half-discs of radius `ε` around the jump points; call the rest `S_ε`. On a half-circle at a jump from `A_i` to `A_j` the two other `u_l` are `O(ε)`. So `(X,Y)` is within `O(ε)` of the edge `w_i w_j`, and `W - T = O(ε)`, because `τ` is 1-Lipschitz and linear on the edge. Also `|dT| = O(1/ε)`, and `W = T` on the rest of the boundary. So

`∫_{S_ε}(|dW|^2-|dT|^2) = ∫_{S_ε}|d(W-T)|^2 + 2∫_{S_ε}<dT,d(W-T)> ≥ -O(ε)`,

since the last integral is one over half-circles of length `O(ε)`, with integrand `O(ε)·O(1/ε)`. For the area: fix `δ > 0` and let `R_δ` be the set of points of `R` farther than `δ` from the edges. For small `ε` the image of the boundary of `S_ε` misses `R_δ` and winds `m` times around each of its points. So `∫_{S_ε}|d(X,Y)|_g^2 ≥ 2|m| Area_g(R_δ)`. Let `ε → 0`, then `δ → 0`.

**The same inequality without `p`.** For fixed sets `A_1,...,A_4` the proof of Lemma 1 uses only the degree `m`, so it holds for every `p` in `(0,1)`. The best `p` gives, on every surface,

`exp(-πK_13/|m|) + exp(-πK_24/|m|) ≤ 1`.

For one boundary curve this is Peter Master's four-arc inequality.

## 1.4 Equality

Let `m ≠ 0` and `E(q) = π|m|`. Then (3) is an equality for almost all `(t,θ)`. So almost every point of `R` has exactly `|m|` preimages and `|d(X,Y)|_g^2` is twice the absolute Jacobian; hence `(X,Y): S → (R,g)` is conformal with one orientation, and `F = (X_0,Y_0)^{-1}∘(X,Y)` is a holomorphic or antiholomorphic map from `S` to the disc. At the boundary `(X,Y)` tends to a corner or an edge, so `|F| → 1` and `F` is proper. A proper holomorphic map to the disc extends to the boundary and sends every boundary curve around the circle with positive degree. `F` sends `A_i` into the closed arc `I_i`, as `q` does, and `I_i` is shorter than a half circle, so `F` and `q` have the same degree on each boundary curve. Hence the degrees of `q` have one sign. This finishes Theorem 3.

# Part 2. A positive exponent forces convergence (Theorem 1)

Under the conditions of BCJ this is their Theorem 1.2. The following proof needs only a `C^2` boundary. `C` stands for constants that depend only on `D`.

For `z` on the boundary and `w` in the closure of `D`, `<w-z,n(z)> ≥ (1/2)ν(z)|w-z|^2 - o(|w-z|^2)` uniformly as `w-z → 0`, and `<w-z,n(z)> ≥ -C|w-z|^2` always. Put `Z = Y - X`. Then `d|Z|^2 = 2<Z,n(Y)>dL^Y - 2<Z,n(X)>dL^X`, so while `|Z|` is small and not zero

(4) `d log|Z| ≤ -(1/2)ν(X)dL^X - (1/2)ν(Y)dL^Y + o(1)(dL^X+dL^Y)`,

and always

(5) `|Z_t| ≤ |Z_s| exp(C(L^X_t - L^X_s + L^Y_t - L^Y_s))`.

The local time up to a fixed time has exponential moments of every order, uniformly in the starting point (Itô's formula for a `C^2` function whose normal derivative on the boundary is `1`). Under the assumptions of BCJ, (5) is their Lemma 3.8; (4) is the easy half of what their Lemma 3.6 says about a modified distance, which changes only while the segment from `X` to `Y` is nearly parallel to the boundary.

**Lemma 2.** Let `x_j ≠ y_j` be points of the closure of `D` with `x_j, y_j → x`. Let `X^j, Y^j, X` start at `x_j, y_j, x`, all driven by `B`. For `τ, η > 0` let `(a_i,b_i)` be the excursions of `X` inside `[0,τ]` from boundary to boundary with `|X_{a_i}-X_{b_i}| ≥ η`. Then almost surely

`limsup_j |X^j_τ-Y^j_τ|/|x_j-y_j| ≤ exp(-∫_0^τ ν(X)dL^X) ∏_i cos α(X_{a_i},X_{b_i})`.

*Proof.* Let `t_j` be the first time at which `L^{X^j}` exceeds `L^X_τ + 1`, or `τ` if that is earlier. Up to `t_j`, (5) for the pair `X^j, X` gives `|X^j - X| ≤ |x_j - x| exp(C(2L^X_τ + 1)) → 0`, uniformly. The measures `n(X^j)dL^{X^j}` on `[0,t_j]` have bounded mass, and their distribution functions `X^j - x_j - B` converge uniformly to `X - x - B`; pairing with a continuous extension of `n` gives `L^{X^j} → L^X` uniformly on `[0,t_j]`. So `L^{X^j} < L^X_τ + 1` at `t_j` for large `j`, that is, `t_j = τ`. The same holds for `Y^j`. So `X^j, Y^j → X` and `L^{X^j}, L^{Y^j} → L^X` uniformly on `[0,τ]`. Let `V = (Y^j-X^j)/|x_j-y_j|`, bounded in `j` by (5). Almost surely, for every excursion `(a,b)` in question and every `h > 0`, `L^X` grows on `[a-h,a]` and on `[b,b+h]` (strong Markov property at `b`, time reversal for `a`). Let `r(h) → 0` bound the change of `n` along the boundary points visited within time `h` of `a`, or of `b`.

*(i) After leaving, `V` is tangent at `X_a`.* Fix `s` in `(a,b)` and `e = n(X_a)`. For small `h` and large `j`, all visits of `X^j, Y^j` to the boundary during `[a-h,s]` happen in `[a-h,a+h]`, and both do visit there, because both local times grow. Let `S_X, S_Y` be the last visits before `s`, say `S_Y ≤ S_X`; the other case is the same with signs changed. Then `V_s = V_{S_X}`, and `<V,n(X^j)> ≥ -C|Z||V|` at `S_X`. At `S_Y`, `<V,n(Y^j)> ≤ C|Z||V|`, and between `S_Y` and `S_X` only `X^j` is pushed, which lowers `<V,e>`. So `|<V_s,e>| ≤ o(1) + C'r(h)`.

*(ii) Arrival.* Let `e' = n(X_b)` and let `U_X, U_Y` be the first visits after `s`, say `U_X ≤ U_Y`; both lie in `[b-h,b+h]` for large `j`. Between them only `X^j` is pushed. The component of `V` along `e'` changes by at least half the total push, and `V` is bounded, so the total push is bounded, and the component orthogonal to `e'` changes by at most `C'r(h)`. At `U_Y` the component along `e'` is `o(1)+O(r(h))`: from above by the inequality for `Y^j` at `U_Y`, from below by the one for `X^j` at its last visit before `U_Y`. With (i), `|V_{U_Y}| ≤ |V_s| cos α(X_a,X_b) + o(1) + C'r(h)`.

*(iii)* Between these finitely many events use (4); its right side converges to `-∫ν(X)dL^X` over the interval. Let `j → ∞`, then `h → 0`. ∎

**From Lemma 2 to a contraction.** For `η, M > 0` let

`F_τ = ∫_0^τ ν(X)dL^X + Σ_i min(M, |log cos α(X_{a_i},X_{b_i})|)`.

Reflected Brownian motion in `D` is uniformly ergodic with uniform stationary law, `dL^X` has stationary density `dx/(2|D|)`, and excursions from `x` end in `dy` at rate `K(x,y)dy` per unit of `L^X`. So `E_x F_τ/τ` converges, uniformly in `x`, to

`(1/(2|D|)) [ ∫ν dx + ∬_{|x-y|≥η} min(M,|log cos α|) K dx dy ]`,

which tends to `Λ(D)/(2|D|)` as `η → 0`, `M → ∞` (possibly `+∞`). By Theorem 2 we can fix `η, M, τ` with `inf_x E_x F_τ > 0`. `F_τ` has exponential moments, uniformly in `x`: this is clear for the local time, and the number of excursions counted in `F_τ` is at most the number of times `T_1 < T_2 < ...` up to `τ` at which `X` has moved by `η/2` since the last one, with `P(T_i ≤ τ) ≤ e^{lτ}(sup_x E_x e^{-lT_1})^i` and a supremum that tends to `0` as `l → ∞`. So for small `δ > 0` we get `sup_x E_x exp(-δF_τ) < 1`. By (5) the numbers `(|Z_τ|/|Z_0|)^δ` are uniformly integrable. So Lemma 2 and compactness give `ρ < 1` and `r > 0` with

(6) `E|Z_τ|^δ ≤ ρ|Z_0|^δ` whenever `0 < |Z_0| ≤ r`.

**End of the proof.** Start with `|Z_0| ≤ r/2` and look at `|Z_{jτ}|^δ` for `j = 0,1,2,...` up to the first value above `r^δ`: a supermartingale. So with probability at least `1-2^{-δ}` it never gets there, and then `|Z_{jτ}| → 0` exponentially fast by (6). The estimate (5) and the moments of the local times fill the gaps between the times `jτ`. From arbitrary starting points `|Z|` falls below `r/2` after a finite time, almost surely: this is Lemma 3.1 of BCJ, whose proof uses only the Skorokhod map and a support theorem, and nothing about curvature. So, by the strong Markov property, at arbitrarily late times the conditional probability of `{Z → 0 exponentially fast}` given the past is at least `1-2^{-δ}`. By Lévy's zero-one law the event has probability one. ∎

# Part 3. Several obstacles with `Λ = 0`

Parts 1 and 2 do not use this part. Let `D` be the outside of `k` disjoint `C^2` obstacles. On the sphere, Theorem 3 with `m = -2k` gives `Λ = -2πk + E(q) ≥ 0`. Equality occurs for every `k`, as follows.

**Slit maps.** Let `Ω` be a domain of the sphere that contains infinity and is bounded by `k` disjoint analytic Jordan curves. Let `P_h, P_v` be its conformal maps onto domains with horizontal and with vertical slits, both `w + O(1/w)` at infinity. So `Im P_h` and `Re P_v` are constant on each boundary curve. For real `φ` put `P_φ = e^{iφ}(cos φ P_h - i sin φ P_v)`. Then `P_φ = w + O(1/w)`, and `Im(e^{-iφ}P_φ)` is constant on each boundary curve. So `P_φ` maps each boundary curve into a segment, no point off these segments is encircled, and by the argument principle `P_φ` takes each such value exactly once: `P_φ` is injective, again a slit map.

(a) *`Re(P_h'/P_v') > 0` in `Ω`.* `P_φ' ≠ 0` for all `φ`, so `P_h'/P_v'` is never `0`, infinite or purely imaginary. It is `1` at infinity and `Ω` is connected.

(b) *`P_h'` and `P_v'` have no common zero on the boundary.* A slit map covers an angle of at most `2π` near a boundary point, so its derivative vanishes there at most to first order. Let both vanish at `x`. In a half-plane coordinate `ζ` at `x`, `P_h = const + aζ^2 + ...` and `P_v = const + ibζ^2 + ...` with real `a, b ≠ 0`. Choose `φ` with `a cos φ + b sin φ = 0`. Then `P_φ'` vanishes at `x` to second order, a contradiction.

**The domain.** Fix a number `σ` with `0 < σ < 1` and put `z = σP_h + (1-σ)P_v`, `S = σP_h - (1-σ)P_v`. By (a), `z' ≠ 0` in `Ω` and `S'/z' = (σP_h'-(1-σ)P_v')/(σP_h'+(1-σ)P_v')` has modulus less than `1`. On the boundary `P_h'/P_v'` is purely imaginary or infinite, so by (b) `z' ≠ 0` there too and `|S'/z'| = 1`. Hence `S'/z'` is a proper holomorphic map from `Ω` to the disc, and along each boundary curve its argument increases strictly.

On the `i`-th boundary curve `conj(z) - S = 2(1-σ)Re P_v - 2iσ Im P_h` is a constant `c_i`. So `conj(dz) = (S'/z')dz` along the curve, and therefore `S'/z' = -conj(q)`, where `q = n^2` is formed with the normal of the image curve. So the tangent of the image curve turns strictly in one direction, clockwise when `Ω` is on the left. It turns exactly once: the direction of the line through `dz = σdP_h+(1-σ)dP_v` is horizontal exactly at the zeros of `P_v'`, and `P_v'` has exactly two zeros on the curve, the ends of the slit. A closed curve with strictly monotone tangent and turning number one is a convex Jordan curve. By the argument principle a point off these curves has `1 - #{i : it lies inside the i-th curve}` preimages under `z`. This number is never negative, so the insides are disjoint, and `z` is injective on `Ω`. Two image curves do not touch: near a boundary point `x` the map `z` is conformal, so it covers the outer side of its image curve near `z(x)`; if `z(x)` were also on another image curve, that outer side would contain points inside the other curve, which have no preimage. Let `D` be its image: the outside of `k` disjoint convex obstacles.

**The value.** Regard `S` as a function on `D`. Then `S' = -conj(q)` on the boundary, and `S'` is a proper holomorphic map of degree `2k` from `D` to the disc. Such a map carries the excursion kernel to `2k` times that of the disc, so `E(q) = 2πk` and `Λ = 0`. For `k = 1`, `P_h = w + 1/w` and `P_v = w - 1/w` on `|w| > 1`, so `z = w + (2σ-1)/w`: these are the outsides of ellipses, and of discs for `σ = 1/2`. For `k ≥ 2` no obstacle is an ellipse: if the `i`-th curve were one, `S + c_i` would equal `conj(z)` on it, so by the identity theorem it would be the Schwarz function of that ellipse in all of `D`. The derivative of that function has modulus less than `1` everywhere outside the ellipse, but `|S'| = 1` on the other boundary curves.

**The processes stay apart.** This is the argument Peter Master found for the disc. The function `h(z) = z + conj(S(z))` equals `2σ Re P_h + 2i(1-σ) Im P_v`, so it is harmonic with normal derivative `0`. In complex notation `dh(X) = dB + conj(S'(X)dB)`; the boundary terms vanish. So `h(X)-h(Y) = h(x_0)-h(y_0) + conj ∫(S'(X)-S'(Y))dB` is a conformal martingale, that is, a time-changed planar Brownian motion. It neither hits `0` nor converges to `0` if it starts away from `0`. And `h` is Lipschitz on `D`: `|dh| ≤ 2`, and two points of `D` are joined in `D` by a path of length at most `C` times their distance, because the obstacles are smooth, convex and disjoint. So `limsup |X_t-Y_t| > 0` almost surely.

It does start away from `0`, because `h` is injective on the closure of `D`. On the `i`-th curve `h = 2z - conj(c_i)`, a scaled copy of the curve, and inside `D` the map `h` is a local homeomorphism that keeps the orientation, since `|S'| < 1`. At infinity `h(z) = z + (2σ-1)conj(z) + const + O(1/|z|)`, which winds once because `|2σ-1| < 1`. So a point `w` off the image curves has exactly `1 - #{i : w inside the i-th image curve}` preimages: at most one, and none if `w` is inside an image curve. Near an interior point `h` covers a full neighbourhood of the image point. Let `x` be a point of the `i`-th curve. No other point of the closure near `x` goes to `h(x)`: on the curve `h` is injective, and an inner point with this value would cover points inside the `i`-th image curve. So on a small half-disc `U` at `x` the map `h` stays away from `h(x)` on the half-circle, and near `h(x)` the number of preimages in `U` is constant on each side of the `i`-th image curve, differs by one, and is `0` inside. So `h(U)` contains the outer side near `h(x)`. Two different points with the same image would therefore give some `w` off the curves with two preimages, or one inside an image curve with one preimage. Both are impossible.
