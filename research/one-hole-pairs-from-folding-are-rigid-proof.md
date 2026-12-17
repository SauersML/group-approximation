---
rg: 2
id: one-hole-pairs-from-folding-are-rigid-proof
kind: route
title: "Count how often the second point runs round the hole while the first one does; Cauchy and Schwarz for the harmonic 1-form then force equality everywhere, and a rotation"
target: one-hole-pairs-from-folding-are-rigid
requires: []
---

Notation as in the claim. `N_i` is the number of sheets of `p_i`. Since `p_i` is a local isometry and `E \ E_i` has area 0, `area(E) = N_i area(D)`. So `N_1 = N_2 =: N`. Assume `p_1(e) ≠ p_2(e)` for all `e` in `E`.

*Why `p_i(W)` is reflected Brownian motion.* For `v` in `H^1(D)` the function `v∘p_i` is in `H^1(E)`, and its Dirichlet form with `u` in `H^1(E)` is that of `v` with the sum of `u` over the sheets of `p_i`, which is in `H^1(D)`. The same holds for the products in `L^2`. So the resolvents match, and `P^E_s(v∘p_i) = (P_s v)∘p_i`. Hence `p_i(W)` is Markov for the filtration of `W`, with the transition probabilities of reflected Brownian motion in `D`.

## 1. Winding numbers

Let `φ` be a homeomorphism of `cl D` onto the round ring `{1 ≤ |w| ≤ 2}` that maps the wall of the hole to `|w| = 1` and keeps the orientation. Put `q = φ∘p_1 - φ∘p_2`. By compactness `|q| ≥ ε_0 > 0` on `E`. Let `0 < δ < min(ε_0, 1/2)`.

For a loop `γ` in `D` that avoids the finitely many branch values, let `c(γ) = p_1^{-1}(γ)`, with the orientation of `γ`. It is a finite union of closed curves in `E_1`, and `p_1` maps it to `N` times `γ`. Let `α` and `β` be the loops with `|φ| = 2-δ` and `|φ| = 1+δ`, each run through once counterclockwise (move `δ` a little to avoid branch values). The part `A` of `D` between them has as preimage a compact surface with boundary `c(α) - c(β)`. As `q` has no zero on it, `q` has the same winding number about 0 along `c(α)` and along `c(β)`.

*Along `c(α)` it is `N`.* For `0 ≤ s ≤ 1` the function `φ∘p_1 - s φ∘p_2` has no zero on `c(α)`. At a zero, `φ∘p_2` would have the direction of `φ∘p_1` and `|φ∘p_2| = (2-δ)/s` in `[2-δ, 2]`, so `|q| ≤ δ`. So the winding number is that of `φ∘p_1`, which is `N`.

*Along `c(β)` it is `λ`,* the winding number of `φ∘p_2` along `c(β)`. For `0 ≤ s ≤ 1` the function `s φ∘p_1 - φ∘p_2` has no zero there. At a zero, `|φ∘p_2| = s(1+δ)` would be in `[1, 1+δ]`, again with `|q| ≤ δ`.

So

(1.1) `λ = N`: along `c(β)` the second map runs round the hole exactly `N` times.

## 2. The harmonic angle

Let `θ` be the harmonic 1-form in `L^2(D)` with Neumann boundary condition and period 1 round the hole, that is, `θ` is closed and `∫_D ⟨θ, du⟩ = 0` for all `u` in `H^1(D)`. Locally `θ = dh`. Since `D` is a ring, `f = h + ig` maps the universal cover of `D` conformally onto a strip `{0 < Im w < L}`, where `g = 0` at the hole and `g = L` at the outer wall (if necessary change the orientation of `h`; this changes the sign of `θ` everywhere and nothing below). `f` is continuous up to the walls, and `θ` has no zero in `D`.

Let `θ_i = p_i^*θ`, a form on `E_i`, so almost everywhere on `E`. The function `h∘p_2` is continuous on `E` up to integers and smooth away from finitely many curves and points. So `θ_2` is closed on `E` (in the weak sense). Let `η` be the form on `D` that is the sum of `θ_2` over the `N` sheets of `p_1`. It is closed, it is in `L^2(D)`, and by (1.1) its period is `∫_β η = ∫_{c(β)} θ_2 = λ = N`. So `η - Nθ` is closed with period 0, hence `= du` with `u` in `H^1(D)`. Therefore

`N ∫_D |θ|^2 = ∫_D ⟨η, θ⟩ = ∫_E ⟨θ_2, θ_1⟩ ≤ (1/2) ∫_E (|θ_1|^2 + |θ_2|^2) = N ∫_D |θ|^2`,

since `p_1` and `p_2` are local isometries with `N` sheets. So there is equality, and

(2.1) `θ_1 = θ_2` almost everywhere on `E`.

Hence the function `h∘p_2 - h∘p_1` (modulo 1) is continuous on `E`, and in the interior of `E` it is locally in `W^{1,2}` with derivative 0 almost everywhere. The interior of `E` is connected, so the function is a constant `c`. Write `G_i = g∘p_i` and `e^ω = |θ|`, and `ω(h,a)` for `ω` at the point with coordinates `h` and `g = a`. On `E_1 ∩ E_2`, away from the cone points, `p_2∘p_1^{-1}` is locally an isometry that preserves `dh`. So there

(2.2) `ω∘p_2 = ω∘p_1`, and `dG_2 = dG_1` or `dG_2 = -dG_1`, locally with a constant sign.

## 3. Both reach the walls together

**Claim.** `E_1 = E_2`.

*Proof.* Suppose there is a point of `E_2` that is not in `E_1`. It is an interior point of `E`, since `E_2` contains no boundary point. `E_2` is open, and in the interior of `E` the set `E \ E_1` is a finite union of curves. So there is such a point `e_0` that is no cone point and near which `E \ E_1` is one smooth arc `C`. Use the flat metric to draw a neighbourhood of `e_0` in the plane.

*`C` is a straight segment.* On the two sides of `C` the map `p_1` is the restriction of two isometries `A_+` and `A_-` of the plane. By continuity they agree on `C`. If `C` were not straight, it would contain three points that are not on a line, so `A_+ = A_-`, and `p_1` would be an isometry near `e_0`. Then `p_1(e_0)` would be an inner point of `cl D`. Since `D` is a Lipschitz domain, it would be in `D`, so `e_0` would be in `E_1`. Contradiction.

*A level line contains a segment.* `p_2` is an isometry near `e_0`, so `p_2(C)` is a straight segment in `D`. On `C` the function `G_1` is constant, 0 or `L`, since `p_1(C)` is a connected part of `∂D`. On one side of `C` we have `G_2 = b' ± G_1` with a constant `b'`, by (2.2). By continuity `G_2` is a constant `b` on `C`, and `0 < b < L` since `p_2(C)` lies in `D`. So the segment `p_2(C)` is contained in the level line `{g = b}`. This is the image of a horizontal line under `f^{-1}`, so it is a closed, simple, regular, real analytic curve. A connected curve of this kind that contains a straight segment lies on one straight line, and then it is not closed. Contradiction. So `E_2` is contained in `E_1`, and in the same way `E_1` in `E_2`. ∎

## 4. The rotation

Let `C` now be a connected component of `E_1 = E_2`. Then `p_1 : C -> D` is a covering, possibly branched, so it is onto. `C` without the cone points is connected, so the sign in (2.2) is constant on `C`, and `G_2 = ±G_1 + k` with a constant `k`. Take a line `h = const` in `D` without branch values and lift it to `C` by `p_1`. On it `G_1` takes all values in `(0,L)`, and `G_2` stays in `(0,L)`. So `G_2 = G_1` or `G_2 = L - G_1` on `C`.

*The second case is impossible.* There `ω(h+c, L-a) = ω(h,a)` for all `h` and `a`, since `p_1(C) = D`. So the map `R` of `D` onto itself with coordinates `(h,a) -> (h+c, L-a)` is antiholomorphic with derivative of absolute value 1. So it is the restriction of an isometry `R` of the plane with `R(D) = D`. An isometry maps the unbounded component of the complement of `D` to itself, so it maps the outer wall to itself. But the map exchanges `a = 0` and `a = L`. Contradiction.

*The first case.* `ω(h+c, a) = ω(h,a)` for all `h` and `a`. So the map `S = f^{-1}(f + c)` of `D` onto itself is holomorphic with `|S'| = 1`. So `S'` is constant and `S` is a rigid motion that preserves the orientation, with `S(D) = D`. As `D` is bounded, `S` is a rotation or the identity. On `C` we have `p_2 = S∘p_1`. The constant `c` is the same for all components, so this holds on all of `E_1`, and by continuity on `E`. `S` is not the identity, since `p_1` and `p_2` never coincide. ∎

## 5. Remarks

* *Where one hole is used.* In (1.1) and in the step from (1.1) to (2.1), since the first homology has rank 1; and in Section 3, since the level lines of `g` are closed curves. In the example with two holes (a rectangle; the surface is a tube with four holes, `N = 2`) the transfer on the first homology has the eigenvalues 2 and 0. The harmonic form with the periods `1` and `-1` round the two holes, both counterclockwise, belongs to 2, and its pullbacks by `p_1` and `p_2` are equal on the whole tube, as in (2.1). What breaks there is Section 3: the level line on which one map folds while the other is inside `D` is a straight segment from wall to wall, the middle line of the rectangle.
* *Lefschetz.* Section 1 is the Lefschetz fixed point formula for the map `x -> {p_2(e) : p_1(e) = x}` with `N` values, done by hand: the number of fixed points, counted with signs, is `N - λ`.
