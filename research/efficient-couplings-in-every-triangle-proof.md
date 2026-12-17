---
rg: 2
id: efficient-couplings-in-every-triangle-proof
kind: route
title: "Keep each of the two points in order with a third one that starts at a corner"
target: efficient-couplings-in-every-triangle-from-all-points
requires: []
---

**Theorem.** Let `D` be a triangle, and `m` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. There is a constant `C` such that for all `x, y ∈ D` there is a co-adapted coupling `(X, Y)` of two reflected Brownian motions in `D`, started at `x` and `y`, with `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0`. Here `τ` is the first time with `X = Y`.

**Idea.** There is an explicit closed set `K` of ordered pairs which a suitable coupling never leaves before the meeting, and a function `f` with `f(x) > f(y)` on `K` for `x ≠ y`. Then `E[f(X_t) - f(Y_t)]` is a difference of two values of the heat semigroup. So it decays like `exp(-mt)`, and it controls the probability of not having met (Sections 1 to 7). One corner `N` of `D` is so extreme that `(x, N) ∈ K` for every `x`. So a third point that starts at `N` can be coupled with `X` and with `Y` at the same time, by the same noise (Section 8).

## 1. Notation and the set K

Let `γ` at `R` be a largest angle, `α ≤ γ` at `N`, `β ≤ γ` at `P`. So `PN` is a longest side. Coordinates: `F = (0,0)` is the foot of the altitude from `P` on the line `NR`; `P = (0,h)`, `N = (-n,0)`, `R = (r,0)`, `h, n > 0`, `n = h cot α`, `r = h cot γ`, and `D` is above the line `NR`. As `α ≤ γ`, `r ≤ n`. `E` is the foot of the altitude from `N` on the line `PR`.

For `x ≠ y` in `D` let `z = x - y`, `u = z/|z|`, `p = (x+y)/2`, let `M` be the perpendicular bisector of `xy`, and `ζ_c = u·(p - c)` for a point `c`. So `|x-c|² - |y-c|² = 2|z|ζ_c`: `ζ_c < 0` means that `c` is on the side of `x`, `ζ_c > 0` that it is on the side of `y`. `ζ_c` is affine in `c`, with `ζ_x = -|z|/2` and `ζ_y = |z|/2`. Hence

**(0)** `ζ_N, ζ_P, ζ_R` are not all `≤ 0` and not all `≥ 0`. A side whose two ends have `ζ ≤ 0` does not contain `y`; one whose two ends have `ζ ≥ 0` does not contain `x`.

**If `γ ≥ 90°`,** let `K = {ζ_P ≤ 0 ≤ ζ_N}`, together with the diagonal.

**If `γ < 90°`,** then `0 < r ≤ n`, and `F` and `E` are inside the sides. Define

- `K₁`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_F ≤ 0`;
- `A`: `ζ_R ≤ 0 ≤ ζ_F`, `p₁ ≤ 0`;
- `K_R`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_R = 0`; here `M` passes through `R` and `p` is anywhere on it;
- `B`: `ζ_E ≤ 0 ≤ ζ_R`, `p` on the line `NE` or on its `P`-side;
- `K₂`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_E ≥ 0`;

and `K` as the union of the five sets and the diagonal. In both cases `K` is closed.

**Symmetry.** Exchange `N` and `P`, `F` and `E`, `x` and `y`. This exchanges `K₁` and `K₂`, `A` and `B`, and keeps `K_R` and the set `{ζ_P ≤ 0 ≤ ζ_N}`. It exchanges the assumptions `α ≤ γ` and `β ≤ γ`.

## 2. Facts about positions for `γ < 90°` (always `x ≠ y`)

**(a)** *On `K`, `ζ_P ≤ 0 ≤ ζ_N`. On `A`, also `z₁ > 0` and `z₂ ≥ 0`.* On `A`: `z·p ≥ 0` and `z·(p - R) ≤ 0`, so `r z₁ ≥ z·p ≥ 0` and `z₁ ≥ 0`. As `p₁ ≤ 0`, `z₂p₂ ≥ -z₁p₁ ≥ 0`. If `p₂ = 0`, then `x` and `y` are on `NR` and `z₂ = 0`; so `z₂ ≥ 0` in all cases. If `z₁ = 0`, then `z₂p₂ = z·p = 0`, and `z = 0`. Now `z·(p - P) = z₁p₁ - z₂(h - p₂) ≤ 0` and `z·(p - N) = z·p + n z₁ ≥ 0`. For `B` use the symmetry.

**(b)** *On `K₁`, `ζ_N > 0 > ζ_R`. On `K₁` and on `A`, `y` is not on `PR`.* If `ζ_N = 0 ≥ ζ_F`, then `ζ_R ≤ 0`, as `F` is between `N` and `R`, against (0). So `ζ_N > 0 ≥ ζ_F`, hence `ζ_R < 0`. The rest is (0).

**(c)** *If `ζ_F = 0`, `ζ_P ≤ 0` and `y ∈ PN`, then `p₁ ≤ 0` and `ζ_R < 0`. If `p₁ = 0`, then `x` is the mirror image of `y` in the line `PF`, and `γ = α`.* Here `|x| = |y|` and `ζ_P = -h u₂`, so `x₂ ≥ y₂` and `|x₁| ≤ |y₁| = -y₁`. So `p₁ ≤ 0` and `z₁ ≥ 0`. If `z₁ = 0`, then `|x₁| = |y₁|`, `x₂ = y₂` and `x = y`. So `z₁ > 0` and `ζ_R = -r u₁ < 0`. If `p₁ = 0`, then `x = (-y₁, y₂)` with `y₁ < 0`. This point is on the segment from `P` to `(n,0)`, and it is in `D` only if `r = n`.

**(d)** *If the pair is in `K_R` and `x ∈ PN`, then `p₁ < 0` and `ζ_F > 0`.* We have `ζ_N = (n + r)u₁` and `ζ_F = r u₁`. By (0), `ζ_N ≠ 0`, so `u₁ > 0`. So `y₁ < x₁ ≤ 0`.

**(e)** *If `z₁ > 0`, `z₂ ≥ 0`, and `x` or `y` is on `PN`, then `p₁ ≤ 0`.* If `x₁ ≤ 0`, then `y₁ < x₁ ≤ 0`. This is always so for `x ∈ PN`. If `x₁ > 0` and `y ∈ PN`, then `y₂ = h + y₁h/n`, and `x₂ ≤ h - x₁h/n` because `r ≤ n`. So `0 ≤ z₂ ≤ -2p₁h/n`.

By the symmetry there are the same facts for `NE`: **(c')** *if `ζ_E = 0`, `ζ_N ≥ 0` and `x ∈ PN`, then `p` is on the line `NE` or on its `P`-side, and `ζ_R > 0`; if `p` is on the line, then the points are mirror images in it, and `γ = β`;* **(d')** *if the pair is in `K_R` and `y ∈ PN`, then `p` is strictly on the `P`-side of `NE` and `ζ_E < 0`.*

## 3. The coupling for starts in K

`X` is driven by a Brownian motion `W`, `Y` by `∫J dW` with orthogonal matrices `J`, both with normal reflection. There are three modes:

- *mirror mode:* `J = I - 2uuᵀ`;
- *`P`-mode:* `J = diag(-1, 1)`, the linear part of the reflection in the line `PF`: movements along `PF` are copied, those across it are reversed; *`N`-mode:* the same with the line `NE`.

If `γ ≥ 90°`, use the mirror mode only. If `γ < 90°`, start in the mirror mode. Change to the `P`-mode when the pair is in `A`, not in `K₁ ∪ K_R`, and `p₁ = 0`. Go back to the mirror mode as soon as the pair is in `K₁ ∪ K_R` or `p₁ = -δ`, where `δ > 0` is fixed. The `N`-mode is used in the same way for `B`, `K₂ ∪ K_R` and the line `NE`. After the meeting, `J = I`.

The changes happen at stopping times, so `J` is adapted, and `X`, `Y` are reflected Brownian motions for the filtration of `W`. In each mode there is a unique strong solution up to the meeting: the coefficients are constant, or Lipschitz as long as `|z|` is bounded below, and `D × D` is convex (Tanaka 1979). The points `X`, `Y` do not visit the corners at positive times.

## 4. The pair never leaves K before the meeting

**Mirror mode.** Itô's formula gives `dz = 2u(u·dW)` and `dp = (I - uuᵀ)dW` plus pushes. All martingale terms in `dζ_c` cancel. So `M` stands still between contacts, and a push `ν dL` at `x`, or at `y`, with the inward normal `ν`, gives

`|z| dζ_c = [ν·(x-c) - ζ_c u·ν] dL`,  or  `|z| dζ_c = [-ν·(y-c) + ζ_c u·ν] dL`.   (1)

If `c` is on the line of the side, the first term is `0`: the sign of `ζ_c` does not change, and `ζ_c = 0` stays `0`. If `c ∈ D` is not on this line, then near `ζ_c = 0` contacts of `x` push `ζ_c` down and contacts of `y` push it up.

*Case `γ ≥ 90°`.* `ζ_P` can be pushed up through `0` only at `y ∈ NR`. Suppose `ζ_P = 0` and `y ∈ NR`. As `ζ_N ≥ 0`, (0) gives `ζ_R < 0`. As `R` is between `N` and `F`, or `R = F`, also `ζ_F < 0`. But `y₂ = 0 ≤ x₂`, so `u₂ ≥ 0` and `ζ_P = ζ_F - h u₂ < 0`, a contradiction. So `ζ_P ≤ 0` remains true, and `ζ_N ≥ 0` by the symmetry. This case is finished.

*Case `γ < 90°`, in `K₁`.* `ζ_N > 0` by (b). `ζ_P` can be pushed up through `0` only at `y ∈ NR`; but there `u₂ ≥ 0` and `ζ_P = ζ_F - h u₂ ≤ 0`. `ζ_F` can be pushed up through `0` only at `y ∈ PN`, by (b); then by (c) the pair comes into `A`, or `p₁ = 0`. In the second case the points are mirror images in an axis of `D`; they stay so, and the pair stays in `K₁`.

*In `A`.* The pair leaves through `ζ_F = 0` into `K₁`, or through `ζ_R = 0` into `K_R`, by (a); or `p₁` reaches `0` and the `P`-mode starts. In the mirror mode `p₁` does not become positive in `A` outside `K₁ ∪ K_R`, because at `p₁ = 0` the mode changes.

*In `K_R`.* Contacts with `NR` and `PR` keep `ζ_R = 0`, because `R` is on both lines. `ζ_P` and `ζ_N` do not reach `0`, by (0). A contact `x ∈ PN` makes `ζ_R` negative, and by (d) the pair is in `A`. A contact `y ∈ PN` makes `ζ_R` positive, and by (d') the pair is in `B`.

*In `B` and `K₂`:* symmetry.

**`P`-mode.** Now `dz = 2(dW₁, 0)` and `dp = (0, dW₂)` plus pushes. So `p₁` is changed by pushes only. Pushes at `NR` leave it unchanged, those at `PR` lower it, those at `PN` raise it. *It does not become positive before the mode ends.* Otherwise let `t₀` be the infimum of the times in this mode with `p₁ > 0`. At `t₀` we have `p₁ = 0`, and the pair is in `A` and not in `K₁`, so `z₁ > 0` by (a), and `z₂p₂ = |z|ζ_F > 0`. So `z₁ > 0` and `z₂ > 0` also shortly after `t₀`, and by (e) there are no contacts with `PN` at times with `p₁ > 0`. So `p₁` cannot rise while it is positive, and as it is `0` at `t₀`, it does not become positive shortly after `t₀`, a contradiction. Hence the pair stays in `A` until `ζ_F = 0` or `ζ_R = 0`, and then it is in `K₁` or `K_R`, by (a). **`N`-mode:** symmetry.

**Changes of mode.** Suppose that infinitely many `P`-modes start before a finite time `T`, which is the first such time, and that the points have not met up to `T`. Then `|z| ≥ s > 0` on `[0,T]`, and `p₁ = 0` at the time `T`, by continuity. After each `P`-mode, `p₁ = -δ`, or the pair is in `K₁ ∪ K_R` and has to come from there into the rest of `A` before the next `P`-mode. Near `T` the first does not happen any more. The same holds for a passage from `K_R` into `A`: it happens at `x ∈ PN`, and by (d) and compactness `p₁ ≤ -c(s) < 0` there. So there are passages from `K₁` into `A` at times that tend to `T`, with `ζ_F = 0` and `y ∈ PN`. By continuity `ζ_F = 0`, `ζ_P ≤ 0`, `y ∈ PN` and `p₁ = 0` at `T`. By (c), `γ = α` and the two points are mirror images in the line `PF` at the time `T`. This line is then an axis of `D`. From `T` on let `Y` be the mirror image of `X` until they meet on the axis. This is the mirror mode; `ζ_F = ζ_P = 0` remains true, the pair is in `K₁`, and the mode does not change any more. For the `N`-mode use the symmetry. So the coupling is defined up to the meeting, and the pair stays in `K`.

## 5. The order function

Let `f(x) = |x - N| - |x - P|`. On `K`, `|x-N| ≥ |y-N|` and `|x-P| ≤ |y-P|`, so `f(x) ≥ f(y)`. Equality gives `|x-N| = |y-N|` and `|x-P| = |y-P|`, so `x = y`, as `D` is on one side of the line `NP`.

Let `P_t` be the semigroup of reflected Brownian motion, and `g = P₁f`. For `(x,y) ∈ K`, `x ≠ y`, `g(x) - g(y) = E[f(X₁) - f(Y₁)] > 0`. Otherwise `X₁ = Y₁` almost surely, the laws `P₁(x,·)` and `P₁(y,·)` agree, all Neumann eigenfunctions agree at `x` and `y`, and `x = y`. As `K` is closed, for every `s > 0`

`c_s = min{ g(x) - g(y) : (x,y) ∈ K, |x-y| ≥ s } > 0`.   (2)

By Section 4, for a start in `K`, `E[g(X_t) - g(Y_t)] = P_{t+1}f(x) - P_{t+1}f(y) ≤ C₀ exp(-mt)`, with `C₀` independent of the start. So

`P(|X_t - Y_t| ≥ s) ≤ (C₀/c_s) exp(-mt)`.   (3)

## 6. Close pairs meet quickly

**Claim.** Let `ω(ρ)` be the supremum of `P(τ > 1)` over all starts in `K` with `|x - y| ≤ ρ` and all modes that are possible there. Then `ω(ρ) → 0` as `ρ → 0`.

*First half of the unit of time.* `P_t f` is Lipschitz with the constant of `f` (couple by the same noise; `D` is convex). So `E[g(X_{1/2}) - g(Y_{1/2})] ≤ 2ρ`, and by (2) `P(|z_{1/2}| ≥ s) ≤ 2ρ/c_s`. The law of `X_{1/2}` has a density that is bounded by a constant, whatever the start, so `X_{1/2}` is within `a` of a side with probability at most a constant times `a`. Choose first `a`, then `s`, then `ρ`. With probability as close to `1` as we like, the points have met or the second half starts, in one of the three modes, from a pair with `|z| ≤ s` and with `X` at distance at least `a` from all sides.

*Second half.* Now `a` is fixed and `s → 0`, and all statements hold with probability tending to `1`. We only use times that tend to `0` with `s`; during them `X` moves by less than `a/4` and `|z|` stays below `a/4`, so no side is touched.

- *Mirror mode.* `M` stands still and `|z| = |z₀| + 2w` with a Brownian motion `w`. Within time `s^{1/2}`, and before `|z|` exceeds `s^{1/2}`, the points meet or the mode changes.
- *`P`-mode.* `p₁` and `z₂` are constant, and `z₁` is twice a Brownian motion. On `A`, `z₁ > 0` by (a). So the `P`-mode ends before `z₁` reaches `0`, hence after a time that tends to `0` and with `|z|` still tending to `0`. As `p₁` is constant, it ends in `K₁ ∪ K_R`. *`N`-mode:* symmetry, it ends in `K₂ ∪ K_R`.

After such an end the mode is the mirror mode. `M` stands still, so the pair stays in `K₁ ∪ K_R`, or in `K₂ ∪ K_R`, the mode does not change again, and the points meet within a time that tends to `0`. ∎

## 7. The exact rate for starts in K

Fix a start in `K` and let `a_t = P(τ > t)`. Choose `ρ` with `ω(ρ) ≤ exp(-m)/2`. By (3) and the claim, `a_{t+1} ≤ P(|z_t| ≥ ρ) + ω(ρ) a_t ≤ C₁ exp(-mt) + ½ exp(-m) a_t`. So `b_t = exp(mt) a_t` satisfies `b_{t+1} ≤ C₂ + ½ b_t`. As `b_t ≤ exp(m)` for `t ≤ 1`, `b` is bounded by a constant `C_K` that does not depend on the start: for every start in `K`

`P(τ > t) ≤ C_K exp(-mt)` for all `t ≥ 0`.   (4)

## 8. All starting pairs

**Lemma.** `(x, N) ∈ K` for every `x ∈ D`.

*Proof.* Let `y = N ≠ x`. Then `ζ_N = |z|/2 > 0`. The point of `D` farthest from `P` is a corner, and `PN` is a longest side. So `|x-P| ≤ |N-P|`, that is `ζ_P ≤ 0`. For `γ ≥ 90°` this is all. Let `γ < 90°`. If `ζ_F ≤ 0`, the pair is in `K₁`; if `ζ_E ≥ 0`, it is in `K₂`. Otherwise `ζ_F > 0 > ζ_E`, and `p₁ = (x₁ - n)/2 ≤ (r - n)/2 ≤ 0`. If `ζ_R ≤ 0`, the pair is in `A`. If `ζ_R ≥ 0`, then `|x-R| ≥ |N-R|`. The triangle `NER` has a right angle at `E`, so `N` is its only point at distance `|N-R|` or more from `R`. So `x` is not in this triangle and lies on the `P`-side of the line `NE`. As `N` is on this line, `p` is on the `P`-side too, and the pair is in `B`. ∎

*Proof of the theorem.* Let `Z` be the reflected Brownian motion driven by a Brownian motion `W`, with `Z₀ = N`. In Section 3 every `J` is a reflection or `I`, so `J⁻¹ = J`. So one may also drive the second point of the pair by `W` and the first one by `∫J dW`; the equations are solved in the same way. Take for `X` the first point of the coupling of Section 3 for the start `(x, N)`, with `Z` as the second point. Take for `Y` the first point of this coupling for the start `(y, N)`, again with `Z` as the second point. All three processes are adapted to the filtration of `W`, and each is a reflected Brownian motion for it. So `(X, Y)` is a co-adapted coupling. Once `X` has met `Z`, they stay together, and the same holds for `Y` and `Z`. So `X` and `Y` have met when both have met `Z`, and by (4)

`P(τ > t) ≤ P(X has not met Z by time t) + P(Y has not met Z by time t) ≤ 2 C_K exp(-mt)`. ∎

If `X` and `Y` shall stay together after `τ`, let `Y` follow `X` from then on.

**The rate cannot be better.** If `φ(x) ≠ φ(y)` for an eigenfunction `φ` for `m`, and the points stay together after `τ`, then `|φ(x) - φ(y)| exp(-mt) = |E[φ(X_t) - φ(Y_t)]| ≤ 2 max|φ| P(τ > t)`.

**Not used.** No property of the second eigenfunction, no hot-spots theorem, no earlier result on couplings in triangles.
