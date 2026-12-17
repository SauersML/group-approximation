---
rg: 2
id: efficient-coupling-in-acute-scalene-triangles-proof
kind: route
title: "Mirror coupling, replaced for short times by the mirror image in an altitude, keeps the two points in order"
target: efficient-coupling-in-acute-scalene-triangles
requires: []
---

**Theorem.** Let `D` be an acute triangle with one angle strictly larger than the two others, and `m` the smallest positive eigenvalue of `-Δ/2` on `D` with Neumann boundary conditions. There is an explicit closed set `K` of pairs, containing pairs of different points, such that for every start in `K` there is a co-adapted coupling of two reflected Brownian motions with `P(τ > t) ≤ C exp(-mt)` for all `t ≥ 0`.

**Idea.** The coupling never leaves `K` before the meeting, and there is a function `f` with `f(x) > f(y)` on `K` for `x ≠ y`. Then `E[f(X_t) - f(Y_t)]` is a difference of two values of the heat semigroup. So it decays like `exp(-mt)`, and it controls the probability of not having met.

## 1. Notation and the set K

Let `γ` at `R` be the largest angle, `α` at `N`, `β` at `P`. Coordinates: `F = (0,0)` is the foot of the altitude from `P` on `NR`; `P = (0,h)`, `N = (-n,0)`, `R = (r,0)`. As `γ > α`, we have `0 < r < n`. `E` is the foot of the altitude from `N` on `PR`. `F` and `E` are inside the sides.

For `x ≠ y` in `D` let `z = x - y`, `u = z/|z|`, `p = (x+y)/2`, let `M` be the perpendicular bisector of `xy`, and `ζ_c = u·(p - c)` for a point `c`. So `|x-c|² - |y-c|² = 2|z|ζ_c`: `ζ_c < 0` means that `c` is on the side of `x`, `ζ_c > 0` that it is on the side of `y`. `ζ_c` is affine in `c`, with `ζ_x = -|z|/2` and `ζ_y = |z|/2`. Hence

**(0)** `ζ_N, ζ_P, ζ_R` are not all `≤ 0` and not all `≥ 0`. A side whose two ends have `ζ ≤ 0` does not contain `y`; one whose two ends have `ζ ≥ 0` does not contain `x`.

Define

- `K₁`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_F ≤ 0`;
- `A`: `ζ_R ≤ 0 ≤ ζ_F`, `p₁ ≤ 0`;
- `K_R`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_R = 0`; here `M` passes through `R` and `p` is anywhere on it;
- `B`: `ζ_E ≤ 0 ≤ ζ_R`, `p` on the line `NE` or on its `P`-side;
- `K₂`: `ζ_P ≤ 0 ≤ ζ_N`, `ζ_E ≥ 0`;

and `K` as the union of the five sets and the diagonal. `K` is closed.

**Symmetry.** Exchange `N` and `P`, `F` and `E`, `x` and `y`. This exchanges `K₁` and `K₂`, `A` and `B`, and keeps `K_R`. It exchanges the assumptions `γ > α` and `γ > β`.

## 2. Facts about positions (always `x ≠ y`)

**(a)** *On `K`, `ζ_P ≤ 0 ≤ ζ_N`. On `A`, also `z₁ > 0` and `z₂ ≥ 0`.* On `A`: `z·p ≥ 0` and `z·(p - R) ≤ 0`, so `r z₁ ≥ z·p ≥ 0` and `z₁ ≥ 0`. As `p₁ ≤ 0`, `z₂p₂ ≥ -z₁p₁ ≥ 0`. If `p₂ = 0`, then `x, y ∈ NR` and `z₂ = 0`; so `z₂ ≥ 0` in all cases. If `z₁ = 0`, then `z₂p₂ = z·p = 0`, and `z = 0`. Now `z·(p - P) = z₁p₁ - z₂(h - p₂) ≤ 0` and `z·(p - N) = z·p + n z₁ ≥ 0`. For `B` use the symmetry.

**(b)** *On `K₁`, `ζ_N > 0 > ζ_R`. On `K₁` and on `A`, `y` is not on `PR`.* If `ζ_N = 0 ≥ ζ_F`, then `ζ_R ≤ 0`, as `F` is between `N` and `R`, against (0). So `ζ_N > 0 ≥ ζ_F`, hence `ζ_R < 0`. The rest is (0).

**(c)** *If `ζ_F = 0`, `ζ_P ≤ 0` and `y ∈ PN`, then `p₁ < 0` and `ζ_R < 0`.* Here `|x| = |y|` and `ζ_P = -h u₂`, so `x₂ ≥ y₂`. If `x₂ = y₂`, then `x` is the mirror image of `y` in the line `PF`. That is outside `D` for `y ∈ PN`, `y ≠ P`, because `r < n`; and for `y = P` it is `y`. So `x₂ > y₂ ≥ 0` and `|x₁| < |y₁| = -y₁`. Hence `p₁ < 0`, `z₁ > 0`, and `ζ_R = -r u₁ < 0`.

**(d)** *If the pair is in `K_R` and `x ∈ PN`, then `p₁ < 0` and `ζ_F > 0`.* We have `ζ_N = (n + r)u₁` and `ζ_F = r u₁`. By (0), `ζ_N ≠ 0`, so `u₁ > 0`. So `y₁ < x₁ ≤ 0`.

**(e)** *If the pair is in `A` and `p₁ = 0`, then neither `x` nor `y` is on `PN`.* By (a), `x₁ = z₁/2 > 0`, so `x ∉ PN`. If `y ∈ PN`, then `x = (-y₁, y₂ + z₂)` with `z₂ ≥ 0` and `y₁ < 0`. The mirror image `(-y₁, y₂)` is already above the line `PR`, so `x ∉ D`.

By the symmetry: **(c')** *if `ζ_E = 0`, `ζ_N ≥ 0` and `x ∈ PN`, then `p` is strictly on the `P`-side of `NE` and `ζ_R > 0`;* **(d')** *if the pair is in `K_R` and `y ∈ PN`, then `p` is strictly on the `P`-side of `NE` and `ζ_E < 0`;* **(e')** *if the pair is in `B` and `p` is on the line `NE`, then neither point is on `PN`.*

## 3. The coupling

`X` is driven by a Brownian motion `W`, `Y` by `∫J dW` with orthogonal matrices `J`, both with normal reflection. There are three modes:

- *mirror mode:* `J = I - 2uuᵀ`;
- *`P`-mode:* `J` is the reflection in the direction of the line `PF`; *`N`-mode:* the same with the line `NE`.

Start in the mirror mode. Change to the `P`-mode when the pair is in `A`, not in `K₁ ∪ K_R`, and `p₁ = 0`. Go back to the mirror mode as soon as the pair is in `K₁ ∪ K_R` or `p₁ = -δ`, where `δ > 0` is fixed. The `N`-mode is used in the same way for `B`, `K₂ ∪ K_R` and the line `NE`. After the meeting, `J = I`.

The changes happen at stopping times, so `J` is adapted, and `X`, `Y` are reflected Brownian motions for the filtration of `W`. In each mode there is a unique strong solution up to the meeting: the coefficients are constant, or Lipschitz as long as `|z|` is bounded below, and `D × D` is convex (Tanaka 1979). The points `X`, `Y` do not hit the corners.

## 4. The pair never leaves K before the meeting

It is enough to show this as long as `|z| ≥ s`, for every `s > 0`. On `|z| ≥ s` all sets of pairs that we use are compact.

**Mirror mode.** Itô's formula gives `dz = 2u(u·dW)` and `dp = (I - uuᵀ)dW` plus pushes. All martingale terms in `dζ_c` cancel. So `M` stands still between contacts, and a push `ν dL` at `x`, or at `y`, with the inward normal `ν`, gives

`|z| dζ_c = [ν·(x-c) - ζ_c u·ν] dL`,  or  `|z| dζ_c = [-ν·(y-c) + ζ_c u·ν] dL`.   (1)

If `c` is on the line of the side, the first term is `0`: the sign of `ζ_c` does not change, and `ζ_c = 0` stays `0`. If `c ∈ D` is not on this line, then near `ζ_c = 0` contacts of `x` push `ζ_c` down and contacts of `y` push it up.

*In `K₁`.* `ζ_N > 0` by (b). `ζ_P` can be pushed up through `0` only at `y ∈ NR`; but there `u₂ ≥ 0` and `ζ_P = ζ_F - h u₂ ≤ 0`. `ζ_F` can be pushed up through `0` only at `y ∈ PN`, by (b); then the pair comes into `A`, by (c).

*In `A`.* The pair leaves through `ζ_F = 0` into `K₁`, or through `ζ_R = 0` into `K_R`, by (a); or `p₁` reaches `0` and the `P`-mode starts.

*In `K_R`.* Contacts with `NR` and `PR` keep `ζ_R = 0`, because `R` is on both lines. `ζ_P` and `ζ_N` do not reach `0`, by (0). A contact `x ∈ PN` makes `ζ_R` negative, and by (d) the pair is in `A`. A contact `y ∈ PN` makes `ζ_R` positive, and by (d') the pair is in `B`.

*In `B` and `K₂`:* symmetry.

**`P`-mode.** Now `dz = 2(dW₁, 0)` and `dp = (0, dW₂)` plus pushes. So `p₁` is changed by pushes only. Pushes at `NR` leave it unchanged, those at `PR` lower it, and by (e) and compactness there are no contacts with `PN` while `p₁` is close to `0`. So `p₁ ≤ 0` remains true. The pair stays in `A` until `ζ_F = 0` or `ζ_R = 0`, and then it is in `K₁` or `K_R`, by (a). **`N`-mode:** symmetry.

**The changes of mode do not accumulate.** By (c), (d) and compactness there is `c(s) > 0` such that `p₁ ≤ -c(s)` whenever the pair leaves `K₁ ∪ K_R` and comes into the rest of `A`. So after a `P`-mode has ended, `p₁` must move from a value `≤ -min(c(s), δ)` to `0` before the next one starts. As `p` is continuous, there are finitely many `P`-modes in a finite time while `|z| ≥ s`. The same holds for the `N`-mode.

## 5. The order function

Let `f(x) = |x - N| - |x - P|`. On `K`, by (a), `|x-N| ≥ |y-N|` and `|x-P| ≤ |y-P|`, so `f(x) ≥ f(y)`. Equality gives `|x-N| = |y-N|` and `|x-P| = |y-P|`, so `x = y`, as `D` is on one side of the line `NP`.

Let `P_t` be the semigroup of reflected Brownian motion, and `g = P₁f`. For `(x,y) ∈ K`, `x ≠ y`, `g(x) - g(y) = E[f(X₁) - f(Y₁)] > 0`. Otherwise `X₁ = Y₁` almost surely, the laws `P₁(x,·)` and `P₁(y,·)` agree, all Neumann eigenfunctions agree at `x` and `y`, and `x = y`. As `K` is closed, for every `s > 0`

`c_s = min{ g(x) - g(y) : (x,y) ∈ K, |x-y| ≥ s } > 0`.   (2)

By Section 4, for a start in `K`, `E[g(X_t) - g(Y_t)] = P_{t+1}f(x) - P_{t+1}f(y) ≤ C₀ exp(-mt)`. So

`P(|X_t - Y_t| ≥ s) ≤ (C₀/c_s) exp(-mt)`.   (3)

## 6. Close pairs meet quickly

**Claim.** Let `ω(ρ)` be the supremum of `P(τ > 1)` over all starts in `K` with `|x - y| ≤ ρ` and all modes that are possible there. Then `ω(ρ) → 0` as `ρ → 0`.

*First half of the unit of time.* `P_t f` is Lipschitz with the constant of `f` (couple by the same noise; `D` is convex). So `E[g(X_{1/2}) - g(Y_{1/2})] ≤ 2ρ`, and by (2) `P(|z_{1/2}| ≥ s) ≤ 2ρ/c_s`. The law of `X_{1/2}` has a density that is bounded by a constant, whatever the start, so `X_{1/2}` is within `a` of a side with probability at most a constant times `a`. Choose first `a`, then `s`, then `ρ`. With probability as close to `1` as we like, the points have met or the second half starts, in one of the three modes, from a pair with `|z| ≤ s` and with `X` at distance at least `a` from all sides.

*Second half.* Now `a` is fixed and `s → 0`, and all statements hold with probability tending to `1`. We only use times that tend to `0` with `s`; during them `X` moves by less than `a/4` and `|z|` stays below `a/4`, so no side is touched.

- *Mirror mode.* `M` stands still and `|z| = |z₀| + 2w` with a Brownian motion `w`. Within time `s^{1/2}`, and before `|z|` exceeds `s^{1/2}`, the points meet or the mode changes.
- *`P`-mode.* `p₁` and `z₂` are constant, and `z₁` is twice a Brownian motion. On `A`, `z₁ > 0` by (a). So the `P`-mode ends before `z₁` reaches `0`, hence after a time that tends to `0` and with `|z|` still tending to `0`. As `p₁` is constant, it ends in `K₁ ∪ K_R`. *`N`-mode:* symmetry, it ends in `K₂ ∪ K_R`.

After such an end the mode is the mirror mode. `M` stands still, so the pair stays in `K₁ ∪ K_R`, or in `K₂ ∪ K_R`, the mode does not change again, and the points meet within a time that tends to `0`. ∎

## 7. End of the proof

Let `a_t = P(τ > t)`. Choose `ρ` with `ω(ρ) ≤ exp(-m)/2`. By (3) and the claim, `a_{t+1} ≤ P(|z_t| ≥ ρ) + ω(ρ) a_t ≤ C₁ exp(-mt) + ½ exp(-m) a_t`. So `b_t = exp(mt) a_t` satisfies `b_{t+1} ≤ C₂ + ½ b_t`, and `b` is bounded. `K` contains pairs of different points: for `y = N` and `x = F` we have `ζ_N > 0 > ζ_F`, and `ζ_P < 0`, as `F` is the point of `NR` nearest to `P`; so the pair is in `K₁`. These inequalities are strict, so all pairs in `D × D` near this one are in `K₁` too. A second eigenfunction `φ` is not constant on any open set, so `K` also contains pairs with `φ(x) ≠ φ(y)`. ∎

**Not used.** No property of the second eigenfunction and no hot-spots theorem. **To check first:** Section 4, the set `K_R`: contacts with the two sides that meet in `R` do not move `M` away from `R`, and contacts with the third side lead into `A` or `B`.
