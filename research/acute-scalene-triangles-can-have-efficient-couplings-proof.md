---
rg: 2
id: acute-scalene-triangles-can-have-efficient-couplings-proof
kind: route
title: "Mirror coupling, corrected at two altitudes, keeps the two points in order"
target: acute-scalene-triangles-can-have-efficient-couplings
requires: []
---

**Idea.** Find a set `K` of ordered pairs which a coupling never leaves before the meeting, and a function `f` with `f(x) > f(y)` on `K` for `x ≠ y`. Then `E[f(X_t) - f(Y_t)]` is a difference of two values of the heat semigroup, so it decays like `exp(-mt)`, and it controls the probability of not having met.

## 1. Notation

Coordinates: `F = (0,0)` is the foot of the altitude from `P` on `NR`; `P = (0,h)`, `N = (-h cot α, 0)`, `R = (h cot γ, 0)`. `E` is the foot of the altitude from `N` on `PR`, `H` the orthocentre, `T` the closed triangle `PNH`. The *inner boundary* of `T` is the union of the segments `PH` and `HN`. Inward unit normals of the sides are written `n`. `D` is closed.

For `x ≠ y` in `D` let `z = x - y`, `u = z/|z|`, `p = (x+y)/2`, let `M` be the perpendicular bisector of `xy`, and for a point `c` let `ζ_c = u·(p - c)`. So `|x-c|² - |y-c|² = 2|z|ζ_c`; `ζ_c < 0` means that `c` is on the side of `x`, `ζ_c > 0` that it is on the side of `y`. Define

- `K₁`: `ζ_F ≤ 0`, `ζ_P ≤ 0`, `ζ_N ≥ 0`;  `K₂`: `ζ_E ≥ 0`, `ζ_P ≤ 0`, `ζ_N ≥ 0`;  `K₃`: `p ∈ T`, `ζ_F ≥ 0`, `ζ_E ≤ 0`;
- `K = K₁ ∪ K₂ ∪ K₃`, together with the diagonal.

There is a symmetry: exchange `N` and `P`, `F` and `E`, `x` and `y`. It exchanges `K₁` and `K₂`, keeps `K₃`, and exchanges (W1), (W3) with (W2), (W4).

## 2. Four facts about positions

**(a)** *On `K` always `ζ_P ≤ 0 ≤ ζ_N`.* Only `K₃` needs an argument. A point `p ∈ T` lies on the `N`-side of the line `PF` and on the `P`-side of the line `NE`. Hence `P - p` and `p - N` are combinations of `E - p` and `p - F` with coefficients `≥ 0`. By the definition of `K₃`, `u·(E-p) ≥ 0` and `u·(p-F) ≥ 0`.

**(b)** *In `K₁`, `ζ_N > 0`, and `y` is not on `PR`. In `K₂`, `ζ_P < 0`, and `x` is not on `NR`.* If `ζ_N = 0` in `K₁`, then `M` passes through the corner `N` and both `F` and `P` are on the closed side of `x`, so `D` is; but `y ≠ x` is strictly on the other side. If `ζ_N > 0 ≥ ζ_F`, then `R` is on the side of `x`, like `P`, so all of `PR` is. The rest is the symmetry.

**(c)** *If `ζ_F = 0`, `ζ_P ≤ 0`, `y ∈ PN`, `x ∈ D`, `x ≠ y`, then `p` is in `T` and not on its inner boundary.* Here `|x| = |y| =: q`, and `z·(P-F) ≥ 0`, so `x₂ ≥ y₂`. Equality would make `x` the mirror image of `y` in the line `PF`, which is outside `D` because `γ > α`. So `x₂ > y₂`, `|x₁| < |y₁|`, and `p₁ < 0`. Let `g` be the signed distance from the line `NE`, positive on the side of `P`. We need `g(x) + g(y) > 0`. Take `|NP| = 1` and let `d = |y - N|`; then `g(y) = d cos β`, `|FN| = cos α`, `|FE| = cos γ`, and the angle `FER` is `α` because `N, F, E, P` lie on a circle. If `q > h`, no point of `D` at distance `q` from `F` is higher than `y`, because to the right of the line `PF` all distances from `F` are at most `h` (`γ ≥ 60°`); so there is nothing to prove. Let `q ≤ h`. The part of the circle `|v| = q` to the right of the line `PF` leaves `D` through `PR` and may come back through `PR` further up; the mirror image of `y` lies on the piece outside, so points of `D` before that piece are lower than `y`. Hence the points of `D` at distance `q` from `F` that are higher than `y` form an arc from a point `x*` on `PR` (the upper one of the two, since `q ≥ cos α sin α > cos γ sin α`, the distance from `F` to `PR`) to a point of `PN`, where `g > 0`. Along this arc `g` is a constant plus `q` times the cosine of an angle that runs through a part of `[-90°, 90°]`, so it first grows and then falls, so its minimum is at an end. At `x*`, `g(x*) = -cos α cos γ + (q² - cos²γ sin²α)^{1/2}`, with `q² = cos²α - 2d cos²α + d²`. So `g(x*) + d cos β > 0` holds if `d cos β > cos α cos γ`, and otherwise it is equivalent to
`d² sin²β - 2d cos α (cos α - cos β cos γ) + cos²α - cos²γ > 0`.
By (W1) this quadratic polynomial has no real zero. By symmetry: *if `ζ_E = 0`, `ζ_N ≥ 0`, `x ∈ PN`, `x ≠ y`, then `p` is in `T`, not on the inner boundary.*

**(d)** *If the pair is in `K₃` and `p ∈ PH`, then neither `x` nor `y` is on `PN`; the same for `p ∈ HN`.* The only exceptions are `p = P` and `p = N`, and there `x = y`. Let `p = (0,p₂)`, `p₂ > 0`, `p ≠ P`. From `ζ_F ≥ 0` we get `z₂ ≥ 0`. If `y = P`, then `x₂ ≥ h`, so `x = P = p`. If `y ∈ PN` is another point, then `x₁ = -y₁` and `x₂ ≥ y₂`, so `x` is above the line `PR`, as `γ > α`. Now let `x ∈ PN`; scale so that `h = 1` and write `x = (-s, 1 - s tan α)`, `g = 1 - p₂`. The height of `E` is `1 - e`, and `E₁ = e cot γ`. The condition `ζ_E ≤ 0` reads `-sE₁ + (g - s tan α)(g - e) ≥ 0`. If `s = 0`, that is `x = P`, it gives `g ≥ e > 1/2`, but `y₂ = 1 - 2g ≥ 0` gives `g ≤ 1/2`. As `z₂ ≥ 0`, for `s > 0` it forces `t := g - e > 0` and `s(E₁ + t tan α) ≤ gt`. From `y₂ = 1 - 2g + s tan α ≥ 0` we get `s tan α ≥ 2g - 1`, which is positive because `e > 1/2` (that is `γ > β`). Together `(2g-1)(ew + t) ≤ gt`, that is `(2e - 1 + 2t) e w ≤ t(1 - e - t)`, against (W3). The case `p ∈ HN` is the symmetry and (W4).

## 3. The coupling

`X` is driven by a Brownian motion `B`, `Y` by `∫J dB` with orthogonal matrices `J`, both with normal reflection. Four modes:

- *mirror:* `J = I - 2uuᵀ`;
- *`P`-mode:* `J` is the reflection in the line `PF`; *`N`-mode:* the reflection in the line `NE`;
- *`H`-mode:* `J = -I`.

Start in the mirror mode at a pair of `K`. Fix a small `δ > 0`. When, in the mirror mode, the pair is in `K₃` but not in `K₁ ∪ K₂` and `p` reaches the inner boundary of `T`, change to the `H`-mode if `|p - H| ≤ δ`, otherwise to the `P`- or `N`-mode, according to the segment. Change from the `P`- or `N`-mode to the `H`-mode when `|p - H| ≤ δ/2` and `p` is on the inner boundary or within `δ²` of it. Go back to the mirror mode as soon as the pair is in `K₁ ∪ K₂`, or `p` is at distance `δ²` from the segment in question (in the `H`-mode: at distance `2δ` from `H`). After the meeting, `J = I`. In each mode the equation has a unique strong solution up to the meeting: the coefficients are constant, or Lipschitz as long as `|z|` is bounded below, and `D × D` is convex (Tanaka 1979). Each of `X`, `Y` is a reflected Brownian motion for the filtration of `B`. That the changes of mode do not accumulate before the meeting is part of Section 4.

## 4. The pair never leaves `K`

**Mirror mode.** Between contacts with the sides, `M` does not move. A push `n dL` at `x`, or at `y`, gives

`|z| dζ_c = [n·(x-c) - ζ_c u·n] dL`,  or  `|z| dζ_c = [-n·(y-c) + ζ_c u·n] dL`.   (1)

(Itô's formula: `dz = 2u(u·dB)` and `dp = (I - uuᵀ)dB` plus pushes, so all martingale terms cancel.) If `c` is on the line of the side, the first term vanishes and the sign of `ζ_c` cannot change. If `c ∈ D` is not on it, the first term is negative for `x` and positive for `y`.

*In `K₁`.* `ζ_N` cannot reach `0`, by (b). `ζ_P` is pushed up only when `y ∈ NR`. Then `y₂ = 0 ≤ x₂`, so `u₂ ≥ 0` and `ζ_P = ζ_F - h u₂ ≤ ζ_F ≤ 0`. So `ζ_P` does not become positive while `ζ_F ≤ 0`. `ζ_F` can be pushed up through `0` only when `y ∈ PN`, by (b). By (c) and compactness, at such contacts with `ζ_F` near `0` the midpoint is in `T`, away from the inner boundary. So the pair can leave `K₁` only into `K₂ ∪ K₃`. *In `K₂`:* symmetry. *In `K₃`:* the pair leaves through `ζ_F = 0` into `K₁` or through `ζ_E = 0` into `K₂`, by (a), or `p` reaches the inner boundary and the mode changes.

**`P`-mode.** The noise does not move `p₁`; only pushes do. Pushes at `NR` leave `p₁` unchanged, those at `PR` lower it, and those at `PN` raise it, but by (d) and compactness there are none when `p` is close to `PH`. So `p₁ ≤ 0` remains true. The pair stays in `K₃` until it reaches `K₁ ∪ K₂`, by (a). **`N`-mode:** symmetry. **`H`-mode:** `p` is moved by pushes only; those at `NR` and `PR` point into `T` or along its inner boundary, those at `PN` do not occur near it, by (d).

*Changes of mode do not accumulate.* On a time interval on which `|z| ≥ s > 0`, all the compactness statements hold with a margin that depends only on `s`, because the sets in (c) and (d) are closed there, corners included. From the `P`-, `N`- and `H`-mode the pair goes back to the mirror mode only after `p` has moved by a fixed amount, or at `ζ_F = 0` or `ζ_E = 0`; in the last case `M` must first be pushed back, at a contact with `p` at a fixed distance from the inner boundary, before the mode can change again. So there are finitely many changes. Reflected Brownian motion does not hit the corners.

## 5. The order function

Let `f(x) = |x - N| - |x - P|`. On `K`, by (a), `|x-N| ≥ |y-N|` and `|x-P| ≤ |y-P|`, so `f(x) ≥ f(y)`. Equality gives `|x-N| = |y-N|` and `|x-P| = |y-P|`, so `x = y`, as `D` is on one side of the line `NP`.

Let `P_t` be the semigroup of reflected Brownian motion, and `g = P₁f`. For `(x,y) ∈ K`, `x ≠ y`, `g(x) - g(y) = E[f(X₁) - f(Y₁)] > 0`: otherwise `X₁ = Y₁` almost surely, the laws `P₁(x,·)` and `P₁(y,·)` agree, all Neumann eigenfunctions agree at `x` and `y`, and `x = y`. As `K` is closed, for every `s > 0`

`c_s = min{ g(x) - g(y) : (x,y) ∈ K, |x-y| ≥ s } > 0`.   (2)

By Section 4, for a start in `K`, `E[g(X_t) - g(Y_t)] = P_{t+1}f(x) - P_{t+1}f(y) ≤ C₀ exp(-mt)`. So

`P(|X_t - Y_t| ≥ s) ≤ (C₀/c_s) exp(-mt)`.   (3)

## 6. Close pairs meet quickly

**Claim.** Let `ω(r)` be the supremum of `P(τ > 1)` over all starts in `K` with `|x - y| ≤ r` and all modes that are possible there. Then `ω(r) → 0` as `r → 0`.

*First half of the unit of time.* `P_t f` is Lipschitz with the constant of `f` (couple by the same noise; `D` is convex). So `E[g(X_{1/2}) - g(Y_{1/2})] ≤ 2r`, and by (2) `P(|z_{1/2}| ≥ s) ≤ 2r/c_s`. The law of `X_{1/2}` has a density that is bounded by a constant, whatever the start, so `X_{1/2}` is within `a` of a side with probability at most a constant times `a`. Choose first `a`, then `s`, then `r`. With probability as close to `1` as we like, the points have met or the second half starts, in one of the four modes, from a pair with `|z| ≤ s` and with `X` at distance at least `a` from all sides.

*Second half.* Now `a` is fixed and `s → 0`, and all statements hold with probability tending to `1`. We only use times that tend to `0` with `s`; during them `X` moves by less than `a/4` and `|z|` stays below `a/4`, so no side is touched.

- *Mirror mode.* `M` stands still and `|z| = |z₀| + 2W` with a Brownian motion `W`. Within time `s^{1/2}`, and before `|z|` exceeds `s^{1/2}`, the points meet or the mode changes.
- *`P`-mode.* `p₁` and `z₂` are constant, and `z₁` is twice a Brownian motion. As `p₁ ≤ 0 < E₁`, there is a constant `C` such that `z₁ ≤ -C|z₂|` gives `z₁(p₁ - E₁) + z₂(p₂ - E₂) ≥ 0`, that is `ζ_E ≥ 0`. So the pair soon reaches `K₁ ∪ K₂`, by (a), unless `p` comes within `δ/2` of `H` before and the `H`-mode begins. *`N`-mode:* symmetry.
- *`H`-mode.* `p` is constant and `z` is twice a planar Brownian motion, started in the cone `ζ_E ≤ 0 ≤ ζ_F`. The opening of this cone is less than 180 degrees, so `z` soon leaves it, and there the pair is in `K₁ ∪ K₂`, by (a).

So after a time that tends to `0`, and with `|z|` still tending to `0`, the points have met, or the pair is in `K₁ ∪ K₂` and the mode is the mirror mode. From then on `M` stands still, the pair stays in `K₁ ∪ K₂`, the mode does not change again, and the points meet within a time that tends to `0`. ∎

## 7. End of the proof

Let `a_t = P(τ > t)`. Choose `r` with `ω(r) ≤ exp(-m)/2`. By (3) and the claim, `a_{t+1} ≤ P(|z_t| ≥ r) + ω(r) a_t ≤ C₁ exp(-mt) + ½ exp(-m) a_t`. So `b_t = exp(mt) a_t` satisfies `b_{t+1} ≤ C₂ + ½ b_t`, and `b` is bounded. ∎

**Not used.** No property of the second eigenfunction and no hot-spots theorem. **To check first:** fact (c), where (W1) enters, and fact (d), where (W3) enters; everything else is soft.
