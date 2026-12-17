# Fair signs below planted signs: the bridge, and all graphs without a wheel

17 December 2026. By hand, by an AI agent; read line by line by a second one and found correct. Steps checked at 150,000 random strengths with rounding (`bridge_check.py`). Literature not searched.
Notation of [fair signs below planted signs](../../research/fair-signs-below-planted-signs.md). Write `g = N/Ẑ`. `φ` is increasing and convex on `[0,1]`. (S) is the stronger statement: `E φ(|g|) ≤ E Ẑ φ(|g|)` for all such `φ`.

**Result.** (S) holds whenever the graph together with the bond `0x` has no minor `W_4` (wheel with four spokes). This contains all six bonds on 4 points, and all graphs with at most two independent cycles.

## 1. Substitution
**If (S) holds for a graph `G` at all strengths, it holds after replacing bonds of `G` by pieces with two ends for which (S) holds.**
Let the pieces have correlations `a_i` and sums `Ẑ_i`. Then `Ẑ = ∏Ẑ_i · Ẑ_G(a)` and `g = g_G(a)`. Given all `|a_i|, Ẑ_i` the signs of the `a_i` are fair and independent (flip the bonds of a piece at one of its ends). Let `F(|a|)`, `J(|a|)` be the means over these signs of `φ(|g_G|)` and of `Ẑ_G φ(|g_G|)`. (S) for `G` says `F ≤ J`.
`J` is convex and increasing in each `|a_i|`: `Ẑ_G` and `N_G` are affine in the signed strength `a_i`, `(z,y) ↦ zφ(|y|/z)` is convex, and the mean over the sign of `a_i` makes `J` even. So the weights `Ẑ_i` may be put in one after the other, by (S) for the pieces:
`E φ(|g|) = E F ≤ E J ≤ E ∏Ẑ_i J = E Ẑ φ(|g|)`. ∎
Series and parallel are the cases where `G` has two bonds. What is attached at a single point changes nothing: its factor of `Ẑ` is independent and has mean 1.

## 2. The bridge
Points `0, x, 1, 2`; bonds `01: p`, `1x: q`, `02: r`, `2x: s`, `12: u`, all in `(0,1)` (the rest by continuity). Let `f1, f2 = ±1` be the products of the signs around `012` and `12x`; they are fair and independent. Let `A = pq`, `B = rs`, `C = pus`, `D = ruq` belong to the four ways from `0` to `x`, and `T1 = pru`, `T2 = qsu`, `T3 = pqrs`. Up to one common sign
    Ẑ = 1 + f1 T1 + f2 T2 + f1f2 T3,        N = A + f1f2 B + f2 C + f1 D.
Values at `(f1,f2)` get the index `++, −−, +−, −+`.

**2a. Only φ(t) = t is needed.** Order the four values `g_1 ≥ g_2 ≥ g_3 ≥ g_4` of `|g|`, let `z_i = Ẑ_i − 1`, `S_j = z_1 + … + z_j`, so `S_4 = 0`. The largest value belongs to `++` (Griffiths), so `S_1 > 0`; and `S_2` is `2T1`, `2T2` or `2T3`. By summation by parts `Σ z_i φ(g_i) = Σ_(j≤3) (φ(g_j) − φ(g_(j+1))) S_j`. If `S_3 ≥ 0` this is `≥ 0`. If `S_3 < 0`, let `λ` be the slope of `φ` between `g_4` and `g_3`; convexity gives `≥ λ Σ z_i g_i`. So it is enough to show
    (L)   Σ |N|/Ẑ  ≤  Σ |N|      (sums over the four sign patterns).

**2b. Which signs N can have.** `N_++ > 0`, `CD = u²AB`. Not only `−−` is negative: else `A ≥ B`, `|C−D| ≤ A−B`, `C+D > A+B`, so `4CD > 4AB`. Not all three others are negative: else `A < B, C, D` and `B < C+D−A`; but `(C−A)(D−A) > 0` gives `A(C+D) < CD + A² ≤ AB + A²`. So either the number of negative ones is even, and then `ε_P N ≥ 0` in all four cases for one of the four ways `P`, `ε_P` being the product of the signs along `P` (case 2c); or exactly one of `+−`, `−+` is negative (case 2d).

**2c. One way gives the sign.** Then `¼Σ|N| = u_P` (the product of the strengths along `P`) and (L) says `E ε_P g ≤ u_P`.
Sum over the spin at 1. *A star is a triangle without frustration:* `1 + pu s_0s_2 + pq s_0s_x + uq s_2s_x` is a constant times `(1 + α s_0s_2)(1 + γ s_0s_x)(1 + δ s_2s_x)` with `α, γ, δ ≥ 0` that depend on the strengths only; with signs, the product of the three signs is `+`. And `pq = (γ+αδ)/(1+αγδ)`, `uq = (δ+αγ)/(1+αγδ)`.
* *`P` = 0-1-x (and 0-2-x by symmetry).* Relative to `ε_P` one has `ε_P g = h(X_1X_2)`, `h(X) = (γ+X)/(1+γX)`, `X_1 = (α+f1 r)/(1+f1αr)`, `X_2 = (δ+f2 s)/(1+f2δs)`. `h` is increasing and concave, `X_1, X_2` are independent with means in `[0,α]` and `[0,δ]`. So `E ε_P g ≤ h(αδ) = pq`.
* *`P` = 0-2-1-x (and 0-1-2-x by symmetry).* Let `y = (δ+f2 s)/(1+f2δs)`, and let `y_1, y_2, y_3` be the correlations of `2x`, `0x`, `02` in the triangle with strengths `y` on `2x`, `α` on `02`, `γ` on `0x`. Then `ε_P g = (r y_1 + f1 y_2)/(1 + f1 r y_3)`. As this is `≥ 0` for both `f1`, `y_1 ≥ |y_2|`, that is `y + αγ ≥ αy + γ`, so `y ≥ γ ≥ 0` for both `f2`. The mean over `f1` is `r(y_1 − y_2y_3)/(1 − r²y_3²)`, at most `r y_1` since `y_2 ≥ y_1y_3` (Griffiths). `y_1 = (y+αγ)/(1+αγy)` is concave and increasing in `y`, and the mean of `y` is at most `δ`. So `E ε_P g ≤ r(δ+αγ)/(1+αγδ) = ruq`.

**2d. Exactly one is negative.** By the symmetry `0 ↔ x` let it be `−+`. Put `T = T1` and
    a = (p+ru)/(1+T),  b = (r+pu)/(1+T),  c = (u+pr)/(1+T),   a' = (p−ru)/(1−T),  b' = (r−pu)/(1−T),  c' = (u−pr)/(1−T).
The signs say `qa ≥ sb` (from `+−`), `sb' ≥ |qa'|` (from `−+` and `−−`). Let `θ = s/q`, `w = q²`. Then half of the right side of (L) minus the left side, divided by `q`, is
    Φ(w) = T(a − θb')  +  θ²c w(b − ac w)/(1 − θ²c²w²)  −  θc' w(a' + θ²b'c' w)/(1 − θ²c'²w²).
* *`Φ` is concave on `[0,1]` for fixed `p, r, u, θ`.* By partial fractions the second term is a constant plus multiples of `1/(1 ∓ θcw)`, both convex, with coefficients of the signs of `θb − a ≤ 0` and `−(θb + a) < 0`. In the third term without its minus sign the coefficients of `1/(1 ∓ θc'w)` are `(θb' ± a')/2 ≥ 0`.
* *`Φ(0) = T(a − θb') ≥ 0`,* since `a ≥ θb` and `b ≥ r ≥ b'`.
* *`Φ(1) ≥ 0`.* First, `θ ≤ 1`: the two conditions give `(p−ru)/(r−pu) ≤ θ ≤ (p+ru)/(r+pu)`, hence `p ≤ r`, hence `θ ≤ 1`. The conditions on the signs contain only `p, r, u, θ`, so they also hold for `q = 1`, `s = θ`. There `Φ(1) ≥ 0` is (L) for the graph with `1` and `x` joined to one point: `p` parallel to (`r` in series with `u` parallel to `s`). This is a series-parallel graph, where (S) is known.
So `Φ ≥ 0` on `[0,1]`, which is (L). ∎

## 3. Conclusion
(S) holds for bonds, series, parallel and the bridge, so by 1 for everything built from them by substitution. If `G + 0x` has no minor `W_4`, its 3-connected components are `K_4`, cycles and multiple bonds (every 3-connected graph on at least 5 points has a minor `W_4`), and `K_4` without one bond, seen from the ends of that bond, is the bridge. So `G` is built in this way, apart from pieces attached at one point.
**A smallest counterexample therefore has `G + 0x` 3-connected with at least 5 points.** There is one with exactly 5: `W_4` without a rim bond (`wheel_exact.py`). For `W_4` without a spoke a full grid of strengths shows no violation (`grid.c`).

## 4. Not done
`W_4` without a spoke. For graphs with a wheel only special `φ`, such as `t²`, can hold: 2a uses that there are only four sign patterns. In general the star step remains exact: a point with three bonds may be replaced by a triangle with fixed strengths, conditioned on having no frustration. This suggests (S) for signs that are uniform on any subgroup of `{±1}^E` which contains all flips at single points. **That is false**, also for `φ(t) = t²` (`five_bonds.py`; attempt 16 on the page).
