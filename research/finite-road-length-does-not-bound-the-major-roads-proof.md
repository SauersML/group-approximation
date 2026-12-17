---
rg: 2
id: finite-road-length-does-not-bound-the-major-roads-proof
kind: route
title: "In a k-adic street grid with speeds 3^n a fastest route uses on each level only streets next to its ends, because an inner street could be shifted; few towns use few streets, dense towns use all"
target: finite-road-length-does-not-bound-the-major-roads
requires: []
---

Fix an integer `k ≥ 64` and put `v = 3`, `δ = 1/4`, `ε = δ/(4k^2)`. `|·|_1` is the sum of the absolute values of the coordinates. `ℓ`, `p(1)`, `E_r`, `D_1` are as in Aldous's paper; `E_r` is `E(∞,r)` there, and it scales like `p(r) = p(1)/r`.

## 1. The network

**Grid.** Let `V_n = X_n + k^n Z`, `n ∈ Z`, with `V_(n+1) ⊂ V_n` and `X_n` uniform on `[0,k^n)`, and let `(W_n)` be an independent copy. A vertical line with `x`-coordinate in `V_n` but not in `V_(n+1)` has *level* `n`; the same for horizontal lines and `W_n`. Almost surely every line has a finite level. The open squares cut out by the lines of level at least `n` are the *`n`-cells*; they have side `k^n`. For a point `z` on no line, `C_n(z)` is the `n`-cell that contains it.

**Slowness.** A line of level `n` lies between two neighbouring parallel lines of level at least `n+1`, at relative position `u ∈ {1/k, ..., (k-1)/k}`. The slowness (time per length) at a point `q` of this line is

`s(q) = v^(-n) (1 + δ u(1-u) + ε Σ_(j≥1) 2^(-j) ω(I_j(q)))`.

Here `I_j(q)` is the piece of the line that contains `q` and is cut out by the perpendicular lines of level at least `n+1-j`, and the `ω(I)` are independent and uniform on `[0,1]`. At the cut points take the smaller of the two values, at a crossing of two lines the smaller slowness, and off the lines `s = ∞`. So on a line of level `n`

(1.1) `v^(-n) ≤ s ≤ 1.07 v^(-n)`.

**Routes.** The *time* of a path of finite length is the integral of `s` along it. `R(z,z')` is the path of least time from `z` to `z'`. A path with finite time runs on lines except for a set of length zero, so its length is at least `|z-z'|_1`.

**1.2 (upper bound for the time).** *If `k^n ≤ |z-z'|_1 = y < k^(n+1)`, there is a path of time at most `17 y v^(-n)`.* Let `c_j(z)` be the lower left corner of `C_j(z)`. From `c_j(z)` go left on a line of level at least `j` and then down on a line of level at least `j+1` to `c_(j+1)(z)`. This has length at most `2k^(j+1)`. The points `c_j(z)` tend to `z` as `j -> -∞`. So the time from `z` to `c_n(z)` is at most `Σ_(j<n) 2.14 k^(j+1) v^(-j) ≤ 6.8 k^n v^(-n)`. The same holds for `z'`. From `c_n(z)` to `c_n(z')` one can go on lines of level at least `n`, on a length of at most `y + 2k^n ≤ 3y`. In sum `(13.6 + 3.21) y v^(-n)`. The same holds if `z` or `z'` lies on a line. In particular the least time tends to 0 as `z' -> z`.

**1.3 (existence).** Let `T` be larger than the least time. The distance from `z` to the lines of level at least `J` is at most `v^J T` with probability at most `4 v^J T k^(-J)`, which is summable. So almost surely it is larger for some `J`. A path from `z` of time at most `T` has speed at most `v^(J-1)` before it reaches such a line, so it never reaches one, and its length is at most `v^(J-1) T`. The function `s` is lower semicontinuous: near a point of a line of level `n` there are, apart from the lines through the point, only lines of smaller level, which are slower; and on the line `s` is a uniformly convergent sum of lower semicontinuous functions. So the time is lower semicontinuous on paths of bounded length, and a path of least time exists by compactness. It is simple.

**1.4 (uniqueness).** Fix `z,z'` and one piece `I` as above. As a function of `ω(I)` alone, the least time is an infimum of affine functions, whose slopes are a positive constant times the length of the path in `I`. So it is concave, and it is differentiable except at countably many values. Where it is differentiable, all paths of least time have the same length in `I`. Almost surely this is so for all of the countably many pieces `I`. Then two paths of least time cover the same part of each line up to length zero, so they are equal.

So almost surely the routes between all points of a Poisson sample are well defined, and a part of a route is again the unique path of least time between its ends. Hence the routes are compatible. The finite-dimensional laws are consistent and measurable in the points. The law is invariant under translations and under scaling by `k`, up to a constant factor in the time, which does not matter. Finally rotate by a uniform angle and scale by `κ = k^U` with `U` uniform on `[0,1]`, both independent. The result is invariant under translations, rotations and all scalings. This is `N_k`. In sections 2 to 4 we work in the grid before this last step.

## 2. The shape of a route

Let `R = R(z,z')`, with `z`, `z'` on no line. Let `I_n` be the set of points of `R` on lines of level at least `n`.

**2.1.** *`I_n` is connected.* Suppose `R` leaves the lines of level at least `n` in a point `p` and meets them again in `q`. In between it runs in one `n`-cell, with slowness at least `v^(-n+1) = 3v^(-n)`, so it takes at least `3v^(-n)|p-q|_1`. On the boundary of the cell one can go from `p` to `q` on a length of at most `2|p-q|_1`, in time at most `2.14 v^(-n)|p-q|_1`. A contradiction.

So the part of `R` before `I_n` lies in `C_n(z)`, and the part after `I_n` in `C_n(z')`. If `I_n` is empty, then `C_n(z) = C_n(z')`. As `n -> -∞` the cells shrink to `z` and `z'`. So `R` consists of segments on lines that accumulate only at `z` and `z'`.

**2.2 (only streets next to the ends).** *Let `S` be a maximal segment of `R` on a line of level `n`. Then for `ζ = z` or `ζ = z'` the line of `S` contains a side of `C_n(ζ)`, and `S` lies on this line within the three intervals of length `k^(n+1)` that are next to `C_n(ζ)`* (the one with `C_n(ζ)` beside it, and its two neighbours; the intervals are cut out by the perpendicular lines of level at least `n+1`).

*Proof.* Let `S` be vertical, at `x`, from height `a` to height `b`. At both ends `R` turns onto horizontal segments `H_a`, `H_b`.

*First case: one of them, say `H_a`, is shorter than `k^n`.* At its other end `R` turns onto a vertical line at `x'` with `0 < |x-x'| < k^n`, so this line has level less than `n`. So there `R` leaves `I_n`, if it has not done so before. By 2.1 the rest of `R` in this direction lies in the `n`-cell of the end `ζ` of `R` on this side. This cell has a point with first coordinate `x'` in its closure, and it is bounded by neighbouring elements of `V_n`. As `|x-x'| < k^n` and `x ∈ V_n`, one of its vertical sides is on the line at `x`. By 2.1 for `n+1`, `S` contains at most one point of `I_(n+1)`, so it crosses at most one horizontal line of level at least `n+1`. It starts at a point at height `a`, in the closure of `C_n(ζ)`. So it stays in the three intervals.

*Second case: both have length at least `k^n`.* Then `H_a` contains the points at `x` and at `x + k^n` or `x - k^n`. Both lie on lines of level at least `n`, so by 2.1 the line of `H_a` has level at least `n`. The same holds for `H_b`. So `|a-b|` is at least `k^n`. We show that `R` can be made faster, so this case does not occur.

*(i) `R` comes from the left and leaves to the right (or the other way round).* Shift `S` to `x - k^n`, or to `x + k^n`. Each shift gives a path from `z` to `z'`: it exchanges a piece of length `k^n` of the line at height `a` with the one at height `b`. Add the two changes of time. The horizontal pieces cancel up to the terms with `ω`, which give at most `2ε v^(-n) k^n`. The lines at `x ± k^n` have level `n`, or a higher level and then smaller slowness than the formula for level `n` gives for `u = 0` or `u = 1`. As `u(1-u)` has second difference `-2/k^2`, the vertical pieces give at most `|a-b| v^(-n) (-2δ/k^2 + 2ε)`. The sum is at most `|a-b| v^(-n)(-2δ/k^2 + 4ε) < 0`. So one of the two shifts saves time.

*(ii) `R` comes from the left and leaves to the left (or both right).* Shift `S` to `x - k^n`. This saves the time on two horizontal pieces of length `k^n`. Not both horizontal lines have level at least `n+1`, because otherwise `S` would lie in `I_(n+1)` by 2.1. So the saving is at least `k^n v^(-n)`. By 2.1, `S` crosses at most one line of level at least `n+1`, so `|a-b| ≤ 2k^(n+1)`. So the loss on the vertical piece is at most `2k^(n+1) v^(-n) (δ/k + ε) < k^n v^(-n)`. QED

## 3. Upper bounds

**3.1.** *`E len R(z,z') ≤ 10^4 |z-z'|`, so `E D_1 ≤ 10^4`.* Let `y`, `n` be as in 1.2, and let `Λ_j` be the length of `R` on lines of level `j`. By 1.2 and (1.1) `Λ_j ≤ 17 y v^(j-n)`. For `j ≤ n` these sum up to at most `26y`. Let `j > n`. If `Λ_j > 0`, then `R` reaches a line of level at least `j`, and before that its length is at most `Σ_(i<j) Λ_i ≤ 8.5 y v^(j-n)`. So `z` is within this distance of such a line, which has probability at most `34 y v^(j-n) k^(-j)`. So

`E Λ_j ≤ 17 · 34 · y · (y k^(-n)) (v^2/k)^(j-n)`.

As `y k^(-n) < k` and `v^2/k ≤ 9/64`, the sum over `j > n` is at most `578 · 9 · 1.17 y < 6100 y`. And `y ≤ √2 |z-z'|`.

**3.2.** *`ℓ ≤ 10 √k`.* Scale the grid by `κ` and put `t_n = κ k^n`. Let `S(1)` be the union of the routes between the points of a Poisson process of intensity 1. By 2.2 each piece of `S(1)` on a line of level `n` belongs to a point `ζ` of the sample such that it lies on one of the four lines that bound `C_n(ζ)`, within a length of `3 t_(n+1)`. So each `ζ` has at most `12 k t_n` of this length, whatever the other points are, and the mean length per unit area on level `n` is at most `12 k t_n`. It is also at most the length of all these lines, `2/t_n`. So it is at most `min(12 k t_n, 2/t_n) ≤ √(24k)`. The numbers `t_n` grow by the factor `k`. So the sum over `n` is at most `2 √(24k) · k/(k-1) < 10 √k`.

**3.3.** *`p(1) ≤ 9k`.* By 2.2 a piece of a route on a line of level `n` is within `4k^(n+1)` of an end of the route. So `E_r` contains no pieces on lines with `4k^(n+1) < r`, and its length per unit area is at most `Σ 2k^(-n)` over the `n` with `k^n ≥ r/(4k)`. This is at most `(8k/r) · k/(k-1) ≤ 9k/r`. The bound `9k` for `p(1)` survives the scaling. So `N_k` is a SIRSN.

## 4. Lower bound for the major roads

**4.1.** *Let `M = k^(n+1)`. The length of `E_(M/40)` per unit area is at least `0.4 k/M`.*

Let `C` be an `(n+1)`-cell, and measure heights from its lower side. Take a vertical line of level `n` through `C`, at `x`, with relative position `u ∈ [1/4, 3/4]`. Let `a` and `a' = a + M/8` be two heights in `[M/4, 3M/4]`. We show that `E_(M/40)` contains the points of the line at heights between `a + M/32` and `a' - M/32`.

Let `z`, `z'` be points of the dense sample within `η` of `(x,a)` and `(x,a')`, with small `η`. Let `S_0 ≤ 1.07 v^(-n) M/8` be the time on the line from `(x,a)` to `(x,a')`. By 1.2 the route `R = R(z,z')` takes at most `S_0 + o(1)` as `η -> 0`.

*`R` stays in `C`.* Otherwise it goes from `z` to the boundary of `C` and back to `z'`, on lines of level at most `n` as long as it is in `C`. This takes at least `2(M/4 - η) v^(-n)`, more than `S_0 + o(1)`.

So `s ≥ v^(-n)` on `R`. Suppose `R` does not contain the whole piece of the line between the heights `a + M/32` and `a' - M/32`. Then there is a set of heights `h` of positive length in this range in which `R` runs on another vertical line. This line does not have level less than `n`: otherwise the point is not in `I_n`, except for countably many heights, so by 2.1 it lies in `C_n(z)` or `C_n(z')`, and its height is within `k^n + η` of `a` or `a'`; but `M/32 ≥ 2k^n`. So the line has level `n`. By 2.2 it contains a side of `C_n(z)` or of `C_n(z')`, so it is the line at `x - k^n` or at `x + k^n`. So `R` runs a horizontal distance of at least `2(k^n - η)`, which takes at least `2(k^n - η) v^(-n)`. Its vertical parts cross all heights from `a + η` to `a' - η`. They run on the lines at `x`, `x ± k^n`, or on lines of level less than `n`, which are slower. The slowness on the lines at `x ± k^n` is smaller than on the line at `x` by at most `v^(-n)(δ/k + ε)`. So the vertical parts take at least `S_0 - (M/8) v^(-n)(δ/k + ε) - o(1) ≥ S_0 - 0.04 k^n v^(-n) - o(1)`. In sum `R` takes more than `S_0 + k^n v^(-n)`, a contradiction for small `η`.

So `R` contains this piece of the line. Its points have distance at least `M/32 - η > M/40` from `z` and `z'`, so they are in `E_(M/40)`. When `a` runs through `[M/4, 5M/8]`, the pieces cover the heights from `M/4 + M/32` to `3M/4 - M/32`, a length of `7M/16`. There are at least `k/2 - 1` such lines in `C`. The same holds for horizontal lines. So the length per unit area is at least `2 (k/2 - 1)(7M/16)/M^2 ≥ 0.4 k/M`. QED

**4.2.** *`p(1) ≥ k/(200 ln k)`.* After scaling by `κ`, the major roads `E_1` are `κ` times the old `E_t`, `t = 1/κ`. So `p(1)` is the mean of `t` times the length of `E_t` per unit area. Let `M = M(t)` be the smallest power of `k` with `M ≥ 40t`. As `E_t ⊃ E_(M/40)`, by 4.1 this is at least the mean of `0.4 k t/M = 0.01 k · (40t/M)`. As `log_k t` is uniform on an interval of length 1, so is `log_k (40t/M)`, on `(-1,0]`. So the mean of `40t/M` is `(1 - 1/k)/ln k`, and `p(1) ≥ 0.01 (1 - 1/64) k/ln k > k/(200 ln k)`. QED

## 5. The mixture

Let `k_i = 64·4^i` and `w_i = c k_i^(-2/3)` with `Σ w_i = 1`. Choose `i` with probability `w_i` and then `N_(k_i)`. The routes are compatible and the law has all invariances. `E D_1 ≤ 10^4`. The length of `S(1)` per unit area has mean at most `Σ w_i · 10 √k_i = 10c Σ k_i^(-1/6) < ∞`. The length of `E_1` per unit area has mean at least `Σ w_i k_i/(200 ln k_i) = (c/200) Σ k_i^(1/3)/ln k_i = ∞`. So (16) holds and (20) does not. QED

## 6. The pre-SIRSN

**6.1.** *For `k ≥ 2^14` the network `N_k` has `ℓ ≥ 10^(-4) √k/ln k`.*

First in the grid before the last scaling. Let `M`, `C`, `x`, `u` be as in 4.1, and `β = 1/250`. Let `z = (x+b, a)` and `z' = (x+b', a')` with `|b|, |b'| ≤ β k^n`, heights `a < a'` in `[M/4, 3M/4]`, and `M/16 ≤ a'-a ≤ M/8`.

*Claim: `R = R(z,z')` contains the piece of the line at `x` between the heights `a + 2k^n` and `a' - 2k^n`.* We repeat 4.1 with numbers in place of `o(1)`. By 1.2 the time from `z` to `(x,a)` is at most `51 max(β, 3/k) k^n v^(-n) ≤ 0.21 k^n v^(-n)`: if `|b|` is at least `k^(n-1)`, use 1.2 with `n-1` in place of `n`; if `k^(n-1-i) ≤ |b| < k^(n-i)` with `i ≥ 1`, then 1.2 gives at most `17 k^(n-i) v^(-n+1+i) ≤ 51 (3/k) k^n v^(-n)`. The same holds for `z'`. So `R` takes at most `S_0 + 0.42 k^n v^(-n)`, where `S_0 ≤ 1.07 v^(-n) M/8` is the time on the line from `(x,a)` to `(x,a')`. To leave `C` and come back takes at least `2(M/4 - βk^n) v^(-n)`, which is more. So `R` stays in `C`. If the claim is false, then at some height between `a + 2k^n` and `a' - 2k^n` the route runs on another vertical line. As in 4.1 its level is not less than `n`, because the height is not within `k^n` of `a` or `a'`. So it is the line at `x - k^n` or at `x + k^n`, and `R` takes at least `2(1-β) k^n v^(-n)` for its horizontal parts and at least `S_0 - 0.04 k^n v^(-n)` for its vertical parts. This is more than `S_0 + 0.42 k^n v^(-n)`, a contradiction.

Now scale by `κ`, and let `t = κ k^n`. The part of the strip of width `2βt` about the line at `x` with heights between `8kt/32` and `9kt/32` has area `kt^2/4000`, and so has the part between `11kt/32` and `12kt/32`. If `t ≥ 64/√k`, both areas are at least 1. Then with probability at least `(1-1/e)^2 > 0.39` both parts contain a point of the Poisson process of intensity 1. By the claim `S(1)` contains a piece of the line at `x` in `C` of length at least `kt/16 - 4t ≥ kt/20`. There are at least `k/2 - 1 ≥ 0.49 k` such lines in `C`, and as many horizontal ones. So the mean length of `S(1)` per unit area on level `n` is at least `2 · 0.49 k · 0.39 · (kt/20)/(kt)^2 ≥ 0.018/t`.

There is exactly one `n` with `t = t_n ∈ (1/k, 1]`, and `log_k t_n` is uniform on `(-1,0]`. So

`ℓ ≥ (1/ln k) ∫_(64/√k)^1 (0.018/t) dt/t = (0.018/ln k)(√k/64 - 1) ≥ 10^(-4) √k/ln k`,

since `√k ≥ 128`. QED

**6.2.** Let `k_i = 4^i`, `i ≥ 7`, and choose `N_(k_i)` with probability proportional to `k_i^(-1/2)`. In each `N_(k_i)` the network `S(1)` almost surely has finite length in bounded sets, by 3.2; so this holds for the mixture. Also `E D_1 ≤ 10^4`. But the mean length per unit area is at least a constant times `Σ k_i^(-1/2) √k_i/ln k_i = Σ 1/(i ln 4) = ∞`. So the mixture is a pre-SIRSN and not a weak SIRSN. QED
