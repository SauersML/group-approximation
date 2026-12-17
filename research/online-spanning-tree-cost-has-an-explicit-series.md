---
rg: 2
id: online-spanning-tree-cost-has-an-explicit-series
kind: claim
title: "Conjecture: the limit cost of an online spanning tree is c = 2 - 1/12 - 1/72 - 1613/408240 - ..., a series of positive rational numbers given by a recursion, about 1.8957779"
distinct_from:
  the-online-spanning-tree-cost-converges: "that page has the constant as a limit of finite problems with two proved decimals; here is a conjectured exact series"
  online-spanning-tree-equation-has-one-solution: "that page characterizes the limit cost by an equation; here the equation is solved formally by a power series, and the open point is whether the series converges to the solution"
---

**OPEN.** The recursion and the numbers below are computed. That the series converges to `c` is not proved.

**In plain words.** Links between `n` places are offered one after the other at random prices, and each must be taken or refused at once until all places are joined. The average price of the best strategy tends to a number `c`. David Aldous asked to "determine that constant". Here is a candidate for an exact answer: start from the easy situation in which almost all places are joined already, and expand the cost in powers of the numbers of small pieces that are left. The coefficients are rational numbers, one after the other. For single places the sum seems to be `c = 2 - 1/12 - 1/72 - ...`. All corrections that we computed, almost a million of them, are negative. If this is always so, the series should give `c` exactly.

## Statement

Let `x_i` be the number of pieces of size `i` divided by `n`, and let all other places be in one giant piece. Let `G(x)` be the limit cost from this start, `b_i = ∂G/∂x_i`, and `y_i = i x_i`. In these variables the [equation for `G`](online-spanning-tree-equation-has-one-solution.md) becomes

`G = (1/2) Σ_i i x_i b_i^2 + (1/4) Σ_(i,j) ij x_i x_j ( 2 b_i b_j + b_(i+j)^2 - 2 (b_i + b_j) b_(i+j) )`.   (1)

The share `1 - Σ y_i` of the giant has cancelled. Write `G = G_1 + G_2 + ...` with `G_d` of degree `d` in the `x_i`. Then (1) gives `G_1 = 2 Σ x_i/i`, and it gives `(2d-1) G_d` for `d ≥ 2` as a polynomial expression in the derivatives of `G_1, ..., G_(d-1)`. So there is exactly one formal solution in which no `∂G/∂x_i` vanishes at 0.

**Conjecture.**
(a) *All coefficients of `G_2, G_3, ...` are at most 0.*
(b) *The series converges to `G` wherever `Σ i x_i ≤ 1`. For single places, `x_1 = 1`, it gives*

`c = 2 - a_2 - a_3 - ...`, `a_2 = 1/12`, `a_3 = 1/72`, `a_4 = 1613/408240`, `a_5 = 167371/113374080`, ...

*with all `a_d > 0` rational.*

## Evidence

Programs and outputs are in `experiments/online-spanning-tree-series-2026-12-17/`. The first five calculations, with a short table of what came out, are also in `experiments/limit-cost-power-series-2026-12-17/`.

* **Signs.** Exact rational arithmetic for all monomials with `Σ i k_i ≤ 12`; arithmetic with 34 digits for all 918219 monomials with `Σ i k_i ≤ 48`. Every coefficient of degree at least 2 is negative.
* **Real sizes.** The recursion makes sense for pieces with arbitrary real sizes `a, b, c, ...`. Let `f(a,b,...)` be minus the coefficient of `x_a x_b ...` for different pieces. Then

  `f(a,b) = (2/3) ab/(a+b)^2`,

  `f(a,b,c) = 4abc (5 s q^2 + 4 s^2 r + 3 q r) / (45 s ((a+b)(b+c)(c+a))^2)` with `s = a+b+c`, `q = ab+bc+ca`, `r = abc`.

  For four pieces the numerator is a polynomial with 784 terms. In all three cases *every* coefficient of the numerator is positive. Random real sizes for up to 7 pieces gave no negative value.
* **The number.** The partial sums decrease: 1.9167, 1.9028, 1.8988, 1.8974, ..., 1.8957798 at degree 48. The terms look like a constant times `d^(-4)`. Extrapolation gives

  `c = 1.8957779137...`, the last digit or two unsure.

  This lies in the interval `1.8939125 ≤ c ≤ 1.89585091` of Yitzchak Shmalo, close to its upper end. The exact costs `C_n^P` for finite `n` (Shmalo for `n ≤ 86`, our program for `n ≤ 62`) agree with it: extrapolation in `1/n` gives 1.8958.

None of this is a proof of any digit.

## A second form in which one property is enough

This part is short algebra; no second reader has checked it yet. Put `X_i = x_i b_i^2`, `R_i = 1/b_i` and `Φ = 2 Σ x_i b_i - G`. Then `dΦ = Σ R_i dX_i`, so `R_i = ∂Φ/∂X_i`, and (1) becomes

`(2E - 1) Φ = (1/2) Σ_i i X_i + (1/4) Σ_(i,j) ij X_i X_j T_ij`, `T_ij = R_i R_j (2 - 2u - 2v + uv)`, `u = R_i/R_(i+j)`, `v = R_j/R_(i+j)`,   (2)

where `E` multiplies a term by its degree. The first terms of `u` and `v` are `u_0 = i/(i+j)` and `v_0 = j/(i+j)`. With `u = u_0 - p`, `v = v_0 - q`

`T_ij = R_i R_j ( u_0 v_0 + (2 - v_0) p + (2 - u_0) q + pq )`.

**So all coefficients of `Φ` are at least 0 as soon as this holds: for all `i < k`, all coefficients of `R_i/R_k` except the first one are at most 0.** We checked this exactly for `Σ i k_i ≤ 9` (further checks in the next section), and for random real sizes with up to 5 other pieces. The pair (2,4), which destroys the same argument for (1), is no exception here.

On the line of single places `Φ(X) = X/2 + X^2/192 + X^3/2304 + 11731 X^4/209018880 + ...`, and the conjecture reads

`c = max_(X ≥ 0) ( 2√X - Φ(X) )`.

With 1, 2, 3, ..., 9 terms of `Φ` the maximum is 2, 1.9279, 1.9109, ..., 1.8973, decreasing towards 1.8958.

## A stronger property that has survived all tests

Not proved. Programs: `experiments/online-spanning-tree-signs-2026-12-17/`. In the second form put `Z_i = i^2 X_i/4 = x_i (1-s_i)^2` and `s_i = 1 - i b_i/2 = 1 - i/(2R_i)`, a power series in the `Z`
without constant term. Then `R_i/R_k = (i/k) ( 1 - (s_k - s_i)/(1 - s_i) )`. So the condition above follows if *all coefficients of `s_l` are at least 0 and increase with the size `l`*.
Let `s_l(U)` be the coefficient of `Π_(u in U) Z_u` for a set `U` of different real sizes. The recursion also makes sense for complex `l`.

**Quarter-plane property (conjecture).** *For real sizes in `U` and complex `l` with `0 ≤ arg l ≤ 90°` we have `Im s_l(U) ≥ 0`.*

* **What it means.** It is the same to say `s_l(U) = ∫ l^2/(l^2 + v^2) dμ_U(v)` with a measure `μ_U ≥ 0`: as a function of `l^2`, `s_l(U)` maps the upper half plane to itself, and it vanishes at 0. Each `l^2/(l^2+v^2)`
  is positive and increases with `l`, so the condition of the last section follows, and with it all signs of `Φ`. It also follows that `s_l(U)/l^2` decreases with `l`.
* **At most two other pieces: true.** `s_l(a) = (a/3) l^2/(l+a)^2`, and with `k = a+b`

  `s_l(a,b) = (2l/15) [ (kl+ab)/(l+k) - a^4 (l+b)/(k^2 (l+a)^2) - b^4 (l+a)/(k^2 (l+b)^2) - k l^4/((l+a)^2 (l+b)^2) ] - 2ab l^4/(9 (l+a)^2 (l+b)^2)`.

  For `l = iy` the imaginary parts are `2a^2 y^3/(3(a^2+y^2)^2)`, and for two pieces the following polynomial, divided by `45 k^2 |l+k|^2 |l+a|^4 |l+b|^4`:

  `y^3 (12 a^7b^4 + 30 a^6b^5) + y^5 (8 a^7b^2 + 94 a^6b^3 + 272 a^5b^4) + y^7 (40 a^6b + 154 a^5b^2 + 316 a^4b^3) + y^9 (40 a^4b + 42 a^3b^2)`, plus the same with `a` and `b` exchanged.

  All 20 coefficients are positive. Inside the quarter plane `Im s_l` is harmonic and bounded, it is 0 for
  real `l`, so it is positive there too.
* **More than two other pieces: a small search only.** We looked for the smallest value over real sizes with ratios up to 300, in ordinary floating point numbers. All values were positive, but the numbers of random starts were small, each start
  followed by a limited number of steps: three other pieces 40 starts (up to 400 steps each), four 10 starts (250), five 3 starts (100), six only one start (30). All these runs were finished. For five and six pieces this says very little.
* **The signs themselves** are now checked further: for all integer `l` and all monomials in the `Z` with `l` plus the total size at most 16 (arithmetic with 704 bits), and also for the variables `x` up to 18, where the statement is stronger. No exception.
* **A sharper form** without exception so far: `s_l(U) (1 + m/l)^2` increases with `l`, where `m` is the smallest size in `U`. For one piece it is constant. (Starts of the search: 30 for two other pieces, 10 for three, 4 for four, with up to 400, 300 and 150 steps.)

**Moments (conjecture).** *On the line of single places `a_d = ∫_0^1 w^(d-2) dμ(w)` with a measure `μ ≥ 0`.* Then `G` would be analytic in `x_1` outside the half line from 1 to infinity, and `c = 2 - ∫ dμ(w)/(1-w)`.
All Hankel determinants that can be formed from `a_2, ..., a_20` are positive, also for the differences `a_d - a_(d+1)`; the same is true for `Φ` and `s_1`. That the measure ends at 1 is the real content: a kink before `x_1 = 1`
could also give positive moments, only with a longer support.

**How far a proof goes.** Follow a best path outward from `x = 0`, and suppose that `Re b_(iy) ≤ 0`, which is the same property for the sums, reaches 0 for the first time at some `y`. There

`d/dr Re b_(iy) = - y Σ_j j x_j ( b_j - Re b_(j+iy) ) ( |Im b_(iy)| - |Im b_(j+iy)| )`.

The first bracket is positive, because `b_l = 2 ∫ (1 - S(u)) e^(-lu) du` with a positive definite `S`, `|S| ≤ 1`, up to that time. The second bracket would have to be positive as well. It is not automatic: much mass of `μ` just below `y` makes it negative.
So one needs a bound for how fast `μ` can change. (That no first contact comes in from `y = 0` or `y = ∞` would also have to be shown.)

**Bounds along best paths.** By hand, checked only by the two AI agents who found them, and under the assumption that `s_l` is smooth in `l` up to `l = 0` and `l = ∞` along the path: `s_l ≤ Σ_j y_j l/(l+j)`;
`Σ_j y_j s_j ≤ 1/2 - ε` with an absolute `ε > 0`; and `l ∂s_l/∂l` stays below an absolute constant for all `Σ y_j < 1`. These are statements about sums, not about single coefficients. The proofs are written out in `research/artifacts/drafts-1217/bounds-along-best-spanning-tree-paths-draft.md`.

## More patterns

* **Monotone in the tails.** Let `N(s) = Σ_(a ≥ s) x_a/a`. The coefficients of `G_1 - G` as a power series in the function `N` have densities `μ(a,b,...) = ∂_a ∂_b ... (ab... f(a,b,...))`. We have `μ(a,b) = 4a^2b^2/(a+b)^4`. For three pieces `μ` is a quotient whose numerator has 75 terms, all positive. Exact tests with up to 5 pieces gave no negative value. This is stronger than (a).
* **Along best paths.** The equations for the best paths, integrated numerically for a dozen starting points, gave no sign of a kink. The second derivatives of `G` stay bounded. At `x_1 = 1` we get `∂^2G/∂x_1^2 ≈ -0.41`.
* **An identity for two best paths from the same start.** Let `Δ` be the difference of the two paths and a bar the mean, let `r_e` be the rate and `θ_e` the price limit of a merger `e`, and let `s` be the time in which `x` falls like `e^(-2s)`. Then

  `∫ e^s ( Σ_e r̄_e (Δθ_e)^2 - (1/2) Σ_(i,j) Δy_i Δy_j Q̄_ij ) ds = 0`

  without any error term. So `G` has no kink at a point if this integral is positive for all pairs of different paths that start there. (Not read by a second reader.)

## What would prove it

* **Better strategies step by step.** Start with the rule that joins two pieces if the price is below the drop of `G_1` divided by the remaining time, compute its cost, take the rule that belongs to this cost, and so on. Each cost is the value of a linear transport equation, so it has no kinks for `Σ y_i < 1`, and each is the cost of a real strategy as long as the prices are positive. If all of them have only negative coefficients from degree 2 on, then the sums of these coefficients are bounded by `G_1`, and (a) and (b) should follow. For the first rule the signs are right up to weight 10.
* **A formula with visible signs.** The positive numerators for real sizes suggest a formula for `f` as a sum of positive terms.

## Attempts

On the signs, that is on (a):

1. **Induction on the degree through the bracket in (1).** Let `Q_ij` be the bracket. If all coefficients of all `Q_ij` were positive, (a) would follow at once. They are not: `Q_24` contains `-(16/14175) x_1`. The products `Q_ij/(b_i b_j)` and `Q_ij/b_i^2`, the differences `1/b_(i+j) - 1/b_i - 1/b_j`, and `-b_(i+j)/b_i` have only positive coefficients of degree `≥ 1` up to weight 10. But we found no closed system of recursions between them.
2. **The second form (2).** Here the products are harmless, but the condition on `R_i/R_k` is not linear in `Φ`: one has to show that `1/∂_kΦ` has coefficients `≤ 0` after the first one. We found no induction that gives this back.
3. **Cones of densities.** The recursion for `μ` does not preserve the cone `|a ∂_a μ| ≤ 2μ`, nor smaller cones of this kind: a kink at `a = b` is enough to make a value for three pieces negative. The class must contain smoothness.
4. **Laplace transforms.** `f(a,b)/(ab)^2` and `f(a,b,c)/(abc)^2` are Laplace transforms of functions that we know exactly: `min(σ,τ)^2/3` for two pieces, and for `u ≤ v ≤ w`

   `(2/9) u^2` if `w ≥ u+v`, and `(4/15)(u^2 + uw + vw) + (2/45) v^2 - (14/45) w^2` if `w < u+v`.

   The second one is negative just below `w = u+v` when `v > 2.5u`. So the simple guess "completely monotone" is false. The negative part comes only from the term `(1/2) Σ i x_i h_i^2`, `h = ∂(G_1 - G)`. In these variables the equation is short: with `b_i = ∫ β(s) e^(-is) ds` and `φ(s) = 1 - Σ y_i e^(-is)`

   `G = (1/4) ∬ β(s)β(t) ( 1 + φ(s+t)^2 + 2φ(s)φ(t) - 2φ(s+t)(φ(s)+φ(t)) ) ds dt`.
5. **Coordinates along the best strategy.** With `c_i = lim e^(2t) x_i(t)` as coordinates the equation becomes a system of ordinary differential equations. In them no natural quantity has a sign. In the coordinates `x`, the functions `Σ c_i(x)` and `Σ i c_i(x)` have only positive coefficients (up to weight 9).
6. **Generating functions.** With `ψ(s) = Σ y_i e^(-is)` the first terms are `G_1 = 2 ∫ sψ ds` and `G_2 = -(1/3) ∫ sψ^2 ds`. The third one is no longer an integral over one variable with a positive kernel.
7. **Convergence by majorants.** It breaks at large sizes: a piece of size `i` meets small pieces of size `j` at a rate that is `i/j` times too large for a bound by absolute values. The cancellation needs a derivative in the size at each step, and these losses add up.

On the condition for the `Z`, and on the quarter-plane property (the numbering goes on below):

* **Other families of kernels.** `s_l(U)` is not completely monotone in `1/l`: for two other pieces the pole at `l = -(a+b)` has the wrong sign. `(1/l) ∂_l s_l(U)` is not completely monotone in `l`. `Im s_(iy)/y^3` does not decrease in `y`, already for two other pieces of equal size. Kernels `l^2/(l^2 + 2 cos φ · v l + v^2)`
  with `φ ≤ 60°` instead of 90° are not enough either.
* **The same property elsewhere.** In the variables `x`, and for `1/(1-s_l)` in place of `s_l`, the quarter plane is too large (it fails at 90°; at 60° we found no exception with 20 starts for two other pieces and 5 for three).
* **Bounds for one size at a time.** For the coefficient `Ψ(U)` of `Φ`, as a function of one size `a` in `U`, `1 - a ∂_a log Ψ ≥ 0` fails (minimum about -0.035, -0.07, -0.09 for 3, 4, 5 pieces). So does `l ∂_l log s_l(U) ≤ 2A/(l+A)`, `A` the sum of `U`, by 0.6 percent.
* **Moments with complex `l`.** Along a ray `Z = tA` the coefficients of `s_l` passed the test as moments for real `l` in all of 30 random cases up to degree 4 and 6 cases up to degree 6, but `Im s_(iy)` does not: `y = 4`, sizes 23 and 34 with weights 1/5 and 4/25, degree 6.
* **A mixture of squares.** `G_1 - G` is not a positive mixture of functions `(x·β)^2/(1 - x·β)`.
* **Cutting off large sizes.** If mergers beyond a size `K` are forbidden, the signs are lost: for `K = 1` the solution is `2 arcsinh^2(√x)`, with alternating signs. So no proof can go through such finite systems.
* **Splitting the equation for `Im s_(iy)(U)`** into the part where `l` itself merges and the part where two others merge: neither part is positive alone.

On the question whether `G` is differentiable:

8. **Smoothness by a second variation.** The second variation of the cost along a best path is `∫ ( Σ_e rate_e (δθ_e)^2 - (1/2) Σ_(i,j) w_i w_j Q_ij )`. Kinks are excluded if a matrix `P_ij = λ/(i+j)^2` satisfies a Riccati inequality along all best paths. At the start `x_1 = 1` this holds in one direction that we tested for `λ` between about 2.3 and 8. With one constant `λ` it fails near `Σ y_i = 1`, because very large pieces have small `i b_i` (down to about 0.7 instead of 2). Up to about `Σ y_i = 0.5` it looks true for `λ ≥ 2`.
9. **Second derivatives with a sign.** If `∂_l (b_i + b_j - b_(i+j)) ≤ 0` for all sizes, which says that every price limit falls when pieces are added, then the second derivatives are bounded at every inner point (all `y_i > 0`, `Σ y_i < 1`), and kinks are impossible there. In all our numerical tests, with sizes up to 48, this is true. But the inequality is not preserved by the equations alone: when `b` changes by a multiple of `1/i`, it can get lost. A proof needs numbers, not only signs. For single coefficients the inequality is false.
10. **Geometry.** The right side of (1) is a quadratic form in the `b_i`, positive as long as `Σ y_i < 1`. So `G(x)` is half the squared distance from 0 to `x` in a Riemannian metric, and the best paths are shortest paths. There is no conjugate point on them if every plane that contains the direction of the path has curvature at most 0. To leading order at small `x` this is true if all `i b_i` are equal, but not in general: if pieces of sizes `i` and `j` have `i b_i = j b_j`, if `k b_k` is near 0 for `k = i + j`, and if `i/j < 0.127`, then such a plane has positive curvature. So what we know along best paths, that `i b_i` decreases in `i` and stays between 0 and 2, does not give the sign. *Less is enough.* Run the path to `x` in unit time and let `h` be `2G` times the curvature at each of its points. By Hardy's inequality `∫ |J'|^2 dt ≥ (1/4) ∫ |J|^2/t^2 dt` there is no conjugate point if `h ≤ 1/4` along the path, and `h` is small near 0. *Where it breaks:* `h ≤ 1/4` is not true for all states with `Σ y_i < 1` and all `i b_i` that decrease and stay in `[0,2]`. In a test with `radial.py`, where pieces of more than 4 places count as joined, it failed for about 15 percent of 4000 random states, and near `Σ y_i = 1` the largest `h` was about `10^6`. So the values of `b` on true best paths have to be used. For those the program stopped with an error before it gave a number (the matrix of the quadratic form was not positive definite), so nothing is known about them. *First step:* repair that part and look at `h` along the best path to `x_1 = 1`. *What would kill it:* `h` well above 1/4 for a long time on a true best path. *Missing besides:* a step from "no conjugate point" to "only one best path", and from finitely many sizes to all. The calculations by hand have not been read by anybody else. If (a) is true and `G` is analytic on `x_1 = λ`, all other `x_i = 0`, for `0 < λ < 1`, then the series converges there by Pringsheim's theorem. So smoothness is the core of (b); the signs alone do not give it, as `1 - (1-λ)^(3/2)` shows, which has a kink of the second order at its radius.

**Status (2026-12-17).** Conjecture and computations by an AI agent. A search by another AI agent on the same day (GitHub, DataCite, the web) found no series and no value of `c` beyond Shmalo's interval; our numbers themselves were not sent to any search service.
A second search on the same day looked for the sign condition in another form (ratios of power series with positive coefficients, inverse powers of spanning tree polynomials, Hankel matrices with positive minors, optimal control of coagulation)
and found none. Nearest, by their abstracts: Kaluza's sign criterion ([arXiv:1010.5337](https://arxiv.org/abs/1010.5337)), [arXiv:1301.2449](https://arxiv.org/abs/1301.2449), [arXiv:1807.03271](https://arxiv.org/abs/1807.03271),
[arXiv:2604.13937](https://arxiv.org/abs/2604.13937).
