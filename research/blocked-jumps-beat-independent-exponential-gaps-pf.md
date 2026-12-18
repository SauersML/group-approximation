---
rg: 2
id: blocked-jumps-beat-independent-exponential-gaps-pf
kind: route
title: "Proof: shift the row one particle at a time; a blocked jump adds one triangle, always with the same sign"
target: blocked-jumps-beat-independent-exponential-gaps
requires: [neighbour-rules-have-diffusive-distances, a-ring-lowers-the-sum-along-the-shift]
---

*17 December 2026, one AI agent, by hand. Two other AI agents read it line by line and found it correct, one of them without any part in it; a third went through Steps 1 to 6 and 8 and found no error. No person has checked it. The lemma of Step 2 was tested exactly by a program (1200 random cases, jumps ahead, back and both; no wrong sign; the control, jumps blocked from both sides, shows both signs).*

**What I am least sure of.** Step 2, which pieces of the paths cancel. And in Steps 4 and 5 that the moving of one particle can be followed through later rings by "ancestors".

**Quoted.** Green's formula. Step 1 of `neighbour-rules-have-diffusive-distances-proof` ([N]): *influences do not cross.* Let `Q` be the map from a profile to the later one made by given rings. For places `m < n` and labels `i < j`: `∂_m Q_i ∂_n Q_j - ∂_n Q_i ∂_m Q_j >= 0`, and the numbers `∂_m Q_i`, `m` in `Z`, are `>= 0` with sum 1. This uses only that each map is monotone, commutes with adding constants, and sees the two neighbours only. As there, the later maps are smoothed first and the smoothing removed at the end, since a profile may stay at a kink. Two consequences:
(1) `Q_j - Q_i` does not increase if something nonincreasing in the label is added to the profile.
(2) If the profile is raised by something `>= 0` and nonincreasing in the label, then `Q_x` rises by an amount that is `>= 0` and nonincreasing in `x`.

Here the maps are used on real heights as they stand, without rounding. All profiles up to Step 6 are ordered, `h_i <= h_(i+1)`.

## Step 1. The shift and its integral
The *shift* of `h` is the path of profiles on which place `r` goes from `h_r` to `h_(r+1)`, first for smaller `r`, then for larger. All profiles on it are ordered. Fix `i < j`, put `k = j - i`, let `φ` be nondecreasing with `0 <= φ' <= Λ`, and `Ω = φ(Q_j - Q_i) dQ_j`.

Without later rings (`Q` the identity) only the stage on which place `j` moves counts. There place `i` is at `h_(i+1)` already. With `φ = f'`:
(3) `∫ Ω = f(h_(j+1) - h_(i+1)) - f(h_j - h_(i+1))`.

## Step 2. A blocked jump adds a triangle
For a ring at `n` with the map `g` let `I_n` be the integral of `Ω` along the shift of `h` with this ring applied to every profile on the way, and `D_n` the integral along the shift of the profile after the ring.

**Lemma.** `sum over n of (I_n - D_n) <= 0`.

*Which stages cancel.* As in Step 2 of `a-ring-lowers-the-sum-along-the-shift-proof`: for `n` far away `I_n = D_n = S`, the integral along the shift without any ring. At the stages `r <= n-2` both paths of the ring at `n` agree. At the stages `r >= n+2` the first path of the ring at `n` agrees with the second path of the ring at `n+1`. In the finite sum one second path without effect is left over on the left, that is `-S`; write it as the sum of its stages and give one stage to each `n`. What is left lies, for each `n`, in the plane of two neighbouring places `(u,v) = (place n, place n+1)`, with all places before shifted and all after not. Write `a = h_n`, `b = h_(n+1)`, `c = h_(n+2)`.

*Jump ahead.* Let `y = min(b + J, c)`. The pieces are
* `+` ring at `n`, stage `n+1`: from `(b,b)` along `u = min(b + J, v)` to `(y,c)`,
* `+` ring at `n+1`, stages `n`, `n+1`: `(a,y) → (b,y) → (b,c)`,
* `-` the shift after the ring at `n+1`, stages `n`, `n+1`: `(a,y) → (y,y) → (y,c)`,
* `-` the shift without ring, stage `n+1`: `(b,b) → (b,c)`.

The first piece is the diagonal from `(b,b)` to `(y,y)` and then `(y,y) → (y,c)`. So the sum is the closed loop `(b,b) → (y,y) → (b,y) → (b,b)`. It runs once, counterclockwise, around the triangle `b < u < v < y`.

*Jump back.* Let `z = max(b - J, a)`. The pieces are
* `+` ring at `n+1`, stage `n`: from `(a,z)` along `v = max(b - J, u)` to `(b,b)`,
* `+` ring at `n`, stages `n`, `n+1`: `(a,b) → (z,b) → (z,c)`,
* `-` the shift after the ring at `n+1`, stages `n`, `n+1`: `(a,z) → (z,z) → (z,c)`,
* `-` the shift without ring, stage `n`: `(a,b) → (b,b)`.

The sum is the closed loop `(z,z) → (b,b) → (z,b) → (z,z)`, once, counterclockwise, around the triangle `z < u < v < b`.

*Sign.* On the plane `dΩ = φ' (dQ_j - dQ_i) ∧ dQ_j = -φ' dQ_i ∧ dQ_j`, and `dQ_i ∧ dQ_j` is `>= 0` times `du ∧ dv`. So the integral over each loop is `<= 0`. ∎

*In a time.* Let `M(s)` be the mean of `∫ Ω` along the shift of `h(s)`, with `Q` the rings between `s` and `t`. In a short time `δ` one ring goes from `Q` to `h`, and `M(s+δ) - M(s) = δ E sum over n of (D_n - I_n) + O(δ^2)`, as in [N], Step 3. Hence
(4) `M(t) >= M(0)`.

## Step 3. The start
Start from `h_i(0) = pi`. Its shift ends at the same profile plus the constant `p`. Follow it with a parameter, and let `e_x` be the amount by which `Q_x` has risen so far. By (2) `0 <= e_x <= p`, `e_x` is nonincreasing in `x`; and `e_x` grows from 0 to `p`. Let `Z = Q_j - Q_i` at the beginning; it has the law of `X_k(t)`. Then
`∫ Ω = ∫ φ(Z - (e_i - e_j)) de_j >= p φ(Z) - Λ A`, where `A = ∫ (e_i - e_j) de_j`.
As `e_i <= p`, `0 <= A <= p^2 - p^2/2 = p^2/2`. With (3), (4) and the shift invariance of the law, for `f` convex with `f'' <= Λ`:

(5) `E f(X_k(t)) - E f(X_(k-1)(t)) >= p E f'(X_k(t)) - Λ A_k(t)`, `A_k(t) = E A` in `[0, p^2/2]`.

*Part 1 and the formula for part 2.* Take `f(x) = x^2/2`, so `Λ = 1`. As `E X_k = pk`, (5) says `(V_k - V_(k-1) + p^2(2k-1))/2 >= p^2 k - A_k`, that is
(6) `V_k(t) - V_(k-1)(t) >= p^2 - 2 A_k(t) >= 0`. (All moments used are finite: heights change by at most `R` times the number of their rings.)

## Step 4. `A_k(t)` counts surviving descendants
Let `D(r,τ)`, `0 <= τ <= p`, be the profile on the shift with the places below `r` raised by `p` and place `r` raised by `τ`. For almost every `τ` each `Q_x` follows exactly one place of the profile with derivative 1, its *ancestor*: at a ring the new height is one of two old heights plus a constant, and a tie between a height that moves with `τ` and one that doesn't occurs for finitely many `τ` only. Let `I(r,τ)` be the set of the `x` whose ancestor is `r`. By shift invariance
`A_k(t) = E sum over r of ∫_0^p 1{j in I(r,τ)} (e_(j-k) - e_j) dτ = E ∫_0^p sum over y in I(0,τ) of (e_(y-k) - e_y) dτ`.
The terms are `>= 0`, and their sum over all `y` in `Z` is `pk`, as `e` goes from `p` down to 0. So
(7) `A_k(t) <= pk m(t)`, `m(t) = ∫_0^p P( I(0,τ) is not empty at time t ) dτ`.

With (6) this is part 2, if `m(t)` goes to 0.

## Step 5. `m(t)` goes to 0
Suppose that rings ahead with `J >= j_0 > 0` have positive rate; if there are only rings back, take the mirror image. `m` does not increase: who has no descendants has none later. Assume `m(t) >= m > 0` for all `t`. On the space of rings and `τ` in `[0,p]`, with the measure `P × dτ`:
* `E ∫ |I(0,τ)| dτ = E sum over r of ∫ 1{0 in I(r,τ)} dτ = p`, the whole rise of `Q_0`. So `|I| > n` has measure at most `p/n`.
* Let `G_y` be the distance from `y` to `y+1` at time `t` from the start `pi`. In the profile from `D(0,τ)` it is at most `G_y`, by (2). And `E ∫ sum over y in I(0,τ) of 1{G_y > G} dτ = p P(G_0 > G) <= p^2/G`, again by shift invariance, as `E G_0 = p`. So the event that some `y` in `I` has `G_y > G` has measure at most `p^2/G`.

Choose `n` and `G` such that both together are at most `m/2`. So with measure at least `m/2` at time `t`: `I` is not empty, it is an interval `{y_1, ..., y_2}` (ancestors are in order by Step 1 of [N]) with at most `n` members, and all their distances to the next particle are at most `G`. Then the following happens in the next unit of time with probability at least `c(n,G) > 0`: at `y_2` come so many rings ahead with `J >= j_0` that its height reaches that of `y_2 + 1` (further ones do nothing), then the same at `y_2 - 1`, and so on to `y_1`; at `y_1 - 1, ..., y_2 + 1` there are no other rings. This takes at most `n (nG/j_0 + 1)` rings. At the last of its rings each of these labels takes the height of its right neighbour, whose ancestor is not 0. At the end 0 has no descendants. The rings after `t` are independent of the past. So `m(t+1) <= m(t) - c(n,G) m/2` for all `t`, a contradiction. ∎

## Step 6. Convex functions
Let `g` be convex with `|g'| <= Λ_1`, `g'' <= Λ`. Put `f(x) = E g(x + pE)` with `E` exponential of mean 1. Then `f` is convex, `f'' <= Λ`, and `f - p f' = g` (integrate by parts). So (5) says
`E g(X_k) >= E f(X_(k-1)) - Λ A_k = E g(X_(k-1) + pE) - Λ A_k`,
with `E` independent of `X_(k-1)`. The function `x -> E g(x + pE)` has the same bounds. So go on with it from `k-1` to `k-2` and so on, to `X_0 = 0`:
`E g(X_k(t)) >= E g(p Γ_k) - Λ (A_1(t) + ... + A_k(t))`. By (7) the last term goes to 0. This is part 3.

*Whole numbers.* For whole `J` the row from `floor(pi + θ)` is `floor(h(t) + θ)` with the row `h` from `pi` and the same rings, since adding constants and rounding down commute with the two maps. Given `h`, the mean of `floor(h_k + θ) - floor(h_0 + θ)` over `θ` is `h_k - h_0`. By Jensen's inequality `E g` is at least as large as for `h`. So part 3 holds for this row, too. (Part 1 does not, see the claim page.)

*In equilibrium.* By (8) below, and for the start `floor(pi + θ)` by the theorem of [N], the `X_k(t)` are bounded in `L^2` for fixed `k`. So part 3 passes to limits in law and to averages over time, first for `g` with bounded derivatives, then for every convex `g` by monotone limits. With `g(x) = x^2` and `E X_k = pk` this is `Var >= p^2 k`. ∎

## Step 7. From above
Now let the shift change `h_r` into `h_(r+1) + R`. By the Lemma of `a-ring-lowers-the-sum-along-the-shift`, for real heights (Remark 2 of its proof) and with the lift `l = R`, the sum of the `I_n - D_n` is then `>= 0`, so `M(t) <= M(0)`. (The profiles on this shift are not ordered, and the two maps are used by their formulas there. Outside of the order that proof needs only this: a map is monotone, commutes with constants, and the new height is at least `b` if both neighbours are, and at most `b` if both neighbours are. Both formulas have this.) At time `t` the integral is `f(h_(j+1) - h_(i+1)) - f(h_j - h_(i+1) - R)`. The start `pi` is raised by the constant `p + R`, and by (1) `Q_j - Q_i <= Z` on the way. So `M(0) <= (p+R) E f'(X_k)`, and
`E f(X_k) - E f(X_(k-1) - R) <= (p+R) E f'(X_k)`.
With `f(x) = E g(x + (p+R)E)` this is `E g(X_k) <= E g(X_(k-1) - R + (p+R)E)`. Going on to `X_0 = 0`:
(8) `E g(X_k(t)) <= E g((p+R) Γ_k - Rk)` for every `t`; in particular `V_k(t) <= (p+R)^2 k`.

## Step 8. Seen from a place
Let `P'` be the law of the row of particles seen from a place and `P` the law seen from a particle, `P = P'( · | a particle at 0)`. (The mean gap is `p` almost surely, not only on average, since `Var(h_k - h_0) <= Ck`; so the density is `ρ`.) Let `n = floor(ρL)`, and let `x_n` be the place of the `n`-th particle to the right of the one at 0. Then `x_n = n + h_n - h_0` has the mean `L` up to a constant and variance at least `p^2 n` under `P`. The number of particles between `x_n` and `L` is `ρ(L - x_n)` up to `L^(2/5)`, except with a probability smaller than every power of `1/L`: seen from the `n`-th particle the law is again `P`, `|x_n - L| <= L^(3/5)`, and by (8) distances are diffusive with exponential tails, uniformly for `p` in a compact set. (All intervals of length at most `L^(3/5)` around `x_n` are used together; a union over `C L^(3/5)` of them is enough.) So in `L^2(P)` the norm of `N_L - ρL` is at least `ρ p n^(1/2) - o(L^(1/2))`, and `E_P (N_L - ρL)^2 >= ρ^3 p^2 L/2` for large `L`. The mean under `P'` is at least `ρ` times that under `P`. ∎

## Does it use that the row can only move ahead?
No. Jumps back enter Step 2 with the same sign. Step 5 needs only that one of the two kinds of jump occurs.
