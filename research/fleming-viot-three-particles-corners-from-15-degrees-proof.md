---
rg: 2
id: fleming-viot-three-particles-corners-from-15-degrees-proof
kind: route
target: fleming-viot-three-particles-corners-from-15-degrees
requires: [fleming-viot-breakdown-only-at-one-corner]
title: "Proof: a mean over the two last lives grows from each death to the next, shown by a program with bounds on boxes"
---

This is the proof of the theorem on the page `fleming-viot-three-particles-corners-from-15-degrees`, with help of a computer. AI agents wrote it, and no human expert has read it.

The wedge has opening `α`, between 15 and 135 degrees. `r` is the distance from the tip. The *gap* `g` of a point, `0 < g ≤ 1/2`, is its angle to the nearer side divided by `α`. For one Brownian path that starts in the wedge let `T` be the time at which it leaves, `B = log r` at this time, `F(u) = P(T ≤ u)` and `S = 1 - F`.

**One path in its own clock.** With the clock `A = ∫ ds/r²` the pair (`log r`, angle) is a plane Brownian motion that starts at `(b, θ)`. The angle leaves `(0,α)` at the clock time `σ`. `σ` does not depend on the motion `γ` of `log r - b`, and `E σ = q := θ(α-θ) ≤ α²/4`. So `E (B-b)² = q`, `E sup_(s≤σ) γ_s = E|γ_σ| ≤ α/2`, and `log T ≤ log σ + 2b + 2 sup γ`.

## 1. A function that must grow

Look at the two survivors `y`, `z` of a death, just before the rebirth. Let both run as independent Brownian motions until each has left the wedge. Let `T_1 > T_2` be the two times and `B_1`, `B_2` the values of `log r` that belong to them. For constants `0 ≤ c ≤ 1/3`, `a > 0`, `μ ≥ 0` put

`F(y,z) = E[ B_1 + c (B_2 - B_1) - a (B_1 - B_2)² + (μ/2) log T_1 ]`.

Now one of the two is doubled, each with chance 1/2, and the three run until the next death. Let `gain(y,z)` be the mean of `F` for the next two survivors, minus `F(y,z)`. If the radii of `y` and `z` are multiplied by `λ`, then `F` grows by `(1+μ) log λ`, so the gain does not change.

**Theorem 1.** If `gain(y,z) ≥ 0` for all `y`, `z` in the wedge, then almost surely the three particles do not all tend to the tip, neither at a finite time nor as time goes to infinity.

*Proof.* `c x - a x² ≤ c²/(4a)`, so by the facts above `F(y,z) ≤ (1+μ) max(b_y, b_z) + C` with a `C` that depends on `α, c, a, μ` only. Let the particles start in the disc of radius `R ≤ 1` around the tip, let `F_n` be the value of `F` at the `n`-th death, and `ν` the first `n` such that a particle has left the disc before the `n`-th death. By the strong Markov property `F_(n∧ν)` is a submartingale. It is integrable, because the second moments of `B` and the mean of `|log(T_1 - T_3)|` are finite, where `T_3` is the time of the next death. For `n < ν` we have `F_n ≤ C`. When a particle leaves the disc, all three have `b ≤ log R ≤ 0`, and up to the next death each survivor's `b` rises by at most `sup γ`, whose mean is at most `α/2`. So `E (F_ν)⁺` is finite, with a bound that does not depend on the start. By Doob's theorem `F_(n∧ν)` converges to a finite limit. If all three tend to the tip without leaving the disc, then `ν = ∞` and `F_n ≤ (1+μ) max b + C → -∞`. So this has probability 0. If all three tend to the tip, they do so from some rational time on without leaving the disc, and the argument holds from every start. ∎

**In a polygon** the process near a corner is the process in the wedge as long as no particle leaves a small disc. By Theorem B of `fleming-viot-breakdown-only-at-one-corner` a breakdown would have to happen at one corner.

**The corollary.** Let `P` be a polygon that is a Lipschitz domain, so without slits and with a boundary that does not touch itself, and let all its corners have at least 15 degrees. Suppose that with positive probability infinitely many deaths happen in a finite time. By Theorem B all three particles then tend to one corner, at a finite time `τ`. From some rational time on they stay in a small disc around it, in which `P` agrees with an infinite wedge `W` of the same opening `β`. So with positive probability three particles in `W` would tend to its tip at a finite time. If `β ≤ 135°`, Theorem 1 excludes this, by sections 2 to 7.

*Corners wider than 135 degrees.* Here we use the proof of Theorem 5.1 of M. Bieniek, K. Burdzy and S. Finch, [arXiv:0905.1999](https://arxiv.org/abs/0905.1999), and apply it to `W`. By Theorem B it is enough to look at three particles in `W`. The theorem is stated for bounded Lipschitz domains with a small Lipschitz constant. For three particles in the plane the bound is `√2 - 1`, by our calculation from their formula. A corner of opening `β` can be written with the slope `tan(|180° - β|/2)`, so the statement covers polygons whose corners all lie between 135 and 225 degrees. The proof uses the Lipschitz constant only for its condition (5.3): each point `x` near the wall lies on the axis of a wedge that has its tip on the wall, an angle above 135 degrees, and lies in the domain near its tip. In `W` every point `x` has such a wedge, and it lies in `W` completely. Choose `p` with `1 < p < 4/3` and `180°/p < β`. The wedge has the angle `180°/p`, and its tip and axis are those of one of these larger ones:

* *`β ≤ 180°`.* Move `W` parallel to itself, so that its axis goes through `x` and its tip lies on the side that is nearer to `x`. As `W` is convex, the moved wedge lies in `W`.
* *`β > 180°`, and `x` is at an angle of at most 90 degrees from one of the sides.* Take the half-plane of this side, with the foot of the perpendicular from `x` as tip.
* *`β > 180°`, and `x` is at more than 90 degrees from both sides.* Take the half-plane whose tip is the tip of `W` and whose axis goes through `x`.

*What the rest of their proof does with it.* The path of a particle is compared with a path in the wedge of its point `x` that starts again from the tip whenever it reaches a side of this wedge. When the particle itself reaches a side of its wedge, or is reborn, the wedge of its new place is taken. As `p > 1`, the wedges are convex, and so the particle can be on a side of its wedge only at times at which the comparison path is at the tip. The wedges lie in `W` completely, so the same is true of the wall of `W`, and the comparison never has to stop. These times form the range of a stable subordinator of index `p/2`, and for the three particles these sets are independent. By a theorem of Hawkes, used there, three such sets have no common point after the start if `3p/2 - 2 < 0`, so if `p < 4/3`. Limits of such times from the left have to be counted too, because `τ` is a limit of deaths. They add only countably many points to each set, and the other two sets almost surely miss them. But at the time `τ` all three particles would be at the tip of `W`. ∎

## 2. The gain as an integral

For one path let

`M(u) = E[B; T > u]`,  `Q(u) = E[B²; T > u]`.

The indices `y`, `z` name the start. Put `w(F) = c + (1-3c) F`.

**(2.1)** `gain = I(y,z) + I(z,y) + a [ (b_y - b_z)² + q_y + q_z ] + μ J`, where

`I(y,z) = ∫ dF_z { M_y [w(F_y) + w(F_z) - (1-2c)] + M_z w(F_y) - c b_y - a [ Q_y S_z + S_y Q_z - 2 M_y M_z + Q_y S_y - M_y² ] }`,

`J = ½ ∫ F_y F_z ½(S_y + S_z) du/u - ½ ∫_0^∞ dx/(e^x - 1) { ∫ dF_z [½ D_y² + D_y D_z] + ∫ dF_y [½ D_z² + D_y D_z] }`, with `D(u,x) = F(u e^x) - F(u)`.

*Proof.* After the next death the two survivors go on independently. So the next value of `F` is the same mean, taken over the two longest of three independent paths, with `T_1` replaced by `T_1 - T_3`, where `T_3` is the time of the next death. The three paths start at `y, y, z` or at `y, z, z`, each with chance 1/2.

* *The longest.* The mean of `B_1` over `m` independent paths is `Σ_i ∫ M_i d(Π_(j≠i) F_j)`. For two paths and for the mean over both triples this gives as the difference `∫ dF_z [ M_y (F_y + F_z - 1) + M_z F_y ]` plus the same with `y` and `z` exchanged.
* *The sum of both.* The mean of `B_1 + B_2` over three paths is `Σ_k ∫ dF_k (M_i S_j + M_j S_i)`, where `i`, `j` are the two others. For two paths it is `b_y + b_z`. As `B_1 + c(B_2 - B_1) = (1-2c) B_1 + c (B_1 + B_2)`, both together give the terms with `w` and `c b`.
* *The square.* For two paths `E (B_1 - B_2)² = (b_y - b_z)² + q_y + q_z`. For three it is `Σ_k ∫ dF_k (Q_i S_j + S_i Q_j - 2 M_i M_j)`.
* *The time.* `E log T_1` grows by `∫ F_y F_z ½(S_y + S_z) du/u`. From this one has to subtract `E log( T_1/(T_1 - T_3) )`. If `s = log(T_1/T_3)`, this logarithm is `∫_s^∞ dx/(e^x - 1)`, and `P(s ≤ x) = Σ_k E[D_i(T_k,x) D_j(T_k,x)]`. ∎

## 3. Bounds on a box

A *box* is a set of states: the gaps of `y` and `z` in small intervals, `l = b_y - b_z` in a small interval, and `α` in `[α_0, α_1]`. As the order of `y` and `z` is free, `l ≥ 0` is enough. Time is cut into cells. On each cell and for the whole box the functions in (2.1) are replaced by bounds.

**(3.1) Monotone.** For a start at radius 1, `S` and `Q` grow with the gap and with the opening and fall with time. In the clock `A` the chance to be alive depends on the gap and on `s/α²` only, grows with the gap and falls with `s/α²`. The same is true of the mean of `θ(α-θ)/α²` while alive. And `Q(u) = E[log² r_u + θ_u(α-θ_u); T > u]`.

**(3.2) `M` changes little.** For two starts or openings or times in this order, `|change of M| ≤ (change of S · change of Q)^(1/2)`, by Cauchy and Schwarz on the event that one path is alive and the other is not. For several steps in the same direction the same holds with the total changes. So on a box `M` lies between bounds that are computed from two corners.

**(3.3) Another radius.** From radius `e^(-l)` the three functions at time `u` are `S`, `M - l S`, `Q - 2l M + l² S`, all taken at time `u e^(2l)` for radius 1.

**(3.4) Integrals.** If `G ≥ G_i` on the cell `i`, then `∫ G dF ≥ Σ_i (G_(i-1) - G_i) F(t_i) + (last G_i)`, with the lower bound of `F(t_i)` where `G_(i-1) > G_i` and the upper bound elsewhere. The first cell begins at time 0. An integral of a monotone function `φ` of one path against `dF` of the other is bounded in the same way.

**(3.5) `D(u,x) ≤ 0.484 x`.** The flux of the path through one side is at most that of the half-plane, so `u F'(u) ≤ 2 sup_d d (2πu)^(-1/2) exp(-d²/(2u)) = 2 e^(-1/2) (2π)^(-1/2) < 0.484`. It is used in `J` for small `x`; for larger `x` the table is used.

**(3.6) `l` as one variable.** With (3.3), and with the laws at the shifted times held fixed, the gain without `μJ` is a polynomial `A_0 + A_1 l + A_2 l²`, where

`A_1 = (1-3c)(P_2 - A)/2 + c(½ - π) + 2a ∫ (S_y M_z - M_y S_z) d(F_y + F_z)`,  `A_2 = a (P_2 + R_2)/2`.

Here `π = P(T_z > T_y)`, `P_2` is the chance that two copies of `z` both outlive `y`, `R_2` that two copies of `y` both outlive `z`, and `A` that `z` outlives two copies of `y`. The program bounds `A_0`, `A_1` and `A_2` from below for all laws inside the bounds of the box (for `l < 0`, which occurs only in parts B and W of section 4, `A_1` from above), and takes the smallest value of `A_0 + A_1 l + A_2 l²` over the interval of `l`. It also computes the bound in which every term takes its own worst `l`. The larger of the two counts.

## 4. All states

`ε = 2·10^(-4)`.

**A. Both gaps at least `ε`, `0 ≤ l ≤ l_max`.** Boxes as in section 3. A box that is not proved is cut into smaller ones.

**B. The gap of `y` is at most `ε`, every `l`.** Take the radius of `z` as unit of length and let `d` be the distance of `y` from its side. Let `R_0 = 0.999 sin α_0` for `α_0 < 90` degrees and `0.999` else. A half disc of radius `R_0 r_y` around the foot of `y` fits into the wedge. So with radius 1 for `y`:

* `|S_y(u) - erf(d/(2u)^(1/2))| ≤ e = 4d/(π R_0)`, since `(4/π) arctan(d/R_0)` is the chance to leave the half disc through the arc. For `α ≤ 180` degrees `S_y ≤ erf`.
* `|M_y| ≤ m`. If the path leaves inside the half disc of radius `R_0/2`, then `E|B| ≤ (d/π) log(1 + R_0²/(4d²)) / (1 - R_0/2)`. It leaves this half disc first with chance at most `8d/(π R_0)`, and then Cauchy and Schwarz with `E B² ≤ α² ε` are used. A term `d²` covers the logarithm of the cosine of the gap.
* `0 ≤ Q_y ≤ α² ε`.

These bounds do not depend on `r_y`. So the polynomial of (3.6) is a bound for every `l`, of both signs, and the program takes its smallest value over all `l ≥ log(d/sin(εα))`. Boxes are in the gap of `z` and in `log d`, with one box for `d` down to 0 and one for `d` up to infinity. For the second one `z` is dead long before `y`, and `J` has one lower bound for all.

**W. Both gaps at most `ε`.** Then only the ratio of the two distances from the sides counts, and both paths have the bounds of B.

**C. `l ≥ l_max`, by hand.** Let `k = α/2`, `q = α²/4`. Then

`gain ≥ a l²/3 - ((1-3c)/8 + c/2 + 8ak) l - (4k + 6aq + 4ak² + μ)`.

*Reasons.* With `v = S_z` as variable and `g(v) = 1 - S_y`, a falling function, the chance that the two last ones come from the same particle is `1/3 + ½ ∫ (g - (1-v))² dv ≥ 1/3`. With `G = ∫ g`, from `0 ≤ g ≤ 1` we get `∫ v g ≥ ½ G²` and `∫ g² ≤ G`. So `(P_2 - A)/2 = ∫ v g - ½ ∫ g² ≥ (G² - G)/2 ≥ -1/8`, and the slope of the part without `a` is at least `-(1-3c)/8 - c/2`. The means of `|B - b|` are at most `(3q)^(1/2)` for the last of three and `(2q)^(1/2)` for the last of two. And the second integral in `J` is at most `∫_0^∞ min(1, 0.968 x) dx/(e^x - 1) < 2`. `l_max` is the larger root of the right side.

## 5. The tables

The program needs `S`, `M`, `Q` for a start at radius 1, for 577 gaps, at the times `e^(k/100)`, at both ends of every interval of openings.

**Series.** Let `ν = kπ/α` for odd `k` and `x = 1/(2u)`. Then `S = Σ_k (4/(kπ)) sin(kπg) R_0`, `M` is the same with `R_1`, and `Q` with `R_2 + 2α²/(kπ)² R_0`, where

`R_j = Σ_n t_n w_j`,  `t_n = Γ(ν/2+1+n)/Γ(ν+1+n) · x^(n+ν/2) e^(-x)/n!`,  `w_0 = 1`, `w_1 = (ψ - log x)/2`, `w_2 = w_1² + ψ'/4`, with `ψ`, `ψ'` at `ν/2+1+n`.

**Small times.** The side is taken as a line, and `log|1+w|` and its square are expanded up to `w^5`. The rest of the expansion and the other side are bounded.

**Errors.** `tables.py` computes in ball arithmetic (Arb, 80 bits), so every sum comes with a bound for its error. The rests of the series are bounded in the head of the program. Every number in every table has a proved error below `10^(-8)`; the program stops otherwise. The box program adds `10^(-8)` to every bound that it takes from a table.

## 6. Rounding in the box program

The box program computes in double precision and accepts a box only if the bound is above `10^(-6)`.

* *Table noise in (3.4).* The bounds of `S` need not be monotone in time, since each entry has its own error. Let `φ'` be `φ` at the true value in the corner, which is monotone. Then `0 ≤ φ' - φ_used ≤ 4·10^(-8)`, and an upward step of the other table is at most `2·10^(-8)`. So `φ'` in place of `φ_used` costs at most `9000 · 8·10^(-16) < 10^(-11)`.
* *Sums.* A sum has at most 9000 terms. In an accepted box its partial sums stay between `-9 G` and `3 G`, where `G` is the largest `|G_i|`. So its rounding error is at most `9000 · 15 · 1.2·10^(-16) · G`. With the constants used `l ≤ 42` and `G ≤ 300`, so this is below `10^(-8)`. The terms in `J` are at least 0 and add up to at most 7 at each time, so the error there is below `10^(-9)`.
* *`l` as one variable.* In (3.6) the errors of `A_1` and `A_2` are multiplied by `l` and `l²`. By part C only `|l| ≤ 42` matters, in the parts B and W too, and `a ≤ 0.1`. So this adds less than `5·10^(-9)`.
* *Functions of the C library.* We take `exp`, `log`, `expm1`, `erf`, `sin`, `sqrt` as right up to a few units in the last place. The proved errors of all 244 tables are below `3.2·10^(-10)`, so more than `9.6·10^(-9)` of the added `10^(-8)` is left for this.

## 7. The run

The program proved that the gain is positive in every state, for every opening from 15 to 135 degrees, both included. No range and no box was left unproved.

| openings, degrees | ranges | boxes in part A |
|---|---|---|
| 15 to 20 | 91 | 163 671 124 |
| 20 to 30 | 71 | 114 267 300 |
| 30 to 45 | 40 | 51 452 216 |
| 45 to 90 | 33 | 23 719 164 |
| 90 to 135 | 8 | 1 898 128 |

These are 243 ranges, which join without a gap, and 244 tables, one for each end point. The computing time for the boxes was 13.5 hours on one core, spread over 24 cores. (A range is counted at its lower end.)

**Two runs.** 242 of the ranges are from the main run (`run.log`). It used a version of `widec.c` with one wrong line: `R_0` of part B was `0.999` in place of `0.999 sin α_0` if the range ends at exactly 90 degrees. Only the range from 84.875 to 90 degrees ends there. It was proved again with the corrected program (`run90.log`), and only this second proof counts. In all other ranges both versions compute the same. `widec.c` in the folder is the corrected version. `run.py` and `run.sh` were changed too: they can now take a part of the openings, and keep the tables in another place. The test that decides whether a range is proved is the same.

The constants `c`, `a`, `μ` are the same within one interval of openings. They are interpolated between these values:

| degrees | c | a | μ |
|---|---|---|---|
| 15 | 0.0375 | 0.0565 | 0.0356 |
| 20 | 0.0336 | 0.0437 | 0.0550 |
| 30 | 0.0331 | 0.0281 | 0.1127 |
| 45 | 0.0331 | 0.0163 | 0.2341 |
| 60 | 0 | 0.0207 | 0.4376 |
| 75 | 0 | 0.03 | 0.8 |
| 90 | 0 | 0.05 | 1.2 |
| 120 | 0 | 0.1 | 2 |
| 180 | 0 | 0.1 | 4 |
