---
rg: 2
id: op-squarepeg-two-scales-proof
kind: route
title: The fourth corner of a square with two corners on the laps runs along a nearly straight line past the point and has to cross the winding
target: op-squarepeg-two-scales
requires: []
---
Rotate so that `psi = 0`. For `|a|, |b| <= eta` let `z_1 = rho_1(pi/4 + a) e^{i(pi/4 + a)}` on `lam_1` and `z_3 = rho_3(-pi/4 + b) e^{i(-pi/4 + b)}` on `lam_3`, and

`z_0 = (z_1 + z_3)/2 + i (z_1 - z_3)/2`, `z_2 = (z_1 + z_3)/2 - i (z_1 - z_3)/2`.

Then `z_0, z_1, z_2, z_3` are the corners of a square in this order. Put `t = (a - b)/2`, `s = (a + b)/2`. Since `(1 + i)/2 = e^{i pi/4}/sqrt(2)`, we get `z_0 = (i/sqrt 2)(rho_1 e^{ia} - rho_3 e^{ib})` and `z_2 = (1/sqrt 2)(rho_1 e^{ia} + rho_3 e^{ib})`, hence

(1) `z_0 = e^{is} ( -sqrt(2) r sin t + i (r_1 - r_3) cos t / sqrt 2 ) + e_0`, `|e_0| <= sqrt(2) h`;

(2) `z_2 = e^{is} ( sqrt(2) r cos t + i (r_1 - r_3) sin t / sqrt 2 ) + e_2`, `|e_2| <= sqrt(2) h`.

We use the rectangle `Q = {(t, s) : |t| <= eta/2, |s| <= eta/2}`; there `|a|, |b| <= eta`. Note `h <= delta/4 <= eta r/8` and `|r_1 - r_3|/sqrt 2 <= q delta < delta <= eta r/2`.

**Step 1: a connected set on which `z_2` is on `lam_2`.** By (2), `|z_2|` lies between `sqrt(2) r cos(eta/2) - sqrt(2) h` and `sqrt(2) r + sqrt(2) h`, so between the radii of the two circles for `lam_2`. For `s = eta/2` the argument of `z_2` differs from `eta/2` by less than `eta/4`: the second term in (2) turns it by at most `(eta r/2) sin(eta/2)/(sqrt(2) r cos(eta/2)) < 0.1 eta`, and `e_2` by at most `arcsin(h/(r cos(eta/2))) < 0.14 eta`. So `arg z_2 > eta/4` for `s = eta/2`, and likewise `arg z_2 < -eta/4` for `s = -eta/2`.

Let `E` be the closed set of all points of `Q` with `z_2` on `lam_2`. *`E` has a component `Gamma` that meets both sides `t = -eta/2` and `t = eta/2` of `Q`.* Otherwise there is a path in `Q` outside `E` from the side `s = -eta/2` to the side `s = eta/2`. Along it `z_2` runs in the ring between the two circles, from `arg < -eta/4` to `arg > eta/4`, with `|arg| < 1`, and does not meet `lam_2`. In the coordinates `(arg z, |z|)` prolong this path at both ends at constant `|z|` to `arg = -1` and `arg = 1`; this does not meet `lam_2` either, as
`lam_2` lies in `|arg| <= eta/4`. So in a rectangle a connected set that joins two opposite sides does not meet a path that joins the other two. Contradiction.

**Step 2: where `z_0` runs.** By (1), `e^{-is} z_0` is at a distance at most `sqrt(2) h` from the horizontal line at the height `(r_1 - r_3) cos t/sqrt 2`, whose modulus is at most `q delta`. As `q delta + sqrt(2) h <= (q + 0.36 (1-q)) delta`, a point `z_0` with `|z_0| >= delta` lies in one of the two sectors

`S_+ = {|arg z| <= omega}`, `S_- = {|arg(-z)| <= omega}`, `omega = eta/2 + arcsin(q + 0.36(1-q))`.

Since `arccos(1 - x) >= sqrt(2x)`, `arcsin(1 - 0.64(1-q)) <= pi/2 - 1.13 sqrt(1-q) <= pi/2 - 1.13 eta`. So `omega < pi/2`, and the two sectors are disjoint. For `t = -eta/2` the real part of `e^{-is} z_0` is at least `sqrt(2) r sin(eta/2) - sqrt(2) h >= 0.69 eta r - 0.18 eta r > eta r/2 >= eps`. So `z_0` is in `S_+` and `|z_0| > eps`. For `t = eta/2`, `z_0` is in `S_-` and `|z_0| > eps`.

**Step 3: `z_0` meets `lam_0`.** Suppose `z_0` is not on `lam_0` for any point of `Gamma`. Lift `lam_0` to the plane with coordinates `(arg z, log|z|)`; let `A` be the angle at its end on `|z| = eps` and `B` the angle at its end on `|z| = delta`. Then `|A - B| >= 3 pi`; let `A < B`, the other case is symmetric. As `2 omega < pi`, there is an integer `k` such that the interval `I = [2 pi k - omega, 2 pi k + omega]` lies in the open interval `(A, B)`: an interval of length `3 pi` contains an interval `[A', A' + 2 pi]` with `A' - omega > A` and `A' + 2 pi + omega < B`, and `2 pi k` can be chosen in it. Add to the lifted arc
the vertical half line from its upper end upwards and the one from its lower end downwards. This is a closed set `X`, a simple line that goes to infinity at both ends, and it separates the plane into a left side and a right side. The points over `log|z| >= log eps` with angle greater than `A` are on the right side, those over `log|z| <= log delta` with angle less than `B` on the left side; here we use that the arc touches these two levels only in its ends.

Let `P` be the set of the points of `Gamma` for which `|z_0| >= delta`, `z_0` is in `S_+`, and the lift of `z_0` with angle in `I` is on the right side of `X`.

- *`P` is not empty:* it contains the points of `Gamma` with `t = -eta/2`, since `|z_0| > eps` there and the angle is greater than `A`.
- *`P` is not all of `Gamma`:* at the points with `t = eta/2`, `z_0` is in `S_-`.
- *`P` is open in `Gamma`:* if `|z_0| = delta`, the lift has an angle less than `B`, so it is on the left side. So `|z_0| > delta` on `P`, and near a point of `P` we still have `|z_0| > delta`, `z_0` in `S_+` (the sectors are closed and disjoint) and the lift on the right side, which is open.
- *`P` is closed:* at a limit point `|z_0| >= delta`, `z_0` is in `S_+`, and the lift is on the right side or on `X`. It is not on the lifted arc by assumption, and not on the half lines, since its angle is in `I` and so different from `A` and `B`.

This contradicts the connectedness of `Gamma`. So for some point of `Gamma` the corner `z_0` is on `lam_0`, while `z_1`, `z_2`, `z_3` are on `lam_1`, `lam_2`, `lam_3`. The side is positive, since `|z_0| <= eps <= r/4` and `|z_1| >= r_1 - h > r/2`. QED.
