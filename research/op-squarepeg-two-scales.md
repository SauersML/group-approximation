---
rg: 2
id: op-squarepeg-two-scales
kind: claim
title: Two pieces of laps near a circle, a crossing further out and a winding inside force a square
---
**Setting.** All angles are taken about the point `0`. Let `0 < q < 1`, `0 < eta <= min(1/2, sqrt(1-q))`, `r > 0`, `0 < delta < eps <= eta r/2`, `0 <= h <= (1-q) delta/4`, and let `psi` be an angle. Let `J` be any plane set that contains the following four pieces.

- *Two pieces of laps.* `lam_1 = {rho_1(t) e^{it} : |t - psi - pi/4| <= eta}` and `lam_3 = {rho_3(t) e^{it} : |t - psi + pi/4| <= eta}` with continuous `rho_1, rho_3`, `|rho_1 - r_1| <= h`, `|rho_3 - r_3| <= h`, where `r = (r_1 + r_3)/2` and `|r_1 - r_3| <= sqrt(2) q delta`.
- *A crossing further out.* A compact connected set `lam_2` in the sector `|arg z - psi| <= eta/4` that joins the circles of radius `sqrt(2) r (1 - eta^2/8) - sqrt(2) h` and `sqrt(2) r + sqrt(2) h` inside the ring between them.
- *A winding inside.* An arc `lam_0` that joins the circles `|z| = eps` and `|z| = delta`, runs between them apart from its ends, and along which the angle changes by at least `3 pi` in total (end minus beginning, in modulus).

**Statement.** There is a square with corners in order on `lam_0, lam_1, lam_2, lam_3`. So `J` contains a square.

**How much this says.** It is an elementary lemma. If two opposite corners of a square are on one circle about `0`, the other diagonal is on a line through `0`; so a corner near `0` can be moved along a line through `0`, and it meets everything that winds round `0`. The lemma is the stable form of this. We have no example yet in which it finds a square that is not visible in a simpler way.

**What it means for a counterexample.** Take a curve without squares that has two pieces of laps within `O(g)` of a circle `|z| = r` about the point, 45 degrees on both sides of a direction in which the curve crosses the circle of radius `sqrt(2) r` nearly radially. Then between the scales `g` and `r`, up to constant factors at both ends, it has no arc that joins two circles about the point while its angle changes by `3 pi` or more. So the tighter the laps at one scale, the smaller everything that winds inside them.

**Relation to the literature (2026-12-16).** We did not search for this lemma separately and claim no novelty. V. Jandhyala, https://doi.org/10.5281/zenodo.25166552, version 2 (not refereed), Theorem 1.13, is much stronger for arms that cross each small circle once, whose turning is bounded by a power and which are not Liouville regular: it gives rectangles of every shape near the point.
