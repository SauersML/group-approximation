---
rg: 2
id: complete-crouzeix-inequality-from-the-general-theorem
kind: route
title: "Matrices are operators on a finite-dimensional Hilbert space"
target: complete-crouzeix-inequality
requires:
  - complete-crouzeix-theorem-holds
---
Take the Hilbert space `C^n` in `complete-crouzeix-theorem-holds`. The numerical range of a matrix is compact, as the image of the unit sphere under a continuous map, so the
supremum there is a maximum. This is the inequality.

The constant cannot be smaller than two for matrices either. Let `A` be the `2 x 2` matrix with `1` in the upper right corner and zeros elsewhere, and `p(z) = z`. Then `||A|| = 1`. For a unit
vector `u = (u_1, u_2)` the number `<Au, u>` has absolute value `|u_1| |u_2| <= 1/2`, with equality for `u = (1, 1)/sqrt(2)`, so the maximum of `|p|` on the numerical range is `1/2`. QED.
