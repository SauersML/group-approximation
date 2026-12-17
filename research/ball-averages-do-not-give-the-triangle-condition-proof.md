---
rg: 2
id: ball-averages-do-not-give-the-triangle-condition-proof
kind: route
title: "Average products of radial powers over all partitions of the coordinates into blocks whose size does not divide d"
target: ball-averages-do-not-give-the-triangle-condition
requires: []
---

Choose b with 2 <= b < d that does not divide d (b = d-1 always works; b = 2 for d = 7 and 9, b = 3 for d = 8 and 10). Let s be slightly below 2b/3 and not an integer. Write J(u) = (1+|u|^2)^(1/2). For a partition pi of the coordinates {1,...,d} into blocks of size at most b
let F_pi(x) = product over the blocks B of J(x_B)^(-s), where x_B are the coordinates of x in B. Let f be the mean of F_pi over all these partitions.

*Symmetry and monotonicity* are clear, and f(0) = 1, 0 < f <= 1.

*Positive type.* J(u)^(-s) = (1/Gamma(s/2)) * integral over t > 0 of t^(s/2-1) e^(-t) e^(-t|u|^2) dt is a mixture of Gaussians, so it is of positive type. Products and means keep this.

*Harris up to a constant: f(x+y) >= c f(x) f(y).* Let pi and pi' be the partitions with the largest F_pi(x) and F_pi'(y), so f(x) f(y) <= F_pi(x) F_pi'(y). Give each block B of pi the size J(x_B) and each block B' of pi' the size J(y_B').
Put every coordinate i into the larger one of the two blocks that contain it. The nonempty groups G that arise are parts of different blocks, have at most b elements, and form a partition pi''. For i in G both |x_i| and |y_i| are at most the size w_G of the block of G,
so J((x+y)_G) <= (1+2b) w_G. All sizes are at least 1, so the product of the w_G is at most the product of the sizes of all blocks of pi and pi'. Hence F_pi''(x+y) >= (1+2b)^(-sd) F_pi(x) F_pi'(y), and f(x+y) >= F_pi''(x+y)/N, N the number of partitions.

*Harris exactly.* Let h = c f outside 0 and h(0) = 1, with c <= 1. This is c f + (1-c) 1_{0}, so it is of positive type. For x, y, x+y all different from 0: h(x+y) = c f(x+y) >= c^2 f(x) f(y) = h(x) h(y). The other cases are trivial.

*Average.* sum over |x| <= r of F_pi(x) <= C r^(e(pi)), e(pi) = sum over blocks of max(|B| - s, 0). At s = 2b/3 each term is at most |B|/3, with equality only for |B| = b. Not all blocks can have b elements, because b does not divide d. So e(pi) < d/3 for all pi at s = 2b/3,
and, there being finitely many pi, also for s slightly below. Take a to be the largest e(pi).

*Triangle.* For x, y in the plane of the first b coordinates f(x) >= J(x)^(-s)/N. The sum over these x, y with |x|, |y| <= r is at least c' r^(2b-3s), which tends to infinity since s < 2b/3. QED

**Example, d = 7:** b = 2 and 11/9 < s < 4/3. For s = 1.3 the ball sums grow like r^2.1, below r^(7/3), and the triangle diverges like r^0.1 in every coordinate plane.
