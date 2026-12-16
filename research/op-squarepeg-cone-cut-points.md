---
rg: 2
id: op-squarepeg-cone-cut-points
kind: claim
title: A Jordan curve with finitely many wild points, each with two different tangent rays and cone cuts, inscribes a square
---
**Setting.** `J: T = R/Z -> C` is a Jordan curve, `B` its wild set (the parameters at which `J` is not locally monotone), `i_J` the index of
`op-squarepeg-local-index-of-wild-set`. Cyclic squares and their sizes are as in `op-squarepeg-mod2-count-lemma`.

Let `t0` be an isolated point of `B` and `x = J(t0)`. We say that `t0` is a *cone cut point* if the following holds.

- *Tangent rays.* The limits `u_+` of `(J(t) - x)/|J(t) - x|` for `t -> t0` from the right and `u_-` for `t -> t0` from the left exist, and `u_+ != u_-`.
- *Cuts on the right.* There are `t1 > t0` and parameters `s_k > t0`, `s_k -> t0`, and for each `k` an open convex cone `K_k` with apex `0` and opening angle `90` degrees
  such that `J(s_k) - x` is in `K_k` and `J(t) - J(s_k)` is in `K_k` for `s_k < t <= t1`.
- *Cuts on the left.* The same for `t < t0`, with other parameters and cones.

In words: from the cut point `J(s_k)` on, the arm that leads away from `x` stays in a quarter plane with corner at the cut point, and `x` lies in the opposite quarter plane.

**Statement.**
1. If `t0` is a cone cut point and `J` has no cyclic square of size `<= e0` for some `e0 > 0`, then `i_J({t0}) = 0`.
2. If `B` is finite and each of its points is a cone cut point, then `J` inscribes a square, even a cyclic one.

**Remarks.** Between two cuts the arm is arbitrary as long as it is locally monotone, stays close to the ray and stays in the quarter planes of the cuts nearer to `x`. They may consist of smaller and smaller beads in each of which the
arm winds many times inwards and outwards round a centre, so that the length is infinite; no bound on length, variation or swept area is assumed. A side of `t0` on which `J` is `C^1` up to `t0` with non-zero
derivative always has cuts. The condition `u_+ != u_-` is used: for two arms that leave `x` in the same direction the proof says nothing. A spiral point has no tangent rays, and there the conclusion can fail
(`op-squarepeg-spiral-loses-odd-count`).
