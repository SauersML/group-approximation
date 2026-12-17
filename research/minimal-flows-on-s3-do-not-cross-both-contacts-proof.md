---
rg: 2
id: minimal-flows-on-s3-do-not-cross-both-contacts-proof
kind: route
title: "Average the flow to a smooth volume-preserving one, thicken it to a filling of both contact spheres, and compare the two standard structures as plane fields"
target: minimal-flows-on-s3-do-not-cross-both-contacts
requires: []
---

Suppose that `X` is transverse to a positive contact structure `x_+` and to a negative one `x_-`. Both are oriented so that `X` crosses them in the positive direction.

**1. A smooth volume-preserving field near `X`.** Let `m` be an invariant probability measure. Its support is closed and invariant, so it is all of `S^3`. For a smooth 1-form `a` let `c(a) = int a(X) dm`. As `m` is invariant, `c(dg) = 0` for every function `g`. Take the mean of the images of `c` under the rotations of `S^3` that lie near the identity, with a smooth density that is positive there. The result is given by a smooth closed 2-form `w = i_Y vol`, where `vol` is the round volume. `Y(x)` is a positive mean of vectors that are images of vectors of `X` at nearby points under small rotations. They all lie near `X(x)`, and `Y(x)` is not 0, because `m` gives every open set positive measure. So if the rotations are small enough, `Y` is smooth, preserves the volume, has no zeros and is transverse to `x_+` and `x_-`, in the positive direction.

**2. A filling with two ends.** Let `a` be a smooth 1-form with `a(Y) = 1`. On `[-1,1] x S^3` put `O = w + e d(ta) = w + e dt ^ a + e t da`. Then

    O ^ O = 2e dt ^ ( a ^ w + e t a ^ da ) > 0   for small e > 0,

since `a ^ w = vol`. On `x_+` and on `x_-` the form `w` is positive, because `Y` crosses both in the positive direction. So for small `e` the form `O` is positive on `x_+` at the upper end and, with the orientation of the boundary, on `x_-` at the lower end. There `S^3` carries the opposite orientation, for which `x_-` is a positive contact structure. So this is a weak symplectic filling of `(S^3, x_+)` together with `(-S^3, x_-)`.

**3. Both are standard.** Contact structures on the boundary of a weak filling are tight (Gromov, Eliashberg). On the three-sphere there is only one tight positive structure up to isotopy (Eliashberg). So `x_+` is isotopic to the standard contact structure, and `x_-` to its mirror image.

**4. But these two are not homotopic.** `x_+` and `x_-` are both transverse to `Y` in the positive direction, so both are homotopic, as oriented plane fields, to the normal planes of `Y`. The standard structure and its mirror image are the normal planes of a left-invariant and of a right-invariant field on the unit quaternions. In the frame of left-invariant fields the first is a constant map from `S^3` to `S^2`, and the second is `x -> x^(-1) i x`, which is the Hopf map up to sign. These maps are not homotopic. Contradiction. QED
