---
rg: 2
id: pinned-norms-let-points-move-freely-proof
kind: route
title: "Glue copies of the space along a tree of lines; on the way between two points the squares of the coordinates on these lines cancel"
target: pinned-norms-let-points-move-freely
requires: []
---

Notation as in the claim.

**The complement of a point.** For `x` in `V` with `n(x) = 1` the form `U_x - L_x >= 0` vanishes at `x`. So the linear functionals `U_x(x, .)` and `L_x(x, .)` agree. Their kernel `V_x` is a complement of `Rx`, orthogonal to `x` for both forms.

**The space.** Take the Bass-Serre tree of `G * <t>` as an extension with the stable letter `t` and trivial edge groups. Put a copy `gE` of `E` at the vertex `gG`, and glue the point `gtx` of `gtE` to the point `gx'` of `gE`. So neighbouring copies share one line. Let `E_1` be the union of all copies, that is, the amalgam along this tree. With the complements `V_x` and `V_x'` there is a projection `P_a` of `E_1` onto the copy at each vertex `a`: everything behind a line `r` of this copy goes to `r`. For a line `r` let `c_r` be the coordinate on `r`; it is the same from both sides.

**The forms.** Let `y` in `V` belong to the copy at the vertex `a`, and write `U^b, L^b` for the forms of the copy at `b`. For `b` different from `a` let `r(b)` be the line of the copy at `b` that points towards `a`. Put

    U_y(z) = U^a_y(P_a z) + sum over b != a of ( U^b_(r(b))(P_b z) - c_(r(b))(z)^2 ),

and define `L_y` in the same way with `L` in place of `U`. Each term of the sum is the form of the part of `P_b z` in the complement of `r(b)`. So all terms are at least 0, and `U_y <= K L_y` holds term by term. For `z = y` the sum is 0, so `U_y(y) = L_y(y) = n(y)^2`. If `y` lies on a line shared by two neighbouring copies, both give the same form. The copies that contain `y` form a connected part of the tree, so all of them give the same one. (Many copies can share one line, namely when some elements of `G` fix `x` or `x'`. On a path two lines `r_i` and `r_(i+1)` can then be the same; the comparison below allows this.) On `E` the forms of the points of `V` are the old ones.

**The comparison `L_y <= U_y'`.** Let `y` be at the vertex `a_0` and `y'` at `a_m`, with the lines `r_1, ..., r_m` on the path between them. In `L_y` the line at `a_i` that points towards `a_0` is `r_i`, for `i = 1, ..., m`. In `U_y'` the line at `a_i` that points towards `a_m` is `r_(i+1)`, for `i = 0, ..., m-1`. So the squares of the coordinates on `r_1, ..., r_m` occur once in both sums, with the same sign, and cancel. What remains is compared vertex by vertex, each time in the old system:

- at `a_0`: `L_y <= U_(r_1)`;
- at `a_i`, `0 < i < m`: `L_(r_i) <= U_(r_(i+1))`;
- at `a_m`: `L_(r_m) <= U_y'`;
- at every other vertex both sums use the same line `r`, and `L_r <= U_r`.

**The group.** The construction uses no choices, so `G_1` permutes the copies and the forms. By the gluing `tx = x'`. For several pairs take one stable letter for each. QED
