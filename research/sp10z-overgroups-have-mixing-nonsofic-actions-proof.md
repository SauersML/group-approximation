---
rg: 2
id: sp10z-overgroups-have-mixing-nonsofic-actions-proof
kind: route
title: Apply the general implication to the nonsofic Deligne quotients and write the section action in coordinates
target: sp10z-overgroups-have-mixing-nonsofic-actions
requires:
  - nonsofic-finite-extension-gives-mixing-action
  - op-finite-extension-sofic-iff-section-action-sofic
  - thom-deligne-extensions-nonsofic-in-genus-at-least-5
---

**The input** is item 2 of `thom-deligne-extensions-nonsofic-in-genus-at-least-5`. Thom, https://arxiv.org/abs/2612.24298, Remark after Corollary C: *for `g >= 5` and every `m >= 3`, the quotient `E_g/mZ` is also non-sofic*, where `Z` is the infinite cyclic kernel of `E_g -> Sp(2g,Z)`. So `W = E_g/mC` is a countably infinite nonsofic group with the central subgroup `N = C/mC` of order `m >= 3`, and `W/N = Q = Sp(2g,Z)`.

**Item 1.** For groups containing `Sp(2g,Z)` apply `nonsofic-finite-extension-gives-mixing-action`, items 3 and 4, to `W` and `N`. For groups containing `PSp(2g,Z)` apply it to `W` and the inverse image of the centre `{1,-1}` of `Sp(2g,Z)`, a normal subgroup of order `2m` with quotient `PSp(2g,Z)`. `Sp(10,Z)` is a subgroup of `SL(10,Z)`, which is a subgroup of `SL(d,Z)` for `d >= 10` through the first ten coordinates.

**Item 2.** Let `t(q)` be the chosen lift of `q` and `t(h) t(q) = c(h,q) t(hq)`, with `N` written as `Z/m`. A point of the space `Omega` of `nonsofic-finite-extension-gives-mixing-action` is `s(q) = f(q) t(q)` with a unique function `f : Q -> Z/m`, and the product measure becomes the Haar measure of `(Z/m)^Q`. As `N` is central,

`(t(h).s)(hq) = t(h) f(q) t(q) = (f(q) + c(h,q)) t(hq)`.

So `t(h)` sends `f` to the function `q -> f(h^(-1)q) + c(h, h^(-1)q)`. An element of `N` adds a constant to `f`. So `Omega/N = K`, and the section action of `Q` is the action in item 2. Its linear part is the shift `f -> f(h^(-1).)`, a continuous automorphism of `K`, so `Q` acts by affine transformations. By `nonsofic-finite-extension-gives-mixing-action`, items 1 and 2, it is essentially free, mixing of all orders and not sofic; by item 4 it is not sofic in the sense of Paunescu either.

For `c = 0` the same computation gives the section action for the group `Q x Z/m`. This group is residually finite, so it is sofic, and its section action is sofic by `op-finite-extension-sofic-iff-section-action-sofic`, item 1, from (a) to (b). For Paunescu's definition: the map from `(Z/m)^Q` to `K` makes this action a factor of a Bernoulli shift of `Q`, Bernoulli shifts of sofic groups are sofic in his sense (Section 2 of his paper), and an embedding of the crossed product restricts to factors. QED
