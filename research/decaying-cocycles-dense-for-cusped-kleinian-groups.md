---
rg: 2
id: decaying-cocycles-dense-for-cusped-kleinian-groups
kind: claim
title: A geometrically finite Kleinian group with rank two cusps and limit set not the sphere has densely many exponentially decaying l2-cocycles
distinct_from:
  kleinian-factor-absorbs-iff-limit-set-not-sphere: that treats groups without parabolic elements; this is the statement about cocycles that is needed when there are cusps.
---

A function on the closed ball can be made constant near every cusp at an
arbitrarily small cost in energy, provided the limit set is not the whole sphere.
There are infinitely many cusps and they are dense in the limit set, so this is not obvious:
a Lipschitz function on a circle that is constant near every rational point, on
intervals of length comparable to `1/q^2` around `p/q`, is constant. What saves the statement
is that one may lose a little regularity: Hoelder functions with exponent close to 1
still have finite energy, because the critical exponent is below 2.

**Setting.** `A` is a torsion-free nonelementary geometrically finite discrete group of orientation
preserving isometries of `H^3`. Its limit set is not the whole sphere, and all its
maximal parabolic subgroups have rank two. `P_1, ..., P_k` (`k >= 0`) represent their conjugacy
classes. `Z^1(A; P)` is the space of real cocycles `c : A -> l^2(A)` such that
`c(p) = (p-1) z_i` on `P_i` for some `z_i` in `l^2(A)`; then `z_i` is unique, as `P_i` is infinite.
A function `k` on `A` *decays* if `sum |k(x)|^2 e^{2 eps |x|} < infinity` for some `eps > 0`, with `|x|`
the word length.

**Theorem.** Those `c` in `Z^1(A; P)` for which all values `c(g)` and all `z_i` decay are dense in `Z^1(A; P)` (norm: `l^2` norms
of the values on generators).

The word length is exponentially distorted in the cusps. The cocycles found here decay all
the same, because they vanish on all group elements whose geodesic has gone deep into a cusp.
