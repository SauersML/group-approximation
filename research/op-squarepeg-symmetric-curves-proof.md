---
rg: 2
id: op-squarepeg-symmetric-curves-proof
kind: route
title: Compare the inner domain with its image under a quarter turn or under a shear, which have the same area
target: op-squarepeg-symmetric-curves
requires: []
---
The inner domain of a Jordan curve is a bounded connected open set whose boundary is the whole curve and which is the interior of its closure (Jordan, Schoenflies).

**Lemma.** Let `D_1, D_2` be the inner domains of two Jordan curves with the same area and `D_1 n D_2` not empty. Let the curves be `K u A_1` and `K u A_2` with the same
closed set `K` (possibly empty), and `A_1, A_2` connected, not empty and disjoint from `K`; let `K` be disjoint from `D_1` and `D_2`. Let `L` be a linear function
with `L <= 0` on `K` and `L > 0` on `D_1 u D_2`, or let `K` be empty. Then `A_1` and `A_2` have a common point.

*Proof.* Suppose not. `A_1` is connected and disjoint from the boundary `K u A_2` of `D_2`; so `A_1` is in `D_2` or disjoint from `D_2`. In the second case `D_2` is connected, disjoint from the boundary
`K u A_1` of `D_1`, and meets `D_1`; so `D_2` is in `D_1`. In the same way `A_2` is in `D_1`, or `D_1` is in `D_2`. It is impossible that `A_1` is in `D_2` and `A_2` in `D_1`: let `L` be the given function, or
any non-constant linear function if `K` is empty. Its maximum on the closure of `D_1 u D_2` is attained at a boundary point of `D_1` or of `D_2`, not on `K`, so on `A_1` or `A_2`, hence at a point of the
open set `D_1 u D_2`: impossible for a non-constant linear function. So one domain contains the other, say `D_2` is in `D_1`. The areas are equal, so the open set
`D_1` minus the closure of `D_2` has area zero and is empty. So `D_1` is in the interior of the closure of `D_2`, which is `D_2`. So `D_1 = D_2`, the boundaries agree, and `A_1 = A_2` because both are the
boundary without `K`. This contradicts that they are disjoint and not empty.

**1. Half turn.** Let `S z = -z` and `S J = J`, with inner domain `D`; so `S D = D`. The closure of `D` is a closed disc, so by Brouwer's theorem it contains a fixed point of `S`, and this is `0`.
`0` is not on `J`: otherwise `S` would be an involution of the circle `J` with exactly one fixed point, and removing it would leave an involution `s` of a line without
fixed points. But if, say, `s(t) > t`, then `s(s(t)) = t < s(t)`, so `s(x) - x` changes sign and has a zero. So `0` is in `D`. The Jordan curves `J` and `iJ` have the inner domains `D` and `iD`, of the same area
and with the common point `0`. By the lemma with `K` empty there is `p` in `J` and `iJ`, `p != 0`. So `p` and `-ip` are on `J`, and by symmetry `-p` and `ip`. These are the corners of a square with centre `0`.

**2. Reflection.** Let `S(u,v) = (-u,v)` and `S J = J`; so `S D = D`. `D` meets the axis `u = 0`, since it is connected, not empty and symmetric. From a point of `D` on the axis one meets the
boundary `J` in both directions along the axis, as `D` is bounded; so `S` has at least two fixed points on `J`. `S` is not the identity on `J`, since `J` is not contained in a line. An involution of a circle that is not the identity and has a
fixed point becomes, after removing this point, a non-trivial involution of a line. A non-trivial involution of a line is decreasing (an increasing one is the identity), so it has exactly one fixed
point. So `S` has exactly two fixed points `P, Q` on `J`; these are the only points of `J` on the axis, and `S` exchanges the two open arcs between them (each is mapped to an arc with the ends `P, Q`, and if an open arc
were mapped to itself, the map would be an involution of a line without fixed points). Each open arc is connected and misses the axis; let `A` be the one in `u > 0`. Let `I = [P,Q]` be the segment on the axis.
`A u I` is a Jordan curve; let `R` be its inner domain. It is in `u > 0`, because the closed half plane `u <= 0` without `I` is connected, unbounded and misses the curve.

The map `f(u,v) = (u, v + 2u)` is linear with determinant `1`, fixes the axis pointwise and maps `u > 0` to itself. So `f(R)` is the inner domain of the Jordan curve `f(A) u I`, and it has the same area as `R`. The two domains have a common point: let
`m` be a point inside `I` and `H` a small open half disc about it in `u > 0` that misses `A` and `f(A)`. `H` is connected and misses the boundaries of `R` and `f(R)`. As `m` is a boundary point of `R` and `R` is in `u > 0`, `R`
meets `H`, so `R` contains `H`; the same holds for `f(R)`. The lemma with `K = I`, `L = u` gives a common point `q` of `A` and `f(A)`.

So `q = f(p)` with `p, q` in `A`: `u(p) = u(q) = k > 0` and `q = p + (0,2k)`. The points `p, q` and their mirror images, all on `J`, are the corners of a rectangle with horizontal and vertical sides
`2k`: a square, symmetric about the axis.
