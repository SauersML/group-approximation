---
rg: 2
id: op-squarepeg-odd-spiral-has-no-square-proof
kind: route
title: A corner near the centre is excluded by angles, the rest by self-similarity and a finite check in exact integers
target: op-squarepeg-odd-spiral-has-no-square
requires: []
artifacts: [research/artifacts/op-squarepeg/spiral_all_orders.py]
---
Let `M = 56` and `d = |mu|^(-M) = (12/13)^56 < 0.0114`. The edge `E_0` runs from `1` to `1 + 5i/12` on the line `x = 1`, so `|z|` increases along it from `1` to `13/12`; by scaling, `|z|` increases from `|mu|^k` to `|mu|^(k+1)` on `E_k` and on `nu E_k`. So for every `r > 0` the circle `|z| = r` meets `G` in exactly two points, `a(r)` on the first arm and `nu a(r)` on the second.

**Reduction.** Suppose `G` contains the corners of a square. Those different from `0` lie on edges `E_k` or `nu E_k`; let `K` be the largest index that occurs. Multiply by `mu^(-K)`; then the largest index is `0`, and a corner on an edge of index `0` has `|z| >= 1`. Let `D = {|z| <= d}`; it contains `0` and all edges of index `<= -M-1`. So one of two cases holds.

(A) All corners are on the `2(M+1) = 114` edges `E_k, nu E_k` with `-M <= k <= 0`, and at least one is on an edge of index `0`.

(B) One corner `w` is in `D`, and another corner has modulus at least `1`.

**Case (B) is impossible.** *How fast the arms turn.* Let `L = log(13/12) = 0.0800...` and let `psi(x)` be the continuous argument of `a(e^x)`. On `E_0`, `cos(arg z) = 1/|z|`; so `psi(x) = g(x) = arccos(e^(-x))` for `0 <= x <= L`, and `psi(x + L) = psi(x) + arctan(5/12)`. The derivative of `g` is `(e^(2x) - 1)^(-1/2)`, which decreases, so `g` is increasing and concave, and `g(0) = 0`. Hence `g(x + h) - g(x) <= g(h)`. An interval of
length `h < L` contains at most one multiple of `L` in its interior and is cut by it into parts of lengths `h_1 + h_2 = h` (with `h_2 = 0` if there is none). So `psi` increases on it by at most `g(h_1) + g(h_2) <= 2 g(h/2)`.

*The angle at `w`.* Let `s` be the side of the square. Some corner has a distance at least `1 - d` from `w`, and all distances are at most `sqrt(2) s`; so `s >= (1 - 0.0114)/sqrt(2) > 0.699`. Let `z_1, z_3` be the two corners next to `w`. Then `|z_1 - w| = |z_3 - w| = s`, so `|z_1|` and `|z_3|` lie in `[s - d, s + d]`, and their logarithms differ by at most `h = log(0.7104/0.6876) < 0.0327 < L`, since `(s + d)/(s - d)` decreases in `s`. As
`2 g(h/2) < 0.361`, the arguments of `a(|z_1|)` and `a(|z_3|)` differ by less than `21` degrees. The argument of `nu` is `143.13...` degrees. So the angle between `z_1` and `z_3`, seen from `0`, is less than `21` degrees if they are on the same arm, and between `122` and `165` degrees if they are on different arms. As `|w| <= d < |z_j|`, the angle between the vectors `z_j` and `z_j - w` is at most
`arcsin(d/|z_j|) <= arcsin(0.0114/0.6876) < 1` degree. So the angle between `z_1 - w` and `z_3 - w` is less than `23` degrees or more than `120` degrees. But it is `90` degrees. Contradiction.

**Case (A).** Number the corners `z_0, z_1, z_2, z_3` round the square. For `o = +-1` they form a square if and only if `z_1 = ((1+oi) z_0 + (1-oi) z_2)/2`, `z_3 = ((1-oi) z_0 + (1+oi) z_2)/2`, `z_0 != z_2`. With `z_j = P_j + t_j D_j`, `0 <= t_j <= 1`, on given edges this is a linear system for `(t_0, t_1, t_2, t_3)`. Eliminating
`t_1`, `t_3` by the cross products with `D_1`, `D_3` leaves two linear equations for `(t_0, t_2)`. Four edges `i <= j <= k <= l`, repetitions allowed, can be placed at the four corners in `24` ways; the `8` symmetries of the square only renumber the corners and change `o`, and up to them there are three ways: the edge opposite to `i` is `k`, `j` or `l`. The script goes through all three with both signs `o`.
Quadruples in which three edges are equal are left out, since three corners of a square are not on a line. A system with determinant zero that is consistent would be reported as a square; none occurs.

After multiplication by a common denominator all numbers are integers, and `research/artifacts/op-squarepeg/spiral_all_orders.py` uses Python integers only, with no rounding. Result: for the 114 edges and all 2999478 combinations of a placement and a sign `o` there is no square. So `G` contains no square. QED.
