---
rg: 2
id: fp2-groups-acting-on-dendrites-split-proof
kind: route
title: Leaves of a foliated 2-complex separate by mod 2 homology, so the dendrite gives an isometric tree with trivial arc stabilizers
target: fp2-groups-acting-on-dendrites-split
requires: []
---

**Results used.**
1. *Convergence groups* (Gehring--Martin, Tukia, Bowditch). An element of infinite order fixes one point (parabolic) or two points (loxodromic).
   A loxodromic `h` has an attracting point `h+` and a repelling point `h-`, and `h^n -> h+` uniformly on compact sets that miss `h-`. If all orbits are dense and `D` is
   infinite, the pairs `(h+, h-)` of loxodromic elements are dense in `D x D`.
2. *Invariant measure* (G. Levitt, *Non-nesting actions on real trees*, Bull. London Math. Soc. 30 (1998), proof of Theorem 1). Let `K` be a finite tree with more than one point,
   with finitely many homeomorphisms between closed subtrees of `K` that have more than one point, such that no composition of them and their inverses maps an arc onto a proper
   subarc of itself. Then there is a probability measure on `K` without atoms that all of them preserve. We quote this from the
   proof of Proposition 9.2 in Dasgupta--Hruska, arXiv:2204.02463v2; we have not seen Levitt's paper itself.
3. *Trees with trivial arc stabilizers* (Sela; V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3, Theorem A.1 and
   Corollary 5.2). If a finitely generated group acts minimally and nontrivially by isometries on an `R`-tree with trivial arc stabilizers,
   then the tree is a line or the group splits over a cyclic group, which may be trivial.

**Step 1. The topological tree.** A point of `D` is *terminal* if its complement is connected. Let `R` be the set of points that are not terminal. It contains
the interior of every arc, it is invariant, and any two of its points are joined by exactly one arc in `R`.

(a) *A fixed point of a loxodromic element is terminal.* Let `h` fix `a` and `b`, with `h^(-n) v -> a` for `v` different from `b`. Suppose that `b` is not terminal. The
components of `D - b` are open and `h` permutes them. The component `U` that contains `a` is mapped to itself. Let `v` be in another component. Then
`h^(-n) v` is never in `U`, but it converges to `a`. This is a contradiction. The same holds for `a`, with the inverse of `h`.

(b) *No `g` in `G` maps an arc `I` in `R` onto a proper subarc.* Suppose it does. Then `h = g^2` maps `I` onto a proper subarc and preserves the order of
`I`. So one end `x` of `I` is moved into `I`. The points `h^n x` converge monotonically to a point `c` of `I`, and `h c = c`. The arcs from `h^(-n) x`
to `c` increase with `n`. The closure of their union is an arc, whose other end `c'` is fixed by `h` and different from `c`. As `G` is torsion-free, `h` is loxodromic. By (a), `c`
is terminal. But `c` is in `R`.

(c) *A nontrivial `g` fixes at most one point of `R`.* If `g` fixes two points, it maps the arc between them to itself with both ends fixed. If it moved a
point `x` of the arc, then `g` or its inverse would map the arc from one end to `x` onto a proper subarc, against (b). So `g` fixes the whole arc, has more than
two fixed points, and has finite order. Hence `g = 1`.

**Step 2. Good generators.** Fix `y` in `R` and two components `D_1`, `D_2` of `D - y`. Let `s_1, ..., s_m` generate `G`. `D` has no isolated points, so
the set of pairs `(a, b)` in `D_1 x D_2` with `s_i a` different from `b` for all `i` is open and not empty. By 1 there is a loxodromic
`h` with `h+` in `D_1`, `h-` in `D_2` and `s_i h+` different from `h-` for all `i`. Put `k_i = h^N s_i h^N`. For large `N` the point `k_i y` is in `D_1`, because `h^N y` is close to `h+`, so
`s_i h^N y` is close to `s_i h+` and stays away from `h-`. In the same way the inverse of `k_i` moves `y` into `D_2`. The elements `h, k_1, ..., k_m` generate `G`. We call this set `S`. For
every `s` in `S`

    (*)   y lies strictly between s^(-1) y and s y.

For `h` this holds because `y` lies between `h-` and `h+`. It follows from (*) that the arcs `s^n [y, sy]`, for all integers `n`, form an embedded line in `R`.

**Step 3. The foliated complex.** Let `r_1, ..., r_q` be relators in `S` whose classes generate the relation module mod 2. Let `n >= 2` be at least the length of each
`r_j`. Let `K` be the smallest subtree of `R` that contains all `w y` with `|w| <= n`. It is a finite tree. For `s` in `S` let `K_s` be the intersection of `K` and `s^(-1) K`. It is a
closed subtree that contains the arc from `s^(-1) y` to `y`. Let `X` be the disjoint union of the copies `(g, K)`, for `g` in `G`, and the bands `(g, s) x K_s x [0,1]`, with

    (g, s, x, 0) glued to (gs, x)   and   (g, s, x, 1) glued to (g, sx).

`G` acts freely on `X` from the left. The map `f : X -> R` with `f(g, x) = g x` and `f(g, s, x, t) = g s x` is equivariant. The bands are foliated by the
intervals `{x} x [0,1]`. A *leaf* is a maximal connected union of such intervals and their end points. `f` is constant on
leaves and injective on each copy of `K`. So a leaf meets each copy of `K` in at most one point.

`X` is homotopy equivalent to the Cayley graph of `G` and `S`, since `K` and all `K_s` are contractible. So `H_1(X; F_2)` is the relation module
mod 2. A relator `r = t_1 ... t_l` gives a loop inside a leaf: it passes through the points `(g t_1...t_i, (t_1...t_i)^(-1) y)`, which lie in copies of `K`
by the choice of `n`. **Hence `H_1(X; F_2)` is generated by loops that lie in leaves.** This is the only use of `FP_2`.

Call a leaf *good* if it contains no point `(g, x)` where `x` is `y`, a vertex of `K`, or an end or a vertex of some `K_s` or `s K_s`. All but countably many leaves are
good. A good leaf `L` is closed in `X`. Near each of its points `X` is a product of an open arc and a contractible piece of `L`. The two
sides of `L` are told apart by `f`, since `f` maps the arcs injectively to `R`, and along a band the values of `f` agree. So counting crossings with `L` mod 2 gives a class in
`H^1(X; F_2)`, and it is zero on loops in leaves: a loop in another leaf misses `L`, and a loop in `L` can be pushed off to one side. So the class
is zero, and `X - L` has exactly two components. Two different good leaves `L`, `L'` are disjoint and connected, so they are *nested*: some side of `L` is disjoint
from some side of `L'`.

**Step 4. The isometric tree.** By Step 1 (b) and result 2 there is a probability measure `mu` on `K` without atoms that is preserved by all `s : K_s -> s K_s`. It
gives a `G`-invariant measure `nu` on the set of good leaves, which agrees with `mu` on the leaves that meet a given copy `(g, K)`. Single
leaves have measure zero. Let `V` be the orbit of the point `o = (1, y)`; we write `w o = (w, y)`. For `u`, `v` in `V` let `d(u, v)` be the measure of the set of good leaves that separate `u`
from `v`. It is finite, because a path crosses finitely many copies of `K`. As good leaves are nested, four points of `V` are divided into two pairs by good leaves in at most one way. So `d` satisfies the four-point
condition, and `V` spans an `R`-tree `T` on which `G` acts by isometries.

*There is `s` in `S` with `mu([y, sy]) > 0`.* `K` is the union of the arcs `w [y, sy]` with `s` in `S` or its inverse in `S`, and `|w| < n`. Let `w = t_1 ... t_l`. The arcs `t_i ... t_l [y, sy]` all lie in `K`,
so the partial maps take `w [y, sy]` to `[y, sy]` and preserve `mu`. As `mu(K) = 1`, one of the arcs `[y, sy]` has positive measure. If `s^(-1)` is in `S`, use that
`s^(-1)` maps `[y, sy]` to `[s^(-1) y, y]`.

*This `s` has no bounded orbit in `T`.* The arcs `(s^n, [y, sy])` and the band intervals between `(s^n, sy)` and `(s^(n+1), y)` form a line in `X`. By (*) `f` is injective on it apart from
these intervals, so each good leaf meets the line at most once. Hence `d(o, s^n o) = n mu([y, sy])`. So `G` fixes no point of `T`.

**Step 5. Arc stabilizers in `T` are trivial.** Let `g` fix an arc of `T` point by point. The arc contains a smaller arc `[a, b]` that lies in some `[o, vo]`, with `a` closer to
`o`. Let `W` be the set of good leaves that separate `o` from `vo`. It is linearly ordered. For `L` in `W` let `tau(L)` be the measure of the set of leaves in `W` that come before `L`. Then
`tau` maps `nu` on `W` to Lebesgue measure on the interval from 0 to `d(o, vo)`.

*What a leaf does to `V`.* For `w` in `G` the leaves of `W` that separate `o` from `wo` form an initial part of `W`. Its measure `p(w)` is the distance from `o` to the projection
of `wo` to `[o, vo]`. So if `tau(L)` is none of the countably many numbers `p(w)`, then `L` divides `V` in the same way as the point `t` of `[o, vo]` at distance `tau(L)` from `o`: the points of
`V` beyond `L` are those in the component of `T - t` that contains the rest of the arc towards `vo`.

*`g` preserves `tau`.* Let `d(o, a) < tau(L) < d(o, b)`, with `tau(L)` as above. `g` fixes `a`, `b` and `t`. So `gL` divides `V` in the same way as `L`, with
the same side towards `vo`. In particular `gL` is in `W`. Let `C` be the set of leaves in `W` that divide `V` as `L` does. It is an order interval of `W`, and `gC = C` with the order preserved. As
`g` preserves `nu`, the part of `C` before `gL` has the same measure as the part before `L`. So `tau(gL) = tau(L)`.

*`g` fixes many leaves.* Choose a path `P` in `X` from `o` to `vo` that consists of finitely many arcs in copies of `K` and band intervals. For `L` in `W` let `p_1(L)` be the first
point of `P` on `L`. If `L` comes before `L'`, then `p_1(L)` comes before `p_1(L')`. The sets of leaves with equal `tau` are order intervals. So those with more than one leaf give disjoint
nondegenerate intervals in `P`, and there are only countably many of them. So all but countably many values of `tau` are taken by only one leaf. A countable set of values has a
preimage of measure zero, because `tau` maps `nu` to Lebesgue measure. So the leaves `L` with `d(o, a) < tau(L) < d(o, b)`, whose value is none of the `p(w)` and is taken by no other
leaf, have together the measure `d(o, b) - d(o, a) > 0`. For each of them `gL = L`. Single leaves have measure zero, so there are uncountably many of them, and uncountably many meet the same
copy of `K`, in different points. So `f` takes
different values on them, and `g` fixes these values. By Step 1 (c), `g = 1`.

**Step 6. The end.** Replace `T` by its smallest invariant subtree. By result 3, `G` splits over a trivial or infinite cyclic group, or `T` is a line. In the second case `G` acts faithfully on
the line, because arc stabilizers are trivial. A torsion-free group of isometries of the line consists of translations, so `G` is abelian. By 1 it contains a loxodromic
element, and `G` preserves its pair of fixed points. But every orbit is dense in the infinite space `D`. This is a contradiction. QED
