---
rg: 2
id: op-squarepeg-paired-wild-arcs-proof
kind: route
title: Approximate symmetrically, so that the squares which shrink away come in pairs, and compare with the total count one
target: op-squarepeg-paired-wild-arcs
requires: [op-squarepeg-mod2-count-lemma]
---
Notation (`F_c`, `Y`, cyclic squares, `I_e`) and items 1-5 are those of `op-squarepeg-mod2-count-lemma`. Write `c` for
the parametrisation of `J`. Assume that `J` has **no cyclic square**. We derive a contradiction.

**0. Parameters.** If `j = j'`, then `S_j` is an involution of the arc `J(G_j)` and not its identity. An
order-preserving involution of an arc is the identity, so `S_j` reverses the arc and has exactly one fixed point
`x_j` on it. An involutive similarity is an isometry, so `S_j` is a half turn about `x_j` or a reflection in a line
through `x_j` (it is not the identity). We may change the parametrisation inside the arcs `G_j`. Do this so that
`c(f_j(t)) = S_j(c(t))` for `t` in `G_j`, where `f_j: G_j -> G_{j'}` is affine, increasing or decreasing according to the direction in which `S_j` runs the arc (if `j != j'`, keep `c` on one arc of the pair
and define it on the other by this formula); if `j = j'`, identify `G_j` with `[-1,1]` affinely, with `x_j = c(0)` and
`f_j(s) = -s`. The ends of the `G_j` are not in `B`.

For `m = 0` the curve is locally monotone and has a cyclic square by item 3 of the lemma; so let `m >= 1`.

**1. Approximation.** We construct closed simple polygons `c_n -> c` (uniformly) with

(a) `c_n(f_j(t)) = S_j(c_n(t))` for `t` in `G_j`;
(b) every `y` in `T` outside the union of the interiors of the `G_j` has a neighbourhood on which, for all large `n`,
some `c_n.v` is strictly monotone, `v` not depending on `n`;
(c) if `j = j'`, then `c_n` has no cyclic square with parameters `{-b, -a, a, b}`, `0 < a < b < 1`, in `G_j = [-1,1]`.

The points of the ends of the arcs `G_j` cut `T` into the arcs `G_j` and complementary arcs `H_i`. On each `H_i`, and on
one arc of each pair `j != j'`, take a shortest chain with chords `<= h` as in item 5 and the polygon through it,
parametrised affinely on each step; on the other arc of the pair use the image under `f_j` and `S_j`. For `j = j'` we
define the polygon on `[0,1]` and extend it by (a). Put `x = x_j`.

*Half turn*, `x = 0`, `S_j z = -z`. For small `r > 0` let `s_r` be the largest `s` in `[0,1]` with `|c(s)| <= r`, and
`p = c(s_r)`. So `|p| = r` and `|c(s)| > r` for `s > s_r`; `s_r -> 0` as `r -> 0`. Use the segment `[0,p]` on `[0,s_r]` and on
`[s_r,1]` a shortest chain `s_r = t_0 < ... < t_N = 1` with chords `<= h`, `h < r`. Let `v_k = c(t_k)`. The polygon
`0 v_0 v_1 ... v_N` is simple: by item 5 only the first edge has to be checked. If `[0,v_0]` and `[v_k, v_{k+1}]`,
`k >= 1`, have a common point, then as in item 5 `|v_k| + |v_0 - v_{k+1}| <= r + h`, and `|v_k| > r`; so
`|v_0 - v_{k+1}| < h`, and `t_1, ..., t_k` could be left out. If `[0,v_0]` and `[v_0,v_1]` have a common point besides
`v_0`, then `v_1` is on the ray from `v_0` to `0` at distance `<= h < r` from `v_0`, so `|v_1| < r`: impossible. The polygon on
`[-1,1]` is this one and its negative. The compact set `c([s_r,1])` lies in `|z| >= r` and meets `|z| = r` only in `p`; so it
is disjoint from `[0,-p]`, because `-p = c(-s_r) != p`. It is disjoint from `c([-1,-s_r])`. So for `h` small, depending on
`r`, the polygon on `[-1,1]` is simple. Property (c) holds for every injective curve with (a): the corners in
cyclic order would be `-q, -p', p', q` with `p' = c_n(a)`, `q = c_n(b)`, and the equality of the midpoints of the
diagonals, `-q + p' = -p' + q`, gives `p' = q`.

*Reflection*, `x = 0`, `S_j(u,v) = (-u,v)`. A point `c(s)`, `s != 0`, is not on the axis `u = 0`, because
`c(-s) = S_j c(s) != c(s)`. So `u(c(s))` has one sign on `(0,1]`, say positive. For small `r > 0` let `s_r` be the largest `s` in
`[0,1]` with `u(c(s)) <= r`, and `p = c(s_r)`. So `u(p) = r`, `u(c(s)) > r` for `s > s_r`, and `s_r -> 0` as `r -> 0`. Use the segment
`[0,p]` on `[0,s_r]` and a shortest chain with chords `<= h` on `[s_r,1]`. All its vertices except the first have `u > r`; so
its polygon meets `u <= r` only in `p`, and the polygon on `[0,1]` is simple and, except for `0`, lies in `u > 0`. With
its mirror image it is simple. For (c): the corners in cyclic order would be `S q, S p', p', q` with `p' = c_n(a)`,
`q = c_n(b)`, and `Sq + p' = Sp' + q` gives `u(p') = u(q) =: k`. The square then has the side `[Sp', p']` of length `2k` and
the side `[p',q]`, so `q = p' +- (0,2k)`. On the segment `(0,p]` different points have different `u`, and `u` is larger
than `r` after it; so `a, b >= s_r`. If for fixed `r` there were such `p', q` for a sequence `h -> 0`, a limit would give
`a, b` in `[s_r,1]` with `u(c(a)) = u(c(b)) = k >= r > 0` and `c(b) = c(a) +- (0,2k)`, so `a != b`, and
`{-b,-a,a,b}`, `0 < a < b`, would be a cyclic square of `J`. This is excluded. So for every small `r` property (c)
holds for all small `h`.

Now choose `r_n -> 0` and `h_n -> 0` with `h_n` small compared with `r_n` as required (at finitely many places). The steps of all chains tend to `0`, and
the arcs `[-s_r,s_r]` shrink to a point; so `c_n -> c` uniformly. *(b):* `y` is not in `B`; let `c.v` be strictly
increasing on `(y-3d, y+3d)`, an interval which we may choose free of the points `x_j`. For large `n` all steps near `y` are
shorter than `d` and all vertices there are values of `c` at increasing parameters, so `c_n.v` is strictly increasing on
`(y-d, y+d)`. (On an arc `G_{j'}` whose polygon is an image under `S_j` this is also true: its vertices are values
of `c`.) *Simplicity:* each piece is simple. Suppose `c_n(t) = c_n(t')` for infinitely many `n` with `t = t(n)`,
`t' = t'(n)` in different pieces, `t != t'`. As `c` is injective and `c_n -> c`, `|t - t'| -> 0`, so along a subsequence both tend to a common
end `y` of two pieces, and `y` is not in the interior of any `G_j`; this contradicts (b). So `c_n` is simple for large
`n`. A simple closed polygon is locally monotone: at a vertex with unit edge directions `u, u'` (in the sense of the
run) we have `u' != -u`, and `v = u + u'` has positive product with both.

**2. All squares of `c_n` are in the arcs `G_j`.** By item 4, applied to `c_n -> J`: for every `e > 0` and all large
`n`, every cyclic square of `c_n` has size `<= e`, and the total count of cyclic squares of `c_n` is `1`. Claim: for
large `n` each cyclic square of `c_n` has its four parameters in the interior of one `G_j`. Otherwise, along a
subsequence, there are cyclic squares of `c_n` violating this, with sizes tending to `0`. As `c` is injective, their
parameters tend, for a further subsequence, to one point `y`. If `y` is in the interior of some `G_j`, the four
parameters are there for large `n`. If not, then by (b) `c_n.v` is strictly monotone on a fixed neighbourhood of `y`,
which contains the four parameters for large `n`; this is impossible (Step 3 in the proof of the lemma: heights
`h0 < h1 < h2 < h3` cannot satisfy `h0 + h2 = h1 + h3`).

Fix such an `n`. The set `Z` of cyclic squares of `c_n` is compact in `Y/(Z/4)` (item 3), and it is the disjoint union
of the relatively open, hence compact, sets `Z_j` of squares with parameters in the interior of `G_j`. Let `m_j` be the
count mod 2 of `Z_j`. Then `sum m_j = 1`.

**3. Pairs.** On `W_j`, the quadruples `t0 < t1 < t2 < t3` in the interior of `G_j`, the cyclic squares are the zeros of
`F = F_{c_n}: W_j -> R^4` (each `Z/4`-orbit with parameters in `G_j` has one representative in `W_j`). Define
`s_j: W_j -> W_{j'}` by `(f_j(t0), ..., f_j(t3))` if `f_j` is increasing and by `(f_j(t3), f_j(t2), f_j(t1), f_j(t0))` if it is
decreasing. Let `A` be the linear part of `S_j`, `|A z| = k|z|`. In the first case
`F(s_j t) = (A F_1, k^2 F_2, k^2 F_3)`. In the second case the new `d0, d1` are `-A d1, -A d0` and the alternating sum
changes sign, so `F(s_j t) = (-A F_1, -k^2 F_2, k^2 F_3)`. In both cases `F o s_j = L o F` with an invertible linear map `L`
of `R^4`. So `s_j` is a homeomorphism (affine, in fact) that carries `Z_j` to `Z_{j'}` and the count to the count:
`m_j = m_{j'}`.

If `j = j'`, then `s = s_j` is the involution `(t0,t1,t2,t3) -> (-t3,-t2,-t1,-t0)` of `W_j`, with fixed points exactly the
quadruples `(-b,-a,a,b)`. By (c) none of them is in `Z_j`. So there is an open `s`-invariant neighbourhood `V` of `Z_j` with
compact closure, on whose closure `s` has no fixed point and `F` no zero outside `Z_j`. Then `F` is the lift of a section
of the vector bundle `(V x R^4)/(s, L)` over the manifold `V/s` (note `L^2 = 1`). A small generic perturbation of that section has
finitely many transverse zeros, say `q`, and lifts to a small perturbation of `F` with `2q` transverse zeros. So `m_j = 0`.

The arcs with `j != j'` contribute `m_j + m_{j'} = 0` for each pair, the others `0`. So `sum m_j = 0`, a contradiction
to `sum m_j = 1`. Hence `J` has a cyclic square.
