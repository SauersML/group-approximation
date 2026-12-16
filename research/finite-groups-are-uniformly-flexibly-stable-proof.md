---
rg: 2
id: finite-groups-are-uniformly-flexibly-stable-proof
kind: route
title: A majority vote gives a partial action with subgroups as stabilizers, which is completed to coset spaces (after Becker and Chapman)
target: finite-groups-are-uniformly-flexibly-stable
requires: []
---
`P` is the uniform probability on `G`.

**0. Symmetric maps.** There is `f' : G -> Sym(X)` with `f'(1) = id`, `f'(g^(-1)) = f'(g)^(-1)`, and `d(f(g), f'(g)) <= 2D` for all `g`. Indeed `d(f(1), id) = d(f(1)f(1), f(1)) <= D`, so `d(f(g)f(g^(-1)), id) <= 2D`. Put `f'(1) = id`. From each pair `g != g^(-1)` choose one element, let `f'` agree with `f` there and take the inverse permutation at the other. If `g^2 = 1`, `g != 1`, let `f'(g)` be `f(g)` on the set `A = {x : f(g)^2 x = x}`,
which `f(g)` preserves, and the identity outside `A`; then `d(f(g), f'(g)) <= d(f(g)^2, id) <= 2D`. The defect of `f'` is at most `D + 3 * 2D = 7D`.

So it is enough to prove, for a symmetric `f` with defect `D`: there are `Y` and `h` with `|Y \ X| <= 78 D n` and `h(g)x = f(g)x` for all but `117 D n` points `x` of `X`, for every `g`. For the original map this gives `|Y \ X| <= 546 D n` and at most `(819 + 2) D n` points of disagreement, and `546 + 821 = 1367`. From now on `f` is symmetric with defect `D`.

**1. Weights.** For `x, y in X`, `g in G` let `T(x,g,y) = {t in G : f(t) f(t^(-1)g) x = y}` and `w(x,g,y) = P(T(x,g,y))`. For fixed `x, g` the sets `T(x,g,y)` form a partition of `G`. So there is at most one `y` with `w(x,g,y) > 1/2`.

- (W0) `w(x,1,x) = 1`, as `f` is symmetric.
- (W1) `w(y,g^(-1),x) = w(x,g,y)`. If `f(t) f(t^(-1)g) x = y`, then `x = f(g^(-1)t) f(t^(-1)) y`, so `g^(-1)t` is in `T(y,g^(-1),x)`; and conversely.
- (W2) If `w(x,g,y)`, `w(y,h,z)`, `w(x,hg,u)` are greater than 2/3, then `u = z`. There is `t` in `T(x,g,y)` with `ht` in `T(y,h,z)` and in `T(x,hg,u)`. Then `z = f(ht) f(t^(-1)) y = f(ht) f(t^(-1)g) x = u`; the second equality holds because `f(t) f(t^(-1)g) x = y`.
- (W3) If `w(x,g,y) > 1 - a` and `w(y,h,z) > 1 - b`, then `w(x,hg,z) > 1 - a - b`. If `t` is in `T(y,h,z)` and `h^(-1)t` in `T(x,g,y)`, then `f(t) f(t^(-1)hg) x = f(t) f(t^(-1)h) f(h^(-1)t) f(t^(-1)hg) x = f(t) f(t^(-1)h) y = z`.

For `a = 1/6, 1/3` let `E_a` be the set of all triples `(x,g,y)` with `w(x,g,y) > 1 - a`. It is not required that `y = f(g)x`. Let `L(x)` be the set of `g` such that `(x,g,y)` is in `E_(1/6)` for some `y`. Let `V = {x : P(L(x)) > 2/3}` and `E = {(x,g,y) in E_(1/3) : x, y in V}`.

**2. E is a groupoid.** It contains `(x,1,x)` for `x in V`, and with `(x,g,y)` also `(y,g^(-1),x)`. Let `(x,g,y)` and `(y,h,z)` be in `E`. The sets `L(z)`, `L(y)h^(-1)`, `L(x)(hg)^(-1)` have measure greater than 2/3, so there is `c` with `c in L(z)`, `ch in L(y)`, `chg in L(x)`. Let `(z,c,p)`, `(y,ch,q)`, `(x,chg,r)` be the triples in `E_(1/6)`. By (W2) for `y, z` we get `q = p`, and by (W2) for `x, y` we get `r = q`.
So `(x,chg,p)` and, by (W1), `(p,c^(-1),z)` are in `E_(1/6)`, and by (W3) `w(x,hg,z) > 2/3`. So `(x,hg,z)` is in `E`.

**3. The action.** For `x in V` let `O(x)` be the set of `g` with `(x,g,y) in E` for some `y`; this `y` is unique and is written `g.x`. Let `G_x = {g : g.x = x}` and `deg(x) = P(O(x))`. By step 2, `G_x` is a subgroup, "`y = g.x` for some `g`" is an equivalence relation on `V`, and its classes are called components. For `g, g' in O(x)`, `g.x = g'.x` if and only if `gG_x = g'G_x`, and `O(x)` is a union of left cosets of `G_x`. So for the component `C` of `x`

`|C| |G_x| = |O(x)|`, that is, `[G : G_x] = |C| / deg(x)`.

If `y = g.x`, then `O(y)g = O(x)`, so `deg` is constant on components. The map `C -> G/G_x`, `g.x -> gG_x`, is well defined and injective, and it sends `k.y` to `k` times the image of `y` whenever `k in O(y)`.

Let `Z` be the union of the components with `deg >= 1/2`. Choose a point `x_C` in each of them, and let `Y_1` be the disjoint union of the sets `G/G_(x_C)`, with `Z` as a subset by the maps above. Let `Y` be the disjoint union of `Y_1` and `X \ Z`. Let `h` be the action of `G` on `Y` by left multiplication on `Y_1` and trivially on `X \ Z`. Then `Y` contains `X`, and `h(g)x = g.x` for `x in Z`, `g in O(x)`.

**4. The count.** For `g in G` the average of `w(x,g,f(g)x)` over `x in X` is the average over `t` of the proportion of `x` with `f(t)f(t^(-1)g)x = f(g)x`, so it is at least `1 - D`. By Markov's inequality, for `a = 1/6, 1/3`,

(M) `(x,g,f(g)x)` is in `E_a` for all but `(D/a) n` points `x`.

- *V.* By (M) for `a = 1/6`, the sum over `x in X` of `1 - P(L(x))` is at most `6Dn`. So `|X \ V| <= 18 D n`.
- *Good points.* For `g in G` let `X(g) = {x : (x,g,f(g)x) in E}`. It consists of the `x` with `(x,g,f(g)x) in E_(1/3)`, `x in V`, `f(g)x in V`. So `|X \ X(g)| <= (3 + 18 + 18) D n = 39 D n`.
- *Degrees.* The sum of `deg(x)` over `x in V` is at least the average of `|X(g)|` over `g`, so it is at least `(1 - 39D) n`. As `deg <= 1` and `|V| <= n`, the sum of `1 - deg(x)` over `x in V` is at most `39 D n`. So `|V \ Z| <= 78 D n`.
- *Size of Y.* `|Y_1|` is the sum of `|C|/deg(x_C)` over the components in `Z`, that is, the sum of `1/deg(x)` over `x in Z`. For `deg(x) >= 1/2` we have `1/deg(x) <= 1 + 2(1 - deg(x))`. So `|Y_1| <= |Z| + 78 D n`, and `|Y \ X| = |Y_1| - |Z| <= 78 D n`.
- *Agreement.* Let `x in X(g)`, and `x in Z`. Then `g in O(x)` and `g.x = f(g)x`, so `h(g)x = f(g)x`. The other points lie in `X \ X(g)` or in `V \ Z`. Their number is at most `(39 + 78) D n = 117 D n`. QED

**Comparison with the source.** This is the argument of Section 2 of Becker and Chapman; their `X_a`, `Y_(1/6)`, `Z` correspond to `E_a`, `E`, `Z` here. Their theorem is right, with their constants; only one definition has to be widened. References are to https://arxiv.org/abs/2005.06652v1, with the pages of the journal, J. Eur. Math. Soc. 25 (2023), in brackets; the wording is the same in both.

Definition 2.9 (page 13; 3611) takes the edges of `X_a` from the graph of `f`, so it also asks that `y = f(g)x`. Lemma 2.14 (page 15; 3613) then gives the right weight for the composed edge, but not that its end point is `f(hg)x`. So Proposition 2.15 (page 16; 3614), that `Y_a` is closed under composition, needs the wider definition used here, in which every triple of large weight is an edge. The rest of their proof goes through without change, because the count of points only uses edges with `y = f(g)x`, as in (M).

*Example, with `a = 1/6`.* Let `G = X = Z/n`, `n >= 30`, and let `g0` in `G` with `2 g0 != 0`. Let `x0 != x1` be two points and `s` the permutation that exchanges them. Put `f(g)x = x + g` for `g != g0, -g0`, and `f(g0)x = s(x) + g0`, and let `f(-g0)` be the inverse of `f(g0)`. Then `f` is symmetric. If neither `t` nor `g - t` is `g0` or `-g0`, then `f(t)f(g - t)x = x + g`. So `w(x,g,x+g) >= 1 - 4/n > 1 - a` for all `x, g`. Every point has degree at least `1 - 2/n > 2/3` in `X_a`, so every point is a vertex of `Y_a`.
Now let `g1 + g2 = g0` with `g1, g2 != g0, -g0`. The edges from `x0` to `x0 + g1` with label `g1` and from there to `x0 + g0` with label `g2` belong to `Y_a`. The composed edge from `x0` to `x0 + g0` with label `g0` does not, because `f(g0)x0 = x1 + g0`. With the wider definition it does. The example was found by a second reader, who had only seen the remark, and was compared again with both printed versions for this page.
