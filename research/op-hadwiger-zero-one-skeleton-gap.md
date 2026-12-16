---
rg: 2
id: op-hadwiger-zero-one-skeleton-gap
kind: claim
title: The covering bound 2^d holds in every dimension for sign-symmetric bodies between two consecutive bodies of |x_1|+...+|x_d| at most n in the cube, so for all paving matroids
---
**Setting.** For `1 <= n <= d` let `P_n = {x in [-1,1]^d : |x_1| + ... + |x_d| <= n}`. This is the convex hull of all coordinate cubes `[-1,1]^F`, `F ⊆ {1,...,d}`, `|F| = n`. Let `K ⊂ R^d` be a convex body that is invariant under all changes of signs of the coordinates and has all its extreme points in `{-1,0,1}^d`. `I(K)` is the illumination number.

**Statement.**

1. If `P_{n-1} ⊆ K ⊆ P_n` for some `n >= 2`, then `I(K) <= 2^d`.
2. More generally let `P_m ⊆ K ⊆ P_n`, `1 <= m <= n <= d`. If `n - m + 1 <= √d/3`, then `I(K) <= 2^d`.

By [[op-illumination-equals-covering]], `K` is then covered by `2^d` smaller positive homothets.

In words: in part 1, `K` contains all coordinate cubes of dimension `n-1`, any collection of coordinate cubes of dimension `n`, and none of dimension `n+1`. So for every `d` and `n` there are `2^{C(d,n)}` such bodies. All dimensions are included, and part 1 is proved by an explicit rule.

**Matroids.** A matroid of rank `n >= 2` is called *paving* if all its circuits have at least `n` elements. Then all sets with `n-1` elements are independent, so part 1 applies to the body `K_M = {x : Σ_{i in A} |x_i| <= rank(A) for all A}` of every paving matroid `M`. Conjecturally these are almost all matroids: Crapo and Rota wrote in 1970 that "paving matroids may predominate in any asymptotic enumeration of matroids", and Conjecture 1.1 in Pendavingh–van der Pol, https://arxiv.org/abs/1602.04763, says that asymptotically almost all matroids are sparse paving, which is a special case of paving. They call it equivalent to a conjecture of Mayhew, Newman, Welsh and Whittle (2011). It is open as far as we know. For other matroids see [[op-hadwiger-matroid-bodies]].

**What was known (checked 2026-12-16).** The bodies `P_n` themselves are 1-symmetric, and for them more is known: [[op-hadwiger-one-symmetric]]. Sun–Vritsiou, https://arxiv.org/abs/2407.11331, prove the better bound `2^d - 2`, for bodies that are not parallelepipeds, if `d <= 4`, if `K` contains one coordinate cube of dimension `d-1` (Theorem 2), or if it contains all those of dimension `d-2` (Proposition 3). So part 1 is known for `n >= d-1`, and its content begins at `n <= d-2`. For `n = d-2` see also [[op-hadwiger-zero-one-codim-two]], for `n <= 3` [[op-hadwiger-zero-one-largest-facet]]. The searches made for this page and for [[op-hadwiger-zero-one-largest-facet]] found no earlier result for the statement above.

**Not covered.** The equality case, and a larger difference `n - m`.
