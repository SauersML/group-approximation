# Part 6 by one slice and two subdivisions (gem-copies, 12:45)

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

No boxes, planes, collars, levels or dummies. One lemma (S) about cones is used twice; the map from the cone over the link to `R^4` is one LINEAR map.
Tested for n = 1 and three K with `slice.py` (link of a vertex in T': closed, all vertex links S^2, connected). The proof below is by hand and has not been read by anybody.

**Circle.** `N = Fin (4n+4)`, `n = |A|`, edges `{k, k+1}` cyclic. `lam k = -1, 0, 1, 0` for `k = 0, 1, 2, 3 mod 4`. Mark of the `a`-th element: `4a+1`. So a mark has `lam = 0`, and its two neighbours have `lam = -1` and `1`. Nothing else about `lam` is used, except that every edge has exactly one zero (only for the dimension).
`U = Fin 3 x N`, `io (i,a) = (i, mark a)`. A finset `s` of `U` is *admissible* if each colour of `s` lies in one edge, and *balanced* if it also has a plus vertex exactly if it has a minus vertex. (Geometry: `S^1 * S^1 * S^1 = S^5`, and the level set `lam = 0` near `K`. This is the page of the open book of `x^n + y^n + z^n`, which contains Pham's complex `A * A * A`.)

**Complex T'** on `V + Finset U`: `s + t`, where `s` is empty or in `K`; `t` is a chain of nonempty balanced sets not of the form `io s'`, `s'` in `K`; `io s` is contained in each member of `t`.
Every simplex of T' whose vertices are all in `V` is in `K`: `K` is full in T'. Simplices have at most 5 vertices: `rank s = |s|`, minus 1 if `s` has a plus vertex, is strictly monotone on balanced sets, `rank <= 5`, and `rank > |s|` for the first member.

**X.** `I` = simplices of T' that meet both `V` and `Finset U`. `X v` = nonempty chains of members of `I` that contain `v`.
`dim`: a chain of sets with 2 to 5 elements. `full`, `cover`: by definition. `meet`: if `v` is in `tau` for all `v` in `s`, then `s` is contained in the `V`-part of `tau`, which is in `K`.

**Lemma S.** Finite `V, U, J`; `io : V -> U` injective; `P` a set of finsets of `V`; `Q` a subset of `J`; `b : J -> Finset U`; vectors `m j >= 0` in `R^U` with support `b j`; `Z` a set of nonnegative vectors in `R^U`. Let `D` be the set of `x >= 0` in `R^(V+J)` such that the `V`-support `s` is in `P`, the `J`-support lies in `Q`, its sets `b j` form a chain, and `io s` is in each `b j`. Let `F x = sum x_v e_(io v) + sum x_j m_j`. Suppose
(1) `F` maps `D` to `Z`; (2) `b` is injective on `Q`; (3) for `z` in `Z` the support is `io s` with `s` in `P`, or `b j` with `j` in `Q`; (4) `b j` is never contained in `io s`, `s` in `P`; (5) if `z` is in `Z`, `j` in `Q`, `c >= 0` and `z - c m_j >= 0`, then `z - c m_j` is in `Z`.
Then `F : D -> Z` is bijective.
*Proof.* (K) If `x` in `D` has nonempty `J`-support, the largest `b j` in it is the support of `F x`.
Onto, by induction on the support of `z`: if it is `io s`, take `x = z` on `V`. If it is `b j`, subtract the largest multiple `c m_j` that leaves `z' >= 0`; the support gets smaller; add `c` at `j` to the preimage of `z'`. Its other sets `b j'` lie in the support of `z'`, so in `b j`.
One to one, by the same induction: let `F x = F x' = z`. If the support is `io s`, both have no `J`-part by (K), (4), and `x = x'`. If it is `b j`, then by (K) and (4) both have `x_j, x'_j > 0`. Subtract the smaller of the two numbers from both. One of the results has `j`-coordinate 0, so by (K), (2), (4) the support of the common image is smaller. []

**Use 1** (link of `v = (i,a)` in T'). `P = {s : v not in s, insert v s in K}`, `J = Finset U`, `Q` = balanced sets, not in `io K`, that contain `io v`; `b s = s - io v`; `m_s (u)` = 1 if `lam u = 0`, the number of minus vertices of `s` if `lam u = 1`, the number of plus vertices if `lam u = -1`. So `sum lam(u) m_s(u) = 0`. `Z` = all `z >= 0` with `z(io v) = 0`, `supp z + io v` admissible, and `sum lam(u) z(u) = 0`. (3): the last equation makes `supp z + io v` balanced. (5) is clear, because all conditions are linear or go down.
Then forget the colour `i`: `Z -> C x C`, with `C` = cone over the circle, is bijective, because in colour `i` only one of the two neighbours of the mark can have weight, and the equation gives its weight from the rest: the negative or the positive part of a sum.

**Use 2** (link of `v` in the thickening). `U := V + Finset U`, `J = I`, `Q` = all `tau` that contain `v`, `b tau = tau - v`, `m_tau` = indicator of `b tau`, same `P`; `Z` = cone over the link of `v` in T'. (4): `b tau` has a member in `Finset U`.

**Circle to R^2.** `k -> (k,1)` for `k <= M = 4n+2`, and `M+1 -> (-1,-1)`. Bijective from `C` to `R^2`. For `(x,y)` the last weight is `r = max(0, -x, (x - M y)/(M-1))`; with `x' = x + r`, `y' = y + r` the others are `max(0, y' - |x' - k y'|)`.

**Piecewise linear.** The composite `R^(V+I) -> R^4` is linear and bijective from the cone to `R^4`. A linear map that is injective on the cone over a simplex is injective on its span, so it has a linear left inverse there; finitely many simplices; the inverse is continuous because the image of each closed cone is closed.

Guess: 600 to 800 lines.
