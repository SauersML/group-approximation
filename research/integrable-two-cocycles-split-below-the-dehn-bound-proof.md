---
rg: 2
id: integrable-two-cocycles-split-below-the-dehn-bound-proof
kind: route
title: "Join each edge to infinity by triangles with random corners, so that no cell is used too often"
target: integrable-two-cocycles-split-below-the-dehn-bound
requires:
  - untwisting-a-central-extension-costs-its-distortion
---

The notation is that of the claim. For points of one orbit let `dist(y, γy) = |γ|`. `C` stands for constants that depend only on `Γ`, the presentation, `A` and `D`; it may change from line to line. `|c|` stands for the sum of all `∫ |c_ρ| dμ`.

**The plan.** For each edge choose a chain of points that goes to infinity in steps of size `2^j`, from both of its ends, and fill the strip between the two chains with triangles. After finitely many steps the two chains meet. The value of `b` at the edge is the sum of `c` over the strip. If the points were fixed, some cells could lie in very many strips. So we choose the points at random and take the mean.

## 1. Partitions

For `n >= 1` and a whole number `r` with `2^n <= r < 2^(n+1)` let `Q_n^r` be the partition with few cuts from the proof of the claim quoted above. Its pieces have diameter at most `2^(n+2)`. We say that `r` *cuts* the point `x` if `x` and `s^-1 x` lie in different pieces of `Q_n^r` for some `s` in `S`. It was shown there that each `x` is cut by at most `C` of the `2^n` numbers `r`.

Let `w_1, w_2, ...` be integrable functions `>= 0` on `X`; they are chosen in step 3 and do not depend on the partitions. Let `L` be a constant, also chosen there. For `j <= n` put

```text
I_(j,n)(r)  =  ∫ w_j(a) · #{ x : dist(x, a) <= L 2^j, r cuts x } dμ(a).
```

The sum of `I_(j,n)(r)` over all `r` is at most `C V(L 2^j) ∫ w_j`. So the mean over `r` is at most `C V(2^j) 2^(-n) ∫ w_j`. Weigh these inequalities with `2^(-(n-j)/2)` and add them over `j <= n`, and add in the same way the ones for `μ{x : r cuts x} <= C 2^(-n)`. We find one `r = r_n` with

```text
I_(j,n)(r_n)  <=  C 2^((n-j)/2) V(2^j) 2^(-n) ∫ w_j     for all j <= n,
```

and `μ{x : r_n cuts x} <= C 2^(-n)`. Let `P_j` be the common refinement of all `Q_n^(r_n)`, `n >= j`, and let `U_j` be the set of all `x` such that `x` and some `s^-1 x` lie in different pieces of `P_j`. Since `2^((n-j)/2) 2^(-n) = 2^(-j) 2^(-(n-j)/2)`, summing over `n >= j` gives

```text
∫ w_j(a) · #{ x in U_j : dist(x, a) <= L 2^j } dμ(a)  <=  C V(2^j) 2^(-j) ∫ w_j,      (1)
μ(U_j)  <=  C 2^(-j).                                                                  (2)
```

`P_j` has pieces of diameter at most `2^(j+2)`, each lies in a piece of `P_(j+1)`, and by (2) almost every point lies in only finitely many `U_j`. Let `P_0` be the partition into single points, and `U_0 = X`.

## 2. The strips

Fix a measurable linear order on `X`. For two points `a < b` of an orbit let `[a, b]` be a shortest path that depends only on the element of `Γ` that takes `a` to `b`, and let `[b, a]` be the same path backwards. (Without the order this is not possible if the element has order 2, since it then takes `b` to `a` as well.) For three points at distances at most `t`, `t >= 1`, choose a 2-chain `Δ(a, b, b')` with

```text
boundary of Δ(a, b, b')  =  [a, b] + [b, b'] + [b', a]
```

and at most `A (3t)^D` cells, such that the choice depends only on the two elements of `Γ` that take `a` to `b` and to `b'` and on the order of the three points. So for two given elements there are at most 6 chains. If two of the three points are equal, the right side is 0, and we take `Δ = 0`.

In each piece of `P_j`, `j >= 1`, fix a root. For each piece choose at random a point in the ball of radius `2^j` round its root, uniformly, and independently for all pieces and all `j`. Let `a_j(x)` be the point chosen for the piece of `x`, and `a_0(x) = x`. The distance of `a_j(x)` from `x` is at most `2^(j+3)`. For an edge `e` from `x` to `x' = s^-1 x` put

```text
T_j(e)  =  Δ(a_j(x), a_j(x'), a_(j+1)(x))  +  Δ(a_j(x'), a_(j+1)(x'), a_(j+1)(x)).
```

To `T_0(e)` we add a 2-chain with the boundary `e - [x, x']`; this is a closed path of length at most 2, and the chain depends only on `s` and on the order of `x` and `x'`. (It is needed if the shortest path from `x` to `x'` is not the edge `e` itself, for example if a generator and its inverse are both in `S`.) If `j >= 1` and `x` is not in `U_j`, then `x` and `x'` have the same points from level `j` on, and `T_j(e) = 0`. For `j >= 1` the boundary of `T_j(e)` is

```text
[a_j(x), a_j(x')] - [a_(j+1)(x), a_(j+1)(x')] + [a_j(x'), a_(j+1)(x')] - [a_j(x), a_(j+1)(x)].   (3)
```

and for `j = 0` it is the same with `e` in the place of the first term. Let `b(e)` be the mean, over the random points, of the sum over `j >= 0` of `c(T_j(e))`. Almost every `x` lies in only finitely many `U_j`, and each `T_j(e)` has only finitely many possible values. So for almost every `x` this is a finite sum of finite means. Step 3 is needed only for its size.

**The boundary is right.** Let `σ` be a 2-cell with the boundary edges `e_1, ..., e_m`. For almost every orbit there is an `N` such that all corners of `σ` lie in one piece of `P_N`. Fix the random points. By (3) the chain that is the sum of all `T_j(e_i)`, `j < N`, has the boundary `e_1 + ... + e_m`: the first two terms in (3) telescope in `j`, and at level `N` all points are equal; the last two terms cancel around the closed path. (An edge that is run through backwards enters with a minus sign.) So this chain minus `σ` is a finite 2-cycle, and `c` is 0 on it. So the sum of all `c(T_j(e_i))` is `c(σ)`. This holds for every choice of the random points, so it holds for the means.

## 3. The size

For an edge `e` from `x` to `s^-1 x` let `G_j(x)` be the mean of the sum of `|c(σ)|` over all cells `σ` of `T_j(e)`, with multiplicity, summed over the finitely many `s`. It is 0 outside `U_j`. We claim

```text
∫ G_j dμ  <=  C 2^(j(D-1)) |c|.                                                    (4)
```

Let first `j >= 1`. Take the first triangle, `Δ(a, b, b')` with `a = a_j(x)`, `b = a_j(x')`, `b' = a_(j+1)(x)`. It is 0 unless `a_j(x)` and `a_j(x')` belong to different pieces. Then the three points are independent and uniform in balls of radius `2^j`, `2^j`, `2^(j+1)`. So every triple `(a, b, b')` has at most the probability `C V(2^j)^(-3)`. All distances between `x, a, b, b'` are at most `L 2^j` for a suitable constant `L`. Define

```text
w_j(a)  =  sum over all b, b' within L 2^j of a, and over all cells σ of Δ(a, b, b'), of |c(σ)|.
```

This does not depend on the partitions. By the choice of `Δ`, for each of the at most `V(L 2^j)^2` pairs of group elements there are at most 6 chains `Δ`, each with at most `C 2^(jD)` cells, at places that are fixed as seen from `a`. Since `μ` is invariant,

```text
∫ w_j dμ  <=  C V(2^j)^2 2^(jD) |c|.
```

The mean for the first triangle is at most `C V(2^j)^(-3)` times the sum of `w_j(a)` over all `a` within `L 2^j` of `x`, and only `x` in `U_j` count. Integrate over `x`, and exchange the roles of `x` and `a`, which is allowed since `μ` is invariant. By (1) we get at most

```text
C V(2^j)^(-3) · V(2^j) 2^(-j) · V(2^j)^2 2^(jD) |c|  =  C 2^(j(D-1)) |c|.
```

The second triangle is 0 unless `x` and `x'` lie in different pieces of `P_(j+1)`. Then `a_j(x')`, `a_(j+1)(x')`, `a_(j+1)(x)` are independent, and the same computation applies, with a function `w_j` of the same kind; we use the sum of the two. For `j = 0` one corner or two corners are fixed, all distances are bounded, and (4) holds with a constant. This proves (4).

Let `p < 1/D`; so `p < 1`. By (2), (4) and the inequality of Hölder

```text
∫ G_j^p dμ  <=  μ(U_j)^(1-p) ( ∫ G_j dμ )^p  <=  C 2^(-j(1-p)) 2^(j p (D-1)) |c|^p  =  C 2^(-j(1 - pD)) |c|^p.
```

The sum over `j` is finite. By `(u + v)^p <= u^p + v^p` the sum of all `G_j` is in `L^p`. It bounds `|b|`, so `b` is in `L^p`. Nothing in the construction depends on `p`. QED

## The two examples and the consequence

*`Z^d`.* Closed paths of length `n` bound at most `C n^2` squares. The class of the Heisenberg group, taken over `Z^2` and pulled back to `Z^d`, has a centre with distortion exponent 2.

*The Heisenberg group `H`.* Closed paths of length `n` bound areas of at most `C n^3` (S. Gersten, D. Holt and T. Riley, *Isoperimetric inequalities for nilpotent groups*, Geom. Funct. Anal. 13 (2003), 795-814, prove the bound `n^(k+1)` for class `k`, and credit the case of `H` to D. Epstein and others, 1992, and to Gersten). The group `E` of `moving-lines-to-infinity-sees-more-than-growth` is a central extension of `H` whose centre has distortion exponent 3.

*Cycles in `H`.* The complex `K` of that page is the 2-skeleton of a complex `K_3` with one 3-cell for each element of `H`, on which `H` acts freely; it is a cell structure of `R^3`. In the dual complex the vertices are the 3-cells, the edges are the 2-cells of `K`, and the 2-cells are the edges of `K`. It has one vertex for each element of `H`, and, as was shown there relation by relation, its edges and 2-cells are those of the Cayley complex of `<x, y, c | xc = cx, yc = cy, xy = cyx>`. A 1-chain `z` on `K` is a function on the 2-cells of the dual complex. If `z` has no boundary, this function is 0 on the boundary of each dual 3-cell. The dual complex is contractible, so each finite 2-cycle is a sum of such boundaries, and `z` is a 2-cocycle. A 2-chain `h` on `K` is a function on the dual edges, and "the boundary of `h` is `z`" says, up to signs, that the sum of `h` along the boundary of each dual 2-cell is `z`. So the theorem gives `h`.
