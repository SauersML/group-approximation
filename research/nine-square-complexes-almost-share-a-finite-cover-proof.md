---
rg: 2
id: nine-square-complexes-almost-share-a-finite-cover-proof
kind: route
title: Check the nine squares with addition modulo 3, and go around a closed loop to exclude an exact common cover
target: nine-square-complexes-almost-share-a-finite-cover
requires: []
---

All numbers are modulo 3 unless they are used as indices. Notation is that of the target.

**Item 1.** The link of the vertex of a square complex with one vertex has one vertex for each end of a loop and one edge for each corner of a square. In `X` the four corners of the square `(i,j)` join: the start of `h_i` with the start of `v_j`; the end of `h_i` with the start of `v_(i-j)`; the start of
`h_(i+j)` with the end of `v_j`; the end of `h_(i+j)` with the end of `v_(i-j)`. Each of the maps `(i,j) -> (i,j), (i,i-j), (i+j,j), (i+j,i-j)` is a bijection; the last has determinant `-2 = 1`. So the link is the complete bipartite graph `K_(6,6)`, without double edges. The same
holds for `Y`. A complete square complex of this kind has the product of two trees as universal cover (Wise; Burger and Mozes), here `T_6 x T_6`.

**Item 3.**

*The labels obey the rule of `X`.* Take an edge `e : (s,u) -> (s+1,u')` of `A` with number `w` and an edge `k : (r,c) -> (r+1,c')` of `B` with number `d`. The square `e x k` has

```text
bottom  e x (r,c)        i = p_r + c_s
left    (s,u) x k        j = u_(r+1) + q_s
top     e x (r+1,c')     p_(r+1) + c'_s = p_r + u_(r+1) + c_s + q_s = i + j
right   (s+1,u') x k     u'_(r+1) + q_(s+1) = p_r - u_(r+1) + c_s - q_s = i - j.
```

So `f` extends to a cellular map on the squares. For `g` the square has bottom and top `h_w`, left and right `v_d`.

*Edges that leave a vertex.* Let `s < n`. At the vertex `((s,u),(r,c))` the edge `w` has the `f`-label `p_r + c_s = w + (u_1 + ... + u_r) + c_s`. This is a bijection in `w`. Let `r < n`. By induction `q_s = (-1)^s d + (a number that depends only on c and s)`. So the label `u_(r+1) + q_s` of the edge `d` is
a bijection in `d`.

*Edges that arrive.* Let `s >= 1` and let `(s,u')` be given. For each `w` there is exactly one `u` such that the edge `w` at `(s-1,u)` ends at `(s,u')`: put `p_0 = w` and, one after the other, `u_r = p_(r-1) - u'_r` and `p_r = p_(r-1) + u_r`. So `p_r = 2 p_(r-1) - u'_r = -p_(r-1) - u'_r`, and
`p_r = (-1)^r w + (a number that depends only on u' and r)`. The label of this edge at `(r,c)` is `p_r + c_(s-1)`, a bijection in `w`. Let `r >= 1` and let `(r,c')` be given. For each `d` there is exactly one `c`: put `q_0 = d` and, one after the other, `c_s = c'_s - q_s` and
`q_(s+1) = c_s - q_s = c'_s - 2 q_s = c'_s + q_s`. So `q_s = d + (a number that depends only on c' and s)`, and the label `u_r + q_s` of this edge at `(s,u)` is a bijection in `d`.

*Links.* The link of a vertex of `A x B` is complete bipartite. By the last two paragraphs `f` and `g` are injective on its vertices and preserve the two sides. The link in `X` and `Y` has no double edges, so `f` and `g` are injective on links. If `0 < s < n` and `0 < r < n`, there are three
horizontal edges that leave, three that arrive, and the same vertically. So both maps are bijective on the 6 + 6 vertices of the link, hence isomorphisms of `K_(6,6)`.

*Counting.* Each floor `s` of `A` has `3^n` vertices, and each floor `r` of `B` too. So the share of vertices with `0 < s < n` and `0 < r < n` is `((n-1)/(n+1))^2`.

**Item 2.** Suppose that a finite complex `Z` covers `X` and `Y`; we may take it connected.

*Reduction to a product.* `pi_1(Z)` is a subgroup `K` of finite index in `pi_1(Y) = F x F'`. The groups `K ∩ F` and `K ∩ F'` have finite index in `F` and `F'`. Their product is contained in `K` and belongs to a cover of `Z` of the form `P x Q` with finite graphs `P` and `Q`. So `P x Q` covers `X`. On each link this covering
is an isomorphism `K_(6,6) -> K_(6,6)`, so it preserves or exchanges the horizontal and the vertical side, and the choice is the same at all vertices because `P x Q` is connected. If it exchanges them, exchange the names of `P` and `Q`. So horizontal edges go to horizontal edges.

*A closed directed path.* Pull back the directions and the labels of `X` to `P x Q`. Opposite edges of a square of `X` have the same direction, and `Q` is connected. So the direction of `e x {b}` does not depend on the vertex `b` of `Q`, and `P` becomes a directed graph. Each of its vertices has three outgoing edges. As `P` is
finite, it has a closed directed path `e_1,...,e_k` with `k >= 1`, from a vertex `a` to `a`. In the same way `Q` is directed, with three outgoing edges at each vertex.

*Going around.* Fix a vertex `b` of `Q` and let `w_l` be the label of `e_l x {b}`. For `m >= 1` and a word `u = (u_1,...,u_m)` there is exactly one directed path of length `m` in `Q` that starts at `b` and has the labels `u_1,...,u_m` in `{a} x Q`, because the three outgoing edges have
three different labels. Let `D_w(u)` be the word `u'` given by `p_0 = w`, `p_r = p_(r-1) + u_r`, `u'_r = p_(r-1) - u_r`. By the rule of `X` the labels of this path are `D_(w_1)(u)` over the end of `e_1`, then `D_(w_2) D_(w_1)(u)` over the end of `e_2`, and so on. After `k` steps we are back over `a`. So
`D_(w_k) ... D_(w_1)` is the identity on words of length `m`, for every `m`.

*Contradiction.* `D_w` is an affine map whose linear part `D` does not depend on `w`. So `D^k` is the identity for every `m`. Write a word as a polynomial `u(z) = u_1 z + ... + u_m z^m` and calculate modulo `z^(m+1)`. For `w = 0` we have `p(z) = u(z)/(1-z)`, so

```text
D u = z p(z) - u(z) = u(z) (2z - 1)/(1 - z) = - u(z) (1 + z)/(1 - z).
```

So `(-1)^k (1+z)^k = (1-z)^k` modulo `z^m` for every `m`, hence as polynomials over the field with three elements. At `z = 1` the left side is `(-2)^k = 1` and the right side is `0`. This is a contradiction. QED
