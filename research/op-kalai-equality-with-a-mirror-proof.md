---
rg: 2
id: op-kalai-equality-with-a-mirror-proof
kind: route
title: The exact count determines the body by its section and a subspace; corners of the section stay corners modulo this subspace, so the subspace respects products and a factor splits off
target: op-kalai-equality-with-a-mirror
requires: [op-kalai-a-mirror-is-worth-a-dimension, op-kalai-equality-up-to-dimension-four]
---
**Conventions.** Polytopes are centrally symmetric about 0 with interior points in their space, faces are nonempty, `f` counts the faces with the polytope itself, `ext` is the set of vertices. A proper face never contains `x` and `-x`. For polytopes `A ⊂ V_A`, `B ⊂ V_B` the product `A × B` lies in `V_A ⊕ V_B`, and `A ⊕ B` is the convex hull of `A` and `B`; it is the polar body of `A° × B°`. We have `f(A × B) = f(A)f(B)` and `f(A°) = f(A)`. For a subspace `L` of `V` and `Q ⊂ V` let `Q/L` be the image of `Q` in `V/L`. Its polar body is `Q° ∩ L^⊥`, where `L^⊥ ⊂ V*`. The polar body of `Q ∩ L` is the image of `Q°` under restriction to `L`. Points of `V* ` are written as linear functions. The *relative interior* is meant when we say "inner point" of a face. Each point is an inner point of exactly one face; this is the smallest face that contains it.

**Complements.** Let `A ⊆ F ⊆ B` be faces. A largest face `G` with `A ⊆ G ⊆ B` and `G ∩ F = A` has `G ∨ F = B`, where `∨` is the smallest face containing both ([[op-kalai-up-to-dimension-four-proof]], Section 1).

## 1. Hanner polytopes

A Hanner polytope of dimension 1 is a segment. One of dimension at least 2 is `A × B` or `A ⊕ B` with Hanner polytopes `A, B` of smaller dimension. This holds for linear images and polar bodies too, since `(A × B)° = A° ⊕ B°`.

**(H1)** *If `h` is a vertex of a Hanner polytope and `y` a vertex of its polar body, then `y(h) = ±1`.* The vertices of `A × B` are the pairs of vertices, and the vertices of its polar body are those of `A°` and of `B°`. So this follows by induction, and for `A ⊕ B` by polarity.

**(H2)** *If `X × Y` is a Hanner polytope and `X, Y` have dimension at least 1, then `X` and `Y` are Hanner polytopes.* Induction on the dimension of `H = X × Y`. *First let `H = A × B` with Hanner polytopes `A, B`.* Each vertex of `H°` lies in `V_X*` or in `V_Y*`, and also in `V_A*` or in `V_B*`. The vertices in `V_X*` span `V_X*`. So `V_X* = (V_X* ∩ V_A*) ⊕ (V_X* ∩ V_B*)`, and in the same way for `V_Y*, V_A*, V_B*`. So there are polytopes with `X = X_A × X_B`, `Y = Y_A × Y_B`, `A = X_A × Y_A`, `B = X_B × Y_B`, where some of them may be points. By induction, applied to `A` and `B`, those that are not points are Hanner polytopes. So `X` and `Y` are. *Now let `H = A ⊕ B`.* Then each vertex of `H` lies in `V_A` or in `V_B`. Let `(x,y)` be one in `V_A` and `(x',y')` one in `V_B`. The vertices `(x,y')` and `(x',y)` have the same sum as these two. Compare the components in `V_A` and `V_B`: they cannot both lie in `V_A`, or both in `V_B`, so one of them is `(x,y)` and the other is `(x',y')`. So `x = x'` or `y = y'`. The same holds with `(-x',-y')` in place of `(x',y')`. As `x` and `y` are vertices, they are not 0, so `x = x'` and `x = -x'` do not both hold, and the same for `y`. So `(x',y') = ±(x,-y)`. So `B` has only two vertices, and `A` also. So `H` has dimension 2, and `X, Y` are segments. ∎

**(H3)** *Let `A` be a Hanner polytope of dimension `a` and `A_+` a facet. Then `f(A_+) <= 3^{a-1}`. If equality holds, then `A = A' × [-1,1]` and `A_+ = A' × {1}`, where `A'` is a Hanner polytope or a point.* For `a = 1` this is clear. If `A = A_1 × A_2`, then `A_+` is, up to order, `C × A_2` with a facet `C` of `A_1`, and the claim follows by induction. Let `A = A_1 ⊕ A_2`, of dimensions `a_1, a_2`. Then `A_+` is the convex hull of a facet `C_1` of `A_1` and a facet `C_2` of `A_2`, and its faces are the convex hulls of a face of `C_1` or the empty set and a face of `C_2` or the empty set, not both empty. With `u = 3^{a_1 - 1}`, `v = 3^{a_2 - 1}` we get `f(A_+) <= (u+1)(v+1) - 1 = uv + u + v <= 3uv = 3^{a-1}`. If equality holds, then `u = v = 1`, so `A` is a parallelogram and `A_+` a side of it. ∎

## 2. The body is determined by `Q` and `L`

Let `P` be as in part 1. Let `n = d - 1`, let `H = e^⊥`, and scale `e` so that the largest value of the coordinate `s` (in the direction of `e`) on `P` is 1. We write points as `(x,s)` with `x` in `H`. Let `Q = P ∩ H`. By the Lemma in [[op-kalai-a-mirror-is-worth-a-dimension-proof]], `F = e + F_0` and `F* = e + F*_0` (in `F*` we write `e` for the coordinate function `s`), where `F_0` lies in a subspace `L` of `H` and `F*_0` in `L^⊥` (in `H*`), both are centrally symmetric about 0 and span these spaces, and `Q` is also the projection of `P` along `e`. Let `k = dim L`. As `F, F*, Q` are Hanner polytopes,

    2·f(F)·f(F*) + f(Q) = 2·3^k·3^{n-k} + 3^n = 3^d = f(P).

So the count in part 1 of that page is exact: each pair `(A,B)` has a face in the upper end, different pairs have different ones, and there are exactly as many pairs as faces in the upper end. And we have, with the proof given there:

- **(E1)** For a face `A` of `F` and a proper face `B` that contains `F` there is exactly one face `G` with `G ∩ F = A` and `G ∨ F = B`.
- **(E2)** If `G` meets `F` and not `-F`, then `G ∨ F ≠ P`.
- **(E3)** A face that meets both or neither of `F, -F` is of the form `P ∩ (K × R)` with a face `K` of `Q`. So it is mapped to itself by the reflection.

A vertex of `P` that is not in `F` or `-F` lies in `H` by (E3). So

    P is the convex hull of Q, F and -F.                                       (1)

The polar body `P°` has the same properties, with `Q°` in place of `Q`, `F*` in place of `F`, and `L^⊥` in place of `L`. So `P°` is the convex hull of `Q°, F*, -F*`, that is,

    P = { (x,s) : x in Q, |s| + y(x) <= 1 for all y in F*_0 }.

For `s = 1` this gives `F_0 = {x in Q : y(x) <= 0 for all y in F*_0} = Q ∩ L`. By polarity `F*_0 = Q° ∩ L^⊥`, the polar body of `Q/L`. Let `N(x)` be the norm of `x + L` for the unit ball `Q/L`. Then

    P = { (x,s) : x in Q, |s| + N(x) <= 1 },   F = e + (Q ∩ L).                 (2)

The three bodies `Q`, `Q ∩ L`, `Q/L` are Hanner polytopes with `3^n`, `3^k`, `3^{n-k}` faces.

**(V)** *If `w` is a vertex of `Q` and not in `L`, then `w + L` is a vertex of `Q/L`.*

*Proof.* First, `w` is a vertex of `P`: otherwise it is an inner point of a face `G` of `P` of dimension at least 1; `G ∩ H` is a face of `Q` with the inner point `w`, so it is `{w}`; so `G` is an edge with ends on both sides of `H`; by (1) these are in `F` and in `-F`, so `w` lies in `L`, a contradiction. As `s` is not largest at `w`, there is an edge `[w,p]` of `P` with `s(p) > 0`, and by (1), `p` is a vertex of `F`. The edge `E = [w,p]` meets `F` in `p` and does not meet `-F`. So by (E2), `B = E ∨ F` is a proper face. By (E1), `E` is the only face `G` with `G ∩ F = p` and `G ∨ F = B`. By the remark on complements it is the only largest face among the faces `G` of `B` with `G ∩ F = p`, so all these faces lie in `E`. Suppose that there is a face `B'` with `F ⊂ B' ⊂ B`, different from both. There is a face `G'` with `G' ∩ F = p` and `G' ∨ F = B'`. It lies in `E`, and it is not `p`, so it is `E`, and `B' = B`, a contradiction. So `B` is a minimal face above `F` (`B ≠ F`, since `w` is in `B`). So the dual face of `B` is a facet of `F*`. As `p` is in `F`, `B` is the smallest face that contains `F` and `w`; so its dual face consists of the points `e + y` of `F*` with `y(w) = 1`, `y` in `(Q/L)°`. So `y(w) = 1` defines a facet of `(Q/L)°`, and `w + L` is a vertex of `Q/L`. ∎

By (H1) and polarity:

**(3)** *If `w` is in `ext Q` and `η` in `ext (Q/L)°`, then `η(w) = ±1`, or `w` is in `L` and `η(w) = 0`.*

**(3')** *If `y` is in `ext Q°` and not in `L^⊥`, then `y(l) = ±1` for all `l` in `ext (Q ∩ L)`.*

**Counting with types.** For `η` in `ext (Q/L)°` let `C_η` be the facet `s + η(x) = 1` of `P`. These are the facets that contain `F`. We claim:

**(T)** *Let `L ≠ H` and let `η` be in `ext (Q/L)°`; so `η ≠ 0`. The faces `φ` of `Q` that have an inner point `x` with `N(x) < 1`, `η(x) = N(x) > 0` and `η'(x) < N(x)` for all other `η'` in `ext (Q/L)°` are exactly `3^k` many.*

*Proof.* Let `φ` and `x` be such, and let `G` be the smallest face of `P` that contains `z = (x, 1 - N(x))`. The facets that contain `z` are `C_η` and those of the form `y = 1` with a vertex `y` of `Q°` with `y(x) = 1`. (By (1) for `P°`, the vertices of `P°` outside `±F*` are vertices of `Q°`. Conversely a vertex `y` of `Q°` with `y(x) = 1 > N(x)` is not in `L^⊥`, so by (V) for `P°` it is a vertex of `P°`.) (The facet opposite to some `C_{η'}` does not contain `z`, because `-s + η'(x) <= -1 + 2N(x) < 1`.) So `G` depends only on `φ`, and different `φ` give different `G`. The face `G` lies in `C_η` and not in its image under the reflection. So by (E3) it meets exactly one of `F, -F`, and this is `F`, since `s = -1` on `-F` and `|η| <= 1`, so `C_η` does not meet `-F`. The only facet that contains `F` and `G` is `C_η`. So `G ∨ F = C_η`. Conversely let `G` be a face with `G ∩ F` not empty and `G ∨ F = C_η`, and `(x,s)` an inner point of it. Then `s = 1 - η(x)`, and `C_η` is the only `C_{η'}` that contains this point, so `η'(x) < η(x)` for the other `η'`. As `-η` is among these, `η(x) > 0`. And `s > 0`, because `s >= 0` on `C_η` and `s = 1` somewhere in `G`. So `N(x) = η(x) < 1`, and `x` is an inner point of a face `φ` as described. By (E1) the number of these `G` is `f(F) = 3^k`. ∎

(If `η` is the only pair, `ext (Q/L)° = {η, -η}`, this is the count for the points with `0 < η(x) < 1`.)

## 3. Part 1

Induction on `d`. If `L = 0`, then `N` is the norm of `Q`, and `P = Q ⊕ [-e,e]`. If `L = H`, then `N = 0` and `P = Q × [-e,e]`. In both cases `P` is a Hanner polytope. For `n <= 1` there is no other case. Let `n >= 2` and `0 ≠ L ≠ H`. If `Q` is not a product of Hanner polytopes of smaller dimension, then `Q°` is, and we replace `P` by `P°`. So let `Q = A × B` with Hanner polytopes `A, B` of dimensions `a, b >= 1`. The vertices of `Q` are the pairs `(a',b')` with `a'` in `ext A` and `b'` in `ext B`. A linear function `η` on `H` has two parts, `η(x_A,x_B) = η_A(x_A) + η_B(x_B)`.

### Case I: some `η` in `ext (Q/L)°` has two parts different from 0

Let `α > 0` be the maximum of `η_A` on `A`, and `β > 0` that of `η_B` on `B`. As `η` is in `Q°`, `α + β <= 1`. By (3), `η` has only the values `0, 1, -1` on `ext Q`. The value `α - β` is attained, so `α = β`. The value `α + β` is attained, so `α = β = 1/2`. For each vertex `a'` of `A` both `η_A(a') + 1/2` and `η_A(a') - 1/2` are attained, so `η_A(a') = ±1/2`. In the same way `η_B = ±1/2` on `ext B`. Let `A_+` and `A_- = -A_+` be the faces of `A` with `η_A = 1/2` and `-1/2`, and `B_+`, `B_-` those of `B`. As `A` is the convex hull of `A_+` and `-A_+`, these two span `V_A`, and `A_+` lies in a hyperplane that does not contain 0; so `dim A_+ = a - 1`, and `A_+` is a facet of `A`. In the same way `B_+` is a facet of `B`.

By (3), the vertices `(a',b')` with `a'` in `A_+` and `b'` in `B_-` lie in `L`. The differences of these vertices span a space of dimension `(a-1) + (b-1)`, on which `η_A = 0` and `η_B = 0`. Together with one of the vertices they span a space of dimension `a + b - 1 = n - 1`. As `η = 0` on `L`, `L` is the kernel of `η`. So `k = n - 1`, `Q/L` is a segment and `N = |η|`.

Let `x = f(A_+)`, `y = f(B_+)`, and let `M_A` be the number of the faces of `A` that lie neither in `A_+` nor in `A_-`, and `M_B` in the same way. So `2x + M_A = 3^a` and `2y + M_B = 3^b`. On the inner points of such a face `2η_A` takes exactly the values between `-1` and `1`, both excluded. The faces of `Q` are the products `φ_A × φ_B`. The faces of `Q ∩ L` correspond to the faces of `Q` that have an inner point in `L`, that is, with `2η_A + 2η_B = 0`. These are the products with `φ_A ⊆ A_+`, `φ_B ⊆ B_-`, or with `φ_A ⊆ A_-`, `φ_B ⊆ B_+`, or with both of the third kind. By (T), the faces with an inner point with `0 < 2η_A + 2η_B < 2` are also `3^{n-1}` many. These are the products with `φ_A ⊆ A_+` and `φ_B` of the third kind, or the other way round, or with both of the third kind. So

    2xy + M_A M_B = 3^{n-1} = x M_B + y M_A + M_A M_B.

Put `p = M_A/x`, `r = M_B/y`. The equation of the two sides says `p + r = 2`. And `(2x + M_A)(2y + M_B) = 3^n = 3(2xy + M_A M_B)` says `(2 + p)(2 + r) = 6 + 3pr`, that is, `8 + pr = 6 + 3pr`, so `pr = 1`. So `p = r = 1`, and `3x = 3^a`, `3y = 3^b`. By (H3), `A = A' × [-1,1]` with `A_+ = A' × {1}`, and `B = B' × [-1,1]` with `B_+ = B' × {1}`. Let `z_1`, `z_2` be the coordinates in the two intervals. Then `η = (z_1 + z_2)/2`, and by (2), `P = A' × B' × R` with

    R = { (z_1,z_2,s) : |z_1| <= 1, |z_2| <= 1, |s| + |z_1 + z_2|/2 <= 1 }.

With `g = (z_1 - z_2)/2` and `h = (z_1 + z_2)/2` the conditions are `|g| + |h| <= 1` and `|s| + |h| <= 1`. So `R` is a double pyramid over a parallelogram, a linear image of the octahedron. So `P` is a Hanner polytope.

### Case II: every `η` in `ext (Q/L)°` has a part equal to 0

These `η` span `L^⊥`. So `L^⊥` is the direct sum of its intersections with `V_A*` and `V_B*`, and `L = L_A ⊕ L_B` with `L_A ⊂ V_A`, `L_B ⊂ V_B`. So

    Q ∩ L = (A ∩ L_A) × (B ∩ L_B),   Q/L = A/L_A × B/L_B,   N(x_A,x_B) = max(N_A(x_A), N_B(x_B)),

where `N_A` and `N_B` are the norms modulo `L_A` and `L_B`. By (H2) the factors of `Q ∩ L` and of `Q/L` that are not points are Hanner polytopes.

**Case IIa: `L_A = V_A` or `L_B = V_B`.** Let `L_A = V_A`. By (2), `P = A × P_B` with `P_B = {(x_B,s) : x_B in B, |s| + N_B(x_B) <= 1}`. This is a polytope of dimension `d - a < d` with the mirror `s = 0`, and `f(P_B) = 3^{d-a}`. Its section is `B`, its highest face is `e + (B ∩ L_B)`, and the dual face is a translate of `(B/L_B)°`. All three are Hanner polytopes or points. (If `B ∩ L_B` or `B/L_B` is a point, then `P_B` is `B ⊕ [-e,e]` or `B × [-e,e]`.) By induction `P_B` is a Hanner polytope, and so is `P`.

**Case IIb: `L_A ≠ V_A` and `L_B ≠ V_B`.** As `L ≠ 0`, we may assume `L_B ≠ 0`. We show that `B ∩ L_B` is a factor of `B` and of `P`.

*(i) For every vertex `b'` of `B`, `b' + L_B` is a vertex of `B/L_B`, so `N_B(b') = 1`; and in the same way for `A`.* As the vertices of `A` span `V_A`, there is a vertex `a'` of `A` that is not in `L_A`. So `(a',b')` is not in `L`, and by (V), `(a',b') + L` is a vertex of `Q/L = A/L_A × B/L_B`.

*(ii) A face `φ` of `B` that contains a point with `N_B < 1` has an inner point in `L_B`.* Let `U` be the set of the faces of `B` that contain a point with `N_B < 1`; then, as `N_B` is convex and at most 1 on `B`, `N_B < 1` at every inner point. The faces of `B` with an inner point in `L_B` belong to `U`, and there are `f(B ∩ L_B)` of them. We have to show that `U` has no more elements. Choose a vertex `η` of `(A/L_A)°`; this is possible since `L_A ≠ V_A`. Let `Z` be the set of the faces `ψ` of `A` that have an inner point `u` with `N_A(u) < 1`, `η(u) = N_A(u) > 0` and `η'(u) < N_A(u)` for all other `η'` in `ext (A/L_A)°`.

- *`Z` has at least `f(A ∩ L_A)` elements.* Let `P_A = {(u,s) : u in A, |s| + N_A(u) <= 1}`, `F_A = e + (A ∩ L_A)` its highest face, and `C` the facet `s + η(u) = 1`. For each face `A_1` of `F_A` there is a face `G` of `P_A` with `G ∩ F_A = A_1` and `G ∨ F_A = C`. As in the second half of the proof of (T), an inner point `(u,s)` of `G` gives a point `u` as required, and `G` is determined by the face of `A` that has `u` as an inner point. So different `A_1` give different elements of `Z`.
- *For `ψ` in `Z` there are such points `u` with `N_A(u)` as close to 1 as we want.* Let `u` be one such point. As `η(u) > 0`, some vertex `a'` of `ψ` has `η(a') > 0`, and by (i) and (H1), `η(a') = 1`. For `0 <= t < 1` the point `u_t = (1-t)u + ta'` is an inner point of `ψ`, and `η(u_t) = (1-t)N_A(u) + t >= N_A(u_t)`, so there is equality. For the other `η'`, `η'(u_t) < η(u_t)`. And `η(u_t)` tends to 1.
- So for `ψ` in `Z` and `φ` in `U` there are inner points `u` of `ψ`, as in the definition of `Z`, and `v` of `φ` with `N_B(v) < N_A(u) < 1`. Then `(u,v)` is an inner point of `ψ × φ` as in (T), for the vertex `(η,0)` of `(Q/L)°`. So `|Z|·|U| <= 3^k = f(Q ∩ L) = f(A ∩ L_A)·f(B ∩ L_B)`. So `|U| <= f(B ∩ L_B)`.

*(iii) `B` is a product.* Let `K = B ∩ L_B`, of dimension at least 1. By (ii), `φ -> φ ∩ L_B` is a bijection from `U` to the set of faces of `K` that preserves inclusions in both directions. For a vertex `l` of `K` let `φ_l` be the face in `U` with `φ_l ∩ L_B = {l}`; so `l` is an inner point of `φ_l`. All faces of `B` that contain `φ_l` are in `U`. So the faces between `φ_l` and `B` correspond to the faces of `K` that contain `l`, and

    dim φ_l = dim B - dim K = dim V_B/L_B.

Let `D_l` be the space of the directions of `φ_l`. As `φ_l ∩ L_B` is only the inner point `l`, `D_l ∩ L_B = 0`. So `V_B = L_B ⊕ D_l`. A proper face of `φ_l` in `U` would have an inner point in `L_B`; this would be `l`, which is an inner point of `φ_l`. So the proper faces of `φ_l` are not in `U`, and `N_B = 1` on them.

*`D_l` does not depend on `l`.* Let `Y` be the set of the vertices `y` of `B°` that are not 0 on `L_B`. Such a `y` is a vertex of `Q°` and not in `L^⊥`. So `y(l) = ±1` for all `l` in `ext K`, by (3') (the vertices of `Q ∩ L` are the pairs of vertices of `A ∩ L_A` and `K`). As `|y| <= 1` on `φ_l` and `l` is an inner point, `y` is constant on `φ_l`, so `y = 0` on `D_l`. Let `D` be the space where all `y` in `Y` are 0. As `K` is the set of the points of `L_B` where `y <= 1` for all `y` in `Y`, and `K` is bounded, `D ∩ L_B = 0`. So `D_l ⊆ D` and `dim D <= dim V_B/L_B = dim D_l`, and `D_l = D`.

*`φ_l = l + B''` with `B'' = {x in D : N_B(x) <= 1}`.* `φ_l - l` is a convex body in `D` that contains 0 as an interior point, `N_B <= 1` on it, and `N_B = 1` on its boundary. So it is `B''`.

*Every vertex `w` of `B` lies in some `φ_l`.* Let `φ` be a smallest element of `U` that contains `w`. By (i), `N_B(w) = 1`, so `φ` has dimension at least 1. A facet `ζ` of `φ` that contains `w` is not in `U`. So `N_B = 1` on `ζ`. Let `η` be a point of `(B/L_B)°` with the value 1 at an inner point of `ζ`. Then `η = 1` on `ζ`, and not on all of `φ`, so `ζ` is the part of `φ` with `η = 1`. So near `w` the face `φ` is described, in its affine hull, by inequalities `η <= 1` with functions `η` that are 0 on `L_B`. If `φ ∩ L_B` had dimension at least 1, there would be `v ≠ 0` in `L_B` that is a direction of `φ`, and `w + εv` and `w - εv` would lie in `φ` for small `ε`. This is impossible, since `w` is a vertex. So `φ ∩ L_B` is a vertex `l` of `K` (it is a face of `K` of dimension 0), and `φ = φ_l`.

So `B` is the convex hull of the sets `l + B''`, `l` in `ext K`. So `B = K × B''`, with `V_B = L_B ⊕ D`.

*(iv) The end.* So `Q = A × K × B''` and `L = L_A ⊕ L_B`, and for `x = (x_A, x_K, x_D)` we have `N(x) = max(N_A(x_A), N_B(x_D))`. By (2), `P = K × P'` with

    P' = { (x_A,x_D,s) : x_A in A, x_D in B'', |s| + max(N_A(x_A), N_B(x_D)) <= 1 }.

This is a polytope of dimension `d - dim K < d` with the mirror `s = 0`. Its section is `A × B''`, its highest face is `e + (A ∩ L_A)`, and the dual face is a translate of `(A/L_A × B'')°`, where `B''` is a linear image of `B/L_B`. By (H2) `K`, `B''`, and `A ∩ L_A` if it is not a point, are Hanner polytopes. So `f(P') = 3^d/f(K)` is `3` to the power `d - dim K`, and by induction `P'` is a Hanner polytope (if `A ∩ L_A` is a point, then `P' = (A × B'') ⊕ [-e,e]`). So `P` is a Hanner polytope. ∎

## 4. Parts 2 and 3

*Part 2, with a mirror.* Let `F, F*, Q` be as above, of dimensions `k`, `n - k`, `n`. By the hypothesis and part 1 of [[op-kalai-a-mirror-is-worth-a-dimension]],

    f(P) >= 2·f(F)·f(F*) + f(Q) >= 2·3^k·3^{n-k} + 3^n = 3^d.

If `f(P) = 3^d`, then `f(F) = 3^k`, `f(F*) = 3^{n-k}` and `f(Q) = 3^n`. So by the hypothesis these are Hanner polytopes (or points), and part 1 applies.

*Part 2, with a facet `F` that is symmetric about a point `c`.* Let `H` be the hyperplane through 0 parallel to `F`. The faces of `F`, those of `-F` and those that meet `H` are disjoint families, and different faces `K` of `P ∩ H` have different smallest faces `G(K)` of `P` that contain them. So `f(P) >= 2f(F) + f(P ∩ H) >= 3^d`. Let `f(P) = 3^d`. Then `f(F) = 3^{d-1}`, so `F` is a Hanner polytope (or a point), and every face that meets `H` is some `G(K)`. No vertex `w` of `P` lies in `H`: for `d = 1` this is clear, and for `d >= 2` some edge from `w` would leave `H`, meet `H` only in `w`, and not be of the form `G(K)`. As there is equality, each face of `P` belongs to one of the three families. So a vertex, which does not lie in `H`, is a face of `F` or of `-F`. So all vertices lie in `F` or `-F = F - 2c`. So `P` is the convex hull of `F` and `F - 2c`, a linear image of `F × [-1,1]`, and a Hanner polytope.

*Part 3.* Induction on `d`. For `d <= 4` this is [[op-kalai-equality-up-to-dimension-four]]. Let `d >= 5` and let `P` have `m >= d - 4 >= 1` pairwise perpendicular mirrors and `3^d` faces. In the proof of part 4 of [[op-kalai-a-mirror-is-worth-a-dimension]] it is shown, for one of these mirrors, that `Q`, `F` and `F*` have at most 4 fewer pairwise perpendicular mirrors than their dimension. So they have at least `3^{d-1}`, `3^k` and `3^{d-1-k}` faces, by the statement of that part 4; only the count of the mirrors comes from its proof. As in part 2 there is equality, so by induction they are Hanner polytopes (or points), and part 1 applies. For `d = 5` this is one mirror. For a centrally symmetric facet and `d = 5` use part 2 with [[op-kalai-up-to-dimension-four]] and [[op-kalai-equality-up-to-dimension-four]]. ∎
