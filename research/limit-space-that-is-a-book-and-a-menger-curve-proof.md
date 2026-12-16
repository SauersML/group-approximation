---
rg: 2
id: limit-space-that-is-a-book-and-a-menger-curve-proof
kind: route
title: "Two left-infinite words give the same point only if they differ in one letter that stands before a word 'marked, fresh'; everything else is a picture of pages glued along a Cantor set, and Anderson's theorem names the space"
target: limit-space-that-is-a-book-and-a-menger-curve
requires: [expanding-covering-with-nonamenable-monodromy-group, dimension-two-decides-amenability-for-marked-groups]
---

Notation as in the target. Words act from the left: `g(xw) = g(x) g|x(w)`, where `g|x` is the *section*. `X^-w` is the space of left-infinite words `... x_3 x_2 x_1`. `S = Q u m(Q)`; it is closed under sections, and `G(d; a, b)` is contracting with nucleus `S` ((1.1) in `dimension-two-decides-amenability-for-marked-groups-proof` with `k = 1`, which uses nothing from this page). By [arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1), Proposition 2.13 (Nekrashevych), the limit space `J` is the quotient of `X^-w` by the relation

    ... x_2 x_1  ~  ... y_2 y_1     if there are g_n in the nucleus with  g_n(x_n ... x_1) = y_n ... y_1  for all n.

We write `[...]` for the point of `J` given by a word. For a finite word `v` the *tile* `T_v` is the set of all points `[z v]`, `z in X^-w`. Tiles are compact, there are `d^n` of them for words of length `n`, `T_v` is the union of the `T_(xv)`, `x in X`.

## Part I. The group `G(d; a, b)`

### 1. Which words give the same point?

**(1.1)** *Two different words are equivalent exactly if they are `u f x w` and `u f x' w` with `u` a left-infinite word in `Y`, `f in F`, `x, x' in X` and `w` a finite word.*

*Proof.* `S` contains the nucleus. Let `g_n in S` be as above. For `n > k` the section `g_n | x_n ... x_(k+1)` is in `S` and takes `x_k ... x_1` to `y_k ... y_1`. As `S` is finite, a diagonal choice gives `g_n in S` with, in addition, `g_n | x_n = g_(n-1)` for all `n`. Let the words be different, say `y_k != x_k`. The elements of `m(Q)` fix the first letter of every word, so `g_k = q in Q`, `q != 1`, and `g_j = 1` for `j < k`. For `n > k` the element `g_n` has a section different from 1, so it is not in `Q`, and `g_n = m(q_n)`. Its section at `x_n` is `g_(n-1)`. So `q_n = q` for all `n > k`, `x_(k+1) in F`, and `x_n in Y` for `n > k + 1`. As `m(q)` fixes first letters, `y_n = x_n` for `n > k`. So the words differ only at `x_k`. Conversely, `Q` is transitive on `X`, so for `x, x'` there is `q` with `q(x) = x'`. Take `g_n = 1` for `n <= |w|`, `g_n = q` for `n = |w| + 1`, and `g_n = m(q)` for larger `n`. QED

So a class has one element or `d` elements. The relation depends only on `X`, `Y`, `F`.

### 2. The book

Let `E = {[u]}` and `A = {[u f]}`, where `u` runs through the left-infinite words in `Y` and `f` through `F`. All these words are alone in their classes, because in them no letter of `F` is followed by another letter. So `E` and `A` are embedded copies of `Y^-w` and `Y^-w x F`, and they are disjoint. If `a >= 2` they are Cantor sets.

**(2.1)** *For every finite word `v` the map `[z] -> [z v]` is a homeomorphism from `J` to `T_v`.* By (1.1) `z ~ z'` implies `zv ~ z'v`, and conversely, if `zv ~ z'v`, then the letter in which they differ is in `z`. So the map is well defined, injective and continuous on a compact space. QED

**(2.2)** *`J` is the union of the `d` pages `T_x`, `x in X`. Any two different pages meet in the same set `B = {[u f x]}`, which in every page `T_x = J` is the copy of `A`.* This is (1.1) with empty `w`. The map `s : J -> J`, `s[... x_2 x_1] = [... x_3 x_2]`, restricted to a page is the inverse of the homeomorphism in (2.1). So `s` closes the book: it lays all pages on each other.

### 3. The graphs

`Delta_n` is the graph with one edge for each word `v in X^n`. Each edge has an E-end and an A-end. The A-ends of the `d` edges `x w`, `x in X`, are one vertex, for every `w in X^(n-1)`. The E-ends of the `d` edges `u f x w`, `x in X`, are one vertex, for every finite word `u` in `Y` (also the empty one), `f in F`, and every `w` of the right length. The other E-ends are free. (`Delta_0` is one edge.) Here every single edge has its own E-end and A-end. The free ends are, for `n >= 1`, the E-ends of the edges `u in Y^n`: they are the E-ends of the whole graph in the statement; the E-ends of the edges `u f`, `u in Y^(n-1)`, `f in F`: they are the A-ends of the whole graph; and the E-ends of the edges in which a blank letter comes before any letter of `F`.

**(3.1)** *Two different words `v, v' in X^n` are neighbours in the Schreier graph of `S` exactly if the edges `v`, `v'` of `Delta_n` have a common end.* The orbits of `Q` in `X^n` are the sets `{x w : x in X}`. `m(Q)` fixes the words `u in Y^n`, `u f` with `u in Y^(n-1)`, and those in which the first letter outside `Y` is not in `F`; its other orbits are the sets `{u f x w : x in X}`. QED

**(3.2)** *`J` is the inverse limit of the graphs `Delta_n`.* Define `t : X^-w -> [0,1]` by `t(z y) = t(z)/2` for `y in Y`, `t(z f) = 1 - t(z)/2` for `f in F`, and `t(z x) = 1/2` for the other letters `x`. This is a well-defined continuous function, as the maps halve distances. We have `t = 0` exactly for the words `u` in `Y`, and `t = 1` exactly for the words `u f`. Let `P_n[z v]`, `v in X^n`, be the point of the edge `v` at the distance `t(z)` from its E-end and `1 - t(z)` from its A-end.

*`P_n` is well defined on `J`*: Let `z v ~ z' v'` be different words in one class, as in (1.1). If the letter in which they differ is in `z`, then `v = v'`, `z = u f x w'`, and `t(z) = t(z')` as `t(u f x) = 1/2` for all `x`. If it is the first letter of `v`, then `z = z' = u f`, `v = x w`, `v' = x' w`, and both points are the common A-end. If it is a later letter of `v`, then `z = z'` is a word in `Y`, `v = u' f x w`, `v' = u' f x' w`, and both points are the common E-end.

*`P_n = r_n P_(n+1)` for a continuous map `r_n : Delta_(n+1) -> Delta_n`*: `r_n` takes the edge `y v` onto the half of the edge `v` at the E-end, the edge `f v` onto the half at the A-end (in it the direction is reversed), and an edge `x v` with another letter `x` to the midpoint. The common A-end of the edges `x v`, `x in X`, goes to the midpoint of `v`.

*Injective.* Let `z != z'` and `P_n[z] = P_n[z']` for all `n`. For all large `n` the words `v`, `v'` of the last `n` letters are different, so this point is a common end of two different edges `v`, `v'`. By the definition of `Delta_n` these words differ in exactly one letter. So `z` and `z'` differ in exactly one letter, say in letter number `k` from the right. For `n > k` this is not the first letter of `v`, so the common end is the E-end, `v = u' f x w` and `v' = u' f x' w` with `u'` in `Y`, `f in F`, and `z = z_1 v`, `z' = z_1 v'` with `t(z_1) = 0`, so `z_1` is a word in `Y`. So `z ~ z'` by (1.1).

*Onto.* `t(X^-w)` is a nonempty compact set `K` with `K = K/2 u (1 - K/2)`, possibly together with `1/2`. The interval `[0,1]` has the same property, and there is only one such set, as the maps halve distances. So `t` is onto and each `P_n` is onto. A continuous map from a compact space to an inverse limit that is onto at each stage is onto. QED

**(3.3)** *`J` is connected and locally connected, and its topological dimension is 1.* The graphs `Delta_n` are connected: `Delta_(n+1)` consists of `d` copies of `Delta_n` (words with the same last letter) that are glued at the free E-ends of the edges `u f`, `u in Y^(n-1)` (for `n = 0`: at the A-end). An inverse limit of connected compact graphs is connected and has dimension at most 1. By (2.1) all tiles are connected. Their diameters tend to 0 uniformly in the level, since `z -> [z]` is uniformly continuous. The union of the tiles of level `n` that contain a point is a connected neighbourhood of this point, as there are finitely many tiles of level `n`. So `J` is locally connected. It has more than one point, so the dimension is 1. QED

(Both facts also follow from general theorems: local connectedness from Nekrashevych, *Self-similar groups*, Corollary 3.5.3, and dimension 1 from [arXiv:2304.11232](https://arxiv.org/abs/2304.11232), since `G` is a quotient of the free product `Q * m(Q)`, which is contracting with the same recursion.)

### 4. No local cut points, if `a, b >= 2`

A point `p` of a connected, locally connected compact space is a *local cut point* if `U - p` is not connected for some connected open `U` that contains `p`. *If `p` has arbitrarily small neighbourhoods `W` such that `W - p` is connected, then it is not a local cut point*: let `U - p` be the union of two disjoint nonempty open sets. Both have `p` in their closure, as `U` is connected. So both meet `W - p` for `W` in `U`, a contradiction.

Let `a, b >= 2`.

**(4.1)** *If `p = [... x_2 x_1]` is alone in its class, then `J - p` is connected.* Let `v_n = x_n ... x_1`, and let `R_n` be the union of the tiles `T_(x v_n)`, `x != x_(n+1)`. It does not contain `p`. It is connected: each of these tiles is connected, and by (2.2) all contain the copy `B v_n` of `B`. Every point of `J - p` is outside `T_(v_n)` for some `n`, so `J - p` is the union of the `R_n`, `n >= 0`. It remains to show that `R_(n-1)` meets `R_n`. `R_(n-1)` contains the set of all `[u f x v_(n-1)]`. This point does not depend on `x`, so it is `[u f v_n]`. Since `b >= 2` we can take `f != x_(n+1)`. Then this point is in `T_(f v_n)`, so in `R_n`. QED

**(4.2)** *No point is a local cut point.* Let first `p = [z v]` be alone in its class, `v in X^n`. Then `T_v` is the only tile of level `n` that contains `p`, so it is a neighbourhood of `p`. By (2.1), `T_v - p` is homeomorphic to `J - [z]`, and `[z]` is alone in its class too. So it is connected by (4.1).

Now let `p = [u f x w]`, and let `u = u' y_j ... y_1`. The tiles of level `j + 2 + |w|` that contain `p` are the `d` tiles `T(x) = T_(y_j ... y_1 f x w)`, `x in X`. Their union is a neighbourhood of `p`. In `T(x) = J` the point `p` is `[u']`, which is alone in its class. So `T(x) - p` is connected. Since `a >= 2`, there is a word `u''` in `Y`, `u'' != u'`. The point `[u'' y_j ... y_1 f x w]` is not `p`, and it does not depend on `x`. So it is in all the sets `T(x) - p`, and their union is connected. QED

### 5. No open piece is planar, if `a >= 2`

**(5.1)** *`J - E` and `J - A` are connected.* For a finite word `v` in `Y` let `C_v` be the union of the tiles `T_(xv)`, `x` not in `Y`. It is connected, as all these tiles contain `B v`. The points outside `E` are those with a letter outside `Y`, so `J - E` is the union of all `C_v`. Let `v = y v'`. By (2.2) `C_(v')` contains `[u f x v']` for all `x`, so also `[u f y v'] = [u f v]`, and this is in `C_v`. So all `C_v` together are connected. For `J - A`: `A` meets `T_x` only for `x = f in F`, and there it is the copy of `E`. So `J - A` is the union of the tiles `T_x`, `x` not in `F`, and of copies of `J - E` in the tiles `T_f`. All these sets contain `B`, which is disjoint from `A`. QED

**(5.2)** *`J` contains the graph `K_(3,3)`.* Connected open subsets of `J` are arcwise connected, by (3.3). So `J - A` and `J - E` are arcwise connected. Let `p = [u f] in A`. The tiles `T_(y_n ... y_1 f)`, where `y_n ... y_1` is the end of `u`, are neighbourhoods of `p` that become arbitrarily small. By (5.1) each of them stays arcwise connected without `A`, since it meets `A` in the copy of `E`. So we can go from any point of `J - A` to `p` by an arc that meets `A` only in `p`. As `a >= 2`, there are three points `p_1, p_2, p_3` in `A`. So there are an arc from `p_1` to `p_2` that has no other points in `A`, and an arc from `p_3` to this arc that meets `A` only in `p_3`, and the first arc only in its last point `c`, which is not in `A`. Together they form a tripod: three arcs from `c` to `p_1, p_2, p_3`, disjoint apart from `c`, that meet `A` only in `p_1, p_2, p_3`. By (2.2) the copies of this tripod in three different pages have the three points of `B` that correspond to `p_1, p_2, p_3` in common and nothing else. This is `K_(3,3)`. (There are at least three pages, as `Y` and `F` are disjoint and `d >= 3`.) QED

Every nonempty open set of `J` contains a tile, and every tile is a copy of `J`. So no nonempty open subset of `J` can be embedded in the plane.

### 6. The name of the space

**Theorem (R. D. Anderson, 1958).** *A compact connected locally connected metrizable space of dimension 1 without local cut points in which no nonempty open set can be embedded in the plane is homeomorphic to the Menger curve.* (*One-dimensional continuous curves and a homogeneity theorem*, Ann. of Math. 68 (1958), 1-16; stated in this form in [arXiv:0710.1085](https://arxiv.org/abs/0710.1085), Theorem 2.1.)

So for `a, b >= 2` the space `J` is the Menger curve. If `a = 1` or `b = 1`, it is not, since the Menger curve has no local cut points:

- `a = 1`, `Y = {y}`. Let `p = [...yyy f x]`. For every `n` the tiles `T_(y^n f x)`, `x in X`, form a neighbourhood of `p`. By (1.1) any two of them meet only in `p`. So `p` cuts this neighbourhood into `d` parts, and every small connected neighbourhood too.
- `b = 1`, `a >= 2`, `F = {f}`. Let `p = [...fff]`, and let `R_n` be the union of the tiles `T_(x f^n)`, `x != f`. `R_n` meets `T_(f^(n+1))` only in the points `[u f f^(n+1)]`, by (2.2). With `u = u' y` this is a point of `T_(y f^(n+2))`, so of `R_(n+2)`, and this word is equivalent only to the words `u f x f^n`. So it is not in `R_(n+1)` and not in `T_(f^(n+3))`. So `R_n` and `R_m`, `n < m`, meet exactly if `m = n + 2`. Hence the union of all `R_n` with even `n` and the union of those with odd `n` are disjoint. Both are closed in `J - p`, as near a point different from `p` there are only finitely many `R_n`. So `J - p` is not connected.

This proves Theorem 1. The projection used for the pictures is the map `J -> [0,1]^2` whose first coordinate is `t` and whose second coordinate `h` is defined by `h(z x) = (1 - t(z)) c_x(h(z)) + t(z) h(z)`, where the `c_x` are affine maps from `[0,1]` onto intervals in `[0,1]` shorter than 1, which are disjoint for different `x in Y`, and for different `x in F`. One step need not contract distances in `h`: the factor is `(1 - t(z)) |c_x'| + t(z)`, and this is 1 if `t(z) = 1`. But then `t(zx) = 1/2`, so two steps together contract by a factor that is bounded away from 1. So `h` exists and is continuous. It respects the gluing: for `z = u f` we have `t(z) = 1`, so `(t, h)(z x) = (1/2, h(z))` does not depend on `x`.

## Part II. The covering

Now `G`, `H = Alt(5)`, `K = H x H x H`, the 1500 letters `(h, r, c)`, the *kind* `r + c in Z/5` of a letter, `m`, `k_0, k_1, k_2` and the covering `f : M -> M` are those of `expanding-covering-with-nonamenable-monodromy-group`. There it is proved that `S = K u m(H)` contains the nucleus, that `M` is the limit space of `G`, and that `f` is a covering; `f` takes away the last letter of a left-infinite word. The section of `k in K` at a letter is 1. The section of `m(q)` at a letter of kind 0 is `m(q)`, at one of kind `i = 1, 2, 3` it is `k_(i-1)(q)`, and at one of kind 4 it is 1. For `q in H` and a letter `x = (h, r, c)` we write `qx = (qh, r, c)`; `qv` means that this is done with all letters of the word `v`. Kinds do not change under `q`. A word is *of kind 0* if all its letters are.

### 7. Which words give the same point?

**(7.1)** *The classes with more than one element are*

1. *`{ qu : q in H }`, `u` a left-infinite word of kind 0;*
2. *`{ (qu)(qf) : q in H }`, `u` as before and `f` a letter of kind 1, 2 or 3;*
3. *`{ (qu)(qf)(k_(i-1)(q) x) w : q in H }`, `u` as before, `f` a letter of kind `i = 1, 2, 3`, `x` any letter, `w` a finite word;*
4. *`{ (qu)(qf) w : q in H }`, `u` as before, `f` a letter of kind 4, `w` a finite word.*

As in (1.1) choose `g_n in S` with `g_n | x_n = g_(n-1)`. If `g_k != 1`, then `g_n` is not in `K` for `n > k`, so `g_n = m(q)` for all `n > k` with one `q != 1`, and `x_n` has kind 0 for `n > k + 1`. If all `g_n` are in `m(H)` and not 1, we have type 1, 2, or 4 with empty `w`, according to the kind of `x_1`. Otherwise let `k` be the largest number for which `g_k` is not `m(q)`. Then `g_k = k_(i-1)(q)` if `x_(k+1)` has kind `i = 1, 2, 3` (type 3), and `g_k = 1` if it has kind 4 (type 4); and `g_j = 1` for `j < k`. Conversely, the elements `m(q)` show that the words in each of these sets are equivalent. As `qu = q'u` only for `q = q'`, different `q` give different words, which differ in all letters of `u`. QED

We need three consequences. Call two letters `x != x'` *`i`-neighbours*, `i = 1, 2, 3`, if `x' = k_(i-1)(q) x` for some `q in H`. So 1-neighbours differ only in `h`, 2-neighbours only in the row `r`, 3-neighbours only in the column `c`.

(a) *If `x, x'` are `i`-neighbours and `v` is a finite word, then `T_(xv)` and `T_(x'v)` have points in common: all `[u f x v]` with `u` of kind 0 and `f` of kind `i`.* This is type 3.

(b) The graph on the letters in which `i`-neighbours (`i = 1, 2, 3`) are joined is the graph of a box `60 x 5 x 5`. It is connected, and stays so if one letter is taken away. The letters of kind different from 0 also form a connected part of it. A 2-neighbour of a letter of kind 0 has another kind.

(c) *All tiles are connected, and `M` is locally connected.* By induction on `n`, the tiles `T_(wv)`, `|w| = n`, form a connected pattern for every `v` (join two of them if they meet): for fixed last letter `x` of `w` this is the statement for `n - 1` and `xv`, and for `i`-neighbours `x, x'` a tile in `T_(xv)` meets one in `T_(x'v)` by (a). As their diameters tend to 0, `T_v` is not a union of two disjoint nonempty closed sets. Local connectedness follows as in (3.3), for `M` and in the same way for every tile `T_v`, which is a union of finitely many small connected tiles `T_(wv)`.

### 8. No local cut points

**(8.1)** *Let `z = ... x_2 x_1 v`, and suppose that no other word in the class of `z` ends in `v`, `|v| >= 0`. Then `T_v - [z]` is connected.* Let `v_n = x_n ... x_1 v`, and let `R_n` be the union of the tiles `T_(x v_n)`, `x != x_(n+1)`. It does not contain `[z]`, by assumption. By (a), (b) and (c) it is connected. The union of all `R_n` is `T_v - [z]`. For `n >= 1` let `x` be a 1-neighbour of `x_n`, and `f != x_(n+1)` a letter of kind 1. By (a), with the common words `v_(n-1)`, the point `[u f x_n v_(n-1)] = [u f v_n]` is in `T_(x v_(n-1))`, so in `R_(n-1)`, and it is in `T_(f v_n)`, so in `R_n`. So the union is connected. QED

**(8.2)** *No point of `M` is a local cut point.* If `p = [z]` and `z` is alone in its class, then for every `n` there is only one tile `T_v` of level `n` that contains `p`. It is a neighbourhood of `p`, and `T_v - p` is connected by (8.1). Now use the criterion of Section 4.

Let the class of `z` have more than one element. `f` is a local homeomorphism, so `p` is a local cut point exactly if `f(p)` is. By (7.1) we come to a point `[u]`, `u` of kind 0, if we apply `f` often enough. So let `p = [u]`, and let `v` be the word of the last `n >= 1` letters of `u`. The tiles of level `n` that contain `p` are the 60 tiles `T_(qv)`, `q in H`, and their union is a neighbourhood of `p`. The only word of the class that ends in `qv` is `qu`. So `T_(qv) - p` is connected by (8.1). Let `u'` be a word of kind 0 with `u'v` not in the class of `u`. The point `[u'v]` is not `p`, and it is equal to `[q(u'v)]`, so it is in all the sets `T_(qv) - p`. So their union is connected. QED

### 9. No open piece of `M` is planar

Every nonempty open set contains a tile `T_w` with `|w| >= 1`. We find a `K_(3,3)` in `T_w`. Let `x_1, x_2, x_3` be three letters of kind 0 that are 1-neighbours of each other, and

    B = { [u f x_1 w] : u of kind 0, f of kind 1 }.

**(9.1)** *`B` is infinite, it is contained in the three tiles `T_(x_j w)`, and any two of these tiles have exactly the set `B` in common.* The first two statements are (a) and its proof: `B` does not change if `x_1` is replaced by `x_j`. Let a point be in `T_(x_1 w)` and `T_(x_2 w)`. So a class contains two words that end in `x_1 w` and in `x_2 w`. As `w` is not empty, their last letters are equal, so the class is of type 3 or 4. The first letter from the right in which they differ, here `x_1` and `x_2`, is in type 3 the letter `x` or, if the letters `k_(i-1)(q) x` of the two words agree, the letter `f` of kind 1, 2 or 3; in type 4 it is the letter `f` of kind 4. As `x_1` has kind 0, it is the letter `x` in type 3, and `x_2 = k_(i-1)(q) x_1` for some `q` (if we begin with the word that ends in `x_1 w`). Hence `i = 1`, and the point is in `B`. QED

**(9.2)** *For every finite word `v` that is not empty, let `E(v) = { [u v] : u of kind 0 }`. Suppose that for every `u` of kind 0 no other word in the class of `uv` ends in `v`. Then `T_v - E(v)` is connected.* For a finite word `y` of kind 0 (possibly empty) let `C_y` be the union of the tiles `T_(x y v)`, `x` of kind different from 0. It is disjoint from `E(v)` by assumption, and connected by (a), (b), (c). The union of all `C_y` is `T_v - E(v)`. Let `y = y_0 y'`, where `y_0` is a letter of kind 0, and let `x` be a 2-neighbour of `y_0`. It has another kind, so `T_(x y' v)` is in `C_(y')`. By (a) it contains the points `[u f y_0 y' v]` with `f` of kind 2, and these are in `T_(f y v)`, so in `C_y`. So the union is connected. QED

**(9.3)** *Let `x = x_1`. The set `T_(xw) - B` is arcwise connected, and from each of its points one can go to any point of `B` by an arc that meets `B` only in its last point.* In the class of a word `u f x w` as in `B`, only this word ends in `xw`, since `k_0(q) x != x` for `q != 1`. So a tile `T_(yxw)` meets `B` only if `y = f` is of kind 1, and then in `E(fxw)`. By (9.2) the sets `T_(fxw) - E(fxw)` are connected. Let `y, y'` be `i`-neighbours. The points `[u g y x w]`, `g` of kind `i`, are common points of `T_(yxw)` and `T_(y'xw)`. They are not in `B`: in all words of their class the letter before the letter number `|w| + 2` from the right is `qg`, which is not of kind 0. So `T_(xw) - B` is connected, by (b). It is an open subset of `T_(xw)`, which is compact, connected and locally connected, by (c). So it is arcwise connected.

Let `p = [u f x w] in B`, and let `v` be a word of the form `y f x w`, where `y` is an end of `u`. `T_v` is a neighbourhood of `p` in `T_(xw)`, since only one word for `p` ends in `xw`. These neighbourhoods get arbitrarily small. `T_v - B = T_v - E(v)` is connected by (9.2), and arcwise connected as before. So we can go to `p` step by step through smaller and smaller neighbourhoods. QED

As in (5.2), for any three points `p_1, p_2, p_3 in B` there is a tripod in `T_(x_1 w)` that joins them and does not meet `B` elsewhere. By symmetry there is one in `T_(x_2 w)` and one in `T_(x_3 w)`, for the same three points. By (9.1) the three tripods have only `p_1, p_2, p_3` in common. Together they are a `K_(3,3)`.

### 10. Conclusion

`M` is compact, metrizable, connected and locally connected ((c), with empty `v`). Its topological dimension is 1, by Theorem 4.4 of [arXiv:2304.11232](https://arxiv.org/abs/2304.11232): `G` is the faithful quotient of the virtually free group `K * m(H)`, which is contracting with the same recursion, because the count in the proof for `G` uses only products in `K` and in `m(H)`. (A direct argument is in Section 7 of `expanding-covering-with-nonamenable-monodromy-group-proof`.) By Sections 8 and 9 and Anderson's theorem `M` is the Menger curve. QED

## What was checked by a program

`research/artifacts/ga-limit-space/check.py` (pure Python, exact): statement (3.1) for `(d; a, b) = (5; 2, 3), (6; 2, 3), (5; 3, 2), (5; 1, 4)` and `n = 1, 2, 3`. The pictures are made by `draw1.py` and `draw4.py` in the same folder. Nothing in the proof depends on a program.
