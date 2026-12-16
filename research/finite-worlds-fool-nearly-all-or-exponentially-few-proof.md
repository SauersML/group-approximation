---
rg: 2
id: finite-worlds-fool-nearly-all-or-exponentially-few-proof
kind: route
title: "Cut a world down to the points that are fooled; for products stack the levels, for free products match them and unwind short circuits in a finite covering"
target: finite-worlds-fool-nearly-all-or-exponentially-few
requires: [nonsofic-leavitt-el4-non-uniform-exponential-growth, self-similar-ring-elementary-groups-non-uniform-growth, universal-leavitt-el4-nonsofic]
---

The words world, `r`-right, `A_r(X)`, `a(r)`, `rate` are those of [the statement](finite-worlds-fool-nearly-all-or-exponentially-few.md). Groups act from the left, and a word is applied letter by letter from right to left. `B_r` is the set of the elements of `G` that are words of length at most `r`. We have `A_0(X) = X`, and `A_(r+1)(X)` is contained in `A_r(X)`. A *letter* is an `s` in `S` or its inverse.

## 1. Cutting

**(1.1)** *If `x` is in `A_(r+t)(X)` and `k` is a word of length at most `t`, then `k x` is in `A_r(X)`.* For words `u`, `v` of length at most `r` the words `uk`, `vk` have length at most `r+t`. So `u k x = v k x` exactly if `uk = vk` in `G`, and this says `u = v` in `G`.

**Cut and repair.** Let `P` be a subset of `X`, not empty. For each `s` in `S` the points `x` of `P` with `s x` not in `P` are as many as the points `y` of `P` with `s^(-1) y` not in `P`: both numbers are `|P|` minus the number of `x` in `P` with `s x` in `P`. Choose a bijection from the first set to the second. Let `s` act on `P` as before where `s x` is in `P`, and by this bijection elsewhere. This makes `P` a world. If a point `x` of `P` has the property that all `k x`, `k` a word of length at most `t`, are in `P`, then words of length at most `t` act at `x` in the new world as in the old one, since no step of the walk uses a repaired arrow. In particular, if `x` is `t`-right in `X`, it is `t`-right in the new world.

**(1.2)** *If `P = A_r(X)` is not empty, then the points of `A_(r+t)(X)` are `t`-right in the world `P`.* This follows from (1.1) and the remark on cutting.

## 2. Theorem 1

Let `X` be a world. If `P = A_r(X)` is empty, then so is `A_(r+t)(X)`. If not, then by (1.2)

    |A_(r+t)(X)| <= a(t) |P| <= a(t) a(r) |X|.

So `a(r+t) <= a(r) a(t)`. The numbers `a(r)` are positive, as we see in a moment. So `L(r) = - log a(r)` satisfies `L(r+t) >= L(r) + L(t)`, and by Fekete's lemma `L(r)/r` has a limit, which is equal to its supremum over `r >= 1`. This gives the rate, and `a(r) >= e^(-r rate)`.

*A piece of the group.* Let `P` be a finite subset of `G`, not empty. For `s` in `S` let `s` act by multiplication where this stays in `P`, and repair as above. A point `p` with `B_r p` contained in `P` is `r`-right. Take `P = B_n`. All points of `B_(n-r)` have this property. So `a(r) >= |B_(n-r)| / |B_n|` for all `n >= r`. The product of these numbers for `n = r, 2r, ..., kr` is `1/|B_(kr)|`. So `a(r) >= |B_(kr)|^(-1/k)` for every `k`, and for `k -> infinity` we get `a(r) >= e^(-r w)`. In particular `a(r) > 0` and `rate <= w`.

*Soficity.* If `a(r) = 1` for all `r`, choose a shortest word for each `g` in `G`. Let a finite set `F` be given, and `m` such that `F` is in `B_m`. In a world in which all but the share `eps` of the points are `2m`-right, let `f(g)` be the action of the word for `g`. For `g`, `h` in `F` the word for `gh` and the word for `g` followed by that for `h` have length at most `2m` and are equal in `G`. So `f(gh)` and `f(g)f(h)` agree at all `2m`-right points, and `f(g)`, `g` other than 1, moves all these points. So `G` is sofic. Now let `G` be sofic, and `r`, `eps` given. Take permutations `f(g)` that imitate `G` on `B_(2r)` with very small errors, such that `f(g)` moves all but a very small share of the points for each `g` other than 1 in `B_(2r)` ([this is possible](../notes/small-steps-about-imitation.md)). Let `s` act as `f(s)`. For all points `x` but a small share the action of each word of length at most `r` at `x` agrees with `f` of the element it stands for, and `f(g) x` differs from `f(h) x` for different `g`, `h` in `B_r`, since `f(h)^(-1) f(g)` is nearly `f(h^(-1) g)`. These points are `r`-right. So `a(r) = 1`.

If the rate is 0, all `L(r)` are 0, as the supremum of the numbers `L(r)/r >= 0` is 0. So `rate = 0` exactly if `G` is sofic. If `a(t) < 1`, then `a(r) <= a(t)^(floor(r/t))`, since `a` does not increase and `a(kt) <= a(t)^k`. This proves Theorem 1.

*Remark on pieces.* For finite `P` in `G` let `P_r = {p : B_r p in P}`. Then `P_(r+t)` is contained in `(P_r)_t`: if `B_(r+t) p` is in `P` and `k` is in `B_t`, then `B_r k p` is in `P`, so `k p` is in `P_r`. So the supremum `b(r)` of `|P_r|/|P|` satisfies `b(r+t) <= b(r) b(t)`, and its rate is 0 exactly if `b(r) = 1` for all `r`, that is, if `G` is amenable (Følner). If `H` is a finitely generated subgroup of `G` with its generators among those of `G`, then `b_G(r) <= b_H(r)`: cut `P` into the pieces in the sets `Hx`; one of them has at least the same share. In the free group with `k` generators `|B_1 Q| >= (2k-1)|Q|` for each finite set `Q`: at least `2k|Q| - (|Q|-1)` lines of the tree touch `Q`, and a forest has more points than lines. So the rate of pieces is `log(2k-1)` there. So for the product of `G` with this free group the rate of pieces is at least `log(2k-1)`, while the rate itself is `rate(G,S)` by Theorem 2.

## 3. Generators, subgroups, limits

*Theorem 2.1.* Let a world `X` for `(G,S)` be given. Let each `t` in `T` act as a word of length at most `c` in `S` that stands for it. If `x` is `cr`-right for `(G,S)`, it is `r`-right for `(H,T)`. So `a_(H,T)(r) >= a_(G,S)(cr)`, and `L_(H,T)(r)/r <= c L_(G,S)(cr)/(cr) <= c rate(G,S)`.

*Theorem 2.3.* That `(G_k,S)` converges to `(L,S)` means: each word in `S` is, for all large `k`, equal to 1 in `G_k` exactly if it is equal to 1 in `L`. For given `r` only finitely many words `v^(-1) u` matter. So `a_(G_k,S)(r) = a_(L,S)(r)` for all large `k`, and `- log a_(L,S)(r) / r <= liminf rate(G_k,S)`. Take the supremum over `r`.

*Theorem 2.4.* The group is not sofic (`universal-leavitt-el4-nonsofic`), and the infimum of `w(G,S)` over all finite generating sets `S` is 0 (`self-similar-ring-elementary-groups-non-uniform-growth`, applied in `nonsofic-leavitt-el4-non-uniform-exponential-growth`). By Theorem 1 `rate(G,S) <= w(G,S)`.

## 4. Towers

Let `R >= 1`. A *tower* of height `R` for `(G,S)` is a world `X` with subsets `X = X_0`, `X_1`, ..., `X_R`, each contained in the one before, such that

- (T1) letters carry `X_(i+1)` into `X_i`, for `0 <= i < R`;
- (T2) each point of `X_i` is `i`-right.

Some of the upper `X_i` may be empty. The *level* of a point is the largest `i` with `x` in `X_i`. By (T1) a word of length `k` lowers the level by at most `k`.

**(4.1)** *Let `X` be a world and `m` such that `A_m(X)` is not empty. Then `A_m(X)`, cut and repaired, with the subsets `A_(m+i)(X)`, `0 <= i <= R`, is a tower.* (T1) is (1.1) with `t = 1`; the arrows that start or end in `A_(m+i+1)(X)` are not repaired. (T2) is (1.2).

*In the same way,* if `X` is a tower and `X_m` is not empty, then `X_m`, cut and repaired, with the subsets `X_(m+i)` for `i <= R - m` and the empty set for larger `i`, is a tower of height `R`. A point `x` of `X_(m+i)` is `i`-right in it, because it is `(m+i)`-right in `X`, and walks of `i` steps from it stay in `X_m` by (T1).

**Lemma 4.2.** *Let `c > rate(G,S)`, and `R >= 1`. There is a tower of height `R` with `X_R` not empty and*

    |X_(R-d)| <= e^(cd) |X_R|        for 0 <= d <= R.

*Proof.* Let `q = rate(G,S)`, let `n` be large, and let `X` be a world with `|A_n(X)| >= (1/2) e^(-qn) |X|`; it exists since `a(n) >= e^(-qn)`. Put `f(i) = log |A_i(X)| + c i` for `0 <= i <= n`. Then `f(n) - f(0) >= (c-q) n - log 2`. Let `m` be a number in `0, ..., n` at which `f` is largest. Then `f(m) - f(0) >= (c-q) n - log 2`. On the other side `f(m) - f(0) <= c m`, because the sets decrease. So `m >= R` if `n` was large enough. Take the tower of (4.1) that starts at `A_(m-R)(X)`. Then `X_(R-d) = A_(m-d)(X)`, and `f(m-d) <= f(m)` says `|A_(m-d)(X)| <= e^(cd) |A_m(X)|`. QED

## 5. Direct products

`rate(G x H) >= rate(G)` and `>= rate(H)`: a world for `S u T`, seen only with `S`, is a world for `G`, and an `r`-right point stays `r`-right. For the other direction let `c` be larger than both rates, and `R >= 1`. Take towers `X` for `(G,S)` and `Y` for `(H,T)` as in Lemma 4.2. Let `S` act on `X x Y` through the first entry and `T` through the second. Let `l` be the level. Put

    P = {(x,y) : l(x) + l(y) >= R},        Q = X_R x Y_R.

A word of length at most `R` in `S u T` acts on `(x,y)` in `Q` by a word `u_1` in `S` on `x` and a word `u_2` in `T` on `y`, with lengths that add up to at most `R`. So `l(u_1 x) + l(u_2 y) >= 2R - R`, and walks of at most `R` steps from `Q` stay in `P`. In `X x Y` the points of `Q` are `R`-right for `G x H`: `u (x,y) = v (x,y)` says `u_1 x = v_1 x` and `u_2 y = v_2 y`, which is the same as `u_1 = v_1` and `u_2 = v_2`, as `x` and `y` are `R`-right. So they are `R`-right in `P`, cut and repaired. Finally

    |P| <= sum over i = 0, ..., R of |X_i| |Y_(R-i)| <= (R+1) e^(cR) |X_R| |Y_R|,

since `(x,y)` in `P` with `l(x) = i` has `y` in `Y_(R-i)`, and `|X_i| <= e^(c(R-i)) |X_R|`, `|Y_(R-i)| <= e^(ci) |Y_R|`. So `a_(G x H)(R) >= e^(-cR) / (R+1)`. Take logarithms, divide by `R`, and let `R` grow: `rate(G x H) <= c`.

## 6. Free products

Again the rate of `G * H` is at least both rates. Let `c`, `R` and the towers `X`, `Y` be as in Section 5. `S` and `T` are two separate lists, also if both contain the letter 1.

*Equal level sizes.* For `0 <= e <= R` let `X^e` be the tower of height `R` that starts at `X_e`, as in Section 4. Its level `i` is `X_(e+i)`, and it is empty for `i > R - e`. Let `Z` be the disjoint union of `|Y_(R-e)|` copies of `X^e`, for all `e` from 0 to `R`. This is a tower for `(G,S)`, and

    |Z_(R-d)| = sum over e = 0, ..., d of |Y_(R-e)| |X_(R-d+e)|.

This sum does not change if `X` and `Y` exchange their roles (put `d - e` for `e`). So the union `Z'` of `|X_(R-e)|` copies of `Y^e`, for all `e`, is a tower for `(H,T)` with `|Z'_i| = |Z_i|` for all `i`. Choose a bijection from `Z` to `Z'` that respects the levels, and identify the two sets. Now `Z` is a finite set on which `S` and `T` act, with one system of subsets `Z_i` that is a tower for both. Moreover

    |Z_R| = |X_R| |Y_R|,        |Z_0| <= (R+1) e^(cR) |X_R| |Y_R|.

*Unwinding short circuits.* Let `D` be the finite graph whose vertices are the orbits of `S` on `Z` and the orbits of `T` on `Z`, with one line for each point `z`: it joins the `S`-orbit of `z` to its `T`-orbit. (Two vertices can be joined by several lines.) A walk in a graph is *reduced* if it never uses a line and then at once the same line backwards. Since free groups are residually finite, `D` has a finite covering `D'` with the same number of sheets over every component in which no reduced walk of length between 1 and `4R + 4` is closed. (For one component: finitely many elements of the free fundamental group, all different from 1, have to survive in a finite quotient, and all their conjugates then do; take the covering that belongs to its kernel. Then take several copies to make the numbers of sheets equal.) Let `Z^` be the set of lines of `D'`. A vertex of `D'` over an `S`-orbit `O` has exactly one line over each point of `O`. So `S` acts on the lines at this vertex as on `O`, and in this way `S` acts on `Z^`, and in the same way `T`. Each `S`-orbit in `Z^` is a copy of an `S`-orbit in `Z`, and the same for `T`. So with the preimages `Z^_i` of the `Z_i` we have again a tower for `(G,S)` and for `(H,T)`, and `|Z^_R| / |Z^_0| = |Z_R| / |Z_0|`.

**(6.1)** *The points of `Z^_R` are `R`-right for `G * H`.*

*Proof.* Let `z` be in `Z^_R`, and let `u` be a word of length at most `R` in `S u T`. Write it as a product of blocks, in turn words in `S` and words in `T`. Suppose that a block `g`, say in `S`, is equal to 1 in `G`, and let `u = u_1 g u_2`. The point `u_2 z` has level at least `R - |u_2| >= |g|`, so it is `|g|`-right, and `g u_2 z = u_2 z`. So we can leave out `g`, and neither `u z` nor the element of `G * H` changes. The new word is shorter, and neighbouring blocks of one kind join. Repeat this until no block is 1 in its group. So let `u = u_k ... u_1` with blocks different from 1, in turn from `G` and from `H`; `k = 0` is possible. The points `z_i = u_i ... u_1 z` satisfy: `z_i` is different from `z_(i-1)`, since `z_(i-1)` has level at least `|u_i|`. As lines of `D'` the two have a vertex in common, which belongs to an `S`-orbit if `u_i` is a word in `S`, and to a `T`-orbit otherwise. So `z = z_0, z_1, ..., z_k` are, one after the other, the lines of a reduced walk in `D'` with `k + 1 <= R + 1` lines. Now lift it to the universal covering tree of `D'`, starting with a fixed line over `z`. In the tree the lines `z~_0, ..., z~_k` form a path without turning back, so they are the lines of the shortest path from `z~_0` to `z~_k`.

Let `v = v_l ... v_1` be another word of length at most `R` that is treated in the same way, with the points `y_j` and the lifted lines `y~_j`, where `y~_0 = z~_0`.

*If `u = v` in `G * H`,* then `k = l` and `u_i = v_i` in `G` or in `H` for all `i`. Indeed `v_l ... v_1 u_1^(-1) ... u_k^(-1) = 1`, and by the [theorem on glued groups](../notes/rooms-and-doors.md) (with trivial common subgroup) a product of at least one block, in turn from `G` and `H` and all different from 1, is not 1. So `u_1` and `v_1` are of the same kind and `v_1 u_1^(-1) = 1`; cancel them and repeat. By induction `z_(i-1) = y_(i-1)`. This point has level at least `R - |u_(i-1) ... u_1|` and at least the same for `v`, so at least `|u_i|` and `|v_i|`. So `u_i z_(i-1) = v_i z_(i-1)`. In the end `u z = v z`.

*If `u z = v z`,* then the lines `z~_k` and `y~_l` lie over the same line of `D'`. The shortest path in the tree that contains both has at most `2R + 2` lines. Suppose that the two lines are different, and let this path start at the vertex `b` of the first of them. The other line lies over the same line of `D'`, so one of its ends lies over the same vertex of `D'` as `b`. This end is reached by the path in full, or by the path without its last line. So we get a closed reduced walk in `D'` of length between 1 and `2R + 2`. There is none. So `z~_k = y~_l`. The shortest path from `z~_0` to this line is unique. So `k = l` and `z~_i = y~_i` for all `i`, and `u_i` and `v_i` are of the same kind, since the vertex that `z~_(i-1)` and `z~_i` have in common is the same. And `u_i z_(i-1) = v_i z_(i-1)`, where `z_(i-1)` has level at least `|u_i|` and `|v_i|`, as before. So `u_i = v_i` in the group. Hence `u = v` in `G * H`. QED

So `a_(G * H)(R) >= |Z_R| / |Z_0| >= e^(-cR) / (R+1)`, and as in Section 5 `rate(G * H) <= c`.

## 7. Networks

Let `Y` be as in Theorem 3, with a vertex `o`. Finite graphs have the same colours and directions. A ball of radius `r` consists of the vertices at distance at most `r`, where directions do not count for distances, and of all edges between them. A vertex `x` of a finite graph `X` is `r`-right if its ball of radius `r` is isomorphic to that of `o`, with the centre marked.

*The law.* If `x` is `(r+t)`-right and `k` is at distance at most `t` from `x`, then `k` is `r`-right: an isomorphism from the ball of radius `r+t` at `x` to that at `o` carries the ball of radius `r` at `k` to a ball of radius `r` in `Y`, and all these are isomorphic. Let `P` be the set of the `r`-right vertices, with all edges between them. If `x` is `(r+t)`-right, its ball of radius `t` in `X` lies in `P`, and it is also its ball of radius `t` in the graph `P`. So `x` is `t`-right in `P`. As in Section 2 this gives `a_Y(r+t) <= a_Y(r) a_Y(t)`. The balls of `Y` itself give `a_Y(r) >= e^(-rw)` as before, without any repair. So the rate exists and is at most `w`.

*Part 1.* Let `m`, `p`, `q` be as in the theorem. For `p = q` there is nothing to show. We may assume `p > q`; otherwise exchange `o` and `y`, which exchanges `p` and `q`. Let `D` be the set of all pairs `(g o, g y)`, `g` a symmetry of `Y`. So each vertex is the first one of exactly `p` pairs and the second one of exactly `q` pairs. Write `D(k)` for the set of all `h` with `(k,h)` in `D`.

There is a number `K >= m` such that every isomorphism from the ball of radius `K` at `o` to itself that fixes `o` carries `D(o)` to itself. Otherwise there would be such isomorphisms for infinitely many `K` that carry some `h` in `D(o)` to a vertex `h'` not in `D(o)`; since `D(o)` and the ball of radius `m` are finite, we can take the same `h` and `h'` for all of them. As all balls are finite, a part of these isomorphisms converges to a symmetry of `Y` that fixes `o` and carries `h` to `h'`. Then `h'` is in `D(o)`, a contradiction.

So for a `K`-right vertex `x` of a finite graph `X` we can define `D_X(x)`: carry `D(o)` to `x` with any isomorphism of the balls of radius `K`; the result does not depend on the isomorphism. It has `p` elements, all at distance `m` from `x`. *A `(K+m)`-right vertex `h` of `X` is in `D_X(x)` for at most `q` vertices `x` that are `K`-right.* For all these `x` have distance `m` from `h`. Take an isomorphism `g` from the ball of radius `K+m` at `o` to that at `h`. Then `x = g(k)` for some `k` at distance `m` from `o`, and `g` carries the ball of radius `K` at `k` to that at `x`. Hence `D_X(x) = g(D(k))`, and `h = g(o)` is in it exactly if `o` is in `D(k)`. There are `q` such `k`.

Now let `r >= K + 2m`. For `x` in `A_r(X)` all `p` elements of `D_X(x)` are in `A_(r-m)(X)`, and `r - m >= K + m`. Count the pairs: `p |A_r(X)| <= q |A_(r-m)(X)|`. So `|A_(K+m+jm)(X)| <= (q/p)^j |X|` for all `j >= 0`, and the rate is at least `log(p/q) / m`.

*Part 2.* In the tree with one incoming and `d` outgoing arrows at each vertex the symmetries that fix a vertex move each child to all `d` children, and those that fix a child fix its parent. So the rate is at least `log d`. A ball of radius `n` in the tree with `d+1` lines at each point has at most a constant times `d^n` points, so `w = log d`.

*The exact value for this tree.* Let `r >= 2` and let `x` be an `r`-right vertex of a finite graph. Its `d` children are `(r-1)`-right, and an `(r-1)`-right vertex has exactly one incoming arrow. So `|A_(r-1)(X)| >= d |A_r(X)|`, and `a_Y(r) <= d^(-(r-1))` for `r >= 1`. For the other direction take the tree of all words of length at most `n - 1` in `d` digits, with an arrow from each word to its `d` extensions by one digit. The arrows that leave the words of length `n - 1` belong to words of length `n`; let each of them end at one of `d^r` new vertices, chosen by the last `r` digits. Let `x` be a word of length between `r` and `n - r`. A path of at most `r` lines from `x` can reach a new vertex only if `x` has length `n - r` and the path always goes down. The `d^r` words of length `n` that extend such an `x` have different last `r` digits, so they lead to different new vertices, and in the ball of radius `r` at `x` each new vertex has only one line. So `x` is `r`-right. There are `(d^(n-r+1) - d^r)/(d-1)` such words, and `(d^n - 1)/(d-1) + d^r` vertices. For large `n` the share is as near to `d^(-(r-1))` as we like.

*The grandparent graph.* In the grandparent graph (an example of Trofimov) every symmetry respects the tree and its directions. Indeed a vertex and its parent have `d + 1` common neighbours, the grandparent and the `d` children of the vertex; a vertex and its grandparent have one, the parent. So one can see which edges belong to the tree. And among the neighbours of a vertex in the tree the parent is the only one that is joined to all the others, as two children are not joined and `d >= 2`. Take a vertex and its grandchild, which are neighbours: `p = d^2` and `q = 1`. So the rate is at least `2 log d`. A walk of `n` steps climbs `i` generations and then goes down `j` generations, or has the same end as such a walk, with `i, j <= 2n`. So a ball of radius `n` has at most `(2n+1)^2 d^(2n)` points, and `w <= 2 log d`. QED
