---
rg: 2
id: big-mapping-class-groups-contain-ordered-groups-proof
kind: route
title: "Handles on strings: every order-preserving shuffle of the strings is a mapping class, by back and forth"
target: big-mapping-class-groups-contain-ordered-groups
requires: []
---

Conventions are those of the claim. `~` between paths means homotopic relative to the end points. Between sets, `<`, `<=` and `>` mean inclusion.

## 1. A half-plane with pieces inside every surface of infinite type

A *piece* is one of three surfaces with one boundary circle: a torus minus an open disc (type T), a closed disc minus one interior point (type P), a closed disc minus a Cantor set in its interior (type C).

**The surface V.** Fix a type, and let `D` be the piece of this type. In the closed half-plane `R x [0,oo)` take for `n >= 1` a small round closed disc with centre `(0, n-1/2)`. Remove the interiors of these discs and glue in copies `D_n` of `D`, always by the same identification up to translation. The result is `V`. Its boundary is the line `R x 0`. Let

- `V' = V` minus the interiors of all `D_n`;
- `H_n` the part of `V` over the rectangle `[-n,n] x [0,n]`, for `n >= 0`; it contains `D_1,...,D_n` and meets no other piece. It is compact for type T, but not for the types P and C;
- `o = (0,0)`, and `q_n` the lowest point of the circle `bd D_n`.

**Lemma 1.** Every surface `S` of infinite type contains, for one of the three types, a closed subset homeomorphic to `V`, disjoint from the boundary of `S`, whose boundary is a properly embedded line.

*Proof.* Write `S` as an increasing union of compact connected subsurfaces `K_n`, each in the interior of the next (except for the boundary of `S`, which lies in `K_1`), such that every component of the closure of `S - K_n` is non-compact and meets `K_n` in one circle. If a surface is cut along finitely many circles into finitely many parts, and all parts have finite type, then it has finite type. So we find components `U_1 > U_2 > ...` of infinite type, `U_n` a component of the closure of `S - K_n`. Let `c_n` be the circle in which `U_n` meets `K_n`, and `P_n` the closure of `U_n - U_(n+1)`. This is a connected surface with the two boundary circles `c_n` and `c_(n+1)`, since `K_(n+1)` is connected and meets `K_n` on the side of `U_n` in one circle only.

- If infinitely many `P_n` have positive genus, these contain a piece of type T.
- Otherwise `P_n` is planar for all large `n`. If infinitely many `P_n` have an isolated end, these contain a piece of type P.
- Otherwise, for all large `n`, `P_n` is planar without isolated ends. Infinitely many of these have an end: a compact planar surface with two boundary circles is an annulus, and if almost all `P_n` were annuli, then `U_n` would have finite type for large `n`. The space of ends of a surface is compact, metrizable and totally disconnected; if it is not empty and has no isolated points, it is a Cantor set. So these `P_n` are spheres minus two open discs and a Cantor set, and contain a piece of type C (a small disc around an open and closed part of the Cantor set).

Unite each `P_n` that has no piece with its successors, up to one that has; we may assume that every `P_n` contains a piece `D_n` of the same type in its interior. The complement of `D_n` in `P_n` is connected. So there are an embedded arc `b_n` in `P_n - D_n` from a point of `c_n` to a point of `c_(n+1)`, such that `b_(n+1)` begins where `b_n` ends, and an arc from an inner point of `b_n` to `bd D_n` which otherwise misses `b_n` and `D_n`. The union of all these arcs and pieces is closed and locally finite, and `b_1 u b_2 u ...` is a proper ray. A regular neighbourhood of the ray is a closed half-plane; with the side arcs and the pieces it becomes `V`. (The side arcs may leave the ray on both sides. This does not matter: any two infinite families of disjoint closed discs in the open half-plane that are locally finite in the closed half-plane correspond to each other under a homeomorphism that fixes the boundary line.) QED

## 2. The strings

**Lemma 2.** There are a bijection `n: Q -> {1,2,...}` and embedded arcs `s_y` (`y in Q`) in `V'` from `o` to `q_(n(y))`, disjoint except at `o`, such that `s_y` leaves `o` to the left of `s_z` if `y < z`, and `s_y` lies in `H_(n(y))`, does not touch the arc in which `H_(n(y))` meets the rest of `V`, and meets `bd V` only in `o`.

*Proof.* Let `n` be any bijection. Suppose that the strings for the first `k` numbers are drawn, in `H_k`. If we cut `H_k` along these strings and their pieces, a disc remains, so it is connected; it contains each of the `k+1` sectors at `o`, and it contains the arc `f_k` in which `H_k` meets the rest of `V`. Hence from the correct sector we can draw an arc to `f_k`, and then in `H_(k+1) - H_k` to `q_(k+1)`. QED

We write `D_y`, `q_y` for `D_(n(y))`, `q_(n(y))`. Let `A_n` be the set of the `n` rational numbers whose piece lies in `H_n`. For `A` in `Q` let `star(A)` be the union of all `s_a` and `D_a`, `a in A`.

    ____________________________________________
      (D)         (D)      (D)                         strings leave o
         \          \      /         (D)               in the order of Q,
          \_____     \    /     _____/                  longer ones run
                \____ \  / ____/                        between shorter ones
    _________________\_\/_/_____________________
                       o                                boundary of V

**(1)** *Every path in `V'` between two points of the set `{o} u {q_y}` is homotopic to a product of paths `s_y`, their inverses, and the loops `bd D_y`.* For a compact path lies in some `H_n`, and `H_n n V'` retracts by deformation to the union of the `s_y` and `bd D_y`, `y in A_n`.

**The group `M`.** Let `M` be the group of all homeomorphisms `F` of `V` that fix the line `bd V` pointwise and carry each piece to a piece by the given identification. An *isotopy in `M`* is an isotopy through elements of `M`; it does not move the points of the pieces. For `A` in `Q` and `g in Aut(Q,<)` let `M_A(g)` be the set of all `F in M` with

    F(D_a) = D_(ga)   and   F(s_a) ~ s_(ga) in V'      for all a in A.

Clearly `F in M_A(g)` and `F' in M_(gA)(g')` give `F'F in M_A(g'g)` and `F^-1 in M_(gA)(g^-1)`, and `M_A(g)` is closed under isotopies in `M`.

## 3. Finitely many strings

**Lemma 3.** For finite `A` and every `g in Aut(Q,<)` the set `M_A(g)` contains an element with support in some `H_n`.

*Proof.* Take `n` such that `H_n` contains `star(A)` and `star(gA)`. Cut `H_n` along `star(A)`. A disc with `n - |A|` pieces remains. If we walk around its outer boundary, we read the boundary of `H_n`, and at `o`, for the elements `a` of `A` one after the other in their order, `s_a`, `bd D_a`, `s_a` backwards. For `gA` we read the same with `ga` for `a`, since `g` preserves the order. So there is a homeomorphism between the two outer boundaries which is the identity on the boundary of `H_n` and carries `s_a` to `s_(ga)` and `bd D_a` to `bd D_(ga)` by the identification. It preserves the orientation. As both sides have the same number of further pieces, it extends to the inside such that these go to each other by the identifications. Outside `H_n` take the identity. QED

**Half-discs.** We call `(X,A)` a *good pair* if `X = E(H_n)` and `A = h A_n` for some `n`, some `h in Aut(Q,<)` and some `E in M_(A_n)(h)`. Then the pieces in `X` are the `D_a` with `a in A`. For `F in M_A(g)` also `(F(X), gA)` is a good pair.

**Lemma 4.** Let `(X,A)` be a good pair and `F, F' in M_A(g)`. Then `F'` is isotopic in `M`, with compact support, to a homeomorphism that agrees with `F` on `X`.

*Proof.* With `E` as above we may replace `F'` by `E^-1 F^-1 F' E`, which lies in `M_(A_n)(1)`, and `F` by the identity. So let `X = H_n`, `A = A_n`, and `F' in M_A(1)`.
The strings `s_a`, `a in A`, are disjoint except at `o` and pairwise not homotopic, and so are the arcs `F'(s_a) ~ s_a`. An isotopy of `V'` with compact support that fixes the boundary of `V'` moves all of them to the `s_a`: homotopic arcs with the same end points on the boundary are isotopic relative to the boundary, so we can move one arc into its place. Then we cut `V'` along it and go on with the next arc. Cutting along an arc keeps the fundamental group embedded, and both systems leave `o` in the same order; so the other pairs of arcs remain homotopic in the surface that we have cut. So we may assume that `F'` is the identity on `star(A)`.
Now cut `V'` along `star(A)`. The arc `f_n` cuts off a disc on the side of `o`, whose boundary consists of `f_n` and of a path `w` along `bd V` and `star(A)`. The arc `F'(f_n)` cuts off the image of this disc, and the rest of its boundary is again `w`. So both arcs are homotopic to `w` relative to the end points, in the surface that we have cut; hence they are isotopic there, relative to the boundary. So we may assume that `F'` is the identity on `f_n` too. Then `F'` carries the disc to itself and is the identity on its boundary. By Alexander's trick it is isotopic to the identity on the disc. QED

## 4. All strings at once

**Lemma 5.** For every `g in Aut(Q,<)` the set `M_Q(g)` is not empty. It contains an `F` such that for every `n` some element of `M` with support in some `H_m` agrees with `F` on `H_n`.

*Proof.* (Back and forth.) We construct good pairs `(X_k, A_k)` and `F_k in M_(A_k)(g)` with support in some `H_m`, `k = 0,1,2,...`, such that `X_k <= X_(k+1)`, `F_(k+1) = F_k` on `X_k`, and

    X_k > H_k  for even k,        F_k(X_k) > H_k  for odd k.

Begin with `A_0 = {}`: let `X_0 = H_0` be the point `o`, and `F_0` the identity. (In the first step Lemma 4 is not needed.)

*To an even number `k+1`.* Choose `n > k` with `H_n > X_k`. Then `A_k <= A_n`. Let `X_(k+1) = H_n`, `A_(k+1) = A_n`. Take an element of `M_(A_n)(g)` from Lemma 3. It also lies in `M_(A_k)(g)`, so by Lemma 4 it is isotopic in `M` to an `F_(k+1)` that agrees with `F_k` on `X_k`; and `F_(k+1)` still lies in `M_(A_n)(g)`.

*To an odd number `k+1`.* Choose `n > k` with `H_n > F_k(X_k)`. The pieces in `F_k(X_k)` are those of `g A_k`, so `A_k <= g^-1 A_n =: A_(k+1)`. As before, find `F_(k+1) in M_(A_(k+1))(g)` that agrees with `F_k` on `X_k`. Let `X_(k+1) = F_(k+1)^-1(H_n)`. This is a good pair, since `F_(k+1)^-1` lies in `M_(A_n)(g^-1)`. As `F_(k+1)(X_k) = F_k(X_k) < H_n`, we have `X_k <= X_(k+1)`.

Let `F = F_k` on `X_k`. By the even steps `F` is defined on all of `V`, and it is injective and continuous. By the odd steps it is onto, and its inverse is continuous for the same reason. So `F` is a homeomorphism, and it lies in `M`. Let `y in Q`. For a large even `k` the string `s_y` lies in `X_k = H_n` and `y in A_k`; so `F(D_y) = D_(gy)` and `F(s_y) = F_k(s_y) ~ s_(gy)`. QED

**Lemma 6.** Every `F in M_Q(1)` is isotopic to the identity in `M`.

*Proof.* By (1), `F(p) ~ p` in `V'` for every path `p` in `V'` between points of `{o} u {q_y}`. We construct `F = F_0, F_1, F_2, ...` in `M` such that `F_n` is the identity on `H_n`, and `F_(n+1)` arises from `F_n` by an isotopy in `M` that moves no point of `H_n`.
Suppose that `F_n` is constructed. Let `W` be the closure of `V - H_n`, and `W' = W n V'`. In `W` take an arc `t` from a point `u` of `f_n` (for `n = 0`: from `o`) to `q_(n+1)`, inside `H_(n+1)`. As `F_n` is the identity on a path from `o` to `u` in `H_n`, and as `F_n` is isotopic to `F` in `M`, we have `F_n(t) ~ t` in `V'`. The surface `V'` arises from `W'` and `H_n n V'` by glueing along the arc `f_n`; so the fundamental group of `W'` embeds in that of `V'`, and `F_n(t) ~ t` in `W'`. Now `W` is again a half-plane with pieces, and the closure of `H_(n+1) - H_n` is a half-disc in it with the one piece `D_(n+1)` and the string `t`. The proof of Lemma 4, for this half-disc in `W`, gives the isotopy to `F_(n+1)`.
Perform the isotopy from `F_n` to `F_(n+1)` in the time from `1 - 2^-n` to `1 - 2^-(n+1)`, and let the identity stand at time 1. After the time `1 - 2^-n` nothing moves in `H_n` any more. So this is an isotopy. QED

## 5. Proof of the theorem

Let `S` have infinite type, and `V` in `S` as in Lemma 1. For `F in M` let `F^` be the homeomorphism of `S` that is `F` on `V` and the identity elsewhere. For `g in Aut(Q,<)` let

    r(g) = class of F^ in Map(S),     F in M_Q(g).

*Well defined.* If `F, F' in M_Q(g)`, then `F^-1 F' in M_Q(1)`, so it is isotopic to the identity by Lemma 6. *Homomorphism.* `M_Q(g') M_Q(g) <= M_Q(g'g)`.

*Injective.* Let `gy != y`. Then `r(g)` carries `D_y` to `D_(gy)`. For type P it moves the end of `S` in `D_y` to another end, so it is not the identity. For types T and C the curves `bd D_y` and `bd D_(gy)` are disjoint, and each is essential. If they were isotopic, they would bound an annulus. They divide `S` into the two pieces and the rest, and the rest contains infinitely many pieces. So `r(g)` is not the identity.

*Infinite genus.* If `S` has infinite genus, choose the `U_n` in Lemma 1 of infinite genus. Then we have type T, and all `H_n` are compact; so by Lemma 5 every `r(g)` is a limit of classes with compact support. Let `e` be the end of `S` that is given by `U_1 > U_2 > ...`. The part of `V` outside `U_n` lies in a compact set, since the pieces are compact. So every end other than `e` has a neighbourhood disjoint from `V`, and `F^` fixes it. As `F^` permutes the ends, it fixes `e` too.

*Finite genus.* A class with compact support fixes every end, and so does a limit of such classes: on a given compact subsurface `K` it agrees with one of them, so it carries every component of `S - K` to a component with the same ends. If `S` has finite genus, the group of all classes that fix every end is residually finite (Patel and Vlamis, [arXiv:1703.02665v2](https://arxiv.org/abs/1703.02665v2), Theorem 3). But `Aut(Q,<)` contains the translations, a group isomorphic to `(Q,+)`, which has no finite quotient except the trivial one. So no copy of `Aut(Q,<)` lies in the closure.

*Countable left-orderable groups.* Let `G` be countable with a left-invariant order `<`. Then `G x Q` with the lexicographic order (first `G`, then `Q`) is countable and dense, without first or last element; so it is isomorphic to `(Q,<)` by Cantor's theorem. `G` acts on it by `h(g,q) = (hg,q)`, and it preserves the order. So `G` is a subgroup of `Aut(Q,<)`, and it acts freely on `Q`: `gy = y` only for `g = 1`.

*Discrete.* The classes that preserve the isotopy class of a given essential curve form an open subgroup of `Map(S)`. For types T and C take the curve `bd D_y`: if `g in G` and `r(g)` preserves it, then `gy = y` (see "injective"), so `g = 1`. For type P take the boundary of a neighbourhood of `star({y,z})` in `S`, `y < z`. One side of this curve contains exactly two ends and has genus 0, the other side has infinite type. So if `r(g)` preserves the curve, then `g` preserves the set `{y,z}` and the order, so `gy = y`, and `g = 1`. QED

## 6. Proof of the corollary

Let `S` have non-empty boundary. Choose a point `o` on one boundary circle and one point on each other boundary circle; these are the *marks*. Let `O` be the set of all homotopy classes (relative to the end points) of paths from `o` to marks, without the constant path. `O` is countable, since a surface has a countable fundamental group.

*`Map(S)` acts faithfully on `O`.* If `f` acts trivially, then it preserves the homotopy class of every loop at `o`, hence of every closed curve, and of every arc between marks. So it preserves the isotopy class of every simple closed curve, and of every arc between boundary points, as `f` and all isotopies fix the boundary. (The arcs are needed: a twist along a boundary circle preserves all closed curves.) By the Alexander method for surfaces of infinite type, with boundary (Hernandez Hernandez, Morales and Valdez, [arXiv:1703.00407v1](https://arxiv.org/abs/1703.00407v1), Theorem 1.1) `f` is isotopic to the identity.

*An invariant order on `O`.* Let `S~` be the universal cover and `o~` a point over `o`. The elements of `O` are the points `!= o~` over the marks, by lifting paths from `o~`. All of them lie on the boundary of `S~`. Three different points on the boundary of the simply connected surface `S~` are the ends of an embedded tripod, and the cyclic order of its three legs, by the orientation, does not depend on the tripod: two tripods with the same ends lie in one closed disc in `S~` that has these ends on its boundary, and there the order is that of the boundary circle. This gives a cyclic order on the boundary of `S~`, and orientation-preserving homeomorphisms preserve it. If we cut it at `o~`, a total order on the other points arises. The lift of `f` that fixes `o~` preserves it.

So `Map(S)` is a subgroup of `Aut(O,<)`. This acts on `O x Q` with the lexicographic order, `f(w,q) = (fw,q)`, and `O x Q` is isomorphic to `(Q,<)`. This proves part 2. In particular, a countable subgroup `G` of `Map(S)` acts faithfully on a countable ordered set and is therefore left-orderable (list the set as `w_1, w_2, ...`, and let `g > 1` if `g w_i > w_i` for the first `i` with `g w_i != w_i`). The converse is part 2 of the theorem. QED
