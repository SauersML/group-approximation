---
rg: 2
id: menger-curve-expanding-double-covering-of-itself-proof
kind: route
title: "Four involutions on binary words give a regular contracting group; at most two words name one point, no point cuts a tile, and a graph with ten vertices shows that no tile fits into the plane; Anderson's theorem names the space"
target: menger-curve-expanding-double-covering-of-itself
requires: []
---

Words are finite or infinite words in the letters 0 and 1. We write `x'` for the letter different from `x`, and `*` for a letter that may be 0 or 1. (In `v*`, `w*`, `z*` the star only marks a second word.) Maps act on a word from the left. If `g(vw) = g(v) h(w)` for all `w`, then `h = g|v` is the *section* of `g` at `v`. The rules are

    a(xw) = x'w        t(xw) = x' b(w)
    b(0w) = 0 c(w)     b(1w) = 1 a(w)
    c(0w) = 0 a(w)     c(1w) = 1 t(w)

By induction on the length, `a, b, c, t` are involutions. `G` is the group of maps of words that they generate, and `S = {1, a, b, c, t}`. Sections of elements of `S` at letters are in `S`:

    b -0-> c    b -1-> a    c -0-> a    c -1-> t    t -*-> b    a -*-> 1        (0)

## 1. The group

**(1.1) `G` is contracting, with nucleus in `S`.** Look at products `gh` of two different generators (`h` acts first); `hg` is the inverse of `gh`, so its sections are the inverses. By the rules

- the sections of `tc` at 0 and 1 are `ba` and `bt`,
- the sections of `tb` at 0 and 1 are `bc` and `ba`,
- the sections of `cb` at 0 and 1 are `ac` and `ta`,
- the sections of `at`, `ab`, `ac` at letters are single generators.

So after four letters all sections of such a product are in `S`. An element that is a product of `2m` generators has, after four letters, sections that are products of at most `m` generators. Repeating this, all sections of an element at long enough words are in `S`. (We used only the rules and that the generators are involutions, so this holds for the free product of four groups of order 2 as well.)

**(1.2) Each of `a, b, c, t` changes one of the first three letters of every word of length at least 3.** `a` and `t` change the first letter. `b(1x..) = 1x'..`, `c(0x..) = 0x'..`, `c(1x..) = 1x'..`, `b(00x..) = 00x'..`, `b(01x..) = 01x'..`. QED

**(1.3) `G` is regular:** *for every infinite word `x_1 x_2 ...` and `g in G` there is `n` such that `g` changes `x_1 ... x_n` or `g|x_1...x_n = 1`.* Take `m` with `h = g|x_1...x_m in S`. If `g` fixes `x_1 ... x_(m+3)`, then `h` fixes three letters, so `h = 1` by (1.2). QED

**(1.4) `G` is transitive on the words of each length.** `a` exchanges the two letters. The elements `b, c, aca, aba, ta` fix the letter 0, and their sections there are `c, a, t, a, b`. So the elements that fix 0 act on the rest of the word as all of `G`. Induction. QED

## 2. Which words are the same point

Let `J` be the limit space of `G`: the space of left-infinite words `... x_3 x_2 x_1`, where two words are identified if there are `g_n` in the nucleus with `g_n(x_n ... x_1) = y_n ... y_1` for all `n` ([arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1), Proposition 2.13). As `S` is finite, we can choose the `g_n` such that also `g_n|x_n = g_(n-1)` for all `n`, with some `g_0`. We say that the pair *ends in `g_0`*. We write `[z]` for the point of a word `z`.

Let `U` be the set of left-infinite words made of blocks `01*`, so `u = ... 01* 01* 01*`. Let `u'` be `u` with the third letter of every block changed.

**(2.1)** *Two different words are the same point exactly if they are one of the following pairs, where `w` is a finite word and `x` a letter:*

    u  and u',     u0 and u'0,     u01 and u'01        (the pair ends in b, c, t)
    u1 and u'1,    u00 and u'00                        (it ends in a)
    u1xw and u'1x'w,     u00xw and u'00x'w             (it ends in 1)

*A word is in at most one such pair.*

*Proof.* As the words are different, `g_n != 1` for all large `n`. By (0) one cannot return from `a` or 1 to `b, c, t`. So for large `n` the `g_n` run through the circle `b, c, t, b, c, t, ...`, and the letters read there are 0, 1, `*`. The circle can be left only by `b -1-> a -x-> 1` or `c -0-> a -x-> 1`. `t` and `a` change the letter that they read, `b` and `c` do not. This gives the list, and conversely all pairs in the list arise in this way.

Suppose that a word is in two such pairs. Far to the left it consists of blocks `01*` in two ways. If the two ways are shifted against each other by one or two letters, then some letter must be 0 for one of them and 1 for the other: this is the second letter of a block of one of them and the first letter of a block of the other. So the blocks are the same. At the beginning of each block the state is `b`, so all `g_n` are the same, and so is the second word. QED

*Notation.* `T` is the space of left-infinite words in which only the pairs that end in 1 are identified. For a finite word `v` let `T_v` be the set of points `[zv]`, in `T` or in `J`; it is called a *tile of level `|v|`*. A relation given by a finite automaton in this way is closed, so `J` and `T` are compact and metrizable.

**(2.2)** *In `T`, for every `v`, the map `[z] -> [zv]` is a homeomorphism `T -> T_v`. In `J` the same is true if `|v| >= 3`.* If `z, z'` are different and `zv, z'v` are a pair, let `g` be the state after `z`. Then `g(v) = v`. In `T` we have `g|v = 1`; if `g != 1`, then `a` acts on some letter of `v` and changes it, a contradiction. In `J` with `|v| >= 3` we get `g = 1` by (1.2). So `z, z'` are a pair that ends in 1. The converse is clear. QED

**(2.3)** *The diameters of the tiles of level `n` tend to 0.* Otherwise there are words `z_n v_n` and `z_n* v_n` with `|v_n| -> infinity` whose points stay apart. On a subsequence both words converge, to the same word. QED

**(2.4)** *`J` has topological dimension at most 1.* By (2.1) each point is in at most two tiles of level `n`. So the tiles of level `n` are a finite closed cover of order at most 2, and by (2.3) they get arbitrarily small. QED

## 3. Connectedness

**(3.1)** *`T` and `J` are connected and locally connected, and the tiles of `T` are connected.*

*Proof.* Let `H_n` be the graph on the words of length `n` in which `v` and `v*` are joined if they are different and `T_v`, `T_v*` meet in `T`. By (2.1) this means that `v* = g(v)` and `g|v = 1` for some `g in S`, `g != 1` (each such state can be reached from the left by infinitely many infinite paths). An edge of `H_(n+1)` either joins `vx` to `v*x` with an edge `v v*` of `H_n`, or `vx` to `v*x'` with `v* = g(v)`, `g|v = a`. So `H_(n+1)` consists of two copies of `H_n` and some edges between them, and there are such edges: for `n = 0` take `g = a`, and for `n >= 1` take `v` that ends a path from `S` to `a`, which exist by (0) for every length. So all `H_n` are connected. If `T` were the union of two disjoint nonempty closed sets, then by (2.3) for large `n` each tile would lie in one of them, and `H_n` would not be connected. By (2.2) all tiles of `T`, and all tiles of `J` of level at least 3, are connected. By (1.4) the graph of touching tiles of level `n` of `J` is connected too, so `J` is connected. The union of the tiles of level `n >= 3` that contain a point `p` is a connected neighbourhood of `p`, and it is small. So `J` is locally connected. The same argument works for `T`. QED

**(3.2)** *Let `w = y v` be a word with first letter `y`, and let `w* = y'v`. In `T`, each of the two tiles `T_(0w)` and `T_(1w)` meets `T_(w*)` in infinitely many points.* These are the points `[u00yv] = [u'00y'v]` and `[u1yv] = [u'1y'v]`, `u in U`. QED

**(3.3)** *For every point `p` of `T` the set `T - p` is connected.*

*Proof.* First let `p` have only one word `... x_3 x_2 x_1`. Let `w_n = x_n ... x_1` and `R_n = T_(w_n*)`. Then `T - p` is the union of all `R_n`, `n >= 1`: the only point in all `T_(w_n)` is `p`, and `p` is in no `R_n`. All `R_n` are connected, and `R_(n+1)` meets `R_n` by (3.2), since `w_(n+1)*` is one of the words `0w_n`, `1w_n`. So the union is connected.

Now let `p` have two words. By (2.1) these are `z0w` and `z*1w`, with a finite word `w`. In the tile `T_(xw)`, which is a copy of `T`, the point `p` has only one word. So `T_(0w) - p` and `T_(1w) - p` are connected. They have a common point, as `[u10w] = [u'11w]` for all `u in U`. So `T_w - p` is connected. If `w` is not empty, let `R_1, ..., R_k` be as before, for the end pieces of `w`, `k = |w|`. They do not contain `p`, their union is connected, `R_k` meets `T_w - p` by (3.2), and `T` is the union of `T_w` and the `R_n`. QED

**(3.4)** *`J` has no local cut points.* We show that each `p in J` has arbitrarily small neighbourhoods `N` such that `N - p` is connected. (This is enough. Let `V` be a connected open set that contains `p`, and suppose that `V - p` is the union of two disjoint nonempty open sets. Take `N` in `V`. Then `N - p` is in one of them, so the other one is open and closed in `V`, a contradiction.) Let `N` be the union of the tiles of level `n >= 3` that contain `p`. These are one or two tiles. If it is one tile, use (2.2) and (3.3). If there are two, `T_v` and `T_v*`, then `v* = g(v)` with `g in S`, `g != 1`. There are infinitely many words `z` that lead to the state `g`, and they give infinitely many common points `[zv]` of the two tiles. So the connected sets `T_v - p` and `T_v* - p` have a common point. QED

## 4. No open set fits into the plane

*The border.* Let `dT` be the set of the points of `T` whose words are

    u          u0         u01        u1 or u00            (u in U)
    state b    state c    state t    state a

Call these four sets `d_b, d_c, d_t, d_a`. By (2.1) these words are in no pair that ends in 1. So in `T` each point of `dT` has only one word, and a point with two words is not in `dT`. If two different tiles `T_v`, `T_v*` of the same level in `T` have a common point `[zv] = [z*v*]`, then the state after `z` is not 1, so `[z] in dT`. In other words: *a tile `T_v` meets the other tiles of its level only in the image of `dT` under `[z] -> [zv]`.* We call this image `dT_v`.

**(4.1)** *`T - dT` is connected, and each `p in dT` has arbitrarily small neighbourhoods `N` in `T` such that `N - dT` is connected.*

*Proof.* *Step 1: `T - d_b` is connected.* Among the eight tiles of level 3 only `T_010` and `T_011` meet `d_b`, since every `u` ends in `01x`; and `[z01x]` is in `d_b` exactly if `[z]` is. The six other tiles touch each other in the order

    110 - 100 - 000 - 001 - 101 - 111        (by b, a, b, a, b)

so their union `C` is connected. Let `f_x([z]) = [z01x]`. The sets `f_0(C)` and `f_1(C)` meet `C`: as `c(01xw) = 0 0 x w`, we have `[u001x] = [u'000x]`, and `[u0]` is in `C`, because `u0` ends in `1y0`. So `f_(x_1) ... f_(x_k) (C)` meets `f_(x_1) ... f_(x_(k-1)) (C)`. The union of all these connected sets is `T - d_b`, since a point that is in none of them has a word made of blocks `01*`.

*Step 2.* Let `D` be a union of some of the sets `d_b, d_c, d_t, d_a`. `T - D` consists of a part in `T_0` and a part in `T_1`. Both parts have the common points `[u10] = [u'11]`, which are not in `dT`. So if both parts are connected, then `T - D` is connected. By the form of the words

- `[zx]` is in `d_b` exactly if `[z]` is in `d_t`,
- `[z0]` is in `d_c` exactly if `[z]` is in `d_b`; `[z1]` is not in `d_c`,
- `[z1]` is in `d_t` exactly if `[z]` is in `d_c`; `[z0]` is not in `d_t`,
- `[z0]` is in `d_a` exactly if `[z]` is in `d_c`; `[z1]` is in `d_a` exactly if `[z]` is in `d_b`.

So the parts of `T - D` in `T_0` and `T_1` are copies of `T - D_0` and `T - D_1`, where

| `D` | `D_0` | `D_1` |
|---|---|---|
| `d_c` | `d_b` | empty |
| `d_t` | empty | `d_c` |
| `d_c, d_t` | `d_b` | `d_c` |
| `d_b, d_t` | `d_t` | `d_c, d_t` |
| `d_b, d_c, d_t` | `d_b, d_t` | `d_c, d_t` |
| `dT` | `d_b, d_c, d_t` | `d_b, d_c, d_t` |

Each line follows from Step 1, (3.1) and the lines above it. So `T - dT` is connected.

*Step 3.* Let `p in dT`. It has only one word, so for each `n` it is in only one tile `T_v` of level `n`, and this tile is a neighbourhood of `p`. `T_v - dT` is a copy of `T - D`, where `D` is obtained from `dT` by `n` steps `D -> D_0` or `D -> D_1`. By the table, and as `d_b` leads to `d_t`, all these sets `D` are in the table or are `d_b` or empty. So `T_v - dT` is connected. QED

**(4.2)** *Let `A` be a set of two or three points of `dT`. Then `T` contains an arc with the ends `A`, or three arcs from the points of `A` to one common point that have only this point in common, and these arcs meet `dT` only in `A`.*

*Proof.* `dT` is closed. So `T - dT` is an open connected subset of a compact, connected and locally connected metrizable space, and it is arcwise connected. The same is true for the sets `T_v - dT` of Step 3. So one can walk from a point of `T - dT` to `p in A`: walk step by step to points in smaller and smaller tiles around `p`, each time inside `T_v - dT`. This path contains an arc that meets `dT` only in `p`. Now join the arcs for two of the points inside `T - dT`; this gives an arc between them. The arc for the third point can be continued inside `T - dT` until it first meets this arc. It meets it in a point of `T - dT`, so not in one of its ends. QED

**(4.3)** *`T` cannot be embedded in the plane.*

*Proof.* Here are some pairs of words of length 4 such that `v* = g(v)` and `g|v = 1` for the given `g`. So `T_v` and `T_v*` meet in `T`.

    a:  0001 - 1001    0010 - 1010    0101 - 1101    0111 - 1111
    b:  0000 - 0010    0001 - 0011    1001 - 1101
    c:  0001 - 0101    0011 - 0111    1010 - 1111
    t:  0000 - 1001    0101 - 1111    0111 - 1101

For example `c(1010) = 1 t(010) = 1 1 b(10) = 1 1 1 a(0) = 1111`.

Let `K` be the graph with these 10 words and 13 edges. It is the graph `K_(3,3)` with two divided edges: each of `0001`, `1101`, `1111` is linked to each of `0101`, `0111`, `1001`, seven times by an edge and twice by a path, `0001 - 0011 - 0111` and `1111 - 1010 - 0010 - 0000 - 1001`. So `K` cannot be drawn in the plane. For each edge `e = {v, v*}` of `K` choose a common point `q_e` of `T_v` and `T_v*`. By (2.1) no point is in three tiles of level 4, so different edges have different points. For each word `v` of `K` the points `q_e` of the two or three edges at `v` are in `dT_v`. By (4.2), applied to the copy `T_v` of `T`, they can be joined inside `T_v` by an arc or by three arcs with one common point, which meet `dT_v` only in the points `q_e`. Two such figures in different tiles have at most the points `q_e` in common. So their union is homeomorphic to `K`. Hence `T` contains a graph that cannot be embedded in the plane. QED

Every nonempty open subset of `J` contains a tile of level at least 3, by (2.3), and this is a copy of `T`. So no nonempty open subset of `J` can be embedded in the plane.

## 5. The space and the covering

`J` is compact, metrizable, connected and locally connected, it has more than one point, and its dimension is at most 1, so it is 1. By (3.4), (4.3) and the theorem of R. D. Anderson, `J` is the Menger curve. (*A compact connected locally connected metrizable space of dimension 1 without local cut points in which no nonempty open set can be embedded in the plane is homeomorphic to the Menger curve*: Ann. of Math. 68 (1958), 1-16; stated in this form in [arXiv:0710.1085](https://arxiv.org/abs/0710.1085), Theorem 2.1.)

Let `s : J -> J` be the map that forgets the last letter. `G` is a contracting group, and it is regular by (1.3). By arXiv:2610.19260v1, Theorem 2.19 (Nekrashevych), a regular contracting group is equivalent to the iterated monodromy group of a locally expanding covering map, and this covering map is topologically conjugate to the shift on the limit space, which is `s`. So `s` is a covering, and it is locally expanding for a suitable metric on `J`.

The degree of `s` is 2: the points over `[z]` are `[z0]` and `[z1]`. They are different, since by (2.1) two words that are the same point differ in infinitely many letters. And if `z, z*` are a pair that ends in `g`, then `g` permutes the two letters, so `[z*0]` and `[z*1]` are the same two points.

## 6. Degree 1 is impossible

**(6.1)** *Let `M` be a compact metric space, `f : M -> M` a homeomorphism, `L > 1` and `e > 0` such that `d(f(p), f(q)) >= L d(p, q)` if `d(p, q) < e`. Then `M` is finite.*

*Proof.* The inverse map is uniformly continuous. So there is `r > 0` such that `d(p, q) < r` implies `d(f^-1(p), f^-1(q)) < e`, and then `d(f^-1(p), f^-1(q)) <= d(p, q)/L < r`. Cover `M` by `N` sets of diameter less than `r`. The images of these sets under `f^-n` cover `M` too, and their diameters are less than `r/L^n`. So `M` has at most `N` points. QED

The Menger curve is infinite. A covering of degree 1 is a homeomorphism. So the degree 2 is the smallest possible. QED
