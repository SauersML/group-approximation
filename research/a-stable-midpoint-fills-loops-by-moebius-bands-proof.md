---
rg: 2
id: a-stable-midpoint-fills-loops-by-moebius-bands-proof
kind: route
title: The middles of all unordered pairs of points of a closed path give a net on a Moebius band, and in a sum modulo 2 all inner edges cancel
target: a-stable-midpoint-fills-loops-by-moebius-bands
requires: []
---
Having a stable middle does not depend on the choice of finitely many generators; only `K` changes.

**Part 1.** Let `g_0, ..., g_(n-1)` be the points of the closed path, indices modulo `n`, and `e_i` the step from `g_i` to `g_(i+1)`. For every unordered pair `{i,j}` of indices, `i = j` allowed, choose an order and let `q{i,j}` be `c(g_i,g_j)` or `c(g_j,g_i)`.

For all `i` and `j` the points `q{i,j}` and `q{i,j+1}` have distance at most `3K`: for equal order it is at most `2K`, and a change of the order costs at most `K` more. Let `s(i,j)` be a shortest path between them; there is one for each `i` and each step `e_j`, so `n^2` in all. Let `r(i)` be a shortest path from `g_i` to `q{i,i} = c(g_i,g_i)`, of length at most `K`.

Consider the following closed paths.

- For `i != j`, one for each unordered pair of steps `e_i`, `e_j`: `Q(i,j)` through `q{i,j}`, `q{i,j+1}`, `q{i+1,j+1}`, `q{i+1,j}`. It consists of `s(i,j)`, `s(j+1,i)`, `s(i+1,j)`, `s(j,i)` and has length at most `12K`.
- For each step `e_i`: `T(i)` through `g_i`, `q{i,i}`, `q{i,i+1}`, `q{i+1,i+1}`, `g_(i+1)`. It consists of `r(i)`, `s(i,i)`, `s(i+1,i)`, `r(i+1)`, `e_i` and has length at most `8K + 1 <= 12K`.

These are `n(n-1)/2 + n = n(n+1)/2` closed paths. Add them all modulo 2. The path `s(i,j)` belongs to the point `i` and the step `e_j`. It occurs in the two closed paths that belong to the pairs of steps `e_(i-1), e_j` and `e_i, e_j`; if `j = i-1` or `j = i`, one of them is `T(j)`. So all `s(i,j)` cancel. Each `r(i)` occurs in `T(i-1)` and `T(i)`, so they cancel. What remains is the sum of all `e_i`, the given path.

The space of unordered pairs of points of a circle is a Moebius band, with the pairs of equal points as its edge. The squares `Q(i,j)` are its pieces for two different steps. `T(i)` is the triangle of the pair `{e_i, e_i}` together with a strip between its diagonal and `e_i`. So one gets the space of pairs with a collar along its edge, which is again a Moebius band, now with the given path as its edge. (For the statement that the path is a sum this is not needed.)

**Part 2.** The elements of the wreath product are pairs `(f,b)` with `b` in `B` and a map `f: B -> A` with `f = 1` outside a finite set. Let `S_A` and `S_B` be finite generating sets of `A` and `B`, without 1. We use the generators that change `f(b)` to `f(b)s`, `s` in `S_A`, at the present place `b`, and those that change `b` to `bs`, `s` in `S_B`. Let `|b|` be the word length in `B`.

Fix `b != 1` in `B`. For an edge of the Cayley graph let `phi` be 1 if it joins `(f,b)` and `(f',b)`, where `f` and `f'` differ only at the place `b`, exactly one of `f(b)` and `f'(b)` is 1, and `f(1) = 1`. For all other edges let `phi` be 0. For a closed path let `phi` be the sum over its edges, modulo 2. This is additive.

(a) *`phi = 0` for every closed path of length less than `2|b|`.* The places visited by such a path form a closed path in `B` of length less than `2|b|`. So it does not visit both 1 and `b`. If it does not visit `b`, all edges have `phi = 0`. If it does not visit 1, then `f(1)` is constant on the path. If this constant is not 1, all edges have `phi = 0`. If it is 1, then `phi` counts how often `f(b)` changes between 1 and other values. On a closed path this happens an even number of times.

(b) *There is a closed path with `phi = 1`.* Let `a` be in `S_A`, `f = 1`, and start at the place 1. Change `f(1)` to `a`, go to `b` on a shortest path, change `f(b)` to `a`, go back, change `f(1)` back to 1, go to `b`, change `f(b)` back to 1, go back to 1. At the first change of `f(b)` we have `f(1) = a`, so `phi = 0` there. At the second one `f(1) = 1`, so `phi = 1`. All other edges have `phi = 0`.

Suppose that there is a stable middle with the number `K`. As `B` is infinite, there is `b` with `|b| > 6K`. By part 1 the path in (b) is a sum of closed paths of length at most `12K < 2|b|`. By (a) `phi = 0` for all of them, so also for the sum. This contradicts (b).

**Part 3.** Let `X` be the universal cover of the presentation complex of `BS(1,q)`. It has the elements `g` as vertices, edges from `g` to `ga` and from `g` to `gt`, and for every `g` a cell `C(g)` whose boundary is the closed path from `g` over `gt`, `gta`, `gtat^(-1) = ga^q` and back to `g` through the `q` edges between `g, ga, ..., ga^q`. `X` is contractible, as the complex of a relation that is not a proper power is aspherical (Lyndon); one also sees directly that `X` is the product of a tree and a line. So `X` has no 2-dimensional cycles modulo 2 except 0, since there are no cells of dimension 3. This can also be seen without these facts: the edge from `g` to `gt` lies in exactly two cells, `C(g)` and `C(ga^(-q))`, so a set of cells with boundary 0 that contains `C(g)` also contains `C(ga^q)`, `C(ga^(2q))`, and so on, and is infinite. So

(c) *every closed path is the boundary, modulo 2, of exactly one finite set of cells.*

In `BS(1,q)` we have `t^i a^s = a^(s q^i) t^i`, and the elements `a^r t^i` with whole numbers `r` and `i >= 0` are different from each other. Let `D` be the set of cells `C(a^(s q^(i+1)) t^i)` with `0 <= i < n` and `0 <= s < q^(n-i-1)`. They form a pyramid: the cells of number `i` stand side by side on the `q^(n-i)` edges between the elements `a^(s q^i) t^i`, `0 <= s <= q^(n-i)`, and their upper sides are the edges of the same kind for `i+1`. So the boundary of `D` consists of the edges between `1, a, ..., a^(q^n)`, the edges between `1, t, ..., t^n`, the edges between `a^(q^n), a^(q^n)t, ..., a^(q^n)t^n`, and the edge from `t^n` to `t^n a = a^(q^n) t^n`. The number of cells is `1 + q + ... + q^(n-1) = (q^n-1)/(q-1)`.

The cells of `aD` are `C(a^(1 + s q^(i+1)) t^i)`. They are different from those of `D`, as the exponents of `a` are 1 and 0 modulo `q`. So `D + aD` has `2(q^n-1)/(q-1)` cells. In its boundary the edges between `a, a^2, ..., a^(q^n)` cancel. What remains is the closed path with the label

`t^n a t^(-n) a t^n a^(-1) t^(-n) a^(-1)`

of length `4n+4`. By (c) it is the boundary of no other set of cells.

Suppose that there is a stable middle with the number `K`. There are finitely many closed paths of length at most `12K` through 1. So there is a number `M` such that each closed path of length at most `12K` is the boundary of at most `M` cells. By part 1 our closed path is the boundary of at most `M (4n+4)(4n+5)/2` cells. So

`2(q^n-1)/(q-1) <= M (4n+4)(4n+5)/2` for all `n`,

which is false for large `n`. QED
