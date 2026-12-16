---
rg: 2
id: defect-zero-is-a-measure-equivalence-invariant-proof
kind: route
title: Reroute the walks of H inside the orbits of G, and translate the result back along the natural tree on the H-orbit inside the free group of G
target: defect-zero-is-a-measure-equivalence-invariant
requires:
  - amenable-kernels-keep-tree-defect-zero
  - detours-stay-bounded-only-for-treeable-groups
  - defect-zero-makes-every-action-sofic
  - broken-2-cells-at-least-second-l2-betti-number
---

Words are read from right to left. Let `S` and `T` be countable alphabets for `G` and `H`, with `q : F(S) -> G` and `p : F(T) -> H`. A word acts on a `G`-space or an `H`-space through its image. All choices are Borel, and all statements about points hold outside null sets.

## 1. Two cocycles

For `h` in `H` and `y` in `Y` let `c(h, y)` be the element of `G` with `hy = c(h, y) y`. It is unique because `G` acts freely, and `c(gh, y) = c(g, hy) c(h, y)`.

For `t` in `T` and `y` in `Y` choose a word `s(t, y)` in `F(S)` over `c(t, y)`. As `F(T)` is free, there is a unique extension to a cocycle `s : F(T) x Y -> F(S)`, that is `s(uv, y) = s(u, vy) s(v, y)`. It satisfies `q(s(w, y)) = c(p(w), y)`. In particular

    (1)  s(w, y) lies in ker q    for w in ker p.

## 2. The natural tree on an H-orbit

For `y` in `Y` let `D(y)` be the set of all `u` in `F(S)` with `uy` in `Hy`. It contains 1. If `u` is in `D(y)`, then `uy` is in `Y` and `Huy = Hy`, so

    (2)  D(uy) = D(y) u^(-1).

Let `T(D)` be the tree with vertex set `D` from Section 1 of `detours-stay-bounded-only-for-treeable-groups-proof`, for nonempty subsets `D` of `F(S)`. It satisfies `T(Du) = T(D)u`. There `S` is finite. For a countable `S` enumerate the letters and their inverses, and take in the definition of `n(v)` the first one in this enumeration that leads closer to `D`. Balls are now infinite, but the cells still depend on `D` in a Borel way, because they are described by countably many conditions of the form "`v'` is in `D`". Everything else is the same.

*Translation of one edge.* For `y` in `Y` and `v` in `D(y)`, `v` not 1, choose a word `l(v, y)` in `F(T)` with `l(v, y) y = vy`, such that `l(v^(-1), vy) = l(v, y)^(-1)`. This is possible, because `v` is different from `v^(-1)` in the free group: choose one element from each pair `{v, v^(-1)}`, choose `l` for it, and define `l` for the other one by the formula.

*Translation of all words.* For `u` in `D(y)` let `1 = d_0, d_1, ..., d_k = u` be the path in the tree `T(D(y))` from 1 to `u`, and

    r(u, y) = l(d_k d_(k-1)^(-1), d_(k-1) y) ... l(d_1 d_0^(-1), d_0 y).

This is a word in `F(T)` with `r(u, y) y = uy`, and `r(1, y) = 1`.

**Lemma.** If `u` is in `D(y)` and `v` is in `D(uy)`, then `vu` is in `D(y)` and `r(vu, y) = r(v, uy) r(u, y)`.

*Proof.* The first part is (2). The edge of `T(D(y))` from `d` to `d'` has the word `l(d'd^(-1), dy)`, and the same edge in the other direction has the inverse word. By (2) right translation by `u^(-1)` maps `T(D(y))` to `T(D(uy))`. The word of the edge from `du^(-1)` to `d'u^(-1)` at the point `uy` is `l(d'd^(-1), dy)` again. So `r(v, uy)` is the product of the words along the path in `T(D(y))` from `u` to `vu`. The path from 1 to `u`,
followed by the path from `u` to `vu`, becomes the path from 1 to `vu` after deleting pieces that go back at once, and these have trivial words. QED

## 3. The rerouting for H

Let `W` be a finite subset of `ker p` and `e > 0`. The words `s(w, y)` with `w` in `W` take countably many values, all in `ker q` by (1). So there is a finite subset `W'` of `ker q` that contains all `s(w, y)`, `w` in `W`, for `y` outside a set of measure less than `e mu(Y)`. Let `a` be a rerouting for `G` over a free action of `G` on a probability space `(Z, zeta)`, with `zeta{z : a(w', z) is not 1} < e` for all `w'` in `W'`.

Let `H` act on `Y x Z` by `h(y, z) = (hy, c(h, y) z)`. This is an action, because `c` is a cocycle. It preserves the product measure: `Y` is the union of the countably many parts on which `c(h, y)` has a fixed value `g`, and there `h(y, z) = (gy, gz)`. (For the same reason the action of `H` on `Y` preserves `mu`.) It is free, because `H` acts freely on `Y`. Put

    A(w, (y, z)) = a(s(w, y), z)    in F(S),        for w in F(T).

By the cocycle rules for `a` and `s`, and because `s(v, y)` acts on `Z` as `c(p(v), y)`,

    (3)  A(uv, (y, z)) = A(u, v(y, z)) A(v, (y, z)).

Also `q(A(w, (y, z))) = q(s(w, y)) = c(p(w), y)`, so `A(w, (y, z)) y = wy`. So `A(w, (y, z))` is in `D(y)`, and we can define

    b(w, (y, z)) = r(A(w, (y, z)), y)    in F(T).

*It is a rerouting.* By (3), the lemma, and `A(v, (y, z)) y = vy` we have `b(uv, (y, z)) = b(u, v(y, z)) b(v, (y, z))`. Also `b(w, (y, z)) y = A(w, (y, z)) y = wy`. As `H` acts freely on `Y`, `p(b(w, (y, z))) = p(w)`.

*The errors.* If `A(w, (y, z)) = 1`, then `b(w, (y, z)) = r(1, y) = 1`. Let `w` be in `W`. For `y` outside a set of measure less than `e mu(Y)` the word `w' = s(w, y)` is in `W'`, and then `A(w, (y, z)) = a(w', z)` is different from 1 only for a set of `z` of measure less than `e`. So after normalizing the measure on `Y x Z` the error of `b` on `w` is less than `2e`. So `H` has defect zero. This proves the theorem.

## 4. The consequences

*Measure equivalence.* Let `H` be measure equivalent to `G`. Then there are free ergodic probability-measure-preserving actions of `G` on `X_1` and of `H` on `Y_1`, and subsets `A` of `X_1` and `B` of `Y_1` of positive measure, with an isomorphism `f` from `B` to `A` that multiplies the measure by a constant and carries the orbit relation of `H` on `B` to that of `G` on `A` (Furman; Gaboriau). Choose a number `n` such that `Y_1` can be divided into `n` pieces, each of measure
at most that of `B`. As `H` acts ergodically, each piece `Y_i` is mapped by an injective map `g_i` into `B`, with `g_i(y)` in `Hy`, preserving the measure. Let `C` be the cyclic group of order `n`. The map

    y -> (f(g_i(y)), i)    for y in Y_i

is injective from `Y_1` to `X = X_1 x C`, multiplies the measure by a constant, and carries the orbit relation of `H` to the restriction of the orbit relation of the free action of `G x C` on `X`. The group `G x C` has the finite normal subgroup `C` with quotient `G`, so it has defect zero (`amenable-kernels-keep-tree-defect-zero`). By the theorem, with `G x C` in place of `G`, the group `H` has defect zero.

Two lattices in a locally compact second countable group are measure equivalent (Furman).

*One-relator groups* have defect zero (Son; see `broken-2-cells-at-least-second-l2-betti-number`). The rest of 2 is `defect-zero-makes-every-action-sofic`. Consequence 3 is the theorem read backwards. For consequence 4 take `H = G`, `Y = X` and the given action: then `c(h, y) = h`, and the proof gives reroutings over `X x Z`.

*Commuting subgroups.* Let `K` be a non-amenable subgroup of `G`, and suppose that its centralizer, now called `C`, is not amenable. The subgroup `KC` of `G` has defect zero. The homomorphism `(k, c) -> kc` from `K x C` onto `KC` has the kernel `{(z, z^(-1)) : z in K and C}`, which is abelian. So `K x C` has defect zero, by the theorem on amenable kernels (`amenable-kernels-keep-tree-defect-zero`). By Gaboriau and Lyons (arXiv:0711.1643, Theorem 1) the Bernoulli actions of `K` on `X_K = [0, 1]^K` and of `C` on `X_C = [0, 1]^C` have the following property: there are free measure-preserving actions of the free group `F_2` on `X_K` and on `X_C` with orbits inside the orbits of `K` and of `C`. So `F_2 x F_2` acts freely on `X_K x X_C`, with orbits inside those of the action of `K x C`, which is free because `K` and `C` are infinite. By the theorem `F_2 x F_2` has defect zero. But its second L2-Betti number is 1, so its defect is positive (`broken-2-cells-at-least-second-l2-betti-number`), a contradiction. QED
