---
rg: 2
id: finite-models-see-area-in-amenable-groups-proof
kind: route
title: Label the cells at random with elements of Z/p, integrate the labels to the edges, and cut the resulting covering at a Folner set
target: finite-models-see-area-in-amenable-groups
requires: []
---

**Conventions.** `F` is the free group on `S`. `X` has the vertex set `G`, an edge `(g,s)` from `g` to `gs` for `s in S`, and a 2-cell `(g,r)` attached along the loop at `g` that reads `r`. `G` acts on the left. A word at `g` is a path from `g`. Permutations act on the right: `x.(uv) = (x.u).v`. (For the other convention replace every `sigma(s)` by its inverse; the numbers `mov` do not change.)

**The chain `c_w`.** As `w = 1` in `G`, `w` is in `F` a product of conjugates `u_i r_i^(e_i) u_i^-1`, `e_i = 1` or `-1`. Let `c_w` be the sum of the `e_i (g_i, r_i)`, where `g_i` is the image of `u_i` in `G`. The 1-chain of the loop of `w` at `1` is the boundary of `c_w`. As `X` is contractible and has dimension 2, the boundary map is injective on 2-chains, so `c_w` is unique.

**Step 1: labels.** Let `phi(g,r)` be independent random elements of `Z/p`: with probability `1 - d` it is `0`, and with probability `d` it is uniformly distributed in `Z/p`. (Only the finitely many cells that occur in Steps 2 and 3 for the finite set `A` need random labels; give all others the label `0`. Then there are finitely many possible `phi`, and we choose one `psi` for each.) View `phi` as a 2-cochain. `X` is contractible, so `H^2(X; Z/p) = 0`, and `X` has no 3-cells. So there is a 1-cochain `psi` with values in `Z/p` whose coboundary is `phi`. For a loop at `g`
that reads a word `v` with `v = 1` in `G`, the sum of `psi` along the loop is `phi(g c_v)`. In particular it is `phi(g,r)` for `v = r`.

*Probability that `w` sees something.* `phi(g c_w)` is the sum of `c_w(c) phi(gc)` over the `|w|_p` cells `c` with `c_w(c)` not divisible by `p`. Call a cell active if it was given a uniformly distributed label. With probability `1 - (1-d)^(|w|_p)` at least one of these cells is active. Given the set of active cells, if it is not empty, the sum is uniformly distributed. So

    Pr( phi(g c_w) != 0 ) = (1 - 1/p) (1 - (1-d)^(|w|_p)),        Pr( phi(g,r) != 0 ) = d (1 - 1/p) <= d.

**Step 2: a finite set.** Let `l` be the maximal length of `w` and the relators. `G` is amenable, so there is a finite set `A <= G` such that for all but `(eta/3)|A|` elements `g in A` the ball of radius `l` around `g` is in `A`; call the other `g` good. (Folner's condition for the ball of radius `l`.) Let `V = A x Z/p`. For `s in S` the map

    (g, z) -> (gs, z + psi(g,s)),        g in A, gs in A,

is an injective map from a part of `V` to `V`. Extend it to a permutation `sigma(s)` of `V`. If `g` is good and `v` is `w` or a relator, then `(g,z).v = (g, z + phi(g c_v))`. So `v` moves `(g,z)` if and only if `phi(g c_v) != 0`.

**Step 3: averaging.** The expectation of `mov(r)` is at most `d + eta/3`, and the expectation of `mov(w)` is at least `(1 - 1/p)(1 - (1-d)^(|w|_p)) - eta/3`. Take `k` independent samples of `phi`, with the same `A`, and let `sigma` be the disjoint union of the `k` permutation models. Its values of `mov` are the averages of those of the samples. By the law of large numbers, for large `k` all
these averages, for finitely many words, are within `eta/3` of the expectations with positive probability. This proves the theorem.

**Consequence 1.** For fixed `d` let `eta -> 0`. The supremum is at least `(1 - 1/p)(1 - (1-d)^(|w|_p)) / (d (1 - 1/p))`, where we use the exact value of the probability for `r`; for `d -> 0` this tends to `|w|_p`. The upper bound: if `w` is a product of `N` conjugates of relators and their inverses, a point that `w` moves is moved by one of the factors, and a conjugate of `r` moves as many
points as `r`.

**Consequence 2.** For `d = 1/|w|_p` and `p = 2`, or any `p`, `(1 - 1/p)(1 - (1-d)^(|w|_p)) >= (1/2)(1 - exp(-1)) > 0.31`. Let `sigma'` be a solution of the relations on the same set, and let `q` be the largest of the fractions of points at which `sigma(s)` and `sigma'(s)` differ, `s in S`. If the path of `w` from `x` for `sigma` uses only values at which `sigma` and `sigma'` agree, it is also the path for `sigma'`, which is closed.
Each of the `|w|` steps of the path is a permutation of the points, so at most the fraction `|w| q` of the points have a path that uses another value. So `mov(w) <= |w| q`, and `q >= (0.31 - eta)/|w|`, which is at least `0.3/|w|` for small `eta`.
