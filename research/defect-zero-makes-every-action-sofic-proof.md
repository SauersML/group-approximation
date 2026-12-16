---
rg: 2
id: defect-zero-makes-every-action-sofic-proof
kind: route
title: A rerouting carries any other action of the group along inside a free action of a free group, and treeable relations have finite models
target: defect-zero-makes-every-action-sofic
requires:
  - amenable-kernels-keep-tree-defect-zero
  - broken-2-cells-at-least-second-l2-betti-number
  - defect-zero-does-not-imply-approximately-treeable
  - kun-thom-nonsofic-wreath
---

Words are read from right to left. Let `S` be a countable alphabet for `G`, `F = F(S)` and `q : F -> G`. A word `u` acts on every `G`-space through `q(u)`.

## 1. Measure-preserving actions

Let `G` act on `(O, nu)`, preserving the measure. Let `W` be a finite subset of `F` and `e > 0`. As `G` has defect zero, there are a free action of `G` on `(X, mu)` and a rerouting `a` with `mu{x : a(w, x) is not 1} < e` for all `w` in `W` that lie in `ker q`. Let `Y` be a free probability-measure-preserving action of `F`, and `Z = X x Y x O` with the product measure. Put

    d(u)(x, y, o) = (ux, uy, uo),        r(u)(x, y, o) = (ux, a(u, x) y, uo).

Both are measure-preserving actions of `F`; for `r` this follows from `a(uv, x) = a(u, vx) a(v, x)`, and because `X` is the union of countably many parts on which `a(u, .)` is constant. As `q(a(u, x)) = q(u)`, the word `a(u, x)` moves `x` to `ux` and `o` to `uo`. So

    (1)  r(u) z = d(a(u, x)) z    for z = (x, y, o).

So the orbit relation of `r` is contained in that of `d`. The action `d` is free, because `Y` is. So its orbit relation is treeable, and so is that of `r` (Gaboriau, *Cout des relations d'equivalence et des groupes*, Theoreme IV.4). By Elek and Lippner (*Sofic equivalence relations*, Theorems 1 and 4) the action `r` has finite models: for every finite Borel partition `B` of `Z`, every finite subset
`U` of `F` and every `t > 0` there are a finite set `V` with an action of `F` and a partition of `V` with the same index set, such that the following data have the same distribution for a random point of `V` as for a random point `z` of `Z`, up to `t`: the parts that contain the points `uz` with `u` in `U`, and the set of all `u` in `U` with `uz = z`.

*Fixed points.* If `r(u) z = z`, then `ux = x`, so `u` is in `ker q`, and `a(u, x) = 1` because `Y` is free. The converse is clear. So for `w` in `W` the set of fixed points of `r(w)` has measure more than `1 - e` if `w` is in `ker q`, and it is empty otherwise.

*The ultraproduct.* Take increasing sequences of finite sets `W` with union `F`, of partitions that come from finite partitions of `O` and generate its Borel sets up to null sets, and `e`, `t` that tend to 0. We get finite sets `V_n` with actions of `F`. In the ultraproduct of the matrix algebras over `V_n` the words give permutation matrices, and those of `ker q` give 1. So we get a homomorphism from
`G`. The sets in the partitions of `O` give diagonal projections. The limits of the distributions give a homomorphism of `L^infinity(O)` to the diagonal that preserves the integral. It is equivariant, because the part that contains `uo` is read off at `uz`. For a function `f` on `O` and `g` in `G` different from 1, the trace of `f u_g` is 0, because the permutation of a word over `g` has almost no
fixed points. This is the trace of the crossed product. So the crossed product embeds as required.

## 2. Actions on countable sets

Let `G` act on the countable set `I`. Let `O` be the space of all maps from `I` to `[0, 1]` with the product of the Lebesgue measures, and `(g o)(i) = o(g^(-1) i)`. Let `E` be a finite subset of `I` and `W` a finite subset of `F`, let `e > 0`, and let `k` be a number with `|E|^2/k < e`. Cut `[0, 1]` into `k` intervals of equal length. For `o` in `O` let `o_k(i)` be the number of the interval
that contains `o(i)`. With probability more than `1 - e` the map `o_k` is injective on `E`. Always

    (2)  (u o)_k(i) = o_k(u^(-1) i).

Take a finite model `V` as in Section 1 for the partition of `Z` by the values `o_k(i)` with `i` in `E`. It gives for every `v` in `V` a map `p_v` from `E` to `{1, ..., k}`. For all `v` outside a set of small share: `p_v` is injective; `p_(uv)(i) = p_v(u^(-1) i)` if `u` is in `W` and both `i` and `u^(-1) i` are in `E`, by (2); and `wv = v` for `w` in `W` and `ker q`. For each `g` in a finite subset of
`G` choose a word over `g`, with the empty word for `g = 1`. If `W` contains these words and the words `w_1 w_2 w_3^(-1)` for the products, we get an almost multiplicative map to the permutations of `V`, and the maps `p_v` are an orbit approximation as in Definition 2.1 of Gao, Kunnawalkam Elayavalli and Patchell. So the action on `I` is sofic.

## 3. Wreath products and one-relator groups

`G` is sofic (`amenable-kernels-keep-tree-defect-zero-proof`, Section 3). So statement 3 is Theorem A of Gao, Kunnawalkam Elayavalli and Patchell. One-relator groups have defect zero by Proposition 3(4) of `broken-2-cells-at-least-second-l2-betti-number`, which is due to Son.

*The implications on the claim page.* Treeable groups are approximately treeable, and the product of a free group of rank two with `Z` shows that the converse fails. For the second one see `defect-zero-does-not-imply-approximately-treeable`. For the last one: if the action of the residually finite group `G` of Kun and Thom on their set `G/Gamma` were sofic, the wreath product would be sofic by Theorem A of Gao,
Kunnawalkam Elayavalli and Patchell, but it is not. The last implication itself: if all actions of `G` are sofic, then so is the action of `G` on itself by left multiplication, and then `G` is sofic (Theorem 2.12 of the same paper). QED
