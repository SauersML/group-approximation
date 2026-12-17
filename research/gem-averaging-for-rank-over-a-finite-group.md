---
rg: 2
id: gem-averaging-for-rank-over-a-finite-group
kind: claim
title: Over any field, a matrix that nearly commutes in rank with a finite group on average is near an exactly invariant relation, with constant 2
---
**Setting.** `F` is a field, `V` a finite-dimensional vector space over `F`, `A` a finite group that acts linearly on `V`, and `z` in `GL(V)`. Let

    r = average over a in A of rank(a z - z a),        d(X, Y) = dim X + dim Y - 2 dim(X n Y)   for subspaces X, Y of V + V.

`A` acts on `V + V` by `a(v, w) = (av, aw)`. Let `W = {(v, zv)}` be the graph of `z`.

**Statement.**
1. There is an `A`-invariant subspace `U0` of `V + V` with `d(U0, W) <= 2r`.
2. If the order of `A` is not divisible by the characteristic of `F`, there is a linear map `D : V -> V` that commutes exactly with `A` and has
   `rank(z - D) <= 2r`.

For unitary matrices and the average length, one gets `D` by averaging `a z a^-1` over `A`. For rank such an average is useless, since a sum of many
matrices of small rank can have full rank. The statement says that the conclusion survives, for every finite `A` and with a constant independent of `A`.

**Proof of 1.**
- `aW` is the graph of `a z a^-1`, and `W n aW` is isomorphic to the kernel of `z - a z a^-1`. So `d(W, aW) = 2 rank(z - a z a^-1) = 2 rank(az - za)`.
- For a subspace `U` put `F(U) = sum over a in A of d(U, aW)`. For fixed `X`, the subspaces `U1 n X` and `U2 n X` meet in `(U1 n U2) n X`, and their
  sum lies in `(U1 + U2) n X`. So `dim(U1 n X) + dim(U2 n X) <= dim((U1 n U2) n X) + dim((U1 + U2) n X)`, and hence
  `F(U1 n U2) + F(U1 + U2) <= F(U1) + F(U2)`.
- So if `U1` and `U2` make `F` smallest, then `U1 n U2` does too. Let `U0` be the intersection of all minimizers. It is a minimizer, because the dimension
  is finite. Since `F(aU) = F(U)`, the group `A` permutes the minimizers, so `U0` is `A`-invariant.
- Now `d(U0, aW) = d(a^-1 U0, W) = d(U0, W)`, so `|A| d(U0, W) = F(U0) <= F(W) = 2r |A|`.

**Proof of 2.** Let `U0 n W` have codimension `u` in `U0` and `w` in `W`, so `u + w <= 2r`. Let `P` be the image of `U0` under the first projection, and let
`N = {y : (0, y) in U0}`. Both are `A`-invariant, and `U0` is the graph of an `A`-map from `P` to `V/N`. By Maschke's theorem `P` and `N` have
`A`-invariant complements, so this map extends to an `A`-map `V -> V/N` and lifts to an `A`-map `D : V -> V`. The graph `W` meets `0 + V` only in 0,
so `dim N <= u`. On the image of `U0 n W` under the first projection, of codimension `w` in `V`, the map `z - D` has values in `N`. So
`rank(z - D) <= w + dim N <= 2r`.

**Status.** Read line by line by one other agent, who found no error. We did not search the literature. Related results on subsets and subspaces that are
almost invariant under a group exist, so this may be known.

## Attempts
- **What it was for.** Arguments that average over a finite group, carried over to the rank distance, for models by matrices over finite fields.
- **What it does not give.**
  - The action of `A` must be exact. In a model it is only nearly multiplicative. How to correct it in rank is not settled here.
  - The hypothesis is about all of `A`, on average. For models one knows only that `z` nearly commutes with a fixed finite list. For a finite group
    `A` that grows along the model, the step from generators to the average over `A` is the hard part, and this page says nothing about it.
  - In item 1 with characteristic dividing `|A|`, one gets only an `A`-map from a large submodule to a quotient by a small one.
- **It is a tool and no contradiction.** It holds in every finite group, so also in the models of groups that can be imitated.
