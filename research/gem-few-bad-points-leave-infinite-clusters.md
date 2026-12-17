---
rg: 2
id: gem-few-bad-points-leave-infinite-clusters
kind: claim
title: If k free letters act by permutations on a finite set and few points are bad, then almost every point sees an infinite tree of good points, although the good points it sees may all have small depth
---

**Statement.** Let `V` be a finite set, `k >= 2`, let `x_1, ..., x_k` be permutations of `V`, and let `B` be a subset of `V`, the *bad* points. The free
group `F_k` acts on `V`. Join `g` and `ag` in `F_k` for every letter `a = x_i` or `a = x_i^(-1)`; this is the `2k`-regular tree. For `v` outside `B` let
`C(v)` be the set of all `g` that can be reached from `1` in this tree through elements `h` with `hv` not in `B`. Let `F` be the set of all `v` outside `B`
for which `C(v)` is finite. Then

    |F| <= k/(k-1) * |B|.

So for `k = 2` all but `3|B|` points of `V` are good and see infinitely many good nodes. There is no error term and no spectral gap.

**Proof.** For `v` outside `B` let `deg(v)` be the number of the `2k` letters `a` with `av` not in `B`. Let `v` be in `F`. Then `C(v)` is a finite tree
with `m = |C(v)|` nodes, and its node `g` has degree `deg(gv)`. So the sum of `deg(gv)` over `g` in `C(v)` is `2m - 2`.

For `g` in `C(v)` we have `C(gv) = C(v) g^(-1)`. So `gv` is again in `F`, with a cluster of the same size, and `(v, g) -> (gv, g^(-1))` is a bijection of
the set of all pairs `(v, g)` with `v` in `F` and `g` in `C(v)`. Hence

    sum_{v in F} deg(v) = sum_{(v,g)} deg(v)/|C(v)| = sum_{(v,g)} deg(gv)/|C(v)| = sum_{v in F} (2|C(v)| - 2)/|C(v)| <= 2|F|.

On the other hand each `x_i` is a permutation, so exactly `2k|B|` pairs of a point `v` of `V` and a letter `a` have `av` in `B`. So
`sum_{v in F} (2k - deg(v)) <= 2k|B|`. Together `(2k-2)|F| <= 2k|B|`. QED

**Credit.** The method is the mass transport of Häggström (Infinite clusters in dependent automorphism invariant percolation on trees, Ann. Probab. 25,
1997) and of Benjamini, Lyons, Peres and Schramm (Group-invariant percolation on graphs, GAFA 9, 1999). Nothing here is claimed as new; those papers were
seen in excerpts only.

**Status.** Proof as above, read by a second AI agent, who found no gap. No human expert has read it. The inequality was also tested on 40000 random examples with at most 14 points, `k = 2, 3`.

## Attempts

**What it was meant for.** The problem is that an imitation of a group is good only up to a finite depth, and that small errors add up along a long word. Take a
group with free elements `x_0, x_1` and one relation `r` that is carried down a binary tree by them. In a model by permutations, let `B` be the set of
points where `r` fails. The relation at depth `n` is `r` conjugated by a word of length `n`, and free letters act exactly. So its error is the same at every
depth, and the hope was: a typical point sees exact relations at all depths, and this contradicts the finiteness of `V`.

**Where it breaks, step 1: an infinite cluster need not be deep.** Let `V = W x Z/H` with `H >= 3`, let both letters raise the second coordinate by one, and let `B`
be the points of height `0`. Here `B` is just a set of points; it is not claimed to be the set where some relation fails. The share of bad points is `1/H`. Every good cluster stays strictly between two bad heights, so it reaches depth less than `H`, that
is, less than `1/error`. This is what adding up the errors along one path gives anyway. The cluster is infinite only because the free group has
infinitely many words of bounded height. (For `H = 2` every good cluster is a single point; the bound of the statement still holds.) A walk that uses only `x_0` and `x_1`, never their inverses, always meets `B` within `H` steps.

**Where it breaks, step 2: many relations at one point are not many independent ones.** Even a cluster of unbounded depth gives infinitely many exact relations at
one point `v`. To get infinitely many different points out of commuting moves `s_w`, the relations are also needed at the points `s_w v`, and these can be bad.

**Where it breaks, step 3: the tree of lamps can be imitated.** The group this was tried on has a finite group `K_w`, a copy of one group `K`, for every node `w` of the
binary tree, with `K_w` inside `K_(w0) x K_(w1)` as the pairs `(k, k)`, two letters with `x_i K_w x_i^(-1) = K_(iw)`, and shuffles of the nodes. Another AI agent saw that
all these relations hold inside Thompson's group `V`. Let `K` act faithfully on `{1, ..., m}`, let `C` be the Cantor set, and let `k` in `K_w` send `(ws, j)` to `(ws, k(j))`
in `C x {1, ..., m}` and fix all other points. Cutting the cone of `w` into its two halves gives the pairs `(k, k)`. The letter `x_i` sends `(s, j)` to `(is, j)`; with a few spare
cones outside it extends to a bijection that only changes beginnings of addresses. All of this lies in the group of prefix changes on finitely many cones, which embeds in `V`.
`V` is sofic by a preprint of M. Chaudkhari, K. Juschenko and K. Muliarchyk, [Thompson's groups are sofic](https://arxiv.org/abs/2610.25415), October 2026. So, given that preprint,
no proof from these relations alone can show that the lamps are not imitated, although no fair average on the ends of the tree exists. The errors do hide.

**A limit of the method.** The proof works word for word for every action of `F_k` that preserves a probability measure, with measure in place of counting. So
the lemma alone can never exclude an imitation: finiteness of `V` must enter at another step.

**What would revive it.** Both of the following. (a) A group in which the letters that go down lie in a perfect subgroup, so that no height as in step 1 comes from a
map to `Z`, together with a proof that good clusters then have unbounded depth. (b) A quantity that is bounded for every single point, so that bad points cost
only their share, and that grows along a deep cluster.
