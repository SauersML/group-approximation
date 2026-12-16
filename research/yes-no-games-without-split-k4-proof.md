---
rg: 2
id: yes-no-games-without-split-k4-proof
kind: route
title: A 2-connected graph that contains K_4 as a minor and is not K_4 contains K_4 with one subdivided edge as a minor
target: yes-no-games-tame-without-gem-domino-split-k4
requires: [yes-no-games-tame-graphs-are-minor-closed, yes-no-games-without-k4-gem-domino-minor-are-tame, four-yes-no-questions-do-not-need-infinity]
---

Tameness is decided block by block, and every minor of a block is a minor of the graph. So let `H` be a block without a gem, domino or `K_4'` minor.

If `H` has no `K_4` minor, it is tame by `yes-no-games-without-k4-gem-domino-minor-are-tame`.

Let `H` have a `K_4` minor. As `K_4` has maximum degree 3, `H` contains a subdivision `S` of `K_4`. If an edge of `K_4` is subdivided in `S`, then `K_4'` is a minor of `S`, which is excluded. So `S = K_4`. Suppose that `H` has a vertex `z` outside `S`. As `H` is 2-connected, there are two paths from `z` to `S` that share only `z` and end in different vertices `a, b` of `S`. Together they form a path of length at least 2 from `a` to `b` whose inner vertices lie outside `S`. Replace the edge `ab` of `S` by this path. The result is a subdivision of `K_4` with a subdivided edge, which is excluded. So `H` has only the four vertices of `S`, and `H = K_4`. It is tame by `four-yes-no-questions-do-not-need-infinity`. ∎
