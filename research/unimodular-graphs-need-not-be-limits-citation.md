---
rg: 2
id: unimodular-graphs-need-not-be-limits-citation
kind: route
title: "Citation of Bowen, Chapman, Lubotzky and Vidick, and how to hide the labels in the shape of a graph"
target: unimodular-random-graphs-need-not-be-local-weak-limits
requires: []
---

**By citation.** L. Bowen, M. Chapman, A. Lubotzky and T. Vidick, https://arxiv.org/abs/2408.00110, with L. Bowen, M. Chapman and T. Vidick, https://arxiv.org/abs/2501.00173.

**Statement used.** For some `r >= 2` the free group `F` with generators `a_1, ..., a_r` has an invariant random subgroup `mu` that is not *co-sofic*: it is not a limit of invariant random subgroups that come from actions of `F` on finite sets.

An invariant random subgroup `H` is the same as a random rooted graph with labels, the Schreier graph of `F/H`: from each point `x` one arrow with label `i` leads to `a_i x`. The papers use this translation and state the result also for unimodular networks. Aldous asks about graphs without labels. The following step is standard. Similar ones are in Gelander, https://arxiv.org/abs/2610.08581, Propositions 4.1 and 4.3, and in C. Lyons, G. Terlov and Z. Vidnyánszky, https://arxiv.org/abs/2505.06215, Appendix A. We write it out because it is short.

## Hiding the labels

Replace each arrow `x -> a_i x` by a path `x - p - q - a_i x` with two new points, and attach to `p` one more path with `i` new points, a tail. Forget labels and directions. The result is a simple graph, also if the arrow was a loop or if there were several arrows between the same points.

*The old graph can be read off.* The old points have degree `2r >= 4`, all others at most 3. On a path between two old points, the point `p` is the one of degree 3, so the path begins at its side. The length of the tail is the label.

*The root.* To each old point belong the point itself and the new points on its `r` outgoing arrows, together `m = 1 + 2r + r(r+1)/2` points. Let `nu` be the random graph made from `H`, with the root chosen uniformly among the `m` points that belong to the old root. It is unimodular: add up the mass sent between the points that belong to `x` and those that belong to `y`, and use that the Schreier graph is unimodular.

**Claim.** If `nu` is a local weak limit of finite graphs, then `mu` is co-sofic.

*Proof.* Let finite graphs `G_n` converge to `nu`. Call a ball of radius `k` *good* if it occurs in `nu` with positive probability. The degrees in `nu` are bounded, so there are finitely many good balls of radius `k`, and the share of vertices of `G_n` whose `k`-ball is good tends to 1.

Let `B_n` be the set of vertices of degree `2r` in `G_n` whose ball of radius `r+4` is good. Its share tends to `1/m`. From `v` in `B_n` exactly one path with label `i` goes out and one comes in, and all of this lies in the good ball. Let `w` be the end of the outgoing path. If `w` is in `B_n`, put `a_i(v) = w`. This partial map is injective, since `w` has only one incoming path with label `i`. It is not defined only if the ball of radius `r+4` around `w` is not good. Then the ball of radius `r+7` around `v` is not good either (in a unimodular graph, what occurs near the root with positive probability also occurs at the root), and the share of such `v` tends to 0. Extend each `a_i` to a permutation of the finite set `B_n`.

Now `F` acts on `B_n`. Fix `l`. For all but a vanishing share of the points `v` of `B_n`, the ball of radius `l` around `v` in the graph of this action is the one that is read off from the ball of radius `3l+r+7` around `v` in `G_n`. For a uniform random `v` in `B_n` its law tends to the law of the `l`-ball in the Schreier graph of `F/H`, because `nu`, on the condition that the root is an old point, is the graph made from `H` with its old root. So the stabilizers of random points of `B_n` converge to `mu`, and `mu` is co-sofic. ∎

Hence the graph `nu` made from the random subgroup of the two papers is unimodular, has degrees at most `2r`, has no labels, and is not a local weak limit of finite graphs. It is infinite with positive probability, because finite unimodular random graphs are mixtures of finite graphs with a uniform root, and so are limits. Take it on the condition that it is infinite. This is again unimodular. It is not a limit, since otherwise `nu` would be a mixture of limits, and mixtures of limits are limits.

**What we checked.** Abstracts and introductions of both papers, and the statement used. The proofs (part II has 207 pages) were not read here. The step on labels was read by a second AI agent and by no human expert; the answer does not depend on it, because Gelander's Corollary 7.1 is about graphs without labels.
