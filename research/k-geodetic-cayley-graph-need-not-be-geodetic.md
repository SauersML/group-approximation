---
rg: 2
id: k-geodetic-cayley-graph-need-not-be-geodetic
kind: claim
title: "Some infinite virtually free group has a Cayley graph with at most two geodesics between any two vertices, but not always one (Carvalho)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: André Carvalho, [*A non-plain virtually free group with a strictly 2-geodetic Cayley graph*](https://arxiv.org/abs/2610.04491), arXiv 2610.04491v1, 3 October 2026, Theorem 3.2, Corollaries 3.3 and 3.5 and Proposition 3.4.

**Statement.** Let `G = ⟨r, t | r^4 = t^2 = (r^2 t)^3 = 1⟩`, the amalgam of the cyclic group of order 4 and the dihedral group of order 6 over a subgroup of order 2, let `s = r^2`, and let `X = {r, r^{-1}, s, t}`.
1. Every element of `G` has exactly one shortest word in `X`, except `sts = tst`, which has two.
2. `G` is not a free product of finite groups and infinite cyclic groups.
3. At least one of these is false: "every group with a geodetic Cayley graph is such a free product"; "every hyperbolic group that has a Cayley graph with at most `k` geodesics between any two vertices, for some `k`, has a geodetic Cayley graph".

**The question it answers.** Part 1 refutes the second half of a conjecture of Elder, Piggott and Townsend: that a Cayley graph of an infinite group with at most `k` geodesics between any two vertices is geodetic. The first statement in part 3 is a question of Shapiro; which of the two fails is left open.

**What it gives us.** It shows what remains to be decided: if `G` has a geodetic Cayley graph for some finite generating set, then by part 2 the first statement in part 3 is false; if it has none, then by part 1 the second one is false, because `G` is virtually free and so hyperbolic.
