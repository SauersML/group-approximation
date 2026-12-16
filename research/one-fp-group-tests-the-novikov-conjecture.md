---
rg: 2
id: one-fp-group-tests-the-novikov-conjecture
kind: claim
title: "One finitely presented group with two generators decides the Novikov conjecture for all groups"
distinct_from:
  full-farrell-jones-fixed-two-generator-all-group-tester: that conjecture passes to subgroups, so any universal group tests it; the Novikov conjecture is not known to pass to subgroups, and the test group here is built so that no homology class is lost.
---

There is a finitely presented group `W` with two generators such that the following are equivalent.

1. The Novikov conjecture (`novikov-conjecture-for-all-groups`) holds for `W`, that is, for all `x ∈ H^*(BW; Q)`.
2. The Novikov conjecture holds for every group.

**What it says.** If higher signatures fail to be homotopy invariant anywhere, they fail for this one group.

**Why it is not automatic.** Containing all groups is not enough. The group `Sym(ℕ)` of all permutations of the natural numbers contains every countable group, and it satisfies the conjecture for an empty reason: it is acyclic (de la Harpe and McDuff, 1983), so it has no classes `x` of positive degree. For the same reason the conjecture would hold for all groups if it passed to subgroups. So the test group must be chosen so that rational homology of the pieces survives, which works from degree 3 on (`higman-embedding-keeps-homology-above-degree-two`); a product with a 3-torus moves every class there.

**What it does not say.** It is a reduction, not progress on the truth of the conjecture. We know no method that proves the conjecture for `W`.

**Novelty.** One web search on 16 December 2026 (excerpts only) showed no such statement; experts may well know it.
