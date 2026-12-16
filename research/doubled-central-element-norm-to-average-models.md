---
rg: 2
id: doubled-central-element-norm-to-average-models
kind: claim
title: "If a letter t doubles a central element c, then a matrix model with small operator-norm errors that sees c gives one with small average errors that sees c"
distinct_from:
  total-collapse-finite-test: "That is about all elements of a finitely generated group without hyperlinear quotients. This is about one central element of any countable group, and the group may have many hyperlinear quotients."
---

A *strict model* of a countable group is a sequence of maps `g -> g^` into unitary matrices with `||g^ h^ - (gh)^|| -> 0` for all `g, h`, in the operator norm. An *average model* is the same with the normalized Hilbert-Schmidt norm `|m| = trace(m* m / d)^(1/2)`. A countable group is *MF* if it has a strict model in which `||g^ - 1||` does not tend to 0, for each `g != 1`.

**Theorem.** Let `G <= G'` be countable groups, `c` a central element of `G`, and `t in G'` with `t c t^-1 = c^2`. If `G'` has a strict model in which `||c^ - 1||` does not tend to 0, then `G` has an average model with `|c^ - 1|^2 >= 1/4` throughout.

**Corollary.** Let `c != 1` be central in `G`, and suppose that `|c^ - 1| -> 0` in every average model of `G`. Then no countable group `G' >= G` that contains a `t` with `t c t^-1 = c^2` is MF. For such a `G` the HNN extension by `t` is an example, if `c` has infinite order.

**Why something is needed.** Small errors in the operator norm are small on average. But `c^` may be far from 1 only on a tiny part of the space, and then the average does not see it. If `c` has finite order, there are gaps between the eigenvalues of `c^`, and one can cut this part out. If `c` has infinite order, there may be no gap.

**The idea.** By the relation, `c^` and its square have the same eigenvalues up to small errors, with multiplicities. So the zone `1/4 < |c-1|^2 <= 1/2` holds at most twice as many eigenvalues as lie beyond it. So for a good `a` between `1/4` and `1/2` the part where `|c-1|^2 > a` has a boundary that is negligible compared with the part itself. Cut there.

**Without the letter `t`: only huge matrices could work.** Let `c` be central in `G`, and suppose that `|c^ - 1| -> 0` in every average model of `G`. For each `delta` in `(0,1]` there are a finite subset `F` of `G` and `kappa, eps_0 > 0` such that unitary `d x d` matrices with operator-norm errors at most `eps <= eps_0` on `F` and `||c^ - 1|| >= delta` have `d >= exp(kappa/eps)`.

**Status.** By hand, by two AI agents. The present proof was read by one fresh AI agent of the project (see `research-reviews/`), by no human expert so far. The corollary is proved in Lean, commit `0de50744c`: `Perfect.not_isOperatorMF_of_doubling` and, as a statement on finite subsets without a rate, `Perfect.doubling_to_one`, both in `GroupApproximation/TwoTapes/Perfect/Doubling.lean`. Not formalized are the theorem with its constant `1/4`, the bound `2.4 eps` given with the proof, the sentence on HNN extensions and the part without the letter `t`.

**Use.** `left-orderable-group-that-is-not-mf`, `locally-indicable-group-that-is-not-mf`.
