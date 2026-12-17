---
rg: 2
id: ultralimits-of-amenable-actions-detect-exactness
kind: claim
title: Ultralimits of uniformly quasi-invariant amenable actions of a countable group are always amenable exactly when the group is exact
---
**Statement.** Let `G` be a countable discrete group.

1. (Sayag.) If `G` is exact, every ultralimit of uniformly quasi-invariant amenable actions of `G` is amenable.
2. If `G` is not exact, there are probability measures `η_1, η_2, ...` on `G`, positive at every point, such that `G` acting on `(G, η_i)` by left multiplication is uniformly quasi-invariant with one bound for all `i`, namely `η_i(g^-1 x) <= e^(t l(g)) η_i(x)` for a length `l` and a number `t`, and for every non-principal ultrafilter on the natural numbers the ultralimit of these actions is not amenable.

Each single action in 2 is amenable, because `G` acts on itself by translations.

**What it answers.** E. Sayag, *Ultralimits, amenable actions and entropy* ([arXiv:2204.11112](https://arxiv.org/abs/2204.11112), version 2), asks in Problem 5 whether an ultralimit of uniformly quasi-invariant amenable actions is necessarily amenable. Lemma 5.2.1 there is part 1. So the answer is yes for a group exactly if the group is exact. Finitely generated groups that are not exact exist (M. Gromov, *Random walk in random groups*, 2003; D. Osajda, *Small cancellation labellings of some infinite graphs and applications*, 2020). As Sayag remarks in 5.2.2, a negative answer to Problem 5 is also one to Problem 6: for these groups an action can have the same minimal entropies as `G` itself without being amenable.

**Terms.** *Amenable action* is meant in Zimmer's sense, for probability spaces that need not be standard; *ultralimit* is the whole ultraproduct with Loeb's measure; *uniformly quasi-invariant* means that one majorant serves all actions. These are Definitions 3.2.1, 2.4.12 and 2.4.10 of the paper. The measures in part 2 are even uniformly bounded quasi-invariant.

**The idea.** Suppose that all these ultralimits are amenable. Then every measure with the bound has a map `P` from `G` to probabilities on one finite set that is nearly equivariant *on average*. The set of these measures is convex, so by the minimax theorem one `P` serves all of them. Among them is, for every point `z`, a measure that gives `z` a weight that does not depend on `z`. So `P` is nearly equivariant *at every point*, and this is exactness. In the words of data privacy: protection on average against all priors that are themselves private is protection in the worst case.

**Near results.** G. Elek, *Uniform hyperfiniteness* ([arXiv:2008.10595](https://arxiv.org/abs/2008.10595)), Proposition 10.1, on groups that are not exact, with a bound at almost every point in place of an average. G. Elek and Á. Timár, *Quasi-invariant means and Zimmer amenability* ([arXiv:1109.5863](https://arxiv.org/abs/1109.5863)), Theorem 3, on limits that are amenable. We found no earlier answer to Problem 5 (a few web searches, 2026-12-16).
