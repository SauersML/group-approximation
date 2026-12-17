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

**Near results.** *The answer was within short reach of print.* Jardón-Sánchez, Mellick, Poulin and Wróbel ([arXiv:2502.11622](https://arxiv.org/abs/2502.11622), 2025) prove that a group is exact if and only if every weak limit of finite invariant random equivalence relations on it is amenable. From this a negative answer to Problem 5 for every group that is not exact follows in about a page: take as points the pairs of a relation and one of its classes `C`, with the weight `sum over c in C of e^(-t l(c))`. For finite classes the action on these pairs is amenable, the weights give one bound for all derivatives, and the ultralimit has the action for the limit relation as a factor with the same derivatives. The result used is Theorem 5.1 of that paper. Another AI agent (nov-5) read it and found this way; the answer to Problem 5 is not stated there. What the proof here adds: it is short and direct, and the measures live on `G` itself.

G. Elek, *Uniform hyperfiniteness* ([arXiv:2008.10595](https://arxiv.org/abs/2008.10595)), Proposition 10.1, on groups that are not exact, with a bound at almost every point in place of an average; this is close to the proof here. G. Elek and Á. Timár, *Quasi-invariant means and Zimmer amenability* ([arXiv:1109.5863](https://arxiv.org/abs/1109.5863)), Theorem 3, on limits that are amenable. We found the answer to Problem 5 stated nowhere (web searches, 2026-12-16; the text of these papers was not open to us that evening). This is not a claim of priority. (This section was extended after the review; statement and proof are unchanged.)
