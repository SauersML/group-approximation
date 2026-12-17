---
rg: 2
id: thompson-f-is-k-free-like
kind: claim
title: Thompson's group F is k-free-like for every k at least 2, in the sense of Olshanskii and Sapir
distinct_from:
  thompson-f-is-not-amenable: that gives each generating set its own positive Cheeger constant; this gives one positive bound for a sequence of generating sets whose shortest relations get longer and longer.
  thompson-f-is-not-uniformly-nonamenable: that finds other generating sets, along which the Cheeger constants tend to 0. Both are true.
  free-metabelian-group-is-a-limit-of-thompson-f: that is a limit of F that is amenable; this is about markings that converge to a free group and keep a uniform Cheeger constant.
---

**ESTABLISHED (2026-12-15)** by `thompson-f-is-k-free-like-proof`.

There is a constant `kappa > 0` such that for all `k >= 2` and `n >= 1` Thompson's group `F` has a generating set `Z` with exactly `k` elements for which

- no nontrivial reduced word of length at most `n` in `Z` is trivial in `F`, and
- the Cheeger constant of the Cayley graph of `F` with respect to `Z` is at least `kappa`.

One can take the first two elements of `Z` equal to a fixed standard generating pair of `F` on any prescribed compact part of the interval.

**The question.** Olshanskii and Sapir (*On k-free-like groups*, arXiv:0811.1607) call a finitely generated group `k`-free-like if it has generating sets with `k` elements, girth tending to
infinity and Cheeger constants bounded away from 0. Brin (arXiv:0904.2626, `k = 2`) and Akhmedov, Stein and Taback (arXiv:0908.1268, `k >= 3`) found generating sets of `F` with girth
tending to infinity. The first version of the latter paper says that `F` is `k`-free-like if it is uniformly nonamenable; the second says that the answer to the amenability problem would also decide this question. But `F` is not uniformly nonamenable (`thompson-f-is-not-uniformly-nonamenable`),
so nonamenability does not give it directly. The recursive colouring that proves nonamenability does.

**Remark.** For fixed `k`, as `n` tends to infinity, the critical probability of bond percolation on these Cayley graphs tends to `1/(2k-1)`, the value for the free group, by Benjamini, Nachmias and Peres (as quoted by Olshanskii and Sapir). This limit does not need the uniform Cheeger
constant: Easo and Hutchcroft (arXiv:2310.10983, abstract) prove that the critical probability is local. `F` has no nonabelian free subgroup.

**Status of novelty.** Searches on 2026-12-15 and 17 December 2026 found no earlier proof. A second AI agent followed all steps, with nonamenability of `F` taken as established: `research-reviews/thompson-f-is-k-free-like-second-reading.md`. The uniform bound rests on the proof of nonamenability by OpenAI (23 September 2026) and Kim and Lodha (arXiv:2610.18360).
