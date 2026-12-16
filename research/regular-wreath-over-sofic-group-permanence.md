---
rg: 2
id: regular-wreath-over-sofic-group-permanence
kind: claim
title: A regular wreath product with sofic acting group is sofic, hyperlinear, linear sofic or weakly sofic when the base is (Hayes--Sale)
distinct_from:
  gkp-wreath-permanence-theorem: "That treats generalized wreath products over sofic set actions; this is the regular wreath product, for four approximation properties of the base."
---

Let `G` and `H` be countable groups with `H` sofic. Let `G wr H` be the restricted regular wreath product, the semidirect product
of the direct sum of copies of `G` indexed by `H` with `H`.

1. If `G` is sofic, so is `G wr H`.
2. If `G` is hyperlinear, so is `G wr H`.
3. If `G` is linear sofic, so is `G wr H`.
4. If `G` is weakly sofic, so is `G wr H`.

**Source.** Ben Hayes and Andrew W. Sale, *Metric approximations of wreath products*, Ann. Inst. Fourier 68 (2018), 423--455,
Theorem 1.3 (Theorem 3 in https://arxiv.org/abs/1608.02610).

**What it does not cover.** The acting group must be sofic, also in part 2. Since hyperlinear nonsofic groups exist
(`hyperlinear-nonsofic-group`), whether `G wr H` is hyperlinear for all hyperlinear `G` and `H` is a separate question. No
answer was found in a search on 2026-12-15. A partial answer is `wreath-over-central-quotient-is-hyperlinear`. The paragraph before
Theorem 6.11 of arXiv:2601.18742 describes Hayes--Sale as covering two hyperlinear groups; the theorem itself requires `H` sofic.
