---
rg: 2
id: some-group-has-a-one-sided-pair-of-word-maps
kind: claim
title: "Over some group K there are two word maps with constants from K, such that the first undoes the second but the second does not undo the first"
refuted_by:
  - gem-free-k-groups-of-finite-rank-are-hopfian
---

**REFUTED** by `gem-free-k-groups-of-finite-rank-are-hopfian`, part 2.

**Statement.** There are a group `K`, a number `k ≥ 1`, and two `k`-tuples `a` and `b` of words in the letters `x_1, ..., x_k` with constants from `K`, such that `b(a(x)) = x` holds in the free product `K * F_k` and `a(b(x)) = x` does not.

**Why it was wanted.** For matrices the second equation follows from the first, because `U(n)^k` is a closed manifold: a continuous map to itself that has a left inverse is onto. A group with such a pair would therefore not be MF. See `non-mf-via-one-to-one-word-maps`.
