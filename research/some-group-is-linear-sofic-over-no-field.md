---
rg: 2
id: some-group-is-linear-sofic-over-no-field
kind: claim
title: Some countable group is not linear sofic over any field
distinct_from:
  non-linear-sofic-group: that asks for failure over one field; this gives one group that fails over every field at once.
  group-not-linear-sofic-in-any-positive-characteristic-exists: that covers positive characteristic only; this adds characteristic zero.
  non-weakly-sofic-group-exists: that forbids all finite groups with invariant metrics; this fixes one approximating field at a time, so rank models over finite fields of growing characteristic remain possible.
  non-finite-field-linear-sofic-group-exists: that forbids rank models over any sequence of finite fields; this forbids only models over one fixed field.
---

There is a countable group `W` such that for every field `K`, `W` does not embed in any metric ultraproduct of the groups `GL_n(K)` with the normalized rank
distance.

**What it rests on.** In positive characteristic: direct finiteness fails for some group algebra in every positive characteristic (Mghirbi--Douglas, arXiv:2611.04599, a preprint of 2026). In characteristic zero: the step from rank models to unitary models, from the manuscript *A group which is not linearly sofic*, written
out in this graph, and one of two theorems on groups without unitary models. The route `some-group-is-linear-sofic-over-no-field-proof` needs `kazhdan-commutants-are-internal` (Liu; Alekseev--Liu--Thom, arXiv:2609.37761), preprints of 2026, and either the deduction from it, made in this repository, that the binary Leavitt unit group is not hyperlinear, or Thom, arXiv:2609.27795. The route `some-group-linear-sofic-over-no-field-via-brin-2v` uses
that `2V` is not hyperlinear, which is proved in Lean without assumptions (`GroupApproximation/TwoTapes/Solution.lean`; see `brin-2v-is-fp-simple-with-trivial-tracial-models`). Both routes need the step from that manuscript, which is not in Lean. None of these is refereed by a journal as far as we know.

**What it does not say.** The field is fixed along the ultraproduct. The group `W` may still have rank models over finite fields whose characteristic tends to infinity. That is the only
way left for `W` to be weakly sofic through rank models, and excluding it for some group is
`non-large-characteristic-linear-sofic-group-exists`, which is open.
