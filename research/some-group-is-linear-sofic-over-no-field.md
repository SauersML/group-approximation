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

**What it rests on.** Two theorems from 2026 preprints that are not refereed as far as we know. In characteristic zero: commutants of Kazhdan groups are internal
(Liu; Alekseev--Liu--Thom, arXiv:2609.37761), here `kazhdan-commutants-are-internal`, through `binary-leavitt-units-not-char-zero-linear-sofic`; the step
from rank models to unitary models is from the manuscript *A group which is not linearly sofic* and is written out in this graph. In positive characteristic: direct finiteness fails for some
group algebra in every positive characteristic (Mghirbi--Douglas, arXiv:2611.04599).

**What it does not say.** The field is fixed along the ultraproduct. The group `W` may still have rank models over finite fields whose characteristic tends to infinity. That is the only
way left for `W` to be weakly sofic through rank models, and excluding it for some group is
`non-large-characteristic-linear-sofic-group-exists`, which is open.
