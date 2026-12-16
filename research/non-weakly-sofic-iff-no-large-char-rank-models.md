---
rg: 2
id: non-weakly-sofic-iff-no-large-char-rank-models
kind: claim
title: Some group is not weakly sofic iff some group has no rank models over finite fields of characteristic tending to infinity
distinct_from:
  root-splits-into-large-and-fixed-characteristic-witnesses: that is the equivalence with two conditions, one for large characteristic and one for all fixed characteristics; since the second is now settled (by a preprint), this is the equivalence with the first alone.
  non-weakly-sofic-iff-non-finite-field-linear-sofic-group: that has rank models over all finite fields on the right side; this only has those of large characteristic.
---

The following are equivalent.

1. Some countable group is not weakly sofic (`non-weakly-sofic-group-exists`).
2. Some countable group embeds in no rank ultraproduct `prod_omega GL_(n_i)(F_(q_i)) / N_omega` with `char F_(q_i) -> infinity` along `omega`
   (`non-large-characteristic-linear-sofic-group-exists`). Notation as in `root-splits-into-large-and-fixed-characteristic-witnesses`.

Both are open. This records what is left of the Glebsky--Rivera question after the results of November 2026: the fixed characteristics are done, by the failure of direct finiteness in
every positive characteristic (Mghirbi--Douglas, a preprint).

**What it rests on.** Besides that preprint, the equivalence uses `non-weakly-sofic-iff-non-finite-field-linear-sofic-group`. That was reviewed on 2026-12-15: its first proof
had a gap, which is repaired in `non-weakly-sofic-iff-lsf-via-schupp`. It rests on Theorem 4 of Nikolov--Schneider--Thom, whose last step is only sketched in print.
