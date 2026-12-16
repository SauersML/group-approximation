---
rg: 2
id: rank-one-lattice-kadison-kaplansky-and-charzero-idempotents
kind: claim
title: Torsion-free real-rank-one lattices satisfy Kadison--Kaplansky and characteristic-zero idempotent
distinct_from:
  real-rank-one-lattices-bcc-finite-wreath-products: that is the analytic assembly theorem for all lattices, including torsion; this records its idempotent consequence under the necessary torsion-free hypothesis.
  kaplansky-three-properties-fixed-fp-torsion-free-tester: that is an unresolved universal tester simultaneously covering domain, idempotent, and unit conjectures over all fields; this is an established idempotent theorem for one geometric class and characteristic zero.
  kaplansky-all-fields-reduce-to-finite-fields-on-one-group: that is an exact all-field reduction on a fixed universal group; this theorem has a restricted group class and does not address positive characteristic.
---

Let `Gamma` be a torsion-free lattice in a simple Lie group of real rank
one with finitely many connected components. Then

1. the reduced group C-star algebra `C_r^*(Gamma)` has no idempotents
   other than `0` and `1`; and
2. for every field `k` of characteristic zero, the group algebra
   `k[Gamma]` has no idempotents other than `0` and `1`.

The first statement is the Kadison--Kaplansky conclusion. The second is
Kaplansky's idempotent conjecture for this class in characteristic zero.
No conclusion in positive characteristic is asserted.

**Update (2026-12-16).** Statement 2 holds for all torsion-free groups: `kaplansky-idempotent-conjecture-characteristic-zero`
(OpenAI). Statement 1 does not: `kadison-kaplansky-counterexample-exists`.

**ESTABLISHED 2026-08-31** by
[[rank-one-bcc-implies-charzero-idempotent-proof]].
