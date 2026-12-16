---
rg: 2
id: kaplansky-idempotent-conjecture-characteristic-zero
kind: claim
title: "Over a commutative domain of characteristic zero the group ring of a torsion-free group has no idempotents except 0 and 1 (OpenAI)"
distinct_from:
  kaplansky-idempotent-conjecture-characteristic-p: that is the same question in positive characteristic, where the answer is no.
  kadison-kaplansky-torsion-free: that is about projections in the reduced C*-algebra, where the answer is no; this is about finite sums.
  rank-one-lattice-kadison-kaplansky-and-charzero-idempotents: that proves this for one class of lattices by index theory, together with the analytic statement; this is the algebraic statement for all torsion-free groups.
---
**ESTABLISHED** by `kaplansky-idempotent-char-zero-via-bass-trace`. The theorem is due to
OpenAI, [*The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture*](https://github.com/openai/math/tree/main/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026), 24 September 2026, Corollary 1.2(ii).

**Statement.** Let `G` be a torsion-free group and `R` a commutative unital domain of characteristic zero. If `e` in `R[G]`
satisfies `e^2 = e`, then `e = 0` or `e = 1`. This is Kaplansky's idempotent conjecture in characteristic zero.

**What it gives us.**
- The two halves of the conjecture now have opposite answers: true in characteristic zero, false in every positive
  characteristic (`direct-finiteness-fails-in-every-positive-char`, item 2). A proof that treats all fields alike cannot exist.
- The analytic version, for the reduced C*-algebra, is false (`kadison-kaplansky-counterexample-exists`). So the boundary runs
  between finite sums and their limits in norm.
- `small-capacity-kk-witnesses-are-algebraic-idempotents` becomes unconditional: over a torsion-free group a self-adjoint
  element of `Z[i][G]` with disconnected spectrum has spectrum of capacity at least `1`.

**Not said.** Zero divisors in characteristic zero are another question; this theorem does not decide it.
