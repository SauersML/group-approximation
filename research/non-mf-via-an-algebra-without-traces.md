---
rg: 2
id: non-mf-via-an-algebra-without-traces
kind: route
title: "Dead. Take the matrix group of an algebra that has no finite-dimensional representations because of the trace, such as the Weyl algebra"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-classical-algebra-has-a-non-mf-matrix-group
---

**This road is closed** for Weyl algebras, enveloping algebras of finite-dimensional Lie algebras, loop and Witt algebras, quantum tori, quantum cluster algebras and `U_q(sl_2)`. The obstacle is a theorem: `algebras-finite-over-centre-mod-p-give-mf-groups`.

**The idea.** The equation `pq - qp = 1` has no solution by finite matrices over a field of characteristic 0, because the trace of a commutator is 0. Matrix groups over an algebra with such an equation might have no imitations by unitary matrices, for a reason that does not use one-sided inverses.

**Where it dies.** The trace excludes representations of the algebra in characteristic 0. But unitary matrices for the group may come from a finite quotient of the ring in characteristic `p`, and there these algebras are finite over their centre and have enough finite quotients. So their matrix groups are locally residually finite.

**What is not closed.** An algebra whose central element is 0 in every finite quotient, although the algebra has no zero divisors. The enveloping algebra of the affine Lie algebra of `sl_2` over a finite field of odd characteristic, with its central element, is an example (last section of `algebras-finite-over-centre-mod-p-give-mf-groups-proof`). Its matrix groups are not covered by the theorem, and we have no argument that they are not MF.
