---
rg: 2
id: weakly-sofic-not-sofic
kind: claim
title: Weakly sofic does not imply sofic
distinct_from:
  hyperlinear-nonsofic-group: that separates *hyperlinearity* from soficity, with a different group; this separates *weak soficity* from soficity and is now settled
  kun-thom-nonsofic-wreath: that is the nonsoficity input; this is the separation of approximation classes obtained by combining it with a weak-soficity permanence theorem
---

The class of weakly sofic groups strictly contains the class of sofic
groups.  A witness is the Kun--Thom wreath product
`W=(directSum_(G/Gamma) Z/2Z) semidirect G` for the explicit residually
finite Kazhdan pair of `kun-thom-nonsofic-wreath` Theorem E.
A second witness is the explicit double of `explicit-double-over-f2-is-nonsofic-in-lean`.
Its nonsoficity is proved in Lean, so with this witness the answer rests only on Glebsky's published theorem.

This answers the inclusion question that Glebsky recorded as open in 2023:
"It is an easy fact that all sofic groups are weakly sofic.  The other
inclusion is an open question."

## Why this belongs in this graph

It separates soficity from a larger metric approximation class, and it is the exact shape of the statement Question 3.4 asks for
with `hyperlinear` in place of `weakly sofic`.  The permanence theorem that
supplies it (Glebsky, below) has **no hypothesis on the coset action** — in
contrast to every wreath-product permanence theorem available on the
hyperlinear side, each of which requires the action to be modelled by
permutations of a finite set:

- Hayes--Sale, arXiv:1608.02610 — standard wreath products, acting group
  must be sofic even when the conclusion is only hyperlinearity;
- Holt--Rees, Pacific J. Math. 287 (2017) 393--409, arXiv:1601.01836 —
  standard wreath products with residually finite acting group, for weakly
  sofic and for sofic groups; no statement for hyperlinear groups;
- Gao--Kunnawalkam Elayavalli--Patchell, arXiv:2401.04945 — generalized
  wreath products, requires the underlying set action to be sofic;
- Alekseev--Bradford, arXiv:2601.18742, Definition 4.23 — even for the
  hyperlinear class the action is modelled by `phi:Gamma->Sym(A)`.

Glebsky's permanence theorem has no normalized-Hilbert--Schmidt analogue. If
"hyperlinear" could replace "weakly sofic" in his Theorem 1.1, then `W` would be
hyperlinear, and by `kun-thom-wreath-family-is-not-hyperlinear` it is not. So `W`
does not settle `hyperlinear-nonsofic-group`.

The separation is stated in Fournier-Facio, arXiv:2608.02025v2 (14 August 2026),
Remark 1.4, with a reference to Glebsky.
