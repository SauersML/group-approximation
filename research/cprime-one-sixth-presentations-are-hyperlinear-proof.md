---
rg: 2
id: cprime-one-sixth-presentations-are-hyperlinear-proof
kind: route
title: Cubulate, pass to virtual specialness, then residual finiteness
target: cprime-one-sixth-presentations-are-hyperlinear
requires:
  - hyperbolic-cubulated-groups-are-residually-finite
  - sofic-implies-hyperlinear
artifacts:
  - research/artifacts/random-relator-density-repair-2026-08-18.md
---

Let `G` be given by a finite classical `C'(1/6)` presentation.

1. *Hyperbolic.*  By Greendlinger's lemma Dehn's algorithm solves the word
   problem for such a presentation (Lyndon and Schupp, *Combinatorial Group
   Theory*, Chapter V, Section 4).  So its Dehn function is linear, and `G` is
   word-hyperbolic.
2. *Cubulated.*  `G` acts properly and cocompactly on a CAT(0) cube complex
   (Wise, *Cubulating small cancellation groups*, GAFA 14 (2004)).  For relators
   that are proper powers we rely on the way in which
   https://arxiv.org/abs/1812.09588, Section 1, reads this theorem; we have not
   seen Wise's text.
3. *Residually finite.*  By 1, 2 and
   `hyperbolic-cubulated-groups-are-residually-finite` (Agol; Haglund and Wise).
4. *Hyperlinear.*  Residually finite groups are sofic, and sofic groups are
   hyperlinear (`sofic-implies-hyperlinear`).

Corrected on 2026-12-16.  The earlier text used the theorem of Martin and
Steenbock for step 2; the target explains why it does not cover every classical
`C'(1/6)` presentation.
