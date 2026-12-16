---
rg: 2
id: phase-safe-toric-via-projective-kernel
kind: route
title: Mine a predicate phase in the tracial projective kernel and compile the toric gap
target: phase-safe-toric-gap-game-exists
requires:
  - mipstar-bcs-tracial-nonru-exists
  - non-ce-bcs-has-robust-approximate-energy-gap
  - boolean-predicate-central-phase-word
  - finite-packet-central-sign-cannot-enforce-nonlinear-support
  - bcs-projective-kernel-phase-compilation
  - gowers-hatami-finite-group-hs-stability
---

**Note, 2026-12-16.** The target is refuted by `normal-phase-safe-toric-games-have-qa-one`. This does not refute the premise `bcs-projective-kernel-phase-compilation`, which stays open, because this route has a gap: the premise gives a compiled presentation with a marked word, and the text does not say how a torically determined two-player game is made from it. Also, the premise speaks of an energy gap for approximate models, while `omega_qa < 1` needs all finite-dimensional vector states.

Use the finite `2`-group word as the scalar phase register and the engineered
tracial model for perfect completeness.  Finite-group flexible stability
controls approximate packet tables after the full compiler has excluded the
exact unwanted marked sectors identified by
`finite-packet-central-sign-cannot-enforce-nonlinear-support`; stability alone
cannot exclude them.  The robust non-RU energy theorem then gives
finite-dimensional soundness, while the full tracial model certifies that the
phase is not killed by normal closure.  These are exactly the three clauses of
the target toric game.

This route counts violations rather than excluding forbidden selector
characters, so it does not invoke the finite-selector induction barrier.
