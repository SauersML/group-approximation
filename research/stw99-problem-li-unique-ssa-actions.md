---
rg: 2
id: stw99-problem-li-unique-ssa-actions
kind: claim
title: Strongly outer actions of torsion-free amenable groups on strongly self-absorbing algebras are unique (STW Problem LI, Izumi-Szabo)
root: true
artifacts:
  - research/artifacts/stw99-actions-classification-cluster-2026-08-30.md
---

**ESTABLISHED (2026-12-16)** by `stw51-unique-actions-via-gardella-gabe-szabo`. The answer is yes. The stably finite case is Eusebio Gardella, [*A classification theorem for amenable, strongly outer actions*](https://arxiv.org/abs/2612.11494), arXiv 2612.11494, 7 December 2026, Corollary C; the purely infinite case was known (Gabe and Szabó). **What this changes for us:** The first open test group that we named, Grigorchuk's group, has torsion, so it was never a test case; torsion-free groups of intermediate growth are covered. What follows was written before we knew this.

**Problem LI of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(Izumi ICM Conjecture 2; Szabo CMP19 Conjecture A).  For `D` strongly
self-absorbing and `G` countable discrete torsion-free amenable, are
all strongly outer actions `G ↷ D` cocycle conjugate?  Torsion is
genuinely obstructed (Izumi, Duke Thm 4.8).

Known: `D` Kirchberg — YES (Gabe--Szabo dynamical Kirchberg--Phillips,
even for amenable actions of exact Haagerup groups); stably finite
side: Kishimoto (`Z` on UHF) through Szabo CMP19 Thm C (the class of
torsion-free elementary amenable groups built from `1` by directed
unions and extensions by `Z`), no UCT needed.

## Attempts

* The gap on the stably finite side is exactly the gap between
  Szabo's induction class and all torsion-free amenable groups — the
  same elementary-amenable-vs-amenable frontier as Problem XXXII's
  known-groups list; the first open test group is again intermediate
  growth (Grigorchuk), where no Rokhlin-dimension or extension
  induction applies.
* A stably finite dynamical Kirchberg--Phillips theorem
  (`stw99-problem-liii-stably-finite-dynamical-kp`) would reduce LI
  to showing the equivariant invariant of a strongly outer action of
  torsion-free amenable `G` on `D` is unique — for `D = Z` this is an
  equivariant-KK collapse computation (`KK^G(Z ⊗ −)` via Baum--Connes
  with the Higson--Kasparov γ-element for a-T-menable `G`), plausible
  machinery already in Szabo's January 2026 equivariant KK-uniqueness
  toolkit; recorded as the expected post-LIII path.
