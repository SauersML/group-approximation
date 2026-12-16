---
rg: 2
id: stw99-problem-xliii-untwisted-groupoid-models
kind: claim
title: Every classifiable C*-algebra is an untwisted etale groupoid algebra (STW Problem XLIII)
root: true
artifacts:
  - research/artifacts/stw99-presentations-cartan-cluster-2026-08-30.md
---

**ESTABLISHED (2026-12-16)** by `stw43-untwisted-models-via-ivanov-raad`. The answer is yes, even with a principal groupoid, by Nikolay A. Ivanov and Ali I. Raad, [*Every classifiable stably finite C\*-algebra has an untwisted étale groupoid model*](https://arxiv.org/abs/2611.16079), arXiv 2611.16079, 11 November 2026, Theorem 1.1, together with Samuel Evington and Philipp Sibbel, [*Every classifiable simple C\*-algebra has a C\*-diagonal*](https://arxiv.org/abs/2611.04648), arXiv 2611.04648, 3 November 2026. **What this changes for us:** The case that we named as missing, torsion in `K_0` together with an arbitrary trace simplex, is covered. What follows was written before we knew this.

**Problem XLIII of Schafhauser--Tikuisis--White, arXiv:2506.10902.**
Given a classifiable C\*-algebra `A`, is there an étale groupoid `𝒢`
with `A ≅ C*(𝒢)`?

Known: with a TWIST, yes — Xin Li (Invent. Math.), building Cartan
subalgebras through Elliott's range-of-invariant inductive limits and
Renault reconstruction; the twist is removable when `K_0` is
torsion-free (Li, Cor 1.8(i)).  Deeley--Putnam--Strung's orbit-breaking
gives genuinely dynamical untwisted models allowing much `K_0`-torsion
but with restricted trace spaces (DPS, Math. Ann. Thm 6.3).

## Attempts

* The open cell is exactly: `K_0`-torsion together with trace spaces
  outside the DPS range.  The two known methods are complementary
  along precisely those two axes (Li: all traces, no torsion without
  twist; DPS: torsion, few traces), so the natural attack is an
  orbit-breaking construction performed fibrewise over Li's Cartan
  systems — break orbits inside each inductive stage to kill the twist
  while Li's machinery carries the trace simplex.  The obstruction to
  merging: orbit-breaking changes `K`-theory by design (that is how it
  inserts torsion), so it must be run against a PRE-corrected
  invariant; no range-of-invariant statement for the broken groupoids
  at Poulsen-type trace simplices exists.  Recorded as the missing
  lemma; nothing suggests an actual obstruction to untwisted models.
