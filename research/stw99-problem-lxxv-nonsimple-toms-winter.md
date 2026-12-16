---
rg: 2
id: stw99-problem-lxxv-nonsimple-toms-winter
kind: claim
title: The nonsimple Toms-Winter equivalences for nowhere scattered nuclear algebras (STW Problem LXXV, APTV)
root: true
distinct_from:
  stw99-problem-xviii-toms-winter-conjecture: that is the simple strict-comparison implication; this is the nonsimple nowhere-scattered cycle among finite nuclear dimension, Z-stability, and Cuntz semigroup regularity, where comparison-only hypotheses are provably insufficient.
artifacts:
  - research/artifacts/stw99-structural-cu-cluster-2026-08-30.md
---

**ESTABLISHED (2026-12-16)** by `stw75-nonsimple-toms-winter-via-openai`. The three conditions are equivalent, by OpenAI, [*Nuclear dimension and Jiang–Su stability without elementary subquotients*](https://github.com/openai/math/tree/main/preprints/Nuclear-dimension-and-Jiang-Su-stability-without-elementary-subquotients-September-23-2026), 23 September 2026, Corollary 1.2. **What this changes for us:** whether pureness implies these conditions is Problem LXXVI and is not answered by it. What follows was written before we knew this.

**Problem LXXV of Schafhauser--Tikuisis--White, arXiv:2506.10902**
(cf. APTV Question B).  For separable nuclear nowhere scattered `A`,
are finite nuclear dimension, `Z`-stability, and `Cu`-regularity
(`Cu(A) ≅ Cu(A ⊗ Z)` via the first-factor map) equivalent?

**Known arcs now formalized:**
`stw99-lxxv-z-stable-implies-cu-regular` (unconditional) and
`stw99-lxxv-fnd-implies-pure` (Robert--Tikuisis + APTV).  The cycle's
open content is exactly: pure ⟹ Cu-regular nonsimply (Problem
LXXVI), Cu-regular ⟹ `Z`-stable nonsimply (the nonsimple Winter
question), and `Z`-stable ⟹ finite nuclear dimension nonsimply
(where LXXXII is the sub-question).

## Attempts

* Known arcs: `Z`-stable ⟹ Cu-regular (Rordam machinery, no
  simplicity needed); finite nuclear dimension ⟹ (m,m')-pure ⟹ pure
  nonsimply (Robert--Tikuisis + APTV24's nonsimple dimension
  reduction); pure ⟹ Cu-regular is OPEN nonsimply — that is the
  peer-covered Problem LXXVI (`stw99-problem-lxxvi-pure-implies-cu-regular`).
  The two load-bearing arcs are Cu-regular ⟹ `Z`-stable (the
  nonsimple Winter question — needs a nonsimple (SI)/CPoU, i.e. the
  glueing frontier again, now over the ideal lattice AND the trace
  space simultaneously) and `Z`-stable ⟹ finite nuclear dimension
  (the nonsimple structure theorem: known for finitely many ideals
  by CETWW-style arguments layer-by-layer, open for infinite
  lattices, where nuclear dimension must be bounded uniformly across
  infinitely many subquotients — the honest candidate counterexample
  is a `Z`-stable algebra over an infinite ideal chain with
  subquotient dimensions forced upward, but Z-stability of every
  subquotient caps each layer at the known finite bound, so a
  counterexample must make the EXTENSIONS expensive; Problem LXXXII
  (dimnuc of extensions, peer-covered) is exactly the sub-question).
  Recorded: LXXV decomposes into LXXVI + nonsimple-Winter + LXXXII;
  all three are in the graph.
