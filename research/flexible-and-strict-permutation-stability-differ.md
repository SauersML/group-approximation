---
rg: 2
id: flexible-and-strict-permutation-stability-differ
kind: claim
title: SL(d,Z) for d at least 6 is flexibly but not strictly permutation stable, and flexibly but not strictly testable, if Thom's preprint is right
distinct_from:
  thom-sl-and-sp-over-z-flexibly-p-stable: that is the flexible stability alone; this combines it with published theorems on strict stability and testability.
  flexibly-but-not-strictly-hs-stable-group-exists: that is the same comparison for unitary matrices in the normalized Hilbert--Schmidt norm; this is about permutations.
---
**Trust.** The positive half, flexible stability and flexible testability, rests on Theorem A of A. Thom,
arXiv:2612.24298v1 (15 December 2026). The negative half rests on published theorems and does not need it: that `SL(n,Z)`,
`n >= 3`, is not permutation stable is due to Becker and Lubotzky, arXiv:1809.00632. *Testable* and *flexibly testable* are
meant as in Definitions 1.6 and 2.5 of arXiv:2011.05234v4.

**Statement.** Let `d >= 6`. Then `SL(d,Z)` is flexibly permutation stable and flexibly testable, but it is
neither permutation stable nor testable. The same holds for `Sp(2g,Z)` with `g >= 5`.

**The questions it answers, given that preprint.**

- Kourovka Notebook, 21st edition, Problem 21.85 (A. Lubotzky): "Is a flexibly permutation-stable group always
  permutation-stable?" No.
- Kourovka Notebook, Problem 21.84 (A. Lubotzky): "Is SL_n(Z) flexibly permutation-stable?" Yes for `n >= 6`.
  This is Thom's theorem. The case `n = 2` is known, because virtually free groups are stable (arXiv:2103.05583).
  The cases `3 <= n <= 5` stay open here; Thom announces `n >= 4` as work in preparation.
- O. Becker, A. Lubotzky, J. Mosheiff, long version of *Testability of relations between permutations*,
  arXiv:2011.05234v4, Problems 2.7 and 2.21: "Is there a flexibly-stable system of relations that is not stable?" and "Are there
  flexibly-testable systems of relations which are not testable?" Yes, to both.

The deduction is immediate and was foreseen. Becker, Lubotzky and Mosheiff write that a flexibly testable system
that satisfies their Theorem 2 would solve Problem 2.21, and in the Israel J. Math. paper they hope for a flexibly
stable group with property (T) and infinitely many finite quotients. Thom's introduction recalls that infinite
sofic Kazhdan groups are not P-stable, but does not draw these conclusions. We found no explicit earlier statement
in arXiv and web searches on 2026-12-15.
