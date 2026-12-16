---
rg: 2
id: planar-unit-distances-have-a-power-saving
kind: claim
title: "There is beta < 4/3 such that every set of n points in the plane has O(n^beta) pairs at distance one (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A power saving for planar unit distances*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-power-saving-for-planar-unit-distances-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There are absolute constants `C > 0` and `1 <= β < 4/3` such that for every `n >= 0` every set of `n` points in the Euclidean plane has at most `C n^β` unordered pairs of points at distance one.

**The question it answers.** Whether the exponent `4/3` in the bound of Spencer, Szemerédi and Trotter (1984) can be lowered, in the unit distance problem of Erdős (1946). Erdős had also conjectured the bound `n^{1 + o(1)}`; this was refuted by an earlier construction of OpenAI, and Sawin found arbitrarily large sets with at least a constant times `n^{1.014114}` unit distances.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The right exponent: it lies between `1.014114` and `β`, and the theorem gives no value of `β`.
