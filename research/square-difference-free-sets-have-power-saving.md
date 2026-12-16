---
rg: 2
id: square-difference-free-sets-have-power-saving
kind: claim
title: "A subset of {1, ..., N} in which no two elements differ by a positive square has at most C N^(1-c) elements, with absolute constants C and c > 0 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A power saving for square-difference-free sets*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** There are absolute constants `c > 0` and `C` such that for every `N >= 1` every subset `A` of `{1, ..., N}` with more than `C N^{1-c}` elements contains two elements whose difference is the square of a positive integer.

**The question it answers.** A question of Lovász. Furstenberg and Sárközy proved that such sets have density zero; the best bound before was `N exp(-c (log N)^{1/2})` (Green and Sawhney), who asked for a fixed power. From below there are, for all large `N`, sets with `N^{0.7527}` elements (Krachun), after earlier constructions by Ruzsa, by Beigel and Gasarch, and by Lewko.

**What it gives us.** A form for groups. Let `G` be a finite group, `g` an element of order `N` and `A` a subset with more than `C N^{-c} |G|` elements. Then there are `a` in `A` and `m >= 1` such that `g^{m^2} a` lies in `A` and is different from `a`. Proof: `G` is the disjoint union of sets `{g x, g^2 x, ..., g^N x}`; in one of them more than `C N^{1-c}` points lie in `A`, so the theorem applies to
the exponents, and exponents between 1 and `N` that are different give different points.

**What it leaves open.** The best exponent; the paper gives no useful numerical value for `c`.
