---
rg: 2
id: andreadakis-conjecture-fails-in-ranks-above-two
kind: claim
title: "The lower central series of IA(F_n) differs from the Andreadakis filtration for all n at least 3, in every degree from 4 on (Kofinas)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: C. E. Kofinas, [*The Andreadakis conjecture*](https://arxiv.org/abs/2610.36302), arXiv 2610.36302v2, 2 November 2026, Theorem 1.

**Statement.** Let `F_n` be the free group of rank `n` and `IA(F_n)` the group of its automorphisms that act trivially on the abelianization. Let `γ_c` denote the lower central series, and let `I_(c+1)A(F_n)` be the group of automorphisms that act trivially on `F_n/γ_(c+1)(F_n)`. Then for all `n ≥ 3` and `c ≥ 4` the inclusion `γ_c(IA(F_n)) ⊆ I_(c+1)A(F_n)` is strict. More precisely, for `n, c ≥ 3` the group `γ_(c+1)(IA(F_n))` is strictly smaller than `γ_c(IA(F_n)) ∩ I_(c+2)A(F_n)`.

**The question it answers.** Andreadakis conjectured equality for all `n` and `c`. It holds for `n = 2`, and for `c ≤ 3` by results of Andreadakis, Bachmuth and Satoh which the paper quotes. Bartholdi had shown that it fails for `n = 3` in certain degrees.

**What it gives us.** The two natural filtrations of `IA(F_n)` have to be kept apart from degree 4 on. The proof gives explicit automorphisms and detects them with Steinberg symbols in the group `K_2` of the truncated polynomial ring `Z[y]/(y^c)`.
