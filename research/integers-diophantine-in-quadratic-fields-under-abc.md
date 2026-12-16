---
rg: 2
id: integers-diophantine-in-quadratic-fields-under-abc
kind: claim
title: "If the abc conjecture holds over a quadratic number field K, then the integers are Diophantine in K (Pasten and Vidaux)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Hector Pasten and Xavier Vidaux, [*On Hilbert's tenth problem for number fields*](https://arxiv.org/abs/2611.24748), arXiv 2611.24748v1, 18 November 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** 1. Let `K` be a number field for which the abc conjecture holds. Suppose that some elliptic curve over `Q` has positive rank over `Q` and the same rank over `K`. Then `Z` is Diophantine in `K`, so no algorithm decides whether a polynomial with coefficients in `K` has a zero in `K`.
2. For quadratic `K` such a curve always exists, by work of Zywina, so the abc conjecture over `K` is enough.

**The question it answers.** Hilbert's tenth problem over number fields themselves. For their rings of integers it was solved without conditions by Koymans and Pagano and by Alpöge, Bhargava, Ho and Shnidman. The theorem here is conditional.

**What it gives us.** It rests on `integers-are-diophantine-in-the-rationals`: the paper shows that `Q` is Diophantine in `K` and then uses that `Z` is Diophantine in `Q`.
