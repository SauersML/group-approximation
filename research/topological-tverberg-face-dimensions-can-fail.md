---
rg: 2
id: topological-tverberg-face-dimensions-can-fail
kind: claim
title: "The topological form of the admissible-prescribable conjecture on Tverberg partitions is false, also for prime powers r (Blagojević, Frick and Sadovek)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Pavle V. M. Blagojević, Florian Frick and Nikola Sadovek, [*The admissible-prescribable conjecture*](https://arxiv.org/abs/2612.02152), arXiv 2612.02152v1, 1 December 2026, Theorem 1.2.

**Statement.** Let `d_1 ≤ ... ≤ d_r ≤ d` with `d_1 ≥ 2`, `d_1 ≥ floor(d/2)` and `d_1 + ... + d_r ≥ (r - 1)d`. Say that the tuple is realized if for some `N` every continuous map from the `N`-simplex to `R^d` has `r` pairwise disjoint faces of dimensions at most `d_1, ..., d_r` whose images have a common point. Put `e_i = min(d_i, d_1 + 1)`.
1. If `r` is a prime power and `e_1 + ... + e_r ≥ (r - 1)d`, the tuple is realized.
2. If `r` is not a prime power or `e_1 + ... + e_r < (r - 1)d`, the tuple is not realized, provided that `d_r ≤ (rd - 3)/(r + 1)`, or that `d_r ≤ d - 2` and `d_1 + ... + d_r = (r - 1)d`.

**The question it answers.** The conjecture said that every such tuple is realized. Part 1 is due to Jojić, Vrećica and Živaljević; when the `d_i` differ by at most one, part 2 was known in part (Mabillard and Wagner; Avvakumov, Mabillard, Skopenkov and Wagner). For affine maps the conjecture is true; the paper derives this from work of Pór.

**What it gives us.** No page here uses it yet.
