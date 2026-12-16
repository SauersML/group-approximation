---
rg: 2
id: gheri-conjecture-fails-for-psu5-4
kind: claim
title: "PSU_5(4) has fewer elements of 5-power order than the conjectured lower bound in terms of its Sylow 5-subgroups (Gheri, Fumagalli and Spiga)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Pietro Gheri, Francesco Fumagalli and Pablo Spiga, [*Sylow incidences and a counterexample to Gheri's conjecture*](https://arxiv.org/abs/2612.24175), arXiv 2612.24175v1, 15 December 2026, Theorem 6.1 and Corollary 1.2.

**Statement.** For a finite group `G` and a prime `p` let `n_p` be the number of Sylow `p`-subgroups, `|P|` the order of one of them, and `u_p` the number of elements of `p`-power order.
1. For `G = PSU_5(4)` and `p = 5` one has `u_p < |P| n_p^(1 - 1/p)`.
2. For almost simple groups with alternating or sporadic socle and every prime `p` one has `u_p ≥ |P| n_p^(1 - 1/p)`.

**The question it answers.** Gheri had conjectured the inequality of part 2 for all finite groups and proved it for `p`-solvable groups.

**What it gives us.** The numbers for part 1 can be checked by hand: `|P| = 625`, `n_5 = 21377581056` and `u_5 = 91791130625`, so `u_5 / |P| = 146865809`, while `n_5^(4/5)` is about 183 600 000. No page here uses it yet.
