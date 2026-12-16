---
rg: 2
id: rognes-connectivity-conjecture-is-false
kind: claim
title: "Rognes's connectivity conjecture for the common basis complex fails for 15 Euclidean rings of integers in quadratic number fields (Brück, Miller and Piterman)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Benjamin Brück, Jeremy Miller and Kevin Ivan Piterman, [*Counterexamples to Rognes' connectivity conjecture*](https://arxiv.org/abs/2612.16744), arXiv 2612.16744v1, 10 December 2026, Theorems 1.3 and 1.5.

**Statement.** Let `O(d)` be the ring of integers of `Q(√d)`, let `CB_n(O(d))` be the common basis complex of its free module of rank `n`, and let `ν_n` be the virtual cohomological dimension of `SL_n(O(d))`.
1. For `d = -2, -7, -11` there is an `n` in `{3, 4}` such that `CB_n(O(d))` is not `(2n-4)`-connected. For `d = 6, 7, 11, 14, 19, 29, 33, 37, 41, 57, 69, 73` the complex `CB_3(O(d))` is not 2-connected.
2. For every `m ≥ 1`: `H^{ν_{2m} - m}(SL_{2m}(O(d)); Q)` is not zero for the three negative `d`, and `H^{ν_{3m} - m}(SL_{3m}(O(d)); Q)` is not zero for the twelve positive `d`.

**The question it answers.** Rognes conjectured in the 1990s that `CB_n(R)` is `(2n-4)`-connected for every Euclidean or local ring `R`. It is true for fields (Miller, Patzt and Wilson). Part 2 answers a question of Brück, Santos Rego and Sroka in the negative. For the ring of integers `Z` the conjecture is not refuted.

**What it gives us.** The case `m = 1` of part 2 for `d = -2, -7, -11`: here `ν_2 = 2`, so `H^1(SL_2(O(d)); Q)` is not zero, and these three groups map onto `Z`. This was known from work of Schwermer and Vogtmann (1983), which the paper uses.
