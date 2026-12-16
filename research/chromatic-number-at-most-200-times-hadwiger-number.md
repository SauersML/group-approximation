---
rg: 2
id: chromatic-number-at-most-200-times-hadwiger-number
kind: claim
title: "A finite graph whose largest complete minor has h vertices has chromatic number at most 200h and list chromatic number at most 219h (Postle and Wood)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Luke Postle and David R. Wood, [*Every K_{t+1}-Minor-Free Graph is 200t-Colourable*](https://arxiv.org/abs/2612.07294), arXiv 2612.07294v1, 4 December 2026, Theorems 1.1 and 1.2.

**Statement.** Let `h` be the largest number such that the complete graph on `h` vertices is a minor of the finite graph `G`. Then `G` has chromatic number at most `200 h` and list chromatic number at most `219 h`.

**The question it answers.** That some constant suffices was proved for the chromatic number by Norin and Steiner and then for lists by OpenAI, whose approach the paper follows; Wood had given the constant 1118430 for the chromatic number. The constant 200 cannot be replaced by a number below 3/2, by examples of Ryan that improve the counterexamples of OpenAI to the conjecture of Hadwiger.

**What it gives us.** It makes the constant explicit in `list-chromatic-number-linear-in-clique-minor`. The constant 1 is impossible by `hadwiger-conjecture-on-minors-fails`.
