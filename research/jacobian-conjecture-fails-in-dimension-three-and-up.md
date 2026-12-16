---
rg: 2
id: jacobian-conjecture-fails-in-dimension-three-and-up
kind: claim
title: The Jacobian conjecture is false in every dimension at least three
---

**ESTABLISHED (2026-12-16)** by `jacobian-conjecture-fails-in-dimension-three-and-up-proof`. Not our result: the map
below was announced by Levent Alpöge in July 2026.

Keller asked in 1939 whether a polynomial map from `C^n` to itself has a polynomial inverse as soon as the determinant
of its Jacobian matrix is a constant other than 0. For every `n >= 3` and every field `K` of characteristic 0 the answer
is no: some polynomial map `K^n -> K^n` has Jacobian determinant `-2` everywhere and takes the same value at three
different points. For `n = 3` one such map is

```text
F1 = (1+xy)^3 z + y^2 (1+xy)(4+3xy)
F2 = y + 3x (1+xy)^2 z + 3x y^2 (4+3xy)
F3 = 2x - 3x^2 y - x^3 z
```

**Who.** The Archive of Formal Proofs entry of Ramos, Hulak and de Queiroz says that the announcement by Alpöge credits
Akhil Mathew with prompting the question and the AI system Claude Fable with work leading to the map. The date is given
as 19 July 2026 (arXiv:2608.00222) or 20 July 2026 (the Archive entry).

**Still open:** dimension two. Nothing here touches it.

**What it gives us.** Nothing for groups directly. The page is here because the question is famous, the proof fits into
five lines, and anybody can check it.
