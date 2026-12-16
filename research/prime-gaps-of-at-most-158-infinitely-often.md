---
rg: 2
id: prime-gaps-of-at-most-158-infinitely-often
kind: claim
title: "Reported: infinitely many pairs of consecutive primes differ by at most 158 (a proposed proof; other groups report 168) (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[Prime gaps of at most 158](https://github.com/elliotglazer/astra-6-3-math/tree/prime-gaps-v2.0.0/prime-gaps)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `prime-gaps-v2.0.0`, 14 December 2026, 146 pages.

**Status.** Reported, not refereed. The paper calls itself a "proposed unconditional proof" and "internally reviewed". By its own account GPT-6.3 Astra produced argument, text and computations, Codex helped with the revision, and the review was done by GPT-6.3 Astra and Claude Fable 5.2, one of them from the author's own model family. It says that review by human experts and a formal proof are still missing. Elliot Glazer directed the project and claims no mathematical credit. There is no Lean for this paper.

**What we checked** (16 December 2026). We read the abstract, the main theorem, the statement of scope and the release record at the tag, and the public abstracts of the two papers with 168. We ran none of the computations. We did not check the proof.

## Statement

For every bound `B` there are consecutive primes `p < p'` with `p > B` and `p' - p ≤ 158`. In the usual notation `H_1 ≤ 158`.

The proof uses 35 shifts in an interval of length 158 and shows that infinitely often at least two of the shifted numbers are prime. It relies on published theorems of analytic number theory, listed in the paper, and on numerical computations. Version 1 of the paper still assumed one estimate, a hybrid large sieve; version 2 proves it in an appendix, following M. P. Young.

## Other claims

None of these is refereed. Two other papers of the same month report the weaker bound 168.

- Zhao Song and Song Yue, *Bounded Gaps Between Primes: An Upper Bound of 168*, [Hexagon 2612.01611v1](https://hexagonmath.org/abs/2612.01611v1). They had 176 shortly before ([arXiv:2612.03693](https://arxiv.org/abs/2612.03693)).
- Xinrui Li, *Prime gaps of at most 168 from a 37-dimensional sieve: Finite integral certification and a Lean assembly*, [Hexagon 2612.01881v1](https://hexagonmath.org/abs/2612.01881v1). The Lean part takes the analytic and numerical input as hypotheses.

The abstract of Song and Yue lists the earlier bounds: 246 (Polymath, 2014), 240 (Stadlmann), 236 (Song and Yue), then as reports 212 (Axiom), 186 (OpenAI) and 182 (Sharifi). The paper on 158 also cites 180 by S. Allahyar and T. Yianni, *Infinitely many small prime gaps of 180 or less*, Hexagon 2612.00427v1 (2026). The paper on 158 claims no priority over the others. Whoever needs a bound for a proof should name the source of the number used.
