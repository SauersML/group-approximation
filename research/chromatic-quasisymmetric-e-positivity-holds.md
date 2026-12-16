---
rg: 2
id: chromatic-quasisymmetric-e-positivity-holds
kind: claim
title: "The chromatic quasisymmetric function of every natural unit interval graph has coefficients in N[q] in the basis of elementary symmetric functions (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Elementary positivity of chromatic quasisymmetric functions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Elementary-Positivity-of-Chromatic-Quasisymmetric-Functions-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `h(1) <= ... <= h(n)` be integers with `i <= h(i) <= n`, and let `G` be the graph on `{1, ..., n}` in which `i < j` are joined if `j <= h(i)`. For a proper colouring `f` of `G` with positive integers let `asc(f)` be the number of edges `{a, b}`, `a < b`, with `f(a) < f(b)`. Then the sum of `q^{asc(f)} x_{f(1)} ... x_{f(n)}` over all proper colourings is a linear
combination of the elementary symmetric functions `e_λ` with coefficients in `N[q]`.

**The question it answers.** The positivity part of a conjecture of Shareshian and Wachs. At `q = 1` it gives the Stanley--Stembridge conjecture, by a reduction of Guay-Paquet. That conjecture was proved before by Hikita, and with an independent proof by Griffin, Mellit, Romero, Weigl and Wen. Hikita's formula has nonnegative values for every positive real `q`, but this does not show that the coefficients lie in `N[q]`.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** That the coefficients are unimodal, the other part of the conjecture; the paper makes no statement on it.
