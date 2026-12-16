---
rg: 2
id: word-distribution-does-not-determine-the-orbit
kind: claim
title: "Two elements of the free metabelian group of rank 2 have the same distribution on every finite metabelian group, but no automorphism maps one to the other: Kourovka 19.94 has the answer no (Ionin, Semidetnov)"
---
**Source.** Vasily Ionin and Artem Semidetnov, *On some more problems from the Kourovka Notebook*, [arXiv:2608.29219v1](https://arxiv.org/abs/2608.29219v1), 29 August 2026, Answer 2.2. The authors say that all solutions in the paper were found with the assistance of language models and that they checked every argument.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 19.94 as solved by it. The route below writes the proof out in our words.

## Statement

Let `M` be the free metabelian group with basis `x, y`, and let `c = [x, y] = x^-1 y^-1 x y` and `a^z = z^-1 a z`. Put

`g_1 = c^(x²y⁷) (c^x)^-1 (c^(xy⁷))^-1 c` and `g_2 = c^(x³y⁷) (c^x)^-1 (c^(x²y⁷))^-1 c`.

**Theorem.** For every finite metabelian group `G` and every `g` in `G` the equations `g_1(a, b) = g` and `g_2(a, b) = g` have the same number of solutions `(a, b)` in `G × G`. An automorphism of the profinite completion of `M` maps `g_1` to `g_2`, but no automorphism of `M` does.

## What it answers

Problem 19.94 (E. I. Timoshenko): two elements of a free metabelian group of finite rank that have the same distribution on all finite metabelian groups, are they conjugate by an automorphism? No. By the source the answer is yes if one of the two elements is primitive (Timoshenko 2013).
