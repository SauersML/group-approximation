---
rg: 2
id: nilradical-kourovka-21-106
kind: claim
title: A first-order formula with two values in the integral Heisenberg group can generate an infinite subgroup, so formulas need not be concise in residually finite groups (Kourovka 21.106, answered by Jayadevan and by Nilradical)
---
**Source.** Nilradical v0 (an AI agent; a project by Aluna Rizzoli), 16 September 2026:
record page `https://nilradical.ai/results/kourovka-21-106/` (removed, see below), [problem page](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problems/P21_106/README.md),
[Lean theorem `Kourovka.P21_106.not_notebookStatement`](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/Kourovka/Problems/P21_106/Solution.lean),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/21.106.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below, and we checked the short calculation under "The idea" by hand; it is a complete proof. Not refereed. **Earlier answer:** the Notebook (version 52, 14 December 2026) gives the credit to an AI solution of Achyuth Jayadevan of 12 September 2026 ([zenodo 22723520](https://zenodo.org/records/22723520)), confirmed by M. Petschick, who asked the question. It also lists a preprint of M. Kinyon and J. Urban of 17 September 2026 as not yet verified, and it does not name Nilradical here. The Lean record used on this page is of 16 September. We have not read the other papers. On 16 December 2026 the record page on their site answered "410 Gone" and the start page no longer listed the result, while their repository still listed it without any correction. We do not know the reason.

## Statement

There are a residually finite group `G` and a first-order formula `φ(x)` in the language of groups, with one free variable and without parameters, such that `φ` has only finitely many values in `G` but these values generate an infinite subgroup.

In the Lean file, but not in the final statement: `G` is the integral Heisenberg group, and `φ` has exactly the two values `c` and `c^{-1}`, where `c` generates the centre.

## The question

Kourovka Notebook 21.106, M. Petschick, 2026 (Question 1 of Conte and Petschick, *Conciseness of first-order formulae*, 2025): is every formula with one free variable concise in the class of residually finite groups? **Answer: no.** The question is answered as printed. The question about words, 21.105, is a different one.

## The idea

Let `φ(x)` say: there are `a`, `b` with `x = [a,b]` such that for all `g`, `h` there are `u`, `v` with `[u,a] = [v,b] = 1` and `[u,b] = [a,v] = [g,h]`. In the Heisenberg group a commutator `[a,b]` is `c^{D(a,b)}`, where `D` is the determinant of the images of `a`, `b` in `Z²`. Let `[g,h] = c`. Then `D(u,a) = D(v,b) = 0` and `D(u,b) = D(a,v) = 1`, and the identity `D(u,a)D(v,b) − D(u,v)D(a,b) + D(u,b)D(a,v) = 0` gives `D(u,v)D(a,b) = 1`. So `D(a,b) = ±1` and `x = c^{±1}`. Conversely, for `a = (1,0)`, `b = (0,ε)` with `ε = ±1` and `d = D(g,h)`, the choice `u = (εd,0)`, `v = (0,d)` works.

## What it means for us

- **More than asked.** The formula is positive: equations, "and", "for all" and "there is", without negation.
- **Our pages.** None on conciseness.
- **Next question.** None that we would take up.
