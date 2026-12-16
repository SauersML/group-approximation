---
rg: 2
id: nilradical-kourovka-14-90
kind: claim
title: In a finite p-group of abundance a and class c the term number i of the lower central series is the term number c+1-i of the upper one, for all i beyond a bound that depends only on a (Kourovka 14.90, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-14-90/),
[Lean theorem `Kourovka1490.kourovka_14_90`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem1490/Kourovka1490.lean#L12),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/14.90.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, a check by the Lean kernel, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

For every integer `a ≥ 0` there is an integer `t ≥ 1` such that for every prime `p` and every finite `p`-group `P` of abundance `a` and nilpotency class `c`: `γ_i(P) = ζ_{c+1−i}(P)` for all `i` with `t ≤ i ≤ c + 1`. Here `γ_i` and `ζ_j` are the terms of the lower and of the upper central series, `γ_1 = P`, `ζ_0 = 1`, and the abundance is defined in `nilradical-kourovka-14-89a`.

No value of `t` is given.

## The question

Kourovka Notebook 14.90, G. Fernández-Alcober, 1999: does such a `t = t(a)` exist? It was known for `a = 0` with `t = 1` and for `a = 1` with `t = 3`. **Answer: yes, for all `a`.** The question is answered as printed.

**Earlier work, by their record.** A. Jaikin-Zapirain bounded the order of `P` in terms of `a` and `p`. Bonmassar and Scoppola have the equality of the two series under a condition on normal subgroups. M. Avitabile and G. Jurman are named for a tool, the theory of thin Lie algebras.

## The idea

One inclusion is always true: `γ_i` lies in `ζ_{c+1−i}`. For the other one has to show that no element outside `γ_i` dies too early under repeated commutators. Among any `2a + 2` consecutive quotients `P/γ_{j+1}` there is one whose centre is exactly the last factor, by counting classes. If from there on every nontrivial element of a factor can be moved to the next factor by a commutator, the equality passes on to the end. Failures of this could only occur late and for large primes. By the bound on the coclass there would then be long stretches of factors of order `p` before them. Passing to a limit gives a Lie bracket in characteristic zero with two commuting shifts, and the Jacobi identity rules it out. The last case, a second wide factor, is excluded by looking at `p`-th powers.

## What it means for us

- **More than asked:** nothing in the statement.
- **Our pages:** none, the subject is outside ours.
- **Next question:** none that we would take up.
