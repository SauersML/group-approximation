---
rg: 2
id: nilradical-kourovka-17-15
kind: claim
title: One algorithm lists, for every integer polynomial f, generators of the group of all automorphisms of Z[x_1,...,x_n] that fix f, with a normal form (Kourovka 17.15, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-17-15/),
[Lean theorem `K1715.bardakov`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem1715/K1715/Answer.lean#L220),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/17.15.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statements, but not the definitions of the lists of terms they work with. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed; a person in their project accepted the formal statement, and the record names no outside reader.

## Statement

For every `n` and every `f ∈ Z[x_1,…,x_n]` there are a sequence of automorphisms `g_0, g_1, …` of the ring `Z[x_1,…,x_n]`, a set `A` of indices (the *active* ones) and a level `ℓ(s) ∈ {0,1,2,…}` for each index such that

1. the `g_s` with `s ∈ A` are different from each other and from 1, and they fix `f`;
2. they generate the group `G_f` of all automorphisms that fix `f`;
3. each level contains only finitely many active indices;
4. every element of `G_f` is a product `g_{s_1} g_{s_2} … g_{s_k}` of active generators with `ℓ(s_1) < ℓ(s_2) < … < ℓ(s_k)` in exactly one way.

*Effectiveness.* In Lean the list, the test for `A`, the level and the normal form are concrete functions of `f` written as executable programs, and further theorems say that they do what they should (`letter_spec`, `factor_spec`, `generator_spec`). That they are computable is visible from the programs; it is not itself a theorem in Lean. To factor an automorphism one has to supply its inverse as well.

## The question

Kourovka Notebook 17.15, V. G. Bardakov, 2010: construct an algorithm which for a given polynomial `f ∈ Z[x_1,…,x_n]` finds, explicitly in terms of generators, the largest group of automorphisms that leaves `f` fixed. **Answer: such an algorithm exists, if a program that lists an infinite family counts as an answer.** More cannot be expected in general: already for `f = x` in `Z[x,y]` the group is not finitely generated. The algorithm does not decide whether `G_f` is finitely generated or trivial.

**Earlier work, by their record.** No earlier algorithm for all integer polynomials is named. S. Gao, S. Jackson and B. Seward had the unique finite products along a residual chain. The other names stand for tools: M. Anders and P. Schweitzer for sifting in finite permutation groups, G. Cooperman and S. H. Murray for chains of subgroups, R. Gilmer for polynomials in one variable.

## The idea

List all pairs of polynomial maps that are inverse to each other and fix `f`. An automorphism acts on the points modulo 2, modulo 3, and so on, and only the identity acts trivially for every modulus. Give each automorphism the first modulus where it does something as its level, and what it does there as its label; for each level there are only finitely many labels. Keep one automorphism per label and divide each new one by those already kept. What remains is the list. This is the sifting procedure known from permutation groups.

## What it means for us

- **More than asked:** a unique normal form for every element of `G_f`.
- **Our pages:** none treats stabilizers of polynomials. The argument uses only that the group is countable, can be listed and has computable finite quotients that separate its elements, so it gives such a normal form for many residually finite groups. Their sketch credits this structural fact to Gao, Jackson and Seward.
- **Next question:** none that we would take up.
