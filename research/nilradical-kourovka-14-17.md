---
rg: 2
id: nilradical-kourovka-14-17
kind: claim
title: The automorphisms of a free group of rank n ≥ 3 that are trivial modulo the second derived subgroup have generators of which none is superfluous and defining relations of length at most 30 (Kourovka 14.17, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 14 December 2026:
[record](https://nilradical.ai/results/kourovka-14-17/),
[Lean theorem `K1417.kourovka_14_17`](https://github.com/alunik/kourovka-lean/blob/a46e19a0c3c2b6f007b5635072a08af9f70796c5/Kourovka/Problem1417/K1417/Theorem.lean#L31),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/walkthroughs/14.17.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

Let `n ≥ 3`, let `F` be free of rank `n`, and let `K = IMA(F)` be the group of automorphisms of `F` that act trivially on `F/F''`. There are homomorphisms `χ_0, χ_1, …` from `K` to `Z` and automorphisms `t_0, t_1, …` in `K` with these properties. Each `t_j` multiplies one basis element by an explicit word and fixes the others; `χ_i(t_j)` is 1 for `i = j` and 0 otherwise; for every `g ∈ K` only finitely many `χ_i(g)` are different from 0.

Let `c_0, c_1, …` be any list, repetitions allowed, of all `g ∈ K` such that `χ_i(g) = 0` for all `i ≥ 2` and in addition `χ_0(g) = 0` or `χ_1(g) = 0`. Put `s_j = t_{j+2}`, `A_j = s_j^{-2} c_j` and `B_j = c_j^{-1} s_j^3`. Then

1. every element of `K` is a product of letters `A_j`, `B_j`, without inverses;
2. all equalities between such products follow from the relations `w = 1` where `w` has at most 30 letters. This is a presentation of `K` even as a monoid;
3. for every letter there is a homomorphism `K → Z` and a prime `p ∈ {2, 3}` such that `p` divides the values of all other letters but not the value of this one. So no letter lies in the normal closure of the others.

## The question

Kourovka Notebook 14.17, V. G. Bardakov, 1999: find generators and defining relations for `IMA(F_n)`, `n ≥ 3`. **Answer: a presentation as above.** Whether it is the one that was asked for is a matter of taste: the letters contain the list `c_j`, which runs through all elements of a large subset of `K`. So the theorem says more about the form of a presentation than about the elements of `K`. By their record, the usual rewriting method already gave some presentation, and T. Satoh had shown that `K` is not finitely generated.

**Earlier work, by their record.** The usual rewriting method is that of K. Reidemeister and O. Schreier, applied to J. Nielsen's presentation of `Aut(F)`. The other names stand for tools: S. Bachmuth and T. Satoh for the identification of the kernel, T. Church and B. Farb for homomorphisms of this kind on covers, P. Růžička for the coprime pairs.

## The idea

The numbers `χ_i(g)` are read off from the word `g(x)`: one follows the exponent sum of a second letter `y` and multiplies small integer matrices at two chosen heights. The pair `s^{-2}c`, `c^{-1}s^3` is the trick with the coprime numbers 2 and 3 which is also used in `nilradical-kourovka-14-11`. An element on which all `χ_i`, `i ≥ 2`, vanish is a product of two members of the list, and it costs at most ten letters. Therefore a word of length 20 for such an element can be replaced by one of length 10, at the price of a relation of length at most 30, and this is enough to reduce every relation.

## What it means for us

- **More than asked:** the bound 30 is the same for all ranks, and the relations are short although `K` needs infinitely many generators.
- **Our pages:** `ia-type-subgroups-have-fixed-price-one` is about larger subgroups of `Aut(F_n)`, those that contain all automorphisms which conjugate the basis elements. `IMA(F_n)` is not among them.
- **Next question:** none that we would take up.
