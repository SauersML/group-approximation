---
rg: 2
id: nilradical-kourovka-18-29
kind: claim
title: A Fitting class of finite soluble groups that contains every soluble product of two abnormal subgroups from the class is a formation and is closed under subgroups (Kourovka 18.29, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 13 December 2026:
[record](https://nilradical.ai/results/kourovka-18-29/),
[Lean theorem `K1829.kourovka_18_29`](https://github.com/alunik/kourovka-lean/blob/052b8f6d86626f152580e437ca15ba5ca5cd2004/Kourovka/Problem1829/K1829/Theorem.lean#L20),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/docs/walkthroughs/18.29.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and the definitions it uses and compared them with the statement below. Their record reports a clean build, both kernel checks, Nanoda (a second, independent proof checker) and only the usual three axioms. Not refereed. A person in their project accepted the formal statement; the record names no outside mathematician who has read the proof.

## Statement

A subgroup `A` of `G` is abnormal if `g ∈ ⟨A, gAg^{-1}⟩` for every `g ∈ G`. Let `𝔉` be a Fitting class of finite soluble groups: it contains the normal subgroups of its members, and every group that is the product of two normal subgroups in `𝔉`. Suppose that `𝔉` also contains every finite soluble group `G = AB` with `A`, `B` abnormal in `G` and in `𝔉`. Then

1. `𝔉` is a formation: it is closed under quotients and under finite subdirect products;
2. `𝔉` is closed under subgroups;
3. call two primes `p`, `q` related if they are equal, or if `𝔉` contains all semidirect products `Q ⋊ U` with `Q` a finite `q`-group and `U` a cyclic `p`-group, and also all those with `p` and `q` exchanged. A finite group `G` is in `𝔉` if and only if it is soluble, each prime that divides `|G|` divides the order of some member of `𝔉`, and for any two primes `p`, `q` that are not related all elements of `p`-power order commute with all elements of `q`-power order.

## The question

Kourovka Notebook 18.29, A. F. Vasil'ev, 2014: is such a class `𝔉` a formation? **Answer: yes.** The question is answered as printed.

**Earlier work, by their record.** A. F. Vasil'ev (1999) had the blocks of primes for classes that are known to be formations. The other names stand for tools: B. Hartley, F. P. Lockett, R. A. Bryce and J. Cossey for results on Fitting classes, A. Henriksson for a related argument on Problem 14.29.

## The idea

Vasil'ev had described these classes under the assumption that they are formations. So the point is to get closure under quotients from closure under two kinds of products. The main trick is doubling: to cut one factor `B` off a semidirect product `(Q × B) ⋊ U` in the class, take a second copy of `Q`. The larger group is a product of two abnormal subgroups that are already in the class, so it is in the class, and an argument with normal products then splits off `Q ⋊ U`. In the same way one member that is a nontrivial `q`-group extended by a group of order `p` acting without fixed points shows that `p` and `q` are related. So the primes fall into blocks, and inside a block everything soluble is allowed. A smallest counterexample to point 3 is then excluded with a maximal subgroup that is not normal, because such a subgroup is abnormal.

## What it means for us

- **More than asked:** points 2 and 3. So these classes are known completely. This also needs the converse, that every division of a set of primes into blocks gives such a class. The converse is not in their proof; a short argument is in [our review of this page](../research-reviews/nilradical-kourovka-18-29-citation.md).
- **Our pages:** none, the subject is outside ours.
- **Next question:** none that we would take up.
