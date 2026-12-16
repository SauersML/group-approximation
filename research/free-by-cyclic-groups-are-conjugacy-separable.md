---
rg: 2
id: free-by-cyclic-groups-are-conjugacy-separable
kind: claim
title: "Every finitely generated free-by-cyclic group is conjugacy separable, and its outer automorphism group is residually finite: Kourovka 19.41 (Dahmani, Hughes, Kudlinska, Touikan)"
---
**Source.** François Dahmani, Sam Hughes, Monika Kudlinska and Nicholas Touikan, *Free-by-cyclic groups are conjugacy separable*, [arXiv:2509.22346v2](https://arxiv.org/abs/2509.22346v2), version 2 of 21 April 2026, Theorems A, B and C. Version 1 treated the case of polynomially growing monodromy only.

**Status.** A preprint. The authors thank a referee of an earlier version; we know of no published version as of 16 December 2026. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 19.41 as solved by it.

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. The route `free-by-cyclic-groups-are-conjugacy-separable-citation` cites the preprint.

## Statement

A group is *free-by-cyclic* if it has a homomorphism onto the integers whose kernel is free. The kernel need not be finitely generated. A group `G` is *conjugacy separable* if any two elements that are not conjugate in `G` have images that are not conjugate in some finite quotient of `G`.

**Theorem A.** Every finitely generated free-by-cyclic group is conjugacy separable.

**Theorem B.** The outer automorphism group of a finitely generated free-by-cyclic group is residually finite.

**Theorem C.** Let `G` be an extension of a finitely generated free group by the integers with polynomially growing monodromy. For cyclic subgroups `H` and `K` and every `g` in `G` the double coset `HgK` is separable: for every `x` in `G` outside `HgK` there is a finite quotient of `G` in which the image of `x` is not in the image of `HgK`.

## What it answers

- Problem 19.41 (I. Kapovich) asks for conjugacy separability when the kernel is finitely generated. By Theorem A the answer is yes.
- The source recalls that conjugacy separability was known for virtually polycyclic groups, virtually free groups, limit groups, groups of compact 3-manifolds and virtually compact special hyperbolic groups, among others, and that it does not pass to subgroups or overgroups of finite index in general.
