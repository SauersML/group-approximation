---
rg: 2
id: cayley-hamilton-fails-for-free-group-automorphisms
kind: claim
title: "An automorphism φ and an element w of the free group of rank 2 such that w, φ(w), φ²(w) generate the group, but w, φ(w) do not: Kourovka 17.32 has the answer no (Ionin, Semidetnov)"
---
**Source.** Vasily Ionin and Artem Semidetnov, *On some more problems from the Kourovka Notebook*, [arXiv:2608.29219v1](https://arxiv.org/abs/2608.29219v1), 29 August 2026, Answer 8.2. The authors say that all solutions in the paper were found with the assistance of language models and that they checked every argument.

**Status.** Preprint. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks Problem 17.32 as solved by it and by a [note of O. Kharlampovich](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/08/kourovka_14_23_17_32_note_with_problem_authors.pdf), August 2026, which has the same example and the same proof with other names for the generators. The proof is the computation below.

## Statement

**Theorem.** Let `F` be free on `x, y`, let `φ` be the automorphism with `φ(x) = yx` and `φ(y) = x`, and let `w = xy`. Then `w, φ(w), φ²(w)` generate `F`, but `w, φ(w)` do not.

## What it answers

Problem 17.32 (O. V. Bogopolski): is there an analogue of the Cayley–Hamilton theorem for free groups, that is, if `w, φ(w), ..., φ^n(w)` generate the free group of rank `n`, do already the first `n` of these elements generate it? Not for `n = 2`.
