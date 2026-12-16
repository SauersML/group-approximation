---
rg: 2
id: three-machine-unit-scheduling-is-polynomial
kind: claim
title: "A shortest schedule for unit-length jobs with precedence constraints on three identical machines can be found in polynomial time (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A Polynomial-Time Algorithm for Three-Machine Unit-Job Scheduling*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-polynomial-time-algorithm-for-three-machine-unit-job-scheduling-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let a finite directed acyclic graph be given as a list. Its vertices are `n >= 1` jobs of length one, which may not be interrupted, and an edge from `u` to `v` means that `u` must be finished before `v` starts. Three identical machines are available. There is a deterministic algorithm that finds a schedule with the earliest possible end of the last job, in time polynomial in the length of the input. It also decides whether a given deadline can be met.

**The question it answers.** The complexity of `P3 | prec, p_j = 1 | C_max`, which is problem OPEN8 in the book of Garey and Johnson for three machines. For two machines polynomial algorithms were known (Fujii, Kasami and Ninomiya; Coffman and Graham). If the number of machines is part of the input, the problem is NP-complete (Ullman). For three machines the paper names an exact algorithm of Nederlof, Swennenhuis and Węgrzycki with running time `2^{O(√n log n)}`.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Four machines, or any other fixed number above three: the theorem is about three. A practical algorithm: the running time in the theorem is a polynomial of degree 150020, and the paper makes no practical claim.
