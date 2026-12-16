---
rg: 2
id: hypercube-ramsey-number-is-linear
kind: claim
title: "The Ramsey number of the n-dimensional cube graph is at most a constant times its number of vertices (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The hypercube Ramsey number has linear order*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `Q_n` be the graph on `{0, 1}^n` in which two points are joined if they differ in one coordinate. There is an absolute constant `C` such that for every `n >= 0` every colouring of the edges of the complete graph on at least `C 2^n` vertices with two colours contains a copy of `Q_n` in one colour. The copy need not be induced.

**The question it answers.** A question of Burr and Erdős from 1975. For graphs of bounded degree and of bounded degeneracy linear bounds were known (Chvátal, Rödl, Szemerédi and Trotter; Lee), but in the cube both numbers are `n`.

**What it gives us.** `Q_n` is the Cayley graph of `(Z/2)^n` with its standard generators, so this is a family of Cayley graphs of growing degree whose Ramsey numbers are at most a constant times the order of the group. By a counting argument of Burr and Erdős that the paper recalls, a family with this property has at most a multiple of `log |V|` edges for each vertex; the cubes
reach this order. No page of ours uses the theorem yet.

**What it leaves open.** The value of `C`, and whether `R(Q_n)/2^n` converges.
