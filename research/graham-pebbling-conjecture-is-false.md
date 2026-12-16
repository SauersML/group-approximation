---
rg: 2
id: graham-pebbling-conjecture-is-false
kind: claim
title: "For some D there is a finite connected graph H with pebbling number 2^D such that the Cartesian product of H with a single edge has pebbling number above 2^(D+1); so Graham's pebbling conjecture is false (Gu, Lean proof)"
---
**Source.** Contributed by Qiyuan Gu: *A counterexample to Graham's pebbling conjecture*, <https://hexagonmath.org/abs/2612.02445v1>, 15 December 2026, Theorem 1.2. Lean: [`Challenge.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/graham-pebbling/lean/Challenge.lean), theorems `not_pebbling_number_conjecture` and `exists_counterexample_K2`.

**Status.** Reported, with a Lean proof. Not refereed; we know of no run by a registry. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". By the repository, result and Lean files "were obtained with an internal agent harness using GPT-6.3 Astra, Claude Opus 5.5 and Claude Fable 5.2". The paper says that GPT-6.3 Astra found the construction and the proof under the substantial direction of the author, and that Claude Opus 5.5 wrote the text and the Lean files. The only review that the repository names is by Claude Opus 5.5.

**What we checked** (16 December 2026). We read the Lean statements with all definitions, the last step of the Lean proof, the README and the introduction of the paper. A script found the definitions to be the same text in the statement file and in the proof, and no `sorry` in the proof files. We did not run Lean and did not check the proof.

## Statement

Pebbles lie on the vertices of a finite connected graph `G`. A *move* takes two pebbles from a vertex and puts one pebble on a neighbour. The *pebbling number* `π(G)` is the least `n` such that from every placement of `n` pebbles, and for every vertex `v`, some sequence of moves, possibly empty, leaves a pebble on `v`. The graph `G □ H` is the Cartesian product, and `K_2` is a single edge.

**Theorem.** There are a finite connected graph `H` and a number `D` with

    π(K_2) = 2,   π(H) = 2^D,   π(K_2 □ H) > 2^(D+1) = π(K_2) π(H).

So the inequality `π(G □ H) ≤ π(G) π(H)`, which Graham conjectured for all connected graphs, is false.

The paper adds that `D = 10^32` is the diameter of `H` and that `H` has fewer than `2^(4·10^29)` vertices. The two Lean theorems do not say this.

## The question and what was known, by the source

- The conjecture is recorded as Question 3 in F. Chung, *Pebbling in hypercubes* (1989). It holds for products of trees, of cycles, of complete bipartite graphs, of fans and of wheels.
- A graph has the *2-pebbling property* if from every placement on `q` vertices with more than `2π(H) - q` pebbles two pebbles can be brought to any vertex. Chung proved the inequality for `K_m □ H` when `H` has this property. So the graph `H` above does not have it.
- J. Asplund, G. Hurlbert and F. Kenter (2018) proved `π(G □ H) ≤ 2 π(G) π(H)` for all connected graphs. What the best constant is remains open; by the theorem it is larger than 1.
