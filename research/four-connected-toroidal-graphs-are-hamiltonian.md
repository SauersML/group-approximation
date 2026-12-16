---
rg: 2
id: four-connected-toroidal-graphs-are-hamiltonian
kind: claim
title: "Every finite 4-connected graph that can be drawn on the torus without crossings has a Hamilton cycle: the conjecture of Grünbaum and Nash-Williams (Gu, Lean proof)"
---
**Source.** Contributed by Qiyuan Gu: *Four-connected toroidal graphs are Hamiltonian: a proof of the Grünbaum–Nash-Williams conjecture*, <https://hexagonmath.org/abs/2612.01537v2>, version 2 of 13 December 2026, Theorem 1.2. Lean: [`Challenge.lean`](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/1977c045ed5d2dc966952e7d06405c4764608010/grunbaum-nash-williams/lean/Challenge.lean), theorem `toroidal_four_connected_hamiltonian`.

**Status.** Reported, with a Lean proof. Not refereed. The proof was registered on 16 December 2026 under the name Alex Gu as [PALOMAR-2026-12-16-000051](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000051&version=1), with the same statement at a later commit. The registry records a check by two Lean kernels, con-ron and nanoda. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". The paper says that GPT-6.3 Astra found the proof under the substantial direction of the author, and that Claude Opus 5.5 wrote the text and the Lean files. The README and `formalization.yaml` of the Lean folder also name Claude Fable 5.2. The only review they name is by Claude Opus 5.5, and it compared the statement with the conjecture.

**What we checked** (16 December 2026). We read the whole Lean statement, which uses no definitions besides those of Mathlib, the last step of the Lean proof, and the introduction of the paper. A script found the statement to be the same text in the statement file and in the proof, and no `sorry` in the proof files. We did not run Lean and did not check the proof.

## Statement

A graph is *4-connected* if it has more than four vertices and stays connected when any three or fewer vertices are deleted. A *Hamilton cycle* is a cycle through all vertices.

**Theorem.** Let `G` be a finite 4-connected graph without loops and multiple edges that can be drawn on the torus without crossings. Then `G` has a Hamilton cycle.

**Also in the paper (Theorem 1.3), with no Lean statement of its own.** Let such a `G` be nonplanar and embedded in the torus. Let `P(G)` be the convex hull of the sums of the homology classes of families of pairwise vertex-disjoint oriented cycles of `G`. If `ka` lies on the boundary of `P(G)`, with `k` a positive integer and `a` in `Z^2` primitive, then `k` disjoint cycles of class `a` together pass through all vertices of `G`. This part is reported only; the route below does not cover it. The Lean proof contains a combinatorial version for the corners of `P(G)` (`exists_spanning_family` in `GNW/TorusSpan.lean`); we found none for the lattice points between two corners.

## The question and what was known, by the source

- W. Tutte (1956) proved the same for 4-connected planar graphs. B. Grünbaum (1970) and C. Nash-Williams (1973) conjectured it for the torus.
- R. Thomas and X. Yu (1997) proved it for 5-connected graphs on the torus. R. Thomas, X. Yu and W. Zang (2005) found a Hamilton path in the 4-connected case, and K. Kawarabayashi and K. Ozeki (2011) a Hamilton cycle for 4-connected triangulations.
- A 4-connected graph on the torus need not have a Hamilton cycle through each of its edges.
