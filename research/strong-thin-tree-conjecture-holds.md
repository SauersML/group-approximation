---
rg: 2
id: strong-thin-tree-conjecture-holds
kind: claim
title: "Every finite k-edge-connected graph has a spanning tree that uses at most a share C/k of the edges of each cut, with one constant C for all graphs (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The strong thin tree conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-strong-thin-tree-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** For a finite graph `G` (several edges between two vertices are allowed, loops are not) and a set `S` of vertices let `δ_G(S)` be the set of edges with exactly one end in `S`. There is a universal constant `C > 0` such that for every
`k >= 1` every finite graph `G` with at least two vertices and `|δ_G(S)| >= k` for all nonempty proper `S` has a spanning tree `T` with `|δ_T(S)| <= (C/k) |δ_G(S)|` for all nonempty proper `S`.

**Such trees can be found (2026-12-16).** A second paper of OpenAI, [*A polynomial-time construction of strong thin trees*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-polynomial-time-construction-of-strong-thin-trees-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1: there is a deterministic algorithm
that finds a spanning tree with this property, for a universal constant `C`, in time polynomial in the length of the input, also if the number of parallel edges is written in binary. OpenAI's list names a Lean proof ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/174.md), `AlgorithmicThinTrees.lean`); we did not run it.

**The question it answers.** Goddyn's thin tree conjecture, in the strong form with the rate `C/k`. Known were planar graphs and graphs of bounded orientable genus (Oveis Gharan and Saberi), and in general a bound that grows with the number of vertices as a power of
`log log n` (Anari and Oveis Gharan). The rate `1/k` cannot be improved: take two vertices and `k` edges between them.

**What it gives us.** Let `Q` be a finite group and `S` a symmetric generating set with `d` elements, without 1. The Cayley graph is `d`-edge-connected, because a finite connected vertex-transitive graph of degree `d` is (Mader). So it has a spanning tree with at
most the share `C/d` of each cut, and with at most `C` edges at each vertex; `C` depends neither on `Q` nor on `S`.

The bound passes to infinite groups. Let `Γ` be an infinite residually finite group with a symmetric generating set of `d` elements, without 1. Then there is a `Γ`-invariant random set `F` of edges of the Cayley graph, without cycles and with all components infinite, such that
`|δ_F(U)| <= (C/d) |δ(U)|` holds for all finite nonempty `U ⊂ Γ` at once. Proof: take such trees in finite quotients that converge to `Γ`, translate each by a uniformly random element of the quotient, lift it to the Cayley graph of `Γ`, and pass to a weak limit. Being without cycles and the bound for one
finite `U` are conditions on finitely many edges; `|δ_F(U)| >= 1` holds in the limit because the trees are connected. (This remark is ours, not the paper's.)
