---
rg: 2
id: clique-free-graphs-need-few-colours-citation
kind: route
title: "Citation of OpenAI, Correspondence coloring graphs with a forbidden clique, the main theorem and its corollary"
target: clique-free-graphs-need-few-colours
requires: []
---

**By citation.** OpenAI, [*Correspondence coloring graphs with a forbidden clique*](https://github.com/openai/math/tree/main/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026), 5 October 2026, the main theorem and its corollary.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/correspondence-coloring-forbidden-clique.pdf

**Statement used.** The theorem and the corollary are the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean file of this family (`lean/docs/184.md`) proves a related theorem on independent sets: a graph on `n` vertices of average degree `d >= 2` without `r` mutually adjacent vertices has an independent set of size at least `c_r n (log d)/d`. This theorem on colouring is not covered.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** A. Johansson had the bound with an additional factor `log log D` for lists, A. Bernshteyn (2019) for correspondence colouring. N. Alon, M. Krivelevich and B. Sudakov (1999) had the order `D / log D` when `F` becomes bipartite after one vertex is removed; A. Dhawan, O. Janzer and A. Methuku for ordinary colouring and every `F` that can be coloured with three colours.
