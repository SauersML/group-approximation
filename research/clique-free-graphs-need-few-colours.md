---
rg: 2
id: clique-free-graphs-need-few-colours
kind: claim
title: "Graphs without a fixed subgraph F need O(D/log D) colours, D the maximal degree, also in list and correspondence colouring (OpenAI)"
---

**ESTABLISHED (literature import)** by `clique-free-graphs-need-few-colours-citation`. The result is OpenAI's, not ours.

In correspondence colouring every vertex `v` has a list `L(v)`, and every edge `vw` carries a matching between `L(v)` and `L(w)` that says which pairs are forbidden. The correspondence chromatic number is the least `k` such that a colouring exists whenever all lists have at least `k` elements. It is
at least the list chromatic number, which is at least the chromatic number.

**Theorem.** For every `r >= 4` there are `C_r` and `D_r` such that every graph of maximal degree `D >= D_r` without `r` mutually adjacent vertices has correspondence chromatic number at most the least integer `>= C_r D / log D`.

**Corollary.** The same holds for graphs that do not contain a given finite graph `F` as a subgraph, with constants that depend only on `F`.

This is a conjecture of Alon, Krivelevich and Sudakov, in a stronger form.

**What it gives us.**

- The corollary follows from the theorem in one line: a graph without `F` has no clique with `max(4, |F|)` vertices.

**What it does not say.** The constant is not explicit. The order `D / log D` cannot be improved in general if `F` contains a cycle, since there are graphs of large girth that need so many colours.

Source: OpenAI, *Correspondence coloring graphs with a forbidden clique*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026
