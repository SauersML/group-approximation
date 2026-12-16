---
rg: 2
id: random-triangle-removal-leaves-a-sharp-constant
kind: claim
title: "If one removes the edges of random triangles from the complete graph on n vertices until no triangle is left, the number of remaining edges divided by n^(3/2) tends in mean square to 1/(2 sqrt(2)) for growing n (OpenAI)"
---
**ESTABLISHED (literature import)** by `random-triangle-removal-sharp-constant-via-openai`. The theorem is due to
OpenAI, [*The sharp terminal leave in random triangle removal*](https://github.com/openai/math/tree/main/preprints/The-Sharp-Terminal-Leave-in-Random-Triangle-Removal-September-25-2026), 25 September 2026.

**In plain words.** Take `n` points, all joined to each other. Choose one of the triangles at random and delete its three edges; choose a random one of the triangles that are left, delete it too, and so on until there is none. How many edges remain? About `0.354 n^(3/2)`.

**Statement.** Start with the complete graph on `n` vertices. In each step choose a triangle uniformly among those whose three edges are still present, and delete these edges; stop when there is no triangle. Let `F_n` be the number of edges at the end. Then the expectation of `(F_n/n^(3/2) - 1/(2 sqrt(2)))^2` tends to zero. So `F_n/n^(3/2)` tends to `1/(2 sqrt(2))` in probability, and so does its expectation.

**History, as told in the paper.** Bollobas and Erdos conjectured in 1990 that the expected number is of order `n^(3/2)`. Spencer, and Roedl and Thoma, showed that it is `o(n^2)`; Grable, and Bohman, Frieze and Lubetzky, had smaller powers; and the last three proved `n^(3/2 + o(1))` in 2015. Joos and Kuehn extended this to hypergraphs and conjectured the constant; the theorem is the case of triangles. It uses their analysis of the early part of the process.

**What it gives us.** No page here depends on it yet.

**Not said.** The result is for the complete graph as start. It says nothing on the size of the fluctuations, on other starting graphs or on the conjecture for general hypergraphs.
