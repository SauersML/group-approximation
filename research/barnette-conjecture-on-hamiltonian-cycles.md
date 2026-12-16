---
rg: 2
id: barnette-conjecture-on-hamiltonian-cycles
kind: claim
title: "Every cubic bipartite planar graph that is 3-connected has a Hamiltonian cycle (OpenAI)"
---
**ESTABLISHED (literature import)** by `barnette-conjecture-on-hamiltonian-cycles-via-openai`. The theorem is due to
OpenAI, [*Paired states and Hamiltonian cycles in cubic bipartite planar graphs*](https://github.com/openai/math/tree/main/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026), 24 September 2026.

**In plain words.** Take a convex solid with flat faces on which three edges meet in each corner, and whose corners can be coloured black and white so that every edge has two different ends. Then one can walk along its edges, visit each corner exactly once, and come back to the start.

**Statement.** Every finite simple graph that is cubic, bipartite, planar and 3-vertex-connected has a Hamiltonian cycle. For any given edge there is even one that avoids it.

Consequence, with a theorem of Gorsky, Steiner and Wiederrecht: in a finite simple cubic bipartite graph that is 3-vertex-connected and Pfaffian, every path of three edges lies on a Hamiltonian cycle.

**History, as told in the paper.** This is Barnette's conjecture, in print since 1969. That it is equivalent to the stronger form, in which the cycle avoids a given edge, was known before through work of Kelmans, explained by Hertel and by Gorsky, Steiner and Wiederrecht. Without "bipartite" it is Tait's conjecture, which Tutte disproved. It was known if all faces have at most six sides (Goodey) or eight (Schnieders), and if the faces of two of the three colours have at most six
(Feder and Subi). Kardos proved the case of faces with at most six sides without assuming that the graph is bipartite.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper does not claim a fast algorithm that finds the cycle.
