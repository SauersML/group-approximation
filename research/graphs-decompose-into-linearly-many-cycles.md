---
rg: 2
id: graphs-decompose-into-linearly-many-cycles
kind: claim
title: "The edges of every graph on n vertices split into at most Cn cycles and single edges (OpenAI)"
---
**ESTABLISHED (literature import)** by `graphs-decompose-into-linearly-many-cycles-via-openai`. The theorem is due to
OpenAI, [*A linear cycle-and-edge decomposition of every graph*](https://github.com/openai/math/tree/main/preprints/A-linear-cycle-and-edge-decomposition-of-every-graph-September-24-2026), 24 September 2026.

**In plain words.** Take any network and colour its connections so that each colour class is a closed round trip or a single connection. How
many colours are needed? A fixed multiple of the number of places suffices, even if there are far more connections than places.

**Statement.** There is an absolute constant `C` such that the edge set of every finite simple graph with `n` vertices has a partition into
at most `C n` sets, each of which is the edge set of a cycle or a single edge. If all degrees are even, at most `C n` cycles suffice.

The order is best possible, since a tree needs `n - 1` parts; some complete bipartite graphs need about `3n/2`.

**History, as told in the paper.** This is a conjecture of Erdos and Gallai; it is in a paper of Erdos, Goodman and Posa of 1966, with the bound
`O(n log n)`. Conlon, Fox and Sudakov improved this to `O(n log log n)`, Bucic and Montgomery to `O(n log* n)`. If cycles and edges may
overlap, `n - 1` suffice (Pyber). Linear bounds were known for random graphs and for graphs of linear minimum degree (Conlon, Fox and
Sudakov; sharper ones by Korandi, Krivelevich and Sudakov and by Girao, Granet, Kuehn and Osthus) and for maximum degree at most four
(Akbari, Aloni, Beikmohammadi and Clow). The proof builds on the methods of Bucic and Montgomery.

**What it gives us.** No page here depends on it yet.

**Not said.** No value of `C` is given in the theorem.
