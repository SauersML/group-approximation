# Review: a cubic arc-transitive graph that is not a limit of finite graphs (2026-12-17)

Pages: `a-cubic-symmetric-graph-is-not-a-limit-of-finite-graphs` and its proof. The reader is an AI agent that did not work on the proof. This file was written by the author from the reader's report.

**Verdict of the reader: correct with fixes.** All fixes were made afterwards by the author; the reader has not seen the corrected text.

## Checked by hand

- **Section 1 (Tutte's argument).** The closed arc round a shortest cycle, the largest `s`, both cases of "a neighbour of a held vertex is held" (also for `s = 1`), and the bound. That the graph is finite is never used.
- **Section 2 (the graph).** Orders of `a` and `b`; no loops; no double edges; simply transitive and faithful action on directed edges; a word that is 1 in `G` gives a closed walk that never turns back.
- **Section 3.** The hypotheses of the cited theorem hold; unimodularity; the only triangles of the Cayley graph are the cosets; its automorphism group acts faithfully on `X`, with finite stabilizers.
- **Section 4.** The map from the ball to the blocks is well defined, injective, onto the ball, and keeps edges in both directions.
- **The cited theorem,** part 1 of `rigid-cayley-graph-is-approximable-iff-group-is-sofic`, with Sections 1 to 3 of its proof: it says what is used, and the proof holds.

## Fixes made

1. Section 4 said "maps" where permutations are needed.
2. The definition of a limit now allows finite graphs that are not connected, and balls are compared centre to centre.
3. "The same thing as a cubic graph" failed for the two groups of order 6; the sentence now asks for more than six elements.
4. Two short explanations were added (transitivity on longer arcs implies it on shorter ones; one sequence of finite graphs for all radii), and the credit to Gelander was made precise.

## Sources

- Levin's theorem was confirmed through the extract of McCool's paper on the page of the journal. Levin's paper itself was not opened.
- A second way to the embedding, from the reader: every countable group lies in a simple group `S` with two generators (quoted from memory). The commutator subgroup `F` of `C_2 * C_3` is free of rank 2 and has index 6. Let `F/R = S`, and let `R_0` be the intersection of the conjugates of `R`. Then `F/R_0` is a direct power of `S`, so `S` embeds in `(C_2 * C_3)/R_0`.
- https://arxiv.org/abs/2101.04064, Theorem 3.2, says that an arc-transitive group with infinite vertex stabilizers on a cubic graph forces the tree.
- Seven web searches found no earlier statement of the theorem. The nearest are Gelander (https://arxiv.org/abs/2610.08581), Timár (https://arxiv.org/abs/1103.4968) and Thom (https://arxiv.org/abs/2502.06144).

## Not checked

The existence of a nonsofic group (taken from its page), the full texts of Levin, McCool and Tutte, parts 2 to 4 of the cited page, MathSciNet and zbMATH.
