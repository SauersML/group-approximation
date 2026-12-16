---
rg: 2
id: weisfeiler-leman-equivalence-is-exptime-complete
kind: claim
title: "How well the Weisfeiler-Leman test tells graphs apart takes exponential time to find out if its dimension is part of the input (OpenAI)"
distinct_from:
  weisfeiler-leman-equivalence-needs-n-to-the-k-time: "there the dimension k is fixed and the exponent of the running time is bounded below; here k is part of the input."
---
**ESTABLISHED (literature import)** by `weisfeiler-leman-is-exptime-complete-via-openai`. The theorem is due to
OpenAI, [*Variable-dimension Weisfeiler–Leman equivalence on general and subcubic graphs*](https://github.com/openai/math/tree/main/preprints/Variable-dimension-Weisfeiler-Leman-equivalence-on-general-and-subcubic-graphs-September-25-2026), 25 September 2026.

The second part is in OpenAI, [*The complexity of identifying a graph by Weisfeiler–Leman refinement*](https://github.com/openai/math/tree/main/preprints/The-complexity-of-identifying-a-graph-by-Weisfeiler-Leman-refinement-September-25-2026), 25 September 2026.

**In plain words.** A standard way to tell two networks apart is to colour all groups of `k` points by how they sit in the network, and to refine the colours again and
again. For fixed `k` this is fast. If `k` is given together with the networks, there is no short cut: finding out what the method would say can take exponential time.

**Statement.** Graphs are finite, simple and uncoloured, given by adjacency matrices.
1. Given two graphs and a number `k >= 2` in binary, it is EXPTIME-complete to decide whether the `k`-dimensional Weisfeiler--Leman
   refinement gives them the same colours equally often. This is still so for connected graphs with equally many vertices and all degrees at most three, and in both cases also with `k` in unary.
2. Given one graph and a number `k >= 1`, in binary or in unary, it is EXPTIME-complete to decide whether the `k`-dimensional refinement tells
   it apart from every graph that is not isomorphic to it.

Here all `k` coordinates of a tuple are replaced by the same new vertex at once (for `k = 1` in part 2: ordinary colour refinement). By the time
hierarchy theorem neither problem has a polynomial-time algorithm; no unproved hypothesis is needed for this.

**History, as told in the papers.** For part 1 it was known that the problem is coNP-hard (Seppelt; Lichter, Rassmann and Schweitzer). Berkholz had asked
whether it is EXPTIME-complete; the question is recorded by Seppelt. For part 2 it was
known that it is NP-hard (Lichter, Rassmann and Schweitzer), and P-hard for each fixed `k` (Arvind, Koebler, Rattan and Verbitsky for `k = 1`; Lichter, Rassmann and Schweitzer for `k >= 2`). The constructions
go back to Cai, Fuerer and Immerman. Isomorphism itself is decidable in polynomial time for graphs of bounded degree (Luks). So in degree three, part 1 is
about the method and not about isomorphism.

**What it gives us.** No page here depends on it yet. For a fixed `k`, see `weisfeiler-leman-equivalence-needs-n-to-the-k-time`.
