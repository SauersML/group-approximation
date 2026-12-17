---
rg: 2
id: light-and-sparse-steiner-spanners
kind: claim
title: "In every dimension d ≥ 3 one Steiner spanner of stretch 1+ε reaches both lower bounds of Bhore and Tóth, for the number of edges and for the length"
---

**Status.** Proved in `light-and-sparse-steiner-spanners-proof`, on top of the proof in `papers/light-steiner-spanners/light-steiner-spanners.pdf`. The proof was written by an AI agent. It is about `d ≥ 3`; the plane stays open. Three other agents found it correct: one read sections 1 to 4, one sections 5 and 6 and the new angles, and one, who had never worked on these networks, read everything, and the proof in the paper as well. The third knew from the notes of the author that the other two had found their parts correct. The small wording changes they asked for were made afterwards. Nobody checked the quoted theorems again (light graphs of stretch 2, Jones and Okikiolu, Besicovitch). Not checked in Lean. On 17 December 2026 we searched for an earlier answer to the question of both bounds at once, in any dimension, also with extra logarithms, and found none. We looked on the web, in arXiv, DataCite and Zenodo, and among the papers that zbMATH and OpenCitations list as citing Bhore and Tóth or Le and Solomon; the nearest ones were searched by words, not read in full. Not searched: MathOverflow, OpenAlex, MathSciNet and Google Scholar. Not seen: three theses on spanners that we looked for, and the journal versions of the article of Bhore and Tóth and of that of Le and Solomon. So this is a first search, not a complete one.

## Statement

**Theorem.** For every `d ≥ 3` there is a constant `C_d` such that for `0 < ε ≤ 1/2` every set `P` of `n ≥ 2` points in `R^d` has a graph `H` with straight edges, whose vertices contain `P`, with

- `dist_H(a,b) ≤ (1+ε)|ab|` for all `a, b` in `P`,
- at most `C_d ε^(-(d-1)/2) n` edges,
- total length at most `C_d ε^(-d/2) MST(P)`.

Both powers are the best possible, by Theorem 1 of Bhore and Tóth, quoted next. So for `d ≥ 3` one spanner attains both of their lower bounds, up to a constant. Bhore and Tóth stated a conjecture on this question; it is quoted below, with the way we read it. For the plane, `d = 2`, the question stays open.

**The conjecture.** Bhore and Tóth, *Euclidean Steiner spanners: light and sparse* (SIAM J. Discrete Math. 36 (2022), arXiv:2206.09648), prove as Theorem 1:

> Let d ∈ N, d ≥ 2, be a constant and let ε > 0. For every integer n ≥ Ω(ε^{(1−d)/2}), there exists a set S of n points in R^d such that any Euclidean Steiner (1 + ε)-spanner for S has lightness Ω(ε^{−d/2}) and sparsity Ω(ε^{(1−d)/2}).

In section 10 they write (and in the same words, with "Therefore, exploring trade-offs", already in section 5 of *On Euclidean Steiner (1+ε)-spanners*, STACS 2021, arXiv:2010.02908):

> We conjecture that a Euclidean Steiner (1 + ε)-spanner cannot simultaneously attain both lower bounds (lightness and sparsity) of Theorem 1. Exploring the trade-offs between lightness and sparsity in Euclidean d-space remains an open problem.

**The same words mean the same here.**

- *Sparsity* is the number of edges of `H` divided by that of a minimum spanning tree, here `n - 1`. *Lightness* is the length of `H` divided by `MST(P)`. So the theorem bounds exactly these two numbers.
- *Steiner points* are "additional vertices in a network (via points) that are not part of the input". Their number is not limited, in the definition or in Theorem 1. In `H` it is at most twice the number of edges, since we may leave out vertices without edges.
- *Crossings.* Edges may cross, and a crossing is not a vertex. Bhore and Tóth treat it in the same way: in section 10 a spanner becomes plane only after one adds "Steiner points at all edge crossings", and this "may substantially increase the number of Steiner points". Their proof of the lower bound for the number of edges uses only the total length and the largest length of one edge, so it does not depend on this.
- *Which sets.* The conjecture names no set. We read it like this: there are sets for which no spanner attains both bounds, up to constants. The theorem says that for `d ≥ 3` every set has a spanner that attains both, with one constant `C_d`. The two grids from their proof of Theorem 1 cannot be meant. At their basic size, `n` about `ε^(-(d-1)/2)`, the complete graph without Steiner points already attains both: it has fewer than `n^2` edges, each of length at most `C`, and the tree has length about `ε^(1-d/2)`.
- *Dimension.* The conjecture names no dimension, so it is also about the plane. The theorem is about `d ≥ 3` only.

## What was known

- *Length alone.* `C ε^(-d/2) MST(P)` for `d ≥ 3` is `light-road-networks-without-logarithm`; for `d = 2` it is a theorem of Bhore and Tóth.
- *Number of edges alone.* The power `ε^(-(d-1)/2)` is known, up to logarithms of `1/ε`. H. Le and S. Solomon, *Truly optimal Euclidean spanners* (FOCS 2019, arXiv:1904.12042, version 3), Theorem 1.3 and the remark after it, have the factor `log^2(1/ε)` and write that they did not try to improve it. H.-C. Chang, J. Conroy, H. Le, L. Milenković, S. Solomon and C. Than, *Optimal Euclidean tree covers* (SoCG 2024, arXiv:2403.17754), Theorem 1.2, cover all pairs by at most `C ε^(-(d-1)/2) log(1/ε)` trees with Steiner points; the union of the trees is a spanner with one logarithm. For general `d` this is also what S. Kisfaludi-Bak and G. van Wordragen give as known, and reach in another way, in arXiv:2509.01443 (September 2025). In the plane the logarithm can be removed: in the proof of Theorem 3 of S. Bhore, S. Kisfaludi-Bak, L. Milenković, C. D. Tóth, K. Węgrzycki and S. Wong (arXiv:2602.17801, February 2026) each pair of points has its way in one of `C ε^(-1/2)` graphs with `C n` edges each. So the union of these graphs, before crossings are made into junctions, is a spanner with `C n ε^(-1/2)` edges; Table 1 of arXiv:2608.04585 (August 2026) lists this bound. The theorem of Le and Solomon is also quoted without any logarithm in every dimension (Table 1 of Bhore and Tóth; arXiv:2602.17801, section 1.2), and its authors write it both ways in arXiv:2008.10582, version 4. We have not seen its journal version (SIAM J. Comput. 54, 2025). So we do not say whether the bound for the edges alone was known without a logarithm for `d ≥ 3`.
- *Both at once, but another question.* H. Le, S. Solomon, C. Than, C. D. Tóth and T. Zhang, *Towards instance-optimal Euclidean spanners* (arXiv:2409.08227), bound the number of edges and the length together, without Steiner points, compared with the best spanners of each point set and at a slightly larger stretch.

## Why both work together

The network of `light-road-networks-without-logarithm` already has the right length. A rough count shows that it has at most `C log(1/ε)` times too many edges, if one starts from a light graph with at most `Cn` edges. Three changes remove this factor.

1. *Hops.* At a place where the points bend strongly, a pair gets no road of its own if one of its ends already has a road, in almost the same direction, to a point at most half as far. The traveller goes there first. A hop of length `r` costs `C ε r` more, and the lengths of the hops add up to less than the whole way. So each point starts roads in one direction at boundedly many sizes only, not at `log(1/ε)` of them.
2. *Weak bends are cheap for another reason.* There all pairs point in almost the same direction, so few directions occur.
3. *Lonely roads become straight.* Roads from different points merge step by step. As long as few of them share a junction, that junction is left out and the road goes straight on. The number of edges is then bounded by the number of roads, and the straight pieces are short enough.

Hops alone could use up the whole allowance for detours. So a pair in a flat place also gets a road if more than a quarter of its way would lead over strong bends.

## What is not known

- The plane. For `d = 2` the bends alone cost `ε^(-3/2)` times the tree in this construction, more than the lower bound `ε^(-1)`.
- Networks in the plane without crossings. S. Bhore and others (arXiv:2602.17801, February 2026) ask whether nearly the best length and the best number of edges can be had together there. Our edges may cross.
- The constant `C_d` is not computed.

## Attempts

* *A greedy rule or a rule with cones at all places*, without the trees of hops. In flat places without gaps, pairs can still get roads, because the direction can turn slowly over many sizes. The numbers `β` do not pay for this.
* *Hops at bends and trees elsewhere, without the count of strong bends in a tree.* Each change from tree to hop costs `ε |ab|` again, and the induction does not close.
* *Leaving out only those junctions that have one edge in and one edge out.* Ways that merge and split again spoil this count, and a factor `log log(1/ε)` stays. This was an error in an early version of the proof, found by its author before anyone else read it. The loads of section 6 repair it.
* *Straight pieces with the old angles* `θ 2^(i/4)`. They become too long for `d = 3` and `d = 4`; with `θ 2^(2i/5)` they do not.
