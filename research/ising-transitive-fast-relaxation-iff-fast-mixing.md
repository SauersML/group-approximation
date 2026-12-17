---
rg: 2
id: ising-transitive-fast-relaxation-iff-fast-mixing
kind: claim
root: true
title: "For the Ising model on connected transitive graphs, relaxation time O(n), mixing time O(n log n) and bounded susceptibility are the same thing (Shuo Zhang, December 2026)"
---

**ANSWERED BY OTHERS, not by us.** The answer is yes. It is a theorem of Shuo Zhang, *Relaxation time and mixing time of Ising Glauber dynamics on vertex-transitive graphs*, 10 December 2026, version 1.2 of 11 December 2026: https://github.com/SRestia/lpw-q4-ising-transitive, DOI 10.5281/zenodo.25063356 for version 1.2 (10.5281/zenodo.25030288 stands for all versions together). The paper is a preprint. By its own account it has had no review by a human expert and has no Lean proof.

**The question** was asked in Levin, Peres and Wilmer, *Markov Chains and Mixing Times*: Question 6 of the open problems in the first edition (2009), Question 4 in the second (2017). The book credits it to nobody else.

## In plain words

Put a small magnet, up or down, on every vertex of a graph that looks the same from every vertex. Neighbours like to agree. Pick a vertex at random, draw its magnet anew given its neighbours, and repeat. There are two ways to say that this forgets its start quickly. One looks at the slowest mode (relaxation time), the other at the distance to equilibrium from the worst start (mixing time). For `n` independent magnets they are about `n` and `n log n`. The question is whether, on such graphs, one is of the best possible order exactly when the other is. It is, and both happen exactly when the total influence of one magnet on all others stays bounded.

## Statement

Let `μ(σ) ∝ exp(β Σ_(xy edge) σ_x σ_y)` on `{-1,1}^V` with `β >= 0`. Let `t_rel` and `t_mix = t_mix(1/4)` belong to the chain that redraws one uniformly random spin per step. Let `χ = Σ_y E[σ_x σ_y]` be the susceptibility.

**Theorem (Zhang).** Let `G_j` be finite connected vertex-transitive graphs with `n_j -> ∞` vertices, and `β_j >= 0`. Degrees and temperatures may change with `j` in any way. The following are equivalent:

1. `t_rel = O(n_j)`;
2. `t_mix = O(n_j log n_j)`;
3. the susceptibilities `χ_j` are bounded.

**Lower bound (Zhang).** If `χ_j` and `1 + β_j deg(G_j)` are `n_j^(o(1))`, then `t_mix >= (1/4 - o(1)) (log(2χ_j)/log 9) n_j log n_j`.

"Of order" is the same as `O` here: `t_rel >= n` always, and `t_mix >= c n log n` on every graph by a theorem of Ding and Peres.

DERIVATION
ising-transitive-fast-relaxation-iff-fast-mixing-via-zhang

## Two remarks on the assumptions

- **Graphs that are not connected.** The book does not say "connected". For `N` copies of a connected graph, "2 implies 1" is shown in section 3.1 of the companion preprint named below. "1 implies 2" follows with the same tools: let `m >= 2` be the number of vertices of one copy, `d` the degree, and `t_rel <= C n`. If `m` is large in terms of `C`, then `χ <= C` bounds `β d`, as in the connected case. If `m` is small, test the gap on the indicator of "all plus in one copy": it gives `1 + e^(2βd) <= 2mC`, so `β d` is bounded again. The upper bounds of the paper hold for every finite graph with bounded `χ` and `β d`. So 1 and 2 are equivalent on all finite transitive graphs. Condition 3 is not: for many copies of one edge and `β -> ∞` the susceptibility stays below 2, but `t_rel/n -> ∞`.
- **Transitivity is needed.** Take isolated vertices and one single edge, with `β` such that the edge alone relaxes in time `log n` (each spin redrawn at rate 1). Then `t_mix = O(n log n)`, but `t_rel` is `n log n`.

## Who did what

- **Known before.** The two-dimensional torus, as the book says. For graphs of bounded degree, "1 implies 2" under stronger assumptions: spectral independence (Anari, Liu, Oveis Gharan; Chen, Liu, Vigoda; Chen, Štefankovič, Vigoda). The paper describes this in its section 1.5 and says that its own proof of "1 implies 2" is close to known results.
- **The main step**, "2 implies 1", is Zhang's paper. It names the AI systems that did the mathematics under Zhang's direction: Claude (Anthropic) for the upper bounds and the reduction, GPT-6.2 Astra (OpenAI) for the lower bound, Gemini (Google) for reviews.
- **A companion preprint**, *Cutoff for fast-mixing Ising heat-bath dynamics on vertex-transitive graphs*, https://github.com/SRestia/peres-cutoff-ising-transitive, 11 December 2026, announces a proof of a conjecture of Levin, Luczak and Peres: mixing in time `O(n log n)` implies cutoff on transitive graphs. We read only its introduction and parts of section 3, and do not vouch for it.

## Status

One AI agent (16 December 2026) read the whole paper, version 1.2, and checked the proof step by step. It found no error; the route page says what was checked. The remark on graphs that are not connected has had no second reader. Three web searches found no other answer and no published review.

## What is still open around it

The lower bound grows like `log χ`, the upper bound like an exponential of `χ`. For product-like systems one expects `t_mix` to be about `t_rel log n`. *Is `t_mix >= c χ n log n` on transitive graphs as long as `χ = n^(o(1))`?* The paper says that its factor `log χ` is not expected to be best possible. We have not searched for this question.

## Attempts

- 16 December 2026: closed after the literature check and the reading. No road of our own was tried.
