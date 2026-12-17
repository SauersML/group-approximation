---
rg: 2
id: aldous-cluster-chain-relaxes-like-its-cluster-count
kind: claim
title: "In Aldous's aggregation-fragmentation chain the whole partition relaxes exactly as fast as the number of clusters alone, and the relaxation time tends to (beta^2+4 beta)^(-1/2)"
---

**In plain words.** `n` items form chain molecules. Every bond breaks at rate `β`; every pair of molecules joins at rate `2/n`. The number of molecules is by itself a simple walk on `1, ..., n`. One would think that the sizes of the molecules take longer to settle than their mere number. They do not: the slowest mode of the whole system is a function of the number of molecules, for every `n` and every `β`. This gives the relaxation time up to an error of order `1/n`.

**Asked by** David Aldous. The model and the question of its relaxation time `τ_2` are in [notes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf) from an unposted section of the book of Aldous and Fill, linked from his open problem [Mixing times for coagulation-fragmentation processes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html) (August 2012). He proves

`(1-o(1)) (β^2+4β)^(-1/2) ≤ τ_2 ≤ 1/β`,

calls his upper bound very crude for small `β`, and suggests the order `n^(1/2)` when `β = b/n`.

**Status.** Proved in `aldous-cluster-chain-relaxes-like-its-cluster-count-proof`. The proof was written by an AI agent. A second AI agent read it line by line and found no gap. No human expert has read it, and there was no computer check. We found no earlier answer in thirteen web searches on 16 December 2026; arXiv itself could not be searched that night.

## Statement

Let `n ≥ 2` and `β > 0`. The state is a partition of `n` into clusters. Each pair of clusters merges at rate `2/n`. A cluster of size `j` has `j-1` bonds in a row, and each bond is cut at rate `β`. Let `N` be the number of clusters. It is a birth and death chain on `1, ..., n` with rates

`i → i+1`: `β(n-i)`, `i → i-1`: `i(i-1)/n`.

1. **Exact reduction.** The spectral gap of the chain on partitions equals the spectral gap of `N`.
2. **Value.** This gap `λ` satisfies `|λ - (β^2+4β)^(1/2)| ≤ 10/n`.

So the relaxation time `τ_2 = 1/λ` behaves as follows.

* For fixed `β`: `τ_2 → (β^2+4β)^(-1/2)`. Aldous's lower bound is the truth.
* For `β = b/n` with `b` fixed: `τ_2 ~ ½ (n/b)^(1/2)`. The order `n^(1/2)` he suggests is right, with this constant. In general the formula holds whenever `n β^(1/2) → ∞`.

3. **A second model.** Let instead each pair of clusters of sizes `i, j` merge at rate `a(i+j)`, and let a cluster of size `j` break at total rate `φ(j-1)`, into sizes `i` and `j-i` with the reversible weights `a_i a_(j-i)`, `a_k = k^(k-1)/k!`. Then the gap lies between `min(φ+an, 2φ)` and `φ+an`. So it equals `φ+an`, the gap of the number of clusters, if `an ≤ φ`.

## Why it is true

Aldous turns the partition into a random set of cuts on a cycle of `n` places. The cuts are exchangeable: any permutation of the places leaves their dynamics unchanged. So the functions of a set of cuts split into layers `k = 0, 1, 2, ...`, as in the Johnson scheme. Layer 0 consists of the functions of the number of cuts. Layer 1 is the slowest of the others, and this is what limits Aldous's coupling. But a function of the cluster sizes does not change when the cycle is rotated, and layer 1 contains no such function except 0. The layers from 2 on are birth and death chains with an extra killing rate, at least `2β`. Comparing them with the discrete derivative of the slowest function of `N` shows that they are never slower than `N` itself. The comparison is tight as `β → 0`.

## What was known before

* Aldous: the two bounds above, the representation by cuts, and the two chains.
* B. Granovsky and M. Erlihson, *On time dynamics of coagulation-fragmentation processes* (arXiv:0711.0503) study all kernels `a(i+j)+b` with the weights that make `N` a Markov chain. They show that if the starting law is Gibbs given `N`, it stays so, and everything is then governed by `N`. For the gap of `N` they give, in the notation used here, `β+2/n ≤ λ ≤ β+2(n-1)/n` for constant kernel, and exactly `φ+an` for the additive kernel. Item 1 is about all starting states.

## What is still open

1. For the additive kernel with `an > φ`: is the gap of the partition chain still `φ+an`? The first cases `n = 2, 3` are trivial, since `N` then determines the partition.
2. For the mixed kernel `a(i+j)+b` with `a, b > 0`: is the gap again that of `N`?
3. Is there a sharp cutoff, and at which time? For fixed `β` the mixing time is of order at most `log n`.

The general theorem, for whole classes of rates, is `clusters-relax-fast-exactly-below-condensation`.

## Attempts

* *Improving the coupling.* Aldous asks whether the rate `β` in his coupling can become `β+μ`, with `μn` the typical number of clusters. A coupling cannot give more than that, since it bounds all functions of the cuts, and in layer 1 the rate really is about `β+μ`. The true value `β+2μ` needs the rotation symmetry.
