---
rg: 2
id: aldous-cluster-chain-relaxes-like-its-cluster-count
kind: claim
title: "Shmalo: in Aldous's aggregation-fragmentation chain the whole partition relaxes exactly as fast as the number of clusters alone, and the relaxation time tends to (beta^2+4 beta)^(-1/2)"
---

**In plain words.** `n` items form chain molecules. Every bond breaks at rate `β`; every pair of molecules joins at rate `2/n`. The number of molecules is by itself a simple walk on `1, ..., n`. One would think that the sizes of the molecules take longer to settle than their mere number. They do not: the slowest mode of the whole system is a function of the number of molecules, for every `n` and every `β`. This gives the relaxation time up to an error of order `1/n`.

**Asked by** David Aldous. The model and the question of its relaxation time `τ_2` are in [notes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag_mix.pdf) from an unposted section of the book of Aldous and Fill, linked from the open problem [Mixing times for coagulation-fragmentation processes](https://www.stat.berkeley.edu/~aldous/Research/OP/coag_frag.html) (August 2012). The notes prove

`(1-o(1)) (β^2+4β)^(-1/2) ≤ τ_2 ≤ 1/β`,

call the upper bound very crude for small `β`, and suggest the order `n^(1/2)` when `β = b/n`.

**Solved by** Yitzchak Shmalo, *Sharp relaxation, cutoff, and graph diffusion for a linear-polymer chain*, public on [GitHub](https://github.com/yspennstate/linear-polymer-relaxation) since 12 October 2026, [Zenodo](https://doi.org/10.5281/zenodo.24150186) 12 November 2026. Items 1 and 2 below are theorems of that paper. That the two gaps are equal had been stated by B. Granovsky and M. Erlihson, *On time dynamics of coagulation-fragmentation processes* (arXiv:0711.0503, section 2.3), for a larger family of processes.

**Status.** Known. The route `aldous-cluster-chain-relaxes-like-its-cluster-count-proof` is a second proof of items 1 and 2, written by an AI agent on 16 December 2026 without knowledge of Shmalo's paper. It is two months later, uses the same idea, and has a weaker constant. An earlier version of this page said that we had found no earlier answer. That was a mistake: our web searches had missed the paper. A second AI agent read our proof line by line and found no gap. No human expert has read it, and there was no computer check.

## Statement

Let `n ≥ 2` and `β > 0`. The state is a partition of `n` into clusters. Each pair of clusters merges at rate `2/n`. A cluster of size `j` has `j-1` bonds in a row, and each bond is cut at rate `β`. Let `N` be the number of clusters. It is a birth and death chain on `1, ..., n` with rates

`i → i+1`: `β(n-i)`, `i → i-1`: `i(i-1)/n`.

1. **Exact reduction (Shmalo).** The spectral gap of the chain on partitions equals the spectral gap of `N`.
2. **Value (Shmalo).** This gap `λ` satisfies `(β^2+4β)^(1/2) - 5/n ≤ λ ≤ (β^2+4β)^(1/2) + 4/n`. (Our proof gives `10/n` on both sides.)

So the relaxation time `τ_2 = 1/λ` behaves as follows.

* For fixed `β`: `τ_2 → (β^2+4β)^(-1/2)`. Aldous's lower bound is the truth.
* For `β = b/n` with `b` fixed: `τ_2 ~ ½ (n/b)^(1/2)`. The order `n^(1/2)` suggested in the notes is right, with this constant. In general the formula holds whenever `n β^(1/2) → ∞`. Shmalo also treats `β = b/n^2`.

3. **An addition: the additive kernel.** Let instead each pair of clusters of sizes `i, j` merge at rate `a(i+j)`, and let a cluster of size `j` break at total rate `φ(j-1)`, into sizes `i` and `j-i` with the reversible weights `a_i a_(j-i)`, `a_k = k^(k-1)/k!`. Then the gap lies between `min(φ+an, 2φ)` and `φ+an`. So for `an ≤ φ` it equals `φ+an`, the gap of the number of clusters. This process belongs to the family of Granovsky and Erlihson, and the value `φ+an` is theirs. What the route adds is a proof for this range that treats all starting states. We did not find it in Shmalo's paper.

## Why it is true

Aldous turns the partition into a random set of cuts on a cycle of `n` places. The cuts are exchangeable: any permutation of the places leaves their dynamics unchanged. So the functions of a set of cuts split into layers `k = 0, 1, 2, ...`, as in the Johnson scheme. Layer 0 consists of the functions of the number of cuts. Layer 1 is the slowest of the others, and this is what limits Aldous's coupling. But a function of the cluster sizes does not change when the cycle is rotated, and layer 1 contains no such function except 0. The layers from 2 on are birth and death chains with an extra killing rate, at least `2β`. Comparing them with the discrete derivative of the slowest function of `N` shows that they are never slower than `N` itself. Shmalo's proof and ours both go this way.

## Other work on this chain

* B. Granovsky and M. Erlihson (arXiv:0711.0503) study all merging rates `a(i+j)+b` with the weights that make `N` a Markov chain. They state that the gap of the process is the gap of `N`. For the gap of `N` they give, in the notation used here, `β+2/n ≤ λ ≤ β+2(n-1)/n` for the constant kernel, and exactly `φ+an` for the additive kernel.
* Zixuan He, *Square-root relaxation in the low-fragmentation polymer partition chain* ([Zenodo](https://doi.org/10.5281/zenodo.24914229), 7 December 2026): `τ_2` has order `n^(1/2)` when `β` is of order `1/n`, by a coupling. We read the abstract only.
* Yitzchak Shmalo, *Relaxation and mixing of linear polymers beyond the count process* ([Zenodo](https://doi.org/10.5281/zenodo.25174672), 14 December 2026): for `β = b/n` the mixing time from the worst start has a sharp cutoff at `(n/b)^(1/2) log(n)/4`, twice the leading time from one single molecule or from `n` single items. The cutoff of `N` is classified as `β` varies.

## What is still open

* For fixed `β`, is there a sharp cutoff from the worst start, and at which time? The mixing time is of order at most `log n`, by Aldous's coupling. We did not check whether the second paper of Shmalo covers this case.

The general question, for whole classes of rates, is `clusters-relax-fast-exactly-below-condensation`.

## Attempts

* *Improving the coupling.* Aldous asks whether the rate `β` in the coupling can become `β+μ`, with `μn` the typical number of clusters. A coupling of the cuts cannot give more than that, since it bounds all functions of the cuts, and in layer 1 the rate really is about `β+μ`. The true value `β+2μ` needs the rotation symmetry.
