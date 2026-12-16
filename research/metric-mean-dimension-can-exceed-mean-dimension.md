---
rg: 2
id: metric-mean-dimension-can-exceed-mean-dimension
kind: claim
title: "Some subshift of [0,1]^Z has mean dimension zero, but every compatible metric gives it metric mean dimension at least one (Li and Shi)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Xianqiang Li and Ruxi Shi, [*Mean dimension, optimal metrics, and small-entropy factors*](https://arxiv.org/abs/2612.24062), arXiv 2612.24062v1, 15 December 2026, Theorems A, B and C and Corollary 1.4.

**Statement.** For a homeomorphism `T` of a compact metrizable space `X` let `m(X, T)` be the infimum of the lower metric mean dimension over all compatible metrics.
1. One compatible metric attains `m(X, T)`, and for this metric the lower and the upper metric mean dimension agree.
2. `m(X, T) = 0` if and only if `(X, T)` is an inverse limit of systems of finite topological entropy.
3. There is a subshift of `[0,1]^Z` with dense periodic points, with mean dimension 0 and with `m = 1`. Every nontrivial factor of it has mean dimension 0 and infinite topological entropy.
4. Let `X → Y` be a factor map and let `X` have finite entropy. Then every number between the entropies of `Y` and `X` is the entropy of a factor of `X` that lies over `Y`.

**The question it answers.** Part 3 answers two questions discussed by Lindenstrauss and Tsukamoto with no: mean dimension is not the least metric mean dimension in general. It also refutes a conjecture of Jin and Qiao.

**What it gives us.** Mean dimension zero does not mean that a system is an inverse limit of systems of finite entropy. For systems with the marker property it does, as the paper recalls. The equality of the radius of comparison with half the mean dimension (`stw99-problem-xxxvi-phillips-toms`) concerns minimal systems and is not affected.
