---
rg: 2
id: random-cluster-interfaces-converge-to-sle
kind: claim
title: "For 1 <= q <= 4 the interface of the critical random-cluster model on the square lattice converges to a chordal SLE, and all its loops together to the nested CLE (OpenAI)"
---

**ESTABLISHED (literature import)** by `random-cluster-interfaces-converge-to-sle-citation`. The result is OpenAI's, not ours.

Fix a real number `q` with `1 <= q <= 4` and put

    p = sqrt(q) / (1 + sqrt(q)),        kappa = 4 pi / arccos(-sqrt(q)/2),

so that `kappa` goes from 6 at `q = 1` down to 4 at `q = 4`. On a finite graph the random-cluster model gives a set `A` of open edges a probability proportional to `p^|A| (1-p)^(number of closed edges) q^(number of components)`; for a wired part of the boundary its vertices count as connected.

**Theorem 1.** Let `D` be a bounded domain in the plane whose boundary is a Jordan curve, with two different marked boundary points `a, b`, and let `D_n` be domains bounded by simple closed polygons of the square lattice of mesh tending to 0 whose marked boundary curves converge uniformly to that of `D`. Take the model on `D_n` with one boundary arc between the marked points wired and the other one free. The interface between the wired cluster and
the dual cluster of the free arc converges in law to chordal `SLE(kappa)` from `a` to `b` in `D`, for the uniform distance of curves up to change of parameter.

**Theorem 2.** The collection of all interface loops of the model on the whole lattice (limit of boxes with free boundary) converges in law, as the mesh tends to 0, to the nested whole-plane `CLE(kappa)`.

**Bond percolation (`q = 1`).** Let every edge in `D_n` be open with probability 1/2, and let `a, b, c, d` be four different boundary points in counterclockwise order. The probability of an open path from the arc `ab` to the arc `cd` tends to the value of Cardy's formula: the integral of `(t(1-t))^(-2/3)` from 0 to `x` divided by the integral from 0 to 1, where a conformal map of `D` to the upper half-plane sends `a, c, d` to `0, 1, infinity` and `b` to `x`.

**What it does not say.** The theorem is about the square lattice at the critical parameter `p`. No rate of convergence and no uniformity in `q` is claimed.

Source: OpenAI, *Conformal Limits of Critical Square-Lattice Random-Cluster Interfaces*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Conformal-Limits-of-Critical-Square-Lattice-Random-Cluster-Interfaces-October-5-2026
