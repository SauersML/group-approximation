---
rg: 2
id: flow-small-bond-discharging-proof
kind: route
title: Discharge from large to small vertices in every quotient, then apply the partition criterion
target: flow-small-bond-discharging
requires: [flow-interval-boundaries-from-trees]
---
By `flow-interval-boundaries-from-trees` it suffices to check, for G, that L|δ(S)| ≥ q − 1 for all cuts, which is given since L|δ(S)| ≥ q, and that

(∗) L·e(P) ≥ q(|P| − 1) − 2 for every partition P of V(G).

If a part induces a disconnected subgraph, splitting it into its components keeps e(P) and increases the right side, so it is enough to prove (∗) for partitions into connected parts. We do this by induction on r = |P|; for r = 1 it is trivial. Let Q = G/P with loops deleted: a connected loopless multigraph with r ≥ 2 vertices, whose vertex degrees are d(v).

**Bonds.** Every cut of Q is a cut of G with the same edges. A bond of Q has connected shores in Q, and since parts are connected its shores are connected in G, so it is a bond of G. A cut is a disjoint union of bonds, each with at least q/L = c/2 edges, so a cut with fewer than c edges is a bond.

**A low vertex with one neighbour.** Call v low if d(v) < c. Suppose a low v has only one neighbour w in Q. Merge v and w to get a partition P' into r − 1 connected parts, with e(P) = e(P') + d(v). By induction, and L·d(v) ≥ q,
L·e(P) ≥ q(r − 2) − 2 + q = q(r − 1) − 2.
So assume every low vertex has at least two neighbours. If there is a low vertex then r ≥ 3.

**Comparison.** Let v be low, B = δ(v), a bond of G, and let e ∈ B join v to w. The cut δ(w) contains e; let B' ⊆ δ(w) be a bond of Q containing e. If B' = B then all edges at v would go to w, which is excluded. So B' is a bond of G different from B that contains e, and μ_B(e) ≤ |B'| ≤ d(w).

**Discharging.** Give each vertex charge d(v). Each vertex w with d(w) > c sends 1 − c/d(w) along each of its edges. It keeps at least c. A low vertex v receives (1 − c/d(w))⁺ along each edge e = vw, so by the comparison it ends with at least
|B| + Σ_{e∈B}(1 − c/μ_B(e))⁺ ≥ c − s(B).
A vertex with d(v) = c ends with at least c. Charge is conserved. The low vertices are pairwise disjoint vertex sets of G whose boundaries are bonds with fewer than c edges, so by hypothesis
2e(P) = Σ d(v) ≥ cr − Σ_{v low} s(δ(v)) ≥ cr − c − 4/L.
Multiply by L/2 and use Lc = 2q: L·e(P) ≥ qr − q − 2. This is (∗). ∎
