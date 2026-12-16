---
rg: 2
id: flow-five-flow-sparse-three-bonds-proof
kind: route
title: Modulus five and width three in the discharging theorem, after contracting 2-edge cuts
target: flow-five-flow-sparse-three-bonds
requires: [flow-small-bond-discharging]
---
**3-edge-connected case.** Apply `flow-small-bond-discharging` with q = 5, L = 3, c = 10/3, a_e = 1; a one-vertex graph is trivial. Cuts have at least 3 ≥ 5/3 edges. The bonds with fewer than 10/3 edges are the 3-edge bonds B, for which c − |B| = 1/3. If B is not crowded, at least two of its edges e have μ_B(e) ≥ 4, and each contributes 1 − 10/(3μ_B(e)) ≥ 1/6, so s(B) = 0. If B is crowded, s(B) ≤ 1/3. In a family of disjoint sets bounded by 3-edge bonds at most fourteen have a crowded boundary, so the sum of the shortfalls is at most 14/3 = c + 4/L. So every boundary modulo 5 is realised by values in {1, 2, 3, 4}. For the zero boundary this is a nowhere-zero Z_5-flow, which by Tutte's theorem gives a nowhere-zero integer 5-flow.

**General case.** Give loops the value 1. Induct on the number of edges of G. If G has no 2-edge cut it is 3-edge-connected or has one vertex. Otherwise let {e, h} be a 2-edge cut and contract e. Bonds of G/e are exactly the bonds of G that avoid e. So G/e is bridgeless, its 3-edge bonds are 3-edge bonds of G, and a bond crowded in G/e is crowded in G. Disjoint vertex sets of G/e lift to disjoint vertex sets of G with the same boundaries, so the hypothesis passes to G/e. By induction G/e has a nowhere-zero 5-flow (if h has become a loop, give it the value 1). Give e the unique value that restores conservation at its two ends; it exists because the two imbalances sum to zero. Conservation across the cut {e, h} gives |f(e)| = |f(h)| ∈ {1, 2, 3, 4}. ∎
