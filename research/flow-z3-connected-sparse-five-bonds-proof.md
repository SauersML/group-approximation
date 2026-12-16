---
rg: 2
id: flow-z3-connected-sparse-five-bonds-proof
kind: route
title: Modulus three and width one in the discharging theorem
target: flow-z3-connected-sparse-five-bonds
requires: [flow-small-bond-discharging]
---
Apply `flow-small-bond-discharging` with q = 3, L = 1, c = 6. Cuts have at least 5 ≥ 3 edges. The bonds with fewer than 6 edges are the 5-edge bonds B, with c − |B| = 1. If B is not crowded, at least four of its edges e have μ_B(e) ≥ 8, and each contributes 1 − 6/μ_B(e) ≥ 1/4, so s(B) = 0. If B is crowded, s(B) ≤ 1. In a family of disjoint sets bounded by 5-edge bonds at most ten have a crowded boundary, so the sum of the shortfalls is at most 10 = c + 4/L.

So for every (a_e) and every boundary γ modulo 3 there is x with x_e ∈ {a_e, a_e + 1} and Dx ≡ γ. Take a_e = 1 for all e, so the values are 1 and 2 ≡ −1. Reversing the edges with value 2 gives an orientation with net outdegree γ modulo 3 at every vertex. With γ = 0 this is a modulo-3 orientation, equivalently a nowhere-zero 3-flow. A one-vertex graph is trivial. ∎
