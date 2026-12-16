---
rg: 2
id: flow-small-bond-discharging
kind: claim
title: Boundaries modulo q are realisable in intervals of width L when every small bond is compensated by the larger bonds through its edges
---
**Definitions.** A *bond* is a minimal nonempty edge cut. For a bond B and e ∈ B let μ_B(e) be the smallest size of a bond different from B that contains e, and μ_B(e) = ∞ if there is none. Write t⁺ = max(t, 0) and 1/∞ = 0.

**Statement.** Let q ≥ 2 and L ≥ 1 be integers and c = 2q/L. Let G be a finite connected graph all of whose cuts have at least q/L edges. For each bond B with |B| < c define its shortfall

s(B) = ( c − |B| − Σ_{e∈B} (1 − c/μ_B(e))⁺ )⁺.

Suppose that Σ_i s(δ(X_i)) ≤ c + 4/L for every family of pairwise disjoint vertex sets X_1, …, X_k whose boundaries δ(X_i) are bonds with fewer than c edges. Then for all integers (a_e) and every boundary β modulo q there is an integer vector y with a_e ≤ y_e ≤ a_e + L and Dy ≡ β (mod q).

**A simpler, stronger hypothesis that also suffices.** It is enough that the shortfalls of all bonds with fewer than c edges have sum at most c + 4/L. Indeed, in a connected graph two disjoint sets have the same boundary only if they are complementary, and then k = 2 and the sum is 2s(B) ≤ 2(c − |B|) ≤ c.

**Meaning.** Tree packing alone needs average degree about c in every quotient. The theorem says that small bonds do no harm when each is surrounded by large ones, however many small bonds there are.

**Cases used.** (q, L) = (5, 3), c = 10/3: 5-flows. (q, L) = (3, 1), c = 6: 3-flows and Z_3-connectivity.

**Limits.** The condition fails for every cubic graph with many vertices when (q, L) = (5, 3) and for every large 5-regular graph when (q, L) = (3, 1). For (q, L) = (3, 1) the tree-packing count itself gives out just below the compensation threshold: a bipartite graph with 7k vertices of degree 5 and 5k of degree 7 has 35k edges, fewer than the 3(12k − 1) − 2 needed as soon as k ≥ 6.
