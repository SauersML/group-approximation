---
rg: 2
id: flow-interval-boundaries-from-trees
kind: claim
title: Intervals of width L realise every boundary modulo q when each partition into r parts has at least (q(r-1)-2)/L crossing edges and each cut has at least (q-1)/L
---
**Setting.** G is a finite graph, loops and parallel edges allowed, with a fixed reference orientation and incidence matrix D (+1 at the tail, −1 at the head, zero column for a loop). A *boundary modulo q* is a map β: V → Z_q with Σβ = 0. For a partition P of V, e(P) is the number of edges joining different parts and |P| the number of parts.

**Statement.** Let q ≥ 2 and L ≥ 1 be integers. Suppose

1. L·|δ(S)| ≥ q − 1 for every nonempty proper S ⊂ V, and
2. L·e(P) ≥ q(|P| − 1) − 2 for every partition P of V.

Then for every choice of integers (a_e) and every boundary β modulo q there is y ∈ Z^E with a_e ≤ y_e ≤ a_e + L for all e and Dy ≡ β (mod q).

**Special cases.** Let q ≥ 3 and suppose 1 and 2 hold with L = q − 2. With a_e = 1 all values are in {1, …, q − 1}, so G is Z_q-connected. For β = 0 this is a nowhere-zero Z_q-flow, and by Tutte's theorem G then has a nowhere-zero integer q-flow (directly: y/q has integral boundary, so Step 4 of the proof gives t ∈ {0,1}^E with Dt = D(y/q), and y − qt is such a flow). With q = 3 and L = 1, three edge-disjoint spanning trees suffice for Z_3-connectivity.

**Source.** Amir Jafari, *Tree packing and the graphic Additive Base Conjecture*, https://arxiv.org/abs/2610.07034v2 , Corollary 13 (constant width). The approximation step comes from Alon, Bucić and Davies, https://arxiv.org/abs/2609.36220 . The later version v4 is retitled *The Modular Nash–Williams Theorem* and keeps the case without the allowance of 2 as Theorems 8 and 12. These are recent preprints, so the route gives a complete proof. It uses only linear algebra, the rank formula for the cycle space and max-flow min-cut.
