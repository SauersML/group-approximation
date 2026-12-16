---
rg: 2
id: flow-interval-boundaries-from-trees-proof
kind: route
title: Weighted nearest-point argument in the cycle space, rounding, and parity of cut charges
target: flow-interval-boundaries-from-trees
requires: []
---
The argument is Jafari's (arXiv 2610.07034v2, Sections 2 and 4), written out in full.

**Reduction to L = 1.** Replace each edge by L parallel copies and β by β − Da. A solution x with values in {0,1} on the copies gives y_e = a_e + (sum of x over the copies of e). Conditions 1 and 2 become the conditions for L = 1. Loops may be given value 0 and are discarded. So let G be loopless, with |δ(S)| ≥ q − 1 for all cuts and *deficit* d(P) := q(|P| − 1) − e(P) ≤ 2 for all partitions. Say that G has property B if every boundary modulo q equals Dx for some x ∈ {0,1}^E. A one-vertex graph has B. Below, G is connected with n ≥ 2 vertices, m edges, g = m − n + 1.

**Step 1 (rank).** Let U be an E × g real matrix whose columns form a basis of ker D. For X ⊆ E let r(X) be the rank of the rows in X. The kernel of the restriction ker D → R^X is the cycle space of G − X, of dimension m − |X| − n + c(G − X), where c counts components. Hence r(X) = |X| − c(G − X) + 1.
Put τ = min e(P)/(|P| − 1) over partitions with at least two parts. If c(G − X) ≥ 2, the partition into components of G − X has all crossing edges in X, so |X| ≥ τ(c(G − X) − 1). If c(G − X) = 1 then r(X) = |X|. Therefore, with α = 1 − 1/τ, and τ ≥ 1 because G is connected, r(X) ≥ α|X| for all X ⊆ E.

**Step 2 (weights).** *For 0 < ε < 1 there are weights w_e > 0 such that ℓ_e := w_e u_e^T (U^T W U)^{-1} u_e ≥ (1 − ε)α for all e, where u_e is row e of U and W = diag(w).*
If g = 0 then r = 0, so α = 0 and ℓ = 0 works; if α = 0 any weights work. Otherwise minimise F(t) = log det(U^T diag(e^{t_e}) U) − (1 − ε)α Σ t_e over t ∈ [0,∞)^E. Order the edges so that t_1 ≥ … ≥ t_m ≥ 0, put t_{m+1} = 0, and choose a row basis B greedily in this order, so |B ∩ {1..i}| = r({1..i}). Keeping only the term of B in the Cauchy–Binet expansion and summing by parts,
F(t) ≥ C + Σ_i (t_i − t_{i+1})(r({1..i}) − (1 − ε)α i) ≥ C + εα Σ_i t_i,
where C is the least logarithm of a nonzero squared basis determinant. So F attains its minimum. There ∂F/∂t_e = ℓ_e − (1 − ε)α is 0 if t_e > 0 and at least 0 if t_e = 0.

**Step 3 (nearest point).** *For every v ∈ R^E there is z ∈ [α/2, 1 − α/2]^E with Dz − Dv ∈ Z^V.*
Fix weights as in Step 2 and minimise Φ(x,k) = Σ w_e ρ_e², ρ = k + ½·1 − v − Ux, over x ∈ R^g and k ∈ Z^E. The minimum exists: a bound on Φ bounds ρ and hence Dρ, and Dρ = D(k + ½·1 − v) lies in a translate of a subgroup of Z^V, so only finitely many affine spaces {ρ : Dρ fixed} occur below a given value. For fixed k, varying x runs through the whole of one such space, because the image of U is ker D, and the positive definite quadratic form has a minimum on it. Minimising over x for fixed k gives h^T Q h with h = k + ½·1 − v and Q = W − WU(U^T W U)^{-1}U^T W; at a minimising pair Qh = Wρ, and Q_ee = w_e(1 − ℓ_e). Replacing k by k ± 1_e and minimising again changes the value by ±2w_eρ_e + w_e(1 − ℓ_e), which must be nonnegative. So |ρ_e| ≤ (1 − ℓ_e)/2 ≤ (1 − (1 − ε)α)/2. Put z = v + Ux − k = ½·1 − ρ. Then Dz − Dv = −Dk ∈ Z^V and |z_e − ½| ≤ (1 − (1 − ε)α)/2. Let ε → 0 along a convergent subsequence in the cube; Z^V is closed, so the limit works.

**Step 4 (rounding).** *If x ∈ [0,1]^E and Dx ∈ Z^V, there is y ∈ {0,1}^E with Dy = Dx.* The edges with non-integral value form a subgraph without vertices of degree one. If it is nonempty it contains a cycle (possibly two parallel edges). Add a multiple of the signed cycle vector until a value first becomes 0 or 1. Repeat.

**Step 5 (parity).** *Let M be the largest cut size. If (q/τ − 1)M < 2 then G has B.*
Take integer representatives of β with sum 0 and v with qDv = β − (1 − q)D1/2, possible since the right side has sum zero and G is connected. Take z from Step 3 and put f = qz + ((1 − q)/2)·1. Then Df ∈ β + qZ^V and |f_e − ½| = q|z_e − ½| ≤ q/(2τ). Put u = 1 − 2f and η = Du = D1 − 2Df. So η is integral, η_v ≡ deg(v) (mod 2), hence η(S) ≡ |δ(S)| (mod 2), and |η(S)| ≤ (q/τ)|δ(S)|. If |η(S)| > |δ(S)| then |η(S)| ≥ |δ(S)| + 2, so (q/τ − 1)|δ(S)| ≥ 2, contrary to assumption. Thus |η(S)| ≤ |δ(S)| for all S, and max-flow min-cut (capacity one each way on every edge) gives u' ∈ [−1,1]^E with Du' = η. Now f' = (1 − u')/2 ∈ [0,1]^E has Df' = Df, and Step 4 makes it 0–1.
In particular, if every deficit is at most 0 then τ ≥ q and G has B.

**Lifting.** Let P be a partition whose quotient G/P (loops deleted) and all of whose induced blocks G[X], X ∈ P, have B. Then G has B: solve on G/P with the summed boundary, subtract the contributions of the crossing edges, and solve the remaining boundary in each block; it has sum zero there. Also, refining one block X by a partition R of X changes the deficit by q(|R| − 1) − e_{G[X]}(R).

**Step 6 (deficit at most 1).** *If every d(P) ≤ 1 then G has B.* No cut hypothesis is needed. A one-vertex graph has B. Otherwise |δ(S)| ≥ q − 1 ≥ 1 for all cuts, so G is connected. If all deficits are ≤ 0, use Step 5. Otherwise choose P with d(P) = 1 and the fewest parts, r ≥ 2. By the refinement formula every block has all deficits ≤ 0, so has B. The quotient Q has m_Q = q(r − 1) − 1 edges, and by the choice of r every partition of Q with between 2 and r − 1 parts has deficit ≤ 0, so ratio at least q. Hence τ(Q) = m_Q/(r − 1), and (q/τ(Q) − 1)M(Q) ≤ (q(r − 1)/m_Q − 1)m_Q = 1. Step 5 gives B for Q. Lift.

**Step 7 (deficit at most 2).** If every deficit is ≤ 1, use Step 6. Otherwise choose P with d(P) = 2 and the fewest parts, r; here r ≥ 2 because the one-part partition has deficit 0. Blocks have all deficits ≤ 0, so have B. The quotient Q has m_Q = q(r − 1) − 2 edges, its cuts have size ≥ q − 1, so r ≠ 2 and r ≥ 3; and every partition of Q with fewer than r parts has deficit ≤ 1.
*(a)* Suppose some partition R of Q with 2 ≤ |R| < r has deficit 1. Refining a block of R gives total deficit ≤ 2, so all deficits inside blocks of R are ≤ 1. Partitions of Q/R are partitions of Q with fewer than r parts, so have deficit ≤ 1. By Step 6 the blocks and Q/R have B, hence so does Q.
*(b)* Otherwise every partition of Q with 2 to r − 1 parts has deficit ≤ 0. Then τ(Q) = m_Q/(r − 1) and q/τ(Q) = 1 + 2/m_Q. The hypothesis of Step 5 may fail with equality, but its construction of f, u and η applies to Q. If some |η(S)| > |δ(S)|, then |δ(S)| + 2 ≤ |η(S)| ≤ (1 + 2/m_Q)|δ(S)| ≤ |δ(S)| + 2, so |δ(S)| = m_Q, every edge of Q crosses the cut, and every current u_e has absolute value 1 + 2/m_Q and the same direction across it. So at each vertex |η_v| = (1 + 2/m_Q)deg(v), and parity makes 2deg(v)/m_Q an even integer. Since 0 < deg(v) ≤ m_Q, every degree equals m_Q, so the degree sum 2m_Q gives r = 2, a contradiction. So |η(S)| ≤ |δ(S)| for all S, and the last part of Step 5 shows that Q has B.
In both cases lift from Q and the blocks to G. ∎
