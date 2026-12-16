---
rg: 2
id: even-paintings-exist-only-for-free-generators-proof
kind: route
title: Small errors give bounded eigenfunctions on the critical ellipse, and a relation leads two routes of different length to one edge
target: even-paintings-exist-only-for-free-generators
requires: []
---
Notation as on the claim page. "Reduced" always means reduced in the free group on the letters S. The *sup norm* is the norm on bounded functions; A has sup norm 2k = q + 1. Everything commutes with translations of G from the left.

**Counting routes.** Let F_n = B_n f, for n ≥ 0. Then F_0 = f, F_1 = f + Af, and

(1) A F_n = F_{n+1} + q F_{n−1} for n ≥ 1.

Indeed, let S_n f be the sum over the reduced words of length n. Then A S_n = S_{n+1} + qS_{n−1} for n ≥ 2, A S_1 = S_2 + (q + 1)S_0 and A S_0 = S_1. Add these up.

## Theorem A

**1 ⇒ 2.** The Cayley graph is the (q + 1)-regular tree, and q is odd. Choose an end ξ. Every vertex x has one neighbour x_1 towards ξ, its parent, and q children. Write x_0 = x, and x_{j+1} for the parent of x_j. Give the vertices on one ray to ξ any colours, and paint downwards such that the children of a vertex of colour c have the sum −c. (Since q ≥ 3, both colours occur among the children, so this fits with the colours on the ray.) Let L_i(x) be the sum over the i-th generation below x, with L_0(x) = f(x) and L_{−1} = 0. By induction L_i(x) = (−1)ⁱf(x), so L_i + L_{i−1} = 0 for i ≥ 1.

The ball of radius n round x consists of the descendants of x_j in the generations 0, …, n − j, without those that are equal to x_{j−1} or below it, for j = 0, …, n. So its sum is

Σ_{j=0}^{n} Σ_{i ≤ n−j} L_i(x_j) − Σ_{j=0}^{n−1} Σ_{i ≤ n−j−2} L_i(x_j) = Σ_{j=0}^{n} (L_{n−j}(x_j) + L_{n−j−1}(x_j)) = f(x_n).

*Even q.* In the (q + 1)-regular tree with q even paint such that the children of every vertex have the sum 0. Then L_i = 0 for i ≥ 1, and the same formula gives f(x_n) + f(x_{n−1}) for n ≥ 1.

**2 ⇒ 3** is clear.

**3 ⇒ 4.** Let 1 < ρ < √q, and let f ≠ 0 be bounded with error rate below ρ. Then sup |F_n| ≤ Cρⁿ. For |z| < 1/ρ put M(z) = z(1 + z)⁻¹ Σ_{n≥0} F_n zⁿ. This is an analytic function of z whose values are bounded functions on G. By (1) and F_1 = f + Af

(2) (1/z + qz − A) M(z) = f for 0 < |z| < 1/ρ.

If ρ/q < |z| < 1/ρ, then 1/(qz) lies in the same ring, and z and 1/(qz) give the same number 1/z + qz. So E_z = M(z) − M(1/(qz)) satisfies

AE_z = (1/z + qz) E_z.

E_z is analytic in z. If it were 0 on the whole ring, then M(z) for |z| < 1/ρ and M(1/(qz)) for |z| > ρ/q would together be a bounded entire function that tends to M(0) = 0 at infinity. So M = 0, and f = 0 by (2). Hence E_z ≠ 0 except for isolated z. Write t = 1/z. The spectrum is closed, so it contains t + q/t for all t with ρ ≤ |t| ≤ q/ρ. By 3 this holds for every ρ > 1, so the spectrum contains t + q/t for all |t| = 1.

**The ellipse.** For 0 < |z| < 1/q the series z(1 − z²)⁻¹ Σ zⁿS_n converges in the sup norm and is the inverse of 1/z + qz − A. The numbers 1/z + qz with 0 < |z| < 1/q are exactly the points outside of the filled ellipse with the boundary {t + q/t : |t| = 1}. So the spectrum lies in the filled ellipse.

**4 ⇒ 1.** Let |t| = 1, t² ≠ 1, and let λ = t + q/t be in the spectrum. Suppose that G has a relation.

*An eigenfunction.* λ is a boundary point of the spectrum, by the last paragraph. So it is an approximate eigenvalue: there are bounded E_j with sup norm 1 and AE_j − λE_j → 0 in the sup norm. Translate such that |E_j(1)| > 1/2. The values at each element lie in a compact set, so a subsequence (or a subnet, if you prefer) converges pointwise to a bounded E ≠ 0 with AE = λE.

*Edges.* An *edge* is a pair e = (g, s) with s ∈ S^{±1}, a letter; it leads from g to gs. The next edges are the q edges (gs, s′) with s′ ≠ s⁻¹ as letters. Put φ(g, s) = E(gs) − (t/q)E(g). The sum of φ over the next edges is

λE(gs) − E(g) − q(t/q)E(gs) = (q/t)E(gs) − E(g) = (q/t)φ(g, s).

So φ(e) is t times the mean of φ over the q next edges. If φ were 0, then E(gs) = (t/q)E(g) for all g and s, so E(g) = (t/q)²E(g) and E = 0. So φ ≠ 0.

*The maximum.* Choose edges (g_j, l) with a fixed letter l on which |φ| tends to its supremum, translate g_j to 1 and take a pointwise limit of the functions E(g_j ·). It has again AE = λE, and now |φ| has its maximum, which is not 0, at e = (1, l). A mean of q numbers of absolute value at most |φ(e)| has this absolute value only if they are all equal. So φ has the value t⁻¹φ(e) on all next edges, and there |φ| is maximal again. By induction: *if a reduced word begins with l and has m letters, then the last edge of its route from 1 has the value t^{1−m}φ(e).*

*The relation.* Let r = r_1…r_L, L ≥ 1, be a cyclically reduced word with r = 1 in G. There are 2k ≥ 4 letters. So there is a letter x different from l⁻¹, r_1⁻¹ and r_L.

- Choose a letter y different from x and l⁻¹. The words l·x r x⁻¹·y and l·y are reduced. Their last edges are the same edge (l, y), because x r x⁻¹ = 1 in G. The lengths are L + 4 and 2. So t^{L+2} = 1.
- Choose a letter y different from x⁻¹ and r_L⁻¹. The words l·x r·y and l·x·y are reduced, and their last edges are the same edge (lx, y). The lengths are L + 3 and 3. So t^L = 1.

Hence t² = 1, a contradiction. ∎

**The consequence on sets.** Let 𝒜 be a subset of G and f = 1_𝒜 − δ. If the sums B_n f are bounded and there is a relation, then f = 0 by theorem A, so 𝒜 is empty or G.

## Theorem B and networks

By (1) B_n is the polynomial b_n(A) with b_0 = 1, b_1 = λ + 1 and b_{n+1} = λb_n − qb_{n−1}. By induction

(3) b_{n+1}² − λb_{n+1}b_n + qb_n² = qⁿ(λ + q + 1).

*There is c > 0, depending only on q ≥ 2, with b_n(λ)² + b_{n+1}(λ)² ≥ 2c²qⁿ for all n and all λ from −(q + 1) to q + 1.* If λ ≥ −2√q, then the right side of (3) is at least qⁿ(√q − 1)², and the left side is at most (q + 1)·(3/2)·(b_n² + b_{n+1}²). If λ < −2√q, write λ = −2√q·cosh τ. Then b_n = (−1)ⁿq^{n/2}(u_n − q^{−1/2}u_{n−1}) with u_n = sinh((n + 1)τ)/sinh τ. Since u_n ≥ u_{n−1} and u_n ≥ n + 1, we get |b_n| ≥ (1 − q^{−1/2})(n + 1)q^{n/2}.

Now let ⟨u, v⟩ be one of the following: for amenable G, the mean of u·v̄ with respect to a mean on bounded functions that is invariant under translations from the right; for a random painting, the expectation of u(1)·v̄(1), for functions u and v that are made from the painting in an invariant way; for a finite network, where (1) is counted in the same way, the average of u·v̄ over the nodes. In each case A is symmetric with norm at most q + 1, and ⟨f, f⟩ = 1. By the spectral theorem ⟨B_n f, B_n f⟩ + ⟨B_{n+1} f, B_{n+1} f⟩ is the integral of b_n² + b_{n+1}² for a probability measure on the interval from −(q + 1) to q + 1. So it is at least 2c²qⁿ, and one of the two terms is at least c²qⁿ. ∎
