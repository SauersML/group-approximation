---
rg: 2
id: flow-approximation-exact-criterion-proof
kind: route
title: A target slightly above half the weighted degrees cannot be reached
target: flow-approximation-exact-criterion
requires: []
---
**1 implies 2.** Suppose p(E(P)) < r − 1 for a partition P with r = |P| ≥ 2 parts. Let Q = G/P without loops and let d(v) be the sum of p over the edges of Q at v. Put s = (r − 1 − p(E(P)))/r > 0 and c(v) = d(v)/2 + s for the vertices v of Q. Then Σ c(v) = p(E(P)) + rs = r − 1. Define β on G by giving one vertex of each part v the value c(v) and all other vertices the value 0. The sum is r − 1, so β is a target.

Suppose h reaches it. The edges inside a part contribute nothing to the total outflow y(v) of the part v, so y(v) = c(v) − k(v) with an integer k(v). The outflows of all parts add up to 0, so Σ k(v) = r − 1. Let S be the set of v with k(v) ≤ 0. It is not empty, since otherwise Σ k ≥ r. It is not everything, since otherwise Σ k ≤ 0 < r − 1. The outflow of S is

Σ_{v∈S} c(v) − Σ_{v∈S} k(v) ≥ Σ_{v∈S} d(v)/2 + s|S| ≥ p(δ(S))/2 + s|S| > p(δ(S))/2,

because an edge inside S is counted twice and an edge of δ(S) once in Σ_{v∈S} d(v). But |h_e| ≤ p_e/2 bounds the outflow of S by p(δ(S))/2. Contradiction.

**2 implies 1.** *Truncation.* Replacing every p_e > 1 by 1 keeps 2. This goes by induction on |P|: if E(P) contains an edge with p_e > 1, merge its two parts. By induction the crossing edges of the merged partition have truncated weight at least |P| − 2, and the edge itself adds 1. So let p ≤ 1.

*Rank.* Let the columns of U be a basis of the space of h with ∂h = 0, let g = m − n + 1 be its dimension and u_e the rows. For X ⊆ E the rows in X have rank |X| − κ + 1, where κ is the number of components of G − X. If κ ≥ 2, applying 2 to these components gives p(X) ≥ κ − 1; for κ = 1 this is trivial. So Σ_{e∈X} (1 − p_e) ≤ rank(X).

*Weights.* If g = 0 then G is a tree, 2 gives p_e = 1 for all e, and the h with ∂h = β' for some β' ≡ β modulo 1 with sum 0 may be changed by integers on each edge to have |h_e| ≤ 1/2. Let g ≥ 1 and 0 < ε < 1. We claim there are w_e > 0 with ℓ_e := w_e u_e^T (U^T W U)^{-1} u_e ≥ (1 − ε)(1 − p_e) for all e, W = diag(w). Let E' be the set of edges with p_e < 1. Put t_e = 0 off E' and minimise F(t) = log det(U^T diag(e^{t}) U) − (1 − ε)Σ_e (1 − p_e)t_e over t ∈ [0, ∞)^{E'}. Order the edges by decreasing t, let X_i be the set of the first i, and choose a row basis B greedily in this order. The Cauchy–Binet term of B and summation by parts give F(t) ≥ const + Σ_i (t_i − t_{i+1})(rank(X_i) − (1 − ε)Σ_{e∈X_i}(1 − p_e)) ≥ const + εΣ_e (1 − p_e)t_e. So F has a minimum, and there ∂F/∂t_e = ℓ_e − (1 − ε)(1 − p_e) ≥ 0 for e ∈ E'. For e ∉ E' the claim is ℓ_e ≥ 0.

*Nearest point.* Choose h^0 with ∂h^0 = β' for some β' ≡ β modulo 1 with sum 0. Among all h = h^0 − k − Ux with k ∈ Z^E and x ∈ R^g choose one that minimises Σ w_e h_e². It exists: ∂h lies in a translate of a subgroup of Z^V, so only finitely many values of ∂h occur below a given energy, and for each of them h runs through a translate of the image of U. Replacing k by k ± 1_e and choosing x again optimally changes the minimum by ∓2w_e h_e + w_e(1 − ℓ_e), which is therefore at least 0. So |h_e| ≤ (1 − ℓ_e)/2 ≤ (1 − (1 − ε)(1 − p_e))/2. Let ε → 0 along a convergent subsequence. The limit has |h_e| ≤ p_e/2, and ∂h ≡ β modulo 1 because Z^V is closed.

**The consequence for constant p.** The constant p = 2δ satisfies 2 exactly when 2δτ ≥ 1.

**Circular flows.** A circular r-flow is a real f with ∂f = 0 and 1 ≤ |f_e| ≤ r − 1. Given f, put h_e = f_e/r − sgn(f_e)/2. Then |h_e| ≤ 1/2 − 1/r, and ∂h ≡ deg/2 modulo 1 because ±1/2 ≡ 1/2. Conversely, given such an h, put x_e = h_e + 1/2 ∈ [1/r, 1 − 1/r]. Then ∂x is integral. Edges with a non-integral value form a subgraph without vertices of degree one, and pushing along its cycles gives z ∈ {0, 1}^E with ∂z = ∂x. Now f = r(x − z) has ∂f = 0 and |f_e| ∈ [1, r − 1]. For r = 2/(1 − 2δ) we have 1/2 − 1/r = δ, and δ = 1/(2τ) gives r = 2τ/(τ − 1).

**The numbers.** *The example −1/n.* In a connected cubic graph let h reach the target with value −1/n at every vertex, with |h_e| ≤ δ. The outflows are y(v) = −1/n − k(v) with integers k(v), and Σ k(v) = −1. So the set T of vertices with k(v) ≤ −1 is not empty. Its outflow is at least |T|(1 − 1/n) and at most 3δ|T|. Hence δ ≥ (n − 1)/(3n), which is more than 3/10 for n > 10.

The partition into single vertices gives τ ≤ m/(n − 1). For a cubic graph, τ/(τ − 1) decreases in τ, and τ = 3n/(2(n − 1)) gives 2τ/(τ − 1) = 6n/(n + 2) = 6 − 12/(n + 2). For a 5-regular graph τ = 5n/(2(n − 1)) gives 10n/(3n + 2). The Petersen graph has τ = 15/9: by cut size at least 3, |E(P)| ≥ 3|P|/2, and 3r/(2(r − 1)) ≥ 5/3 for r ≤ 10. So 2τ/(τ − 1) = 5. Its circular flow number is 5, since it has a nowhere-zero 5-flow and no circular r-flow with r < 5 (known). K_4 has τ = 2 and 2τ/(τ − 1) = 4. It has no circular r-flow with r < 4: divide by r and take h as above, so every vertex has outflow ±1/2 modulo 1 with |h_e| < 1/4, hence outflow exactly ±1/2 at every vertex; two vertices have +1/2, their joint outflow is 1, but it crosses four edges with total less than 1. ∎
