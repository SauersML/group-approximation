---
rg: 2
id: near-isometric-actions-give-matrix-models-proof
kind: route
title: A near isometry almost preserves the space of functions of low energy, because this space has the least total energy among all spaces of its dimension
target: near-isometric-actions-give-matrix-models
requires: []
---

Notation: ‖X‖_HS is the Hilbert–Schmidt norm, ‖X‖ the operator norm, ‖X‖₁ the trace norm. For operators on a space of dimension N let tr_N = trace/N and ‖X‖₂ = N^(−1/2)·‖X‖_HS.

## 1. The space of low energy

Let X be a closed Riemannian manifold of dimension d ≥ 1 and U ⊂ X open and not empty. The distance between points of different components of X is set to be one fixed number, at least all the diameters of components. Let H¹₀(U) be the closure in H¹(X) of the set Lip_c(U) of Lipschitz functions with compact support in U, and q(f) = ∫|∇f|². As H¹(X) → L²(X) is compact, q has eigenvalues 0 ≤ λ₁ ≤ λ₂ ≤ … → ∞ and an orthonormal basis of real functions e₁, e₂, … of L²(U) in H¹₀(U) with q(f) = Σ λ_i |⟨f,e_i⟩|² (Dirichlet problem on U). For λ > 0 let N(λ) be the number of i with λ_i ≤ λ.

**Weyl's law on U.** *For every Borel set B ⊂ U, as λ → ∞,*

Σ_{λ_i ≤ λ} ∫_B |e_i|² = (w_d·vol(B) + o(1))·λ^(d/2), w_d = ((4π)^(d/2)·Γ(d/2 + 1))⁻¹.

*Proof.* Let p_U and p_X be the heat kernels, p_U for Dirichlet conditions. Then p_U(t,x,x) = Σ e^(−tλ_i)|e_i(x)|² ≤ p_X(t,x,x) ≤ C·t^(−d/2) for t ≤ 1, and (4πt)^(d/2)·p_U(t,x,x) → 1 for t → 0 and every x ∈ U. By dominated convergence (4πt)^(d/2)·Σ e^(−tλ_i)∫_B|e_i|² → vol(B). Karamata's Tauberian theorem gives the claim. ∎

For λ with N = N(λ) ≥ 1 let E be the span of all e_i with λ_i ≤ λ, and P the projection onto E. By Weyl's law

- (W1) trace(1_B P)/N → vol(B)/vol(U) for λ → ∞, for every Borel set B ⊂ U;
- (W2) N((1+δ)λ)/N(λ) → (1+δ)^(d/2) for λ → ∞, for every δ > 0.

For a subspace E' ⊂ H¹₀(U) of finite dimension let q(E') = Σ q(f_j) for an orthonormal basis (f_j) of E'; it does not depend on the basis. Clearly q(E) ≤ λN.

**Lemma 1.** *Let E' ⊂ H¹₀(U) have the same dimension N as E, let P' be the projection onto E', and suppose q(E') ≤ q(E) + αλN. Then for every δ > 0*

‖(1−P)P'‖²_HS ≤ (α/δ)·N + N((1+δ)λ) − N(λ).

*Proof.* Let p_i = ⟨P'e_i, e_i⟩ ∈ [0,1]. Then Σ p_i = N and q(E') = Σ λ_i p_i. As Σ_{i>N} p_i = Σ_{i≤N} (1−p_i),

αλN ≥ q(E') − q(E) = Σ_{i>N} (λ_i − λ)p_i + Σ_{i≤N} (λ − λ_i)(1−p_i),

and all terms are ≥ 0. So the sum of all p_i with λ_i > (1+δ)λ is at most αN/δ. The number of i with λ < λ_i ≤ (1+δ)λ is N((1+δ)λ) − N(λ), and p_i ≤ 1. Together this bounds Σ_{i>N} p_i = trace(P'(1−P)) = ‖(1−P)P'‖²_HS. ∎

**Lemma 2 (gradients do not concentrate).** *For every ε > 0 there are θ > 0 and λ' such that for all λ ≥ λ' and all Borel sets B ⊂ U with vol(B) ≤ θ*

Σ_{i≤N} ∫_B |∇e_i|² ≤ ε·λN.

*Proof.* Choose a Lipschitz function χ with compact support in U, 0 ≤ χ ≤ 1, such that the set where χ < 1 has volume at most (ε/4)·vol(U). Let h = 1 − χ, with Lipschitz constant ℓ. As h·e_i ∈ H¹₀(U),

λ_i ∫h·e_i² = ∫∇e_i·∇(h·e_i) = ∫h·|∇e_i|² + ∫e_i·∇e_i·∇h,

and the last term is at most ℓ·λ^(1/2) in absolute value for i ≤ N. So Σ_{i≤N} ∫h|∇e_i|² ≤ λ·Σ_{i≤N} ∫h·e_i² + ℓλ^(1/2)·N, which is at most (ε/2)·λN for large λ by (W1).

On the support of χ there is a pointwise bound. Let u = Σ_{i≤N} a_i e_i with real a_i, Σ a_i² = 1. The function v(x,s) = Σ a_i·cosh(λ_i^(1/2)·s)·e_i(x) is harmonic on U × ℝ. Let r = λ^(−1/2), smaller than the distance from the support of χ to the complement of U, and so small that the gradient estimate for harmonic functions holds on X × ℝ with one constant for all balls of radius r. The gradient estimate for harmonic functions on balls of radius r gives, for x in the support of χ,

|∇u(x)|² ≤ |∇v(x,0)|² ≤ C·r^(−2)·r^(−d−1)·∫_{|s|≤r} ∫_U v² ≤ C·r^(−d−3)·2r·cosh(1)² = C'·λ^(d/2+1),

where C and C' do not depend on λ, x and u. Taking the supremum over u for each of the d components of the gradient, we get Σ_{i≤N} |∇e_i(x)|² ≤ d·C'·λ^(d/2+1). By Weyl's law λ^(d/2) ≤ C''·N. So Σ_{i≤N} ∫_B χ|∇e_i|² ≤ d·C'·C''·θ·λN, which is at most (ε/2)·λN if θ is small. ∎

## 2. Near isometries

Let g be an L-bi-Lipschitz homeomorphism of U, and T_g f = f∘g⁻¹. The volume is the d-dimensional Hausdorff measure. So there is a measurable function ρ on U with L^(−d) ≤ ρ ≤ L^d and vol(gB) = ∫_B ρ for all Borel sets B ⊂ U. Hence T_g is defined on L²(U), and

(1) ‖T_g f‖² = ∫ρ|f|², which lies between L^(−d)·‖f‖² and L^d·‖f‖².

If f ∈ Lip_c(U), so is T_g f. For a real Lipschitz function the length of the gradient is, by Rademacher's theorem, almost everywhere its local Lipschitz constant at the point. Hence |∇(f∘g⁻¹)| ≤ L·|∇f|∘g⁻¹ almost everywhere, and

(2) q(T_g f) ≤ L²·∫ρ|∇f|².

For complex f apply this to the real and the imaginary part. By density T_g maps H¹₀(U) to itself, and (2) holds for all f ∈ H¹₀(U).

**Lemma 3.** *For every η > 0 we have q(T_g E) ≤ L²·q(E) + η·λN for all large λ.*

*Proof.* All matrices here are N × N, for the basis e₁, …, e_N of E. Let A_ij = ∫ρ e_i e_j, let Q_ij be the form q for the vectors T_g e_i, and Q'_ij = ∫ρ ∇e_i·∇e_j. By (1) A is the matrix of scalar products of the T_g e_i, and by (2) Q ≤ L²·Q'. So

q(T_g E) = trace(A^(−1/2) Q A^(−1/2)) ≤ L²·trace(A⁻¹Q').

Let ε > 0, and take θ from Lemma 2, with θ ≤ ε·vol(U). There are a Lipschitz function ρ' on U with L^(−d) ≤ ρ' ≤ L^d and a Borel set B with vol(B) ≤ θ such that |ρ − ρ'| ≤ ε outside B. Let A' and Q'' be the matrices A and Q' with ρ' in place of ρ. All of A, A' lie between L^(−d) and L^d, and 0 ≤ Q'' ≤ L^d·λ, since the matrix ∫∇e_i·∇e_j is diagonal with entries λ_i ≤ λ.

*For ρ'.* As ρ'e_j ∈ H¹₀(U), Q''_ij = ∫∇e_i·∇(ρ'e_j) − ∫e_j·∇e_i·∇ρ' = λ_i·A'_ij − R_ij. If ℓ is the Lipschitz constant of ρ', then ‖R‖ ≤ ℓλ^(1/2), since |∫b·∇a·∇ρ'| ≤ ℓ·‖b‖·q(a)^(1/2). So

trace(A'⁻¹Q'') = trace(A'⁻¹·diag(λ_i)·A') − trace(A'⁻¹R) ≤ q(E) + L^d·ℓ·λ^(1/2)·N.

*The error.* We have ‖A − A'‖₁ ≤ Σ_{i≤N} ∫|ρ − ρ'|e_i² ≤ εN + 2L^d·Σ_{i≤N} ∫_B e_i², which is at most (ε + 4L^d·ε)·N for large λ by (W1), and ‖Q' − Q''‖₁ ≤ Σ_{i≤N} ∫|ρ − ρ'||∇e_i|² ≤ ελN + 2L^d·ελN by Lemma 2. As A⁻¹ − A'⁻¹ = A⁻¹(A' − A)A'⁻¹,

|trace(A⁻¹Q') − trace(A'⁻¹Q'')| ≤ L^d·‖Q' − Q''‖₁ + L^(2d)·‖A − A'‖₁·L^d·λ ≤ C_L·ε·λN,

where C_L depends only on L and d. Choose ε small, then ρ' and B, then λ large. ∎

So for every η > 0 and all large λ Lemma 1 applies to E' = T_g E with α = L² − 1 + η. As T_g P = P' T_g P, we get

(3) ‖(1−P) T_g P‖²_HS ≤ L^d·((α/δ)·N + N((1+δ)λ) − N(λ)).

**Lemma 4.** *Let φ be a real Lipschitz function on U with constant ℓ, w = e^(iφ), and β, δ > 0. Then*

‖wP − Pw‖²_HS ≤ 2·( (α_φ/δ)·N + N((1+δ)λ) − N(λ) ), α_φ = β + (1 + 1/β)·ℓ²/λ.

*Proof.* For f ∈ H¹₀(U) we have wf ∈ H¹₀(U), ‖wf‖ = ‖f‖, and q(wf) = ∫|∇f + i f∇φ|² ≤ (1+β)·q(f) + (1+1/β)·ℓ²‖f‖². So q(wE) ≤ q(E) + α_φ λN, and Lemma 1 bounds ‖(1−P)wP‖²_HS. The same holds for the complex conjugate w̄, and ‖wP − Pw‖²_HS = ‖(1−P)wP‖²_HS + ‖Pw(1−P)‖²_HS, where the last term is ‖(1−P)w̄P‖²_HS. ∎

**Lemma 5 (moved sets do not contribute to the trace).** *Let B ⊂ U be compact with gB ∩ B = ∅. Then there is a Lipschitz function φ on U, which depends only on B and gB, such that for w = e^(iφ)*

|trace(P T_g 1_B)| ≤ L^(d/2)·N^(1/2)·‖wP − Pw‖_HS.

*Proof.* Let φ(x) = π·min(1, dist(x,B)/dist(B,gB)) (φ = 0 if B is empty). Then w = 1 on B and w = −1 on gB. Let Y = T_g 1_B. The functions in its image vanish outside gB. So wY = −Y and Yw = Y. Hence trace(PY) = trace(PYw) = trace(wPY) and trace(PwY) = −trace(PY), and 2·trace(PY) = trace((wP − Pw)Y). The operator wP − Pw has rank at most 2N, so its trace norm is at most (2N)^(1/2)·‖wP − Pw‖_HS. And ‖Y‖ ≤ L^(d/2). ∎

## 3. Proof of Theorem 1

We may assume that S = S⁻¹. Put κ'_n = d_n·log L_n → 0. Choose numbers R_n → ∞ such that κ_n := R_n·κ'_n + 1/n → 0. Let F_n be the finite set of all g ∈ G of word length at most R_n. Each g ∈ F_n is Λ_n-bi-Lipschitz on U_n with Λ_n = e^(κ_n/d_n). Fix a large n, and leave out the index n for the moment. So Λ = e^(κ/d), and we may assume κ ≤ 1/4. Put δ = κ^(1/2)/d and η = κ/d. Then

- α = Λ² − 1 + η = e^(2κ/d) − 1 + κ/d ≤ 5κ/d, so α/δ ≤ 5κ^(1/2);
- (1+δ)^(d/2) − 1 ≤ e^(κ^(1/2)/2) − 1 ≤ κ^(1/2);
- Λ^d = e^κ ≤ 2.

*The sets.* For g ∈ F let Fix(g) be the set of fixed points in U. The open set U ∖ Fix(g) is a countable union of open sets O with compact closure in U such that g maps the closure of O to a set disjoint from it. So there are finitely many disjoint compact sets B_{g,j} ⊂ U ∖ Fix(g), 1 ≤ j ≤ J, with gB_{g,j} ∩ B_{g,j} = ∅, such that the rest R_g = U ∖ (Fix(g) ∪ ⋃_j B_{g,j}) has volume at most vol(U)/n². Here J is chosen large enough for all g ∈ F.

*The choice of λ.* By Lemma 4 and (W2) we can first choose δ' > 0 and β > 0 small and then λ large such that ‖wP − Pw‖_HS ≤ N^(1/2)/(nJ) for all the finitely many functions w that belong to the sets B_{g,j} by Lemma 5. (Use Lemma 4 with δ' in place of δ: first δ' with (1+δ')^(d/2) − 1 small, then β with β/δ' small, then λ.) By (W1), (W2) and Lemma 3 we can moreover choose λ so large that (3) holds for all g ∈ F, with Λ in place of L and these α and δ, and that

- trace(1_{Fix(g)}P)/N ≤ vol(Fix(g))/vol(U) + 1/n and trace(1_{R_g}P)/N ≤ 2/n² for all g ∈ F;
- N((1+δ)λ) − N(λ) ≤ 2κ^(1/2)·N.

*The matrices.* For g ∈ F let V_g = P T_g restricted to E. By (3), ‖(1−P)T_gP‖²_HS ≤ 2·(5κ^(1/2) + 2κ^(1/2))·N = 14κ^(1/2)·N. Since T_g T_h = T_{gh},

V_g V_h − V_{gh} = −P T_g (1−P) T_h P on E, if g, h, gh ∈ F,

so ‖V_g V_h − V_{gh}‖₂ ≤ 2^(1/2)·(14κ^(1/2))^(1/2). And V_g* V_g − 1 = (P T_g* T_g P − P) − P T_g* (1−P) T_g P on E; by (1) the first part has operator norm at most e^κ − 1, and the second has ‖·‖₂ at most 2^(1/2)·(14κ^(1/2))^(1/2). Also ‖V_g‖ ≤ 2^(1/2).

*The trace.* Note T_g 1_{Fix(g)} = 1_{Fix(g)} as operators, since g⁻¹x ∈ Fix(g) if and only if x ∈ Fix(g), and then g⁻¹x = x. So

trace(P T_g) = trace(P 1_{Fix(g)}) + Σ_j trace(P T_g 1_{B_{g,j}}) + trace(P T_g 1_{R_g}).

The first term is at most N·(vol(Fix(g))/vol(U) + 1/n). By Lemma 5 the second is at most J·2^(1/2)·N/(nJ) ≤ 2N/n. The third is trace(P T_g·1_{R_g}P), at most ‖P T_g‖_HS·‖1_{R_g}P‖_HS ≤ (2N)^(1/2)·(2N/n²)^(1/2) = 2N/n. So |tr_N V_g| ≤ vol(Fix(g))/vol(U) + 5/n.

*The limit.* Now let n vary, V_g^(n) for g ∈ F_n as above and V_g^(n) = 1 for g ∉ F_n. For a non-principal ultrafilter ω let 𝓜 be the tracial ultraproduct of the matrix algebras on the spaces E_n. The sequences (V_g^(n)) are bounded in operator norm and define elements u_g ∈ 𝓜. As κ_n → 0 and every g is in F_n for large n, u_g u_h = u_{gh} and u_g* u_g = 1. So u is a homomorphism to the unitary group of 𝓜 (in a finite von Neumann algebra u*u = 1 implies uu* = 1), and |τ(u_g)| ≤ lim_ω vol(Fix_n(g))/vol(U_n).

If every g ≠ 1 moves at least the share δ_g > 0, then |τ(u_g)| ≤ 1 − δ_g < 1, so u_g ≠ 1, u is injective, and G is hyperlinear. ∎

## 4. Proof of Theorem 2

A homeomorphism of a compact manifold with boundary preserves the interior, which is dense. The manifold embeds isometrically into a closed Riemannian manifold of the same dimension (extend the metric over a collar, and close up), and near interior points the two distances agree. So it is enough to treat open subsets of closed manifolds.

Suppose there is no such κ. Then for every n there are a closed Riemannian manifold of dimension d_n ≥ 1, a nonempty open subset X_n of it, and an action of G on X_n by homeomorphisms such that all s ∈ S are e^(1/(n·d_n))-bi-Lipschitz and K does not act trivially. Let U_n be the set of all points of X_n that are moved by some element of K. It is open and not empty. It is preserved by G, as K is normal. Here d_n·log L_n = 1/n → 0. By Theorem 1 there is a homomorphism u from G to the unitary group of a tracial ultraproduct with |τ(u_g)| ≤ lim_ω vol(Fix_n(g))/vol(U_n).

Let k₁, …, k_r generate K. By hypothesis u is trivial on K, so lim_ω vol(Fix_n(k_i))/vol(U_n) = 1 for all i. So for some n the set of points of U_n that are not fixed by all of k₁, …, k_r has volume less than vol(U_n). Hence some point of U_n is fixed by K. This contradicts the choice of U_n. ∎

*The two cases.* If G is simple and not hyperlinear, then a homomorphism from G to the unitary group of a tracial ultraproduct is not injective, so it is trivial, and K = G. If c is central, the group generated by c is normal and finitely generated.

## 5. Proof of Proposition 3

A homeomorphism that is L-bi-Lipschitz in the local sense changes the length of every path at most by the factor L. So it is L-bi-Lipschitz for the distance given by the lengths of paths. For an action let δ(x) = max_{s∈S} dist(x, sx), a continuous function.

*Enlarging.* Suppose that G acts on Riemannian manifolds Y_n of dimension d with L_n-bi-Lipschitz generators, L_n → 1, and that there are points x_n ∈ Y_n with δ_n := δ(x_n) > 0 such that the ball of radius n·δ_n around x_n, with distances divided by δ_n, is (1 + 1/n)-bi-Lipschitz to the Euclidean ball of radius n around 0, with x_n going to 0. In these coordinates each word in the generators is defined on larger and larger balls. By the theorem of Arzelà and Ascoli a subsequence converges, uniformly on compact sets, to an action of G on ℝ^d by isometries, and max_{s∈S} |s0| = 1. So we get a nontrivial homomorphism from G to the isometry group of ℝ^d, which is a linear group. As G is simple, this homomorphism is injective, and by Malcev's theorem G is residually finite. An infinite simple group is not. So this situation is impossible.

*(a)* Otherwise there are nontrivial actions on connected manifolds Y_n of dimension d with common fixed points and L_n → 1. The set of common fixed points is closed, not empty and not all of Y_n, so it has a boundary point p_n. Points x near p_n with δ(x) > 0 exist, and δ(x) → 0 for x → p_n. Near p_n a Riemannian metric is as close to a Euclidean one as we like. So a point x_n as above exists, if it is close enough to p_n.

*(b)* Otherwise there are nontrivial actions on X with L_n → 1. The group G permutes the finitely many components of X, trivially, as it is infinite and simple. By Arzelà and Ascoli a subsequence of the actions converges uniformly to an action by isometries of X. The isometry group of X is a compact Lie group, hence linear, so as above the limit action is trivial. So δ → 0 uniformly on X for this subsequence. Take x_n with δ(x_n) > 0. As X is one fixed compact manifold, balls of small radius are close to Euclidean ones, uniformly. After passing to a subsequence, the x_n are as above. ∎

*The bound for the entropy.* Let ε be smaller than the distances between components. Points x, y with dist(gx, gy) ≥ ε for some g of word length at most m satisfy dist(x, y) ≥ ε·L^(−m). So the number of points that are pairwise separated in this sense is at most C·(L^m/ε)^d, with C depending on X, and its exponential growth rate in m is at most d·log L. The same count for the metric ρ_ε, whose generators have the constant e^ε, gives h ≤ D·ε for its upper box dimension D.

## 6. The examples on the claim page

*Intervals.* Let G act on a countable set Y with one orbit, such that the graph with edges {y, sy}, s ∈ S, has subexponential growth. Then Σ_y e^(−ε|y|) is finite for every ε > 0. As | |sy| − |y| | ≤ 1, a generator changes lengths by a factor between e^(−ε) and e^ε. The union of the intervals I_y is open in the circle and G acts on it. If G has subexponential growth, take Y = G; then every g ≠ 1 moves every interval. If G is a finitely generated group of homeomorphisms of an infinite minimal subshift Z that map each point to a point of its shift orbit, by powers of the shift that depend continuously on the point, take for Y the orbit of a point under the shift T; since the powers are bounded for each generator, balls in an orbit of G grow at most linearly. For the commutator subgroup of the topological full group, which is finitely generated and simple by a theorem of Matui and acts with the same orbits as T, the graph is connected. If g ≠ 1, then g moves all points of a nonempty open set, and by minimality every interval of k_g consecutive integers contains an n with T^n z in this set. The space Z is a finite union of clopen sets V such that V, TV, T²V are disjoint, and for each of them the group contains the element that permutes V, TV, T²V cyclically by T, T, T^(−2) and moves nothing else. So T^n z and T^(n+1) z are joined by a path of bounded length in the graph, for all n, and a fixed share of the total length is moved, for all small ε.

*Mann and Su.* Let G be infinite and simple, and let it act nontrivially on a compact manifold. Its action on the finite set of components is trivial. So it acts faithfully on one component, and, if this component has a boundary, also on its double, which is a closed manifold. So the ranks of its elementary abelian p-subgroups are bounded.

*The collar.* If G acts on [0,1] by homeomorphisms that fix 0 and 1, then its action on the second factor of S^(d−1) × [0,1] is trivial on the two boundary spheres, so it extends by the identity. A simple infinite group has no subgroup of index 2, so it does not exchange 0 and 1.
