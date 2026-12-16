---
rg: 2
id: linear-groups-have-finite-completion-number-proof
kind: route
title: A matrix of size d nearly kills at most d − 1 vectors in general position, so one of the long elements always leads outwards, and places without a way out are isolated
target: linear-groups-have-finite-completion-number
requires: [completing-finite-sets-counts-direct-factors, groups-with-hyperbolic-quotients-have-cheap-tiles]
---
## 1. The general theorem

**Setting.** Let G be a group, G° a normal subgroup of finite index, and S a finite nonempty set on which G acts such that G° acts trivially. For every s in S let 𝕜_s be a local field and V_s a vector space over 𝕜_s of finite dimension d_s ≥ 2, such that 𝕜_{xs} = 𝕜_s for x in G. Every x in G gives linear isomorphisms V_s → V_{xs} for all s, which we also write as x, and (xy)u = x(yu). So every V_s is a representation of G°. For an orbit O of G in S the fields 𝕜_t, t ∈ O, are equal. We call a subset of G° *closed* if it is an intersection of finitely or infinitely many sets of the form {g ∈ G° : f((g|V_t)_{t ∈ O}) = 0}, where O is an orbit of G in S and f is a polynomial function on the product of the spaces End(V_t), t ∈ O. So intersections of closed sets are closed. We do not need unions. We assume:

- **(A1)** G° is not a union of finitely many closed proper subsets.
- **(A2)** Every V_s is an irreducible representation of G°.
- **(A3)** For every s there are g_n in G° and scalars a_n in 𝕜_s such that a_n^{−1}g_n|V_s converges to a linear map of rank one.
- **(A4)** |det(g|V_s)| = 1 for g in G°.
- **(A5)** Let K be the set of all x in G that fix every s and act on every V_s as a scalar. K is finite. If b is in G and b^{−1}g^{−1}bg acts as a scalar on V_s for all g in G° and all s in S, then b is in K.

Let D = Σ_s (d_s − 1).

**Theorem A.** Under these assumptions k(G) ≤ |K| + D − 1.

*Conventions.* K is a finite normal subgroup, so its scalars are roots of unity. Let Ḡ = G/K. On every V_s we fix a norm whose values are absolute values of scalars (a maximum norm). For x in G let ‖x‖_s be the operator norm of x : V_s → V_{xs}, and for a subspace E of V_s let ‖x|E‖ be the norm of its restriction. These numbers depend only on the image of x in Ḡ, and so does the subspace xE. So we use them for elements of Ḡ too. By (A4), |det(x : V_s → V_{xs})|, for fixed volume forms, depends only on s and on the coset xG°. So it takes only finitely many values, and there is c_0 > 0 with ‖x‖_s ≥ c_0 for all x and s.

A map of rank one is written w ⊗ ψ : u ↦ ψ(u)w, with a vector w ≠ 0 and a linear form ψ ≠ 0.

## 2. Long elements

**Lemma 1.** There are g_n in G° and for every s vectors w_s, v_s ≠ 0 in V_s and linear forms ψ_s, φ_s ≠ 0 on V_s such that, after division by suitable scalars of absolute value ‖g_n‖_s and ‖g_n^{−1}‖_s, the maps g_n|V_s converge to w_s ⊗ ψ_s and the maps g_n^{−1}|V_s converge to v_s ⊗ φ_s, for every s. Moreover ‖g_n‖_s → ∞ and ‖g_n^{−1}‖_s → ∞.

*Proof.* For a sequence x_n in G° we may pass to a subsequence such that all x_n|V_s and all x_n^{−1}|V_s converge after division by scalars of absolute value ‖x_n‖_s and ‖x_n^{−1}‖_s. Let the limits be A_s and A_s^−. They are not 0. We say that the sequence is *good* at (s, +) if A_s has rank one, and at (s, −) if A_s^− has rank one. By (A3) for every s there is a sequence that is good at (s, +), and the sequence of the inverses is good at (s, −).

Let x_n and y_n be two such sequences, with limits A_s, A_s^− and B_s, B_s^−. We claim that there is c in G° with A_scB_s ≠ 0 and B_s^−c^{−1}A_s^− ≠ 0 for all s. Each of the conditions A_scB_s = 0 and B_s^−c^{−1}A_s^− = 0 defines a closed set of elements c (for the second one multiply c^{−1} by det c). It is a proper subset of G°: if u ≠ 0 is in the image of B_s, the vectors cu, c ∈ G°, span V_s by (A2), so not all of them are in the kernel of A_s; and in the same way for the second condition. So c exists by (A1). Now x_ncy_n, divided by suitable scalars, converges on V_s to A_scB_s, and the inverse y_n^{−1}c^{−1}x_n^{−1} converges to B_s^−c^{−1}A_s^−. The rank of a product is at most the rank of each factor. So the sequence x_ncy_n is good wherever one of the two sequences was good. After finitely many steps we get a sequence that is good everywhere. (The limits are not 0. So the norm of x_ncy_n is ‖x_n‖_s‖y_n‖_s up to a bounded factor, and, after passing to a subsequence, we may divide by a scalar whose absolute value is this norm.)

The limit of rank one has determinant 0, as d_s ≥ 2. So ‖g_n‖_s^{−d_s} = |det| → 0 for the divided maps, by (A4), and ‖g_n‖_s → ∞. The same holds for the inverses. ∎

**Choice of positions.** Let F ⊂ G be finite and not empty. We may assume 1 ∈ F: otherwise take f in F and treat f^{−1}F; if T is a tile that contains f^{−1}F, then fT is a tile that contains F. Let 𝓑 ⊂ G be the finite set FF^{−1}. It contains F, F^{−1} and 1, and 𝓑 = 𝓑^{−1}. Let L = |K| + D − 1. For p_1, …, p_L, q_1, …, q_L in G° we put, for all i and s,

w_{i,s} = p_iw_s, φ_{i,s} = φ_s ∘ p_i^{−1}, v_{i,s} = q_iv_s, ψ_{i,s} = ψ_s ∘ q_i^{−1}, Φ_{i,s} = ker φ_{i,s}, Ψ_{i,s} = ker ψ_{i,s}.

So Φ_{i,s} = p_i ker φ_s and Ψ_{i,s} = q_i ker ψ_s are hyperplanes in V_s. For I ⊂ {1, …, L} with |I| = d_s − 1 let V_{I,s} be the span of the v_{i,s} with i in I. (L ≥ D ≥ d_s − 1.)

**Lemma 2.** One can choose the p_i and q_i in G° such that for all s in S:

- (G1) any d_s of the vectors v_{1,s}, …, v_{L,s} are linearly independent (if L ≥ d_s), and all V_{I,s} are hyperplanes;
- (G2) w_{j,s} is not in Φ_{i,s} for i ≠ j, and w_{j,s} is in no V_{I,s};
- (G3) Ψ_{i,s} ≠ Ψ_{j,s} for i ≠ j, and bΦ_{i,s} ≠ Ψ_{j,bs} for all b in 𝓑 and all i, j;
- (G4) for every b in 𝓑 that is not in K there is an s = s(b) in S such that bE ≠ E′ whenever E is one of the Φ_{i,s} or V_{I,s} and E′ is one of the Φ_{i,bs} or V_{I,bs}, and bV_{I,s} ≠ Ψ_{j,bs} for all I and j.

*Proof.* We choose s(b) by (A5), such that b^{−1}g^{−1}bg does not act as a scalar on V_{s(b)} for some g in G°. Then the lemma is a finite list of conditions. For each of them we say what we call its *failure*. If a condition does not fail in this sense, it holds.

- (G1) fails for d_s vectors, or for the d_s − 1 vectors of a set I, if they are linearly dependent.
- w_{j,s} ∉ V_{I,s} fails if the d_s vectors w_{j,s} and v_{i,s}, i ∈ I, are linearly dependent.
- bV_{I,s} ≠ V_{J,bs} fails if for every l in I the d_s vectors bv_{l,s} and v_{j,bs}, j ∈ J, are linearly dependent.
- In all other conditions one of the two sides is a hyperplane given as the kernel of a linear form χ, and the other side is one vector, or the image of a fixed hyperplane under a variable, or the span of vectors v_{l,s}. The condition fails if χ vanishes on this vector, or on this image, or on all these vectors.

So each failure means that certain determinants, or certain values χ(u), are 0. As functions of one variable p_i or q_i, with the others fixed, these are polynomials in the matrices of this variable on the spaces V_t, t in one orbit of G, after multiplication by powers of determinants because of p_i^{−1} and q_i^{−1}. (One variable can occur on V_s and on V_{bs} at the same time.) So each failure is a closed condition on each single variable.

*It is enough to satisfy each condition alone.* Let C_1, …, C_r ⊂ (G°)^m be proper subsets that are closed in each variable separately. We show by induction on m that their union is not everything. For each j the set of all first coordinates p such that C_j contains all points with first coordinate p is an intersection of closed sets, so it is closed, and it is a proper subset of G°. By (A1) there is a p outside all these sets. For this p we apply the induction hypothesis to the other m − 1 variables. ∎(claim)

Now we go through the conditions. We use again and again: (*) if u ≠ 0 is in V_s and E is a proper subspace, then qu ∉ E for some q in G°, since the vectors qu span V_s; and if E ≠ 0 is a proper subspace and E′ any subspace, then qE ≠ E′ for some q in G°, since otherwise E = E′ would be invariant.

- *(G1), (G2), (G3)*: choose the variables one after the other with (*). In (G2), w_{j,s} = p_jw_s, while Φ_{i,s} with i ≠ j and V_{I,s} do not depend on p_j. In (G3), Ψ_{j,s} = q_j ker ψ_s, while Ψ_{i,s} with i ≠ j and bΦ_{i,s} do not depend on q_j.
- *(G4), different variables.* bΦ_{i,s} ≠ Φ_{j,bs} for i ≠ j, bΦ_{i,s} ≠ V_{I,bs} and bV_{I,s} ≠ Φ_{i,bs} follow in the same way. For bV_{I,s} ≠ V_{J,bs} with I ≠ J choose first the q_j, j ∈ J, such that V_{J,bs} is a hyperplane, then i in I that is not in J, and vary q_i: by (*) bq_iv_s is not always in V_{J,bs}. For bV_{I,s} ≠ Ψ_{j,bs}, if I contains some i ≠ j, vary q_i.
- *(G4), the same variable.* Three cases are left: bΦ_{i,s} ≠ Φ_{i,bs}; bV_{I,s} ≠ V_{I,bs}; and bV_{I,s} ≠ Ψ_{j,bs} if I = {j}, so d_s = 2. Suppose that one of them fails for all choices of the variables. Then there are X ⊂ V_s and X′ ⊂ V_{bs}, both lines or both hyperplanes, such that

 (2.1) bqX = qX′ for all q in G°.

 In the first case X = ker φ_s and X′ = ker φ_{bs}. In the third case X = 𝕜v_s and X′ = ker ψ_{bs}, which is a line. In the second case let X = 𝕜v_s and X′ = 𝕜v_{bs}: fix i in I and q = q_i. If bqv_s were not in the line qX′, we could choose the other q_l, l in I, by (*) such that qv_{bs}, bqv_s and the vectors q_lv_{bs}, l ∈ I ∖ {i}, are d_s linearly independent vectors. These are bv_{i,s} and the v_{j,bs}, j ∈ I. So the condition would not fail, a contradiction.

 From (2.1) we get for g, q in G°: bgqX = gqX′ = g(bqX). So the element u = b^{−1}g^{−1}bg, which lies in G°, satisfies uqX = qX for all q in G°. If X is a line, all vectors qv with 0 ≠ v ∈ X are eigenvectors of u on V_s. The eigenspaces of u on V_s are finitely many, and for each of them the set of all q with qv in it is closed. By (A1) one of the eigenspaces contains all qv. These vectors span V_s, so u is a scalar on V_s. If X is a hyperplane, we apply the same argument to the linear forms with kernel qX in the dual space. So b^{−1}g^{−1}bg is a scalar on V_s for all g in G°. This contradicts the choice of s = s(b). ∎

## 3. The tile

We fix positions as in Lemma 2. The letter C stands for constants ≥ 1, different ones at different places. They depend on the positions, on 𝓑 and on the norms, but not on the numbers ε and n below. Let z_i = p_ig_nq_i^{−1} with g_n from Lemma 1. After division by scalars, z_i converges on V_s to w_{i,s} ⊗ ψ_{i,s}, and z_i^{−1} = q_ig_n^{−1}p_i^{−1} converges to v_{i,s} ⊗ φ_{i,s}, up to scalar factors that are bounded from above and below. Let μ_{i,s} = ‖z_i‖_s and λ_{i,s} = ‖z_i^{−1}‖_s. They tend to ∞ with n. So there is η = η(n) → 0 such that for all i, s and all y in G

- (3.1) ‖yz_i^{−1}‖_s ≥ λ_{i,s}(C^{−1}‖yv_{i,s}‖ − η‖y‖_s) and ‖yz_i^{−1}|Φ_{i,s}‖ ≤ ηλ_{i,s}‖y‖_s,
- (3.2) ‖yz_i‖_s ≥ μ_{i,s}(C^{−1}‖yw_{i,s}‖ − η‖y‖_s) and ‖yz_i|Ψ_{i,s}‖ ≤ ημ_{i,s}‖y‖_s.

We first choose ε > 0 small, depending on the constants C, and then n large, depending on ε. For large n the images z̄_i in Ḡ are different, since the hyperplanes Ψ_{i,s} are (if z_i = z_jk with k in K for infinitely many n, the limits would have the same kernel), and not in F̄, since ‖z_i‖_s → ∞. Let T = F ∪ {z_1, …, z_L}. We use the proposition in Section 3 of the proof of `completing-finite-sets-counts-direct-factors`. It says that T is a tile if there are, for every y in Ḡ, *free* indices and a set of *crowded* elements such that three conditions hold: enough free indices, (b) and (c).

**Bad indices.** The index i is *bad for* y ∈ Ḡ *in the coordinate* s if ‖yv_{i,s}‖ ≤ ε‖y‖_s. By (G1) at most d_s − 1 indices are bad for y in the coordinate s: if v_{i,s} for d_s bad indices i form a basis of V_s, then ‖y‖_s ≤ Cε‖y‖_s, which is false for small ε. An index is *free for* y if it is bad for y in no coordinate. We call y *crowded* if D different indices are bad for y. Then in every coordinate s the set I_s of the bad indices has exactly d_s − 1 elements. The number of free indices is L − D = |K| − 1 if y is crowded, and at least L − (D − 1) = |K| if not.

**Roles and centres.** Let ρ be a role for y: ρ = z̄_i with i free for y, or ρ = 1 and y is crowded. Let γ = yρ^{−1}. We define hyperplanes E_s ⊂ V_s: E_s = Φ_{i,s} if ρ = z̄_i, and E_s = V_{I_s,s} if ρ = 1. Then

- (3.3) ‖γ|E_s‖ ≤ Cε‖γ‖_s for all s.

For ρ = 1 this follows from the definition of I_s and (G1). For ρ = z̄_i we have ‖yv_{i,s}‖ > ε‖y‖_s, so by (3.1) ‖γ‖_s ≥ λ_{i,s}(C^{−1}ε − η)‖y‖_s ≥ C^{−1}ελ_{i,s}‖y‖_s if η is small compared with ε, and ‖γ|Φ_{i,s}‖ ≤ ηλ_{i,s}‖y‖_s ≤ (Cη/ε)‖γ‖_s ≤ ε‖γ‖_s.

Now let z̄_j ≠ ρ and v = γz̄_j. By (G2) w_{j,s} is not in E_s. So V_s is the sum of E_s and the line of w_{j,s}, and ‖γ‖_s ≤ C(‖γ|E_s‖ + ‖γw_{j,s}‖). With (3.3) and small ε this gives ‖γw_{j,s}‖ ≥ C^{−1}‖γ‖_s. By (3.2), for small η,

- (3.4) ‖v‖_s ≥ C^{−1}μ_{j,s}‖γ‖_s and ‖v|Ψ_{j,s}‖ ≤ ε‖v‖_s for all s.

We also use two simple facts.

- (3.5) For b in 𝓑, x in Ḡ and a subspace E ⊂ V_s we have C^{−1}‖x‖_{bs} ≤ ‖xb‖_s ≤ C‖x‖_{bs} and ‖x|bE‖ ≤ C‖xb|E‖.
- (3.6) Let E ≠ E′ be two hyperplanes in V_s from a fixed finite set (all Φ_{i,s}, Ψ_{i,s}, V_{I,s} and their images under elements of 𝓑). Then there is no x in Ḡ with ‖x|E‖ ≤ Cε‖x‖_s and ‖x|E′‖ ≤ Cε‖x‖_s, if ε is small: as E + E′ = V_s, we would get ‖x‖_s ≤ C′ε‖x‖_s.

**(a)** *If y is crowded and b ∈ 𝓑 is not in K, then yb is not crowded.* Suppose that both are crowded, with sets I_s for y and I′_s for yb. Let s = s(b) as in (G4). Then ‖yb|V_{I′_s,s}‖ ≤ Cε‖yb‖_s, so by (3.5) ‖y|bV_{I′_s,s}‖ ≤ Cε‖y‖_{bs}. Also ‖y|V_{I_{bs},bs}‖ ≤ Cε‖y‖_{bs}. By (G4) these two hyperplanes in V_{bs} are different, against (3.6).

**(b)** *Let γ and γ′ be the centres for y, ρ and y′, ρ′, and v = γt = γ′t′ with t, t′ in T̄, t ≠ ρ, t′ ≠ ρ′. Then γ = γ′.* Let E_s and E′_s be the hyperplanes that belong to y, ρ and y′, ρ′. Suppose γ ≠ γ′.

- *t, t′ in F̄.* There is b in 𝓑 with image t′t^{−1} = γ′^{−1}γ ≠ 1 in Ḡ. So b is not in K, and γ = γ′b in Ḡ. Let s = s(b). By (3.3) and (3.5), ‖γ′|bE_s‖ ≤ Cε‖γ′‖_{bs}, and ‖γ′|E′_{bs}‖ ≤ Cε‖γ′‖_{bs}. By (G4) bE_s ≠ E′_{bs}, against (3.6).
- *One of them in F̄*, say t in F̄ and t′ = z̄_j. By (3.4) for γ′, ‖v|Ψ_{j,s}‖ ≤ ε‖v‖_s for all s. Let b be in 𝓑 with image t^{−1}. Then γ = vb, and by (3.3) and (3.5) ‖v|bE_s‖ ≤ Cε‖v‖_{bs} for all s. By (3.6) bE_s = Ψ_{j,bs} for all s. If ρ = z̄_i, then E_s = Φ_{i,s}, against (G3). If ρ = 1, then t ≠ 1, so b is not in K, and E_s = V_{I_s,s}. For s = s(b) this contradicts (G4).
- *t = z̄_i and t′ = z̄_j.* By (3.4), v is small on Ψ_{i,s} and on Ψ_{j,s}. By (3.6) and (G3), i = j. So γ = γ′.

**(c)** For y in Ḡ let N(y) = Σ_s log ‖y‖_s. It is bounded from below. For b in 𝓑 we have |N(yb) − N(y)| ≤ C_0 with a constant C_0, by (3.5), because s ↦ bs is a permutation of S. Let h(y) = N(y) if y is not crowded, and h(y) = N(y) − C_0 − 2 if y is crowded. *If γ is the centre for y, ρ, and y′ = γt with t in T̄, t ≠ ρ, then h(y′) > h(y) + 1.*

- *ρ = z̄_i.* We saw ‖γ‖_s ≥ C^{−1}ελ_{i,s}‖y‖_s for all s. So N(γ) ≥ N(y) + Σ_s log(C^{−1}ελ_{i,s}), and this sum is as large as we like, if n is large. If t is in F̄, then N(y′) ≥ N(γ) − C_0. If t = z̄_j, then N(y′) ≥ N(γ) by (3.4), for large n. So h(y′) ≥ N(y′) − C_0 − 2 > h(y) + 1.
- *ρ = 1.* Then y is crowded and γ = y. If t is in F̄, then t ≠ 1, so y′ = yt is not crowded by (a), and h(y′) = N(yt) ≥ N(y) − C_0 = h(y) + 2. If t = z̄_j, then N(y′) ≥ N(y) + Σ_s log(C^{−1}μ_{j,s}) by (3.4), and h(y′) > h(y) + 1 for large n.

So the proposition applies. T is a tile with at most |F| + L = |F| + |K| + D − 1 elements. This proves Theorem A. ∎

## 4. Parts 2 and 3 of the statement

Let ρ : G → GL_d(𝕜) be as in part 2. Let S have one element, with V = 𝕜^d. Let G° be the set of all x in G for which ρ(x) lies in the identity component of the Zariski closure of ρ(G). It is a normal subgroup of finite index, and its image is Zariski dense in this component, which is an irreducible variety. So (A1) holds: a closed subset of G° in our sense is the preimage in G° of a Zariski closed set under ρ. (A2) holds because ρ is strongly irreducible. For (A3) let g be proximal. Some power g^m is in G° and is also proximal. Its powers, divided by the powers of the largest eigenvalue, which lies in 𝕜, converge to a map of rank one. (A4) is assumed.

*(A5).* K is finite by assumption. Suppose that b^{−1}g^{−1}bg = c(g) is a scalar on V for all g in G°. Its determinant is 1, so c(g)^d = 1. For each of the finitely many d-th roots of unity c, the set of all g in G° with bg = cgb is closed. So by (A1) c(g) is constant on G°, and c(1) = 1. So ρ(b) commutes with G°. Then it commutes with the limit w ⊗ ψ in (A3), and so w is an eigenvector of ρ(b), with an eigenvalue β. The kernel of ρ(b) − β is not 0 and invariant under G°. By (A2) it is V. So ρ(b) is a scalar, and b is in K.

By Theorem A, k(G) ≤ |K| + (d − 1) − 1 = |K| + d − 2. This is part 2.

*Part 3.* SL_d(ℤ) is Zariski dense in SL_d (Borel), and so are its subgroups of finite index. So its representation on ℝ^d is strongly irreducible. It contains proximal elements, for instance for d ≥ 2 the product of an upper and a lower triangular matrix with positive integer entries on and above, or on and below, the diagonal and with ones on the diagonal: all entries of the product are positive, and Perron's theorem applies. The scalar matrices in it are 1, and −1 if d is even. So k ≤ 1 + d − 2 = d − 1 if d is odd, and k ≤ 2 + d − 2 = d if d is even. The number is at least 1 for every group with at least three elements (part 1 of `completing-finite-sets-counts-direct-factors`, with K = 1). ∎

## 5. Finitely generated linear groups

Let G ⊂ GL_m(F) be finitely generated, where F is an algebraically closed field. Let R = R(G).

**If R is infinite, then k(G) = ∞.** By part 3 of `groups-with-hyperbolic-quotients-have-cheap-tiles` it is enough that R contains an infinite abelian subgroup: then every tile around a suitable set of m elements has at least κm² elements, with a fixed κ > 0. R is amenable, so it contains no nonabelian free group. By Tits' theorem it has a solvable normal subgroup P such that R/P is locally finite (*Free subgroups in linear groups*, J. Algebra 20 (1972)). If P is finite, R is an infinite locally finite group and contains an infinite abelian subgroup (Hall and Kulatilaka; Kargapolov). If P is infinite, let A be the last infinite term of its derived series. The commutator subgroup A′ is finite, so the centralizer E of A′ in A has finite index in A. It is infinite, and its commutator subgroup lies in A′, so it is central in E. Let B be a maximal abelian subgroup of E. It contains the center of E, so it is normal in E, and it is its own centralizer in E. If B were finite, E would be finite, since E/B embeds in the automorphism group of B. So B is infinite.

**If R is finite, then k(G) is finite.** If G is finite, k(G) ≤ |G|. Let G be infinite and R finite.

*The algebraic group.* Let 𝐀 be the Zariski closure of G, 𝐀° its identity component, and 𝐑_1 the preimage in 𝐀° of the center of the semisimple group 𝐀°/Rad(𝐀°). It is a solvable normal subgroup of 𝐀. Let 𝐁 = 𝐀/𝐑_1. Its identity component 𝐁° is semisimple with trivial center. So it is the direct product, as an abstract group, of its simple closed normal subgroups 𝐇_τ, τ ∈ Σ, which have trivial center too. Let π_τ : 𝐁° → 𝐇_τ be the projection. (It may fail to be a morphism of varieties in positive characteristic, because of inseparable isogenies; then replace 𝐁 by its quotient by the scheme-theoretic center of 𝐁°. This center is normal in 𝐁 and has only one point, so the quotient map is bijective, and the new 𝐁° is, as an algebraic group, the product of the groups 𝐇_τ/(scheme-theoretic center). We do not change the notation.) G acts on 𝐁° by conjugation and permutes the 𝐇_τ. Let G° be the set of all x in G whose image in 𝐁 lies in 𝐁°. It is a normal subgroup of finite index in G, so it is finitely generated, and its image is dense in 𝐁°.

*The kernel.* Let N be the set of all x in G that act trivially on 𝐁°. We show N = R. The group N ∩ 𝐑_1 is amenable. N/(N ∩ 𝐑_1) embeds in the centralizer of 𝐁° in 𝐁, which meets 𝐁° only in 1, so it is finite. So N is an amenable normal subgroup, and N ⊂ R. Conversely, the image of the finite group R in 𝐁 is normalized by the image of G, which is dense, so by 𝐁. The connected group 𝐁° acts on this finite set by conjugation, so trivially. So R ⊂ N. In particular Σ is not empty, since otherwise G = N = R would be finite.

*An unbounded eigenvalue.* Let τ ∈ Σ, and let 𝔥_τ be the Lie algebra of 𝐇_τ. We claim that there is g in G° such that Ad(π_τ(g)) on 𝔥_τ has an eigenvalue that is not a root of unity. Suppose not. Let Y be a nontrivial irreducible algebraic representation of 𝐇_τ. Its weights are rational linear combinations of the roots. So all eigenvalues of all g in G° on Y are roots of unity. As G° is finitely generated, it acts on Y by matrices over a finitely generated field F_0. The eigenvalues have degree at most dim Y over F_0, and there are only finitely many roots of unity of bounded degree over a finitely generated field (their minimal polynomials have coefficients in the algebraic closure of the prime field in F_0, which is a finite extension of the prime field). So the elements of G° have only finitely many traces on Y. An irreducible group of matrices with finitely many traces is finite (Burnside). But the image of G° in 𝐇_τ is dense, and so infinite, and the kernel of Y is trivial or finite. This is a contradiction.

*The representations.* We choose one τ from each orbit of G on Σ, and for each of them g as above, with an eigenvalue λ_τ that is not a root of unity. Let F_1 ⊂ F be a finitely generated field that contains all these λ_τ, over which the groups 𝐇_σ, their Lie algebras 𝔥_σ for all σ in Σ, and the isomorphisms 𝐇_σ → 𝐇_{xσ} for generators x of G are defined, and such that π_σ(x) ∈ 𝐇_σ(F_1) for all σ in Σ and all x in a finite generating set of G°. Now fix one of the chosen τ. By a lemma of Tits (Lemma 4.1 of the paper quoted above) there is a local field 𝕜 = 𝕜_τ that contains F_1 such that |λ_τ| ≠ 1. As det Ad(π_τ(g)) = 1, some eigenvalue of g on 𝔥_τ has absolute value larger than 1. Let j be the number of eigenvalues of g on 𝔥_τ of the largest absolute value, with multiplicity. Not all eigenvalues are of this kind, by the determinant. For σ in Gτ let W_σ = ∧^j(𝔥_σ ⊗ 𝕜). On W_τ the element g has exactly one eigenvalue of largest absolute value, with multiplicity one, and this absolute value is larger than 1. Take a composition series of the G°-representation W_τ. In exactly one factor U = M/M′ this eigenvalue occurs. So g is proximal on U, and this eigenvalue lies in 𝕜. G acts on the direct sum of the W_σ and permutes them. For x in G the subspaces xM′ ⊂ xM ⊂ W_{xτ} are invariant under G°, and they depend only on the coset xG°. So the set S_τ of all pairs (xM, xM′) is finite, G acts on it transitively, and G° acts trivially. For s = (xM, xM′) let V_s = xM/xM′. Let S be the union of the sets S_τ for the chosen τ. For every σ in Σ there is s in S such that V_s is a factor of W_σ. We say that s *lies over* σ.

*The assumptions of Theorem A.* The representation of G° on V_s, for s over σ, is the restriction of an algebraic representation of 𝐇_σ over 𝕜_s: the stabilizers of xM and xM′ in 𝐇_σ are closed and contain the image of G°, which is dense. (The points π_σ(g), g ∈ G°, lie in 𝐇_σ(F_1). A set of F_1-points that is dense over F is dense over every extension field of F_1: write a function that vanishes on it as Σ c_if_i with c_i linearly independent over F_1 and f_i defined over F_1; then every f_i vanishes on it.)

- (A1): Let O = S_τ be an orbit of G in S, and 𝐏 the product of the groups 𝐇_σ, σ ∈ Gτ. For g in G° let π(g) ∈ 𝐏 be the point with the coordinates π_σ(g). A set {g ∈ G° : f((g|V_t)_{t ∈ O}) = 0} is the set of all g in G° with f̃(π(g)) = 0, for a regular function f̃ on 𝐏 with coefficients in 𝕜_τ. Write f̃ = Σ c_if_i with c_i in 𝕜_τ linearly independent over F_1 and f_i defined over F_1. As π(g) is a point over F_1, the condition says that f_i(π(g)) = 0 for all i. So the set is the preimage in G° of a closed subset of 𝐁° over F. This is so for all orbits, with the same field F_1. As the image of G° is dense in the irreducible variety 𝐁°, (A1) holds.
- (A2): U is irreducible by its choice, and so are its images V_s, since G° is normal.
- (A3): For U take the powers of the proximal element g, and for the image under x the powers of xgx^{−1}.
- (A4): 𝐇_σ is equal to its own commutator group. So det(g|V_s) = 1 for g in G°. In particular d_s ≥ 2, because g has an eigenvalue of absolute value larger than 1 on U.
- (A5): Suppose that b^{−1}g^{−1}bg acts as a scalar on V_s for all g in G° and all s. Let σ ∈ Σ and let s lie over σ. The elements of 𝐇_σ that act on V_s as scalars form a proper closed normal subgroup, since V_s is irreducible of dimension at least 2. As 𝐇_σ is simple with trivial center, this subgroup is trivial. (Here 𝐇_σ is taken over an algebraic closure of 𝕜_s. It is still connected and simple with trivial center, because F and this field have a common extension over F_1. A proper closed normal subgroup is finite, so central.) So π_σ(g) = π_σ(b^{−1}gb) for all g in G°. Both sides are morphisms in g on 𝐁°, and G° is dense. So π_σ(h) = π_σ(b^{−1}hb) for all h in 𝐁° and all σ. So b acts trivially on 𝐁°, and b ∈ N = R. If x is in K, then x^{−1}g^{−1}xg acts as a scalar on every V_s, so x ∈ R by what we have just shown. Conversely R acts trivially on 𝐁°, so on every W_σ and V_s, and R ⊂ K. So K = R is finite.

By Theorem A, k(G) ≤ |R| + Σ_s (d_s − 1) − 1. This is finite. ∎
