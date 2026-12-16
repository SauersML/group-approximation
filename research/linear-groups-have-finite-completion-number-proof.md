---
rg: 2
id: linear-groups-have-finite-completion-number-proof
kind: route
title: An element that spoils as many long elements as possible is near to one of finitely many directions, so such elements are isolated and may take the role of the identity
target: linear-groups-have-finite-completion-number
requires: [tile-cost-gap-for-linear-groups, completing-finite-sets-counts-direct-factors]
---
This proof is an addition to the proof of `tile-cost-gap-for-linear-groups` by ga-trees. We quote it as [T]. We take over its notation and the following parts of it: Step 1 (generic elements, (Gen), Lemma 1), the limits (1) in Step 2 and the conditions (G2) to (G5) there, the word "near" in Step 3, the function μ with its rule (5) in Step 4, and Steps 7 to 9. The condition (G1) is changed, and the g′_i are now chosen before the g_i. The tiling itself is made with the proposition in Section 3 of the proof of `completing-finite-sets-counts-direct-factors`, quoted as [C].

## 1. Setting

Let ρ_j : G → PGL(W_j), j = 1, …, q, be as in part 1 of the statement, d_j = dim W_j, and K the common kernel, which is finite. Let D = Σ_j (d_j − 1) and L = |K| + D − 1. So L ≥ D ≥ d_j − 1 for all j. Let Ḡ = G/K. For a matrix of norm 1 that lifts ρ_j(g) we write again ρ_j(g). It is unique up to a scalar of absolute value 1, and it depends only on the image of g in Ḡ.

Let F ⊂ G be finite and not empty. We may assume 1 ∈ F: otherwise take f in F and a tile T that contains f^{−1}F; then fT is a tile that contains F. Let 𝓑 = FF^{−1}. It contains F and F^{−1}, and 𝓑 = 𝓑^{−1}.

Let s_n be the sequence of Lemma 1 of [T], with limits v_j ⊗ φ_j of ρ_j(s_n) and v_j^− ⊗ φ_j^− of ρ_j(s_n^{−1}). Then

(1.1) φ_j(v_j^−) = 0 for every j.

Indeed ρ_j(s_n)ρ_j(s_n^{−1}) is a scalar matrix for every n. So its limit φ_j(v_j^−) v_j ⊗ φ_j^− is a scalar matrix. Its rank is at most 1 < d_j, so it is 0.

As in [T] let z_i = g_is_ng′_i for i = 1, …, L, with g_i and g′_i in the subgroup G° of [T]. For fixed j (which we often do not write) let

v_i = ρ(g_i)v, φ_i = φρ(g′_i), u_i = ρ(g′_i)^{−1}v^−, ψ_i = φ^−ρ(g_i)^{−1}, scaled to norm 1.

For n → ∞ we have ρ(z_i) → v_i ⊗ φ_i and ρ(z_i^{−1}) → u_i ⊗ ψ_i, for suitable lifts. By (1.1), φ_i(u_i) = 0.

## 2. More conditions on the positions

Let d = d_j. For a set I ⊂ {1, …, L} with d − 1 elements let w_I ∈ W_j be the vector with χ(w_I) = det(φ_i (i ∈ I), χ) for all linear forms χ, with the φ_i in increasing order. If the φ_i, i ∈ I, are linearly independent, then w_I ≠ 0 and w_I spans the line ⋂_{i ∈ I} ker φ_i. In this case let v_I be a multiple of w_I of norm 1.

**Lemma 1.** The g_i and g′_i in G° can be chosen such that for every j the following holds, for all b in 𝓑, all i, k in {1, …, L} and all I, I′ with d_j − 1 elements:

- (G1) any d_j − 1 of the φ_i are linearly independent, and any d_j of them if L ≥ d_j;
- (G2) ρ(b)v_i and v_k are not proportional, except if i = k and ρ(b) = 1;
- (G3) ρ(b)v_i and u_k are not proportional;
- (G4) ψ_k(v_i) ≠ 0 if i ≠ k;
- (G5) u_i and u_k are not proportional if i ≠ k;
- (G6) ρ(b)v_I and v_k are not proportional;
- (G7) if ρ(b) ≠ 1, then ρ(b)v_I is proportional neither to v_{I′} nor to u_k;
- (G8) ψ_k(v_I) ≠ 0.

*Proof.* We choose first the g′_i. The conditions (G1), (G5) and (G7) contain only these. We say what we call the *failure* of a condition:

- (G1) fails if the linear forms are linearly dependent; (G5) fails if u_i and u_k are proportional;
- (G7) for I, I′ fails if φ_i(ρ(b)w_I) = 0 for all i in I′;
- (G7) for I, k fails if φ_i(ρ(b)^{−1}u_k) = 0 for all i in I.

Here and below ρ(b) = 1 is meant in PGL(W_j). If (G1) holds and neither of the last two failures occurs, for any j, any b in 𝓑 with ρ_j(b) ≠ 1 and any I, I′, k, then (G7) holds. Each failure is given by the vanishing of polynomials that are homogeneous in the entries of ρ_j(g′_i) and, separately, in the entries of ρ_j(g′_i)^{−1}, for each i. Up to a scalar the inverse is the adjugate matrix. So for fixed values of all variables but one this defines a closed subset of G°.

*It is enough that no single condition fails always.* Let C_1, …, C_r be proper subsets of (G°)^L that are closed in each variable, when the others are fixed. We show by induction on L that they do not cover (G°)^L. For each C_a the set of all g in G° such that C_a contains all points with first coordinate g is an intersection of closed sets, so it is closed, and it is not G°. As G° is irreducible, there is a g outside all these sets. For this g apply the induction hypothesis to the other L − 1 variables.

*No single condition fails always.*

- (G1) and (G5): choose the g′_i one after the other with (Gen).
- (G7) for I ≠ I′: choose k in I′ that is not in I. Choose the g′_i with i in I such that w_I ≠ 0, and then g′_k with φ_k(ρ(b)w_I) ≠ 0, by (Gen).
- (G7) for I = I′: let ρ(b) ≠ 1. There is g in G° such that φρ(g)ρ(b) and φρ(g) are not proportional. Otherwise all φρ(g) with g in G° are eigenvectors of ρ(b), acting on linear forms from the right. There are finitely many eigenspaces, and each of them defines a closed set of elements g. As G° is irreducible, one eigenspace contains all φρ(g). By (Gen) these span the dual space. So ρ(b) is a scalar matrix, a contradiction. Now fix k in I and let g′_k = g. Choose the other g′_i, i in I, by (Gen) one after the other such that the d linear forms φ_i (i ∈ I) and φ_kρ(b) are linearly independent. Then φ_k(ρ(b)w_I) = ± det(φ_i (i ∈ I), φ_kρ(b)) ≠ 0. (For d = 2 there are no other g′_i.)
- (G7) for I and k, if I contains some i ≠ k: choose g′_k, and then g′_i with φ_i(ρ(b)^{−1}u_k) ≠ 0 by (Gen).
- (G7) for I and k, if I = {k}, so d = 2: as φ_k(u_k) = 0, the vector u_k is a multiple of w_I. So this is the case I = I′ for b^{−1}, which is in 𝓑 too.

Now fix the g′_i and choose g_1, …, g_L one after the other. For (G2) and (G4) see [T]. For (G3) and (G6) the vector ρ(g_k)v must avoid finitely many lines, and for (G8) we need φ^−(ρ(g_k)^{−1}v_I) ≠ 0 for finitely many vectors v_I. By (Gen) this is possible. ∎

## 3. Directions

A matrix A of norm 1 is η-*near to* a vector e of norm 1 if ‖A − e ⊗ χ‖ ≤ η for a linear form χ. Let 𝓔_j be the finite set of all vectors v_i and v_I in W_j. We choose constants in the following order, for all j at once.

- δ > 0 such that |ψ_k(v_i)| ≥ δ for i ≠ k and |ψ_k(v_I)| ≥ δ for all k and I. This is possible by (G4) and (G8).
- η_1 > 0 such that no A of norm 1 is η_1-near to two vectors that are not proportional and belong to the finite list of all normed vectors ρ_j(b)e, with b in 𝓑 and e in 𝓔_j, and all u_k. This is possible by compactness, as in [T].
- η ∈ (0, η_1] such that (3.2) and (3.3) below hold for all large n.
- ε ∈ (0, 1) such that for every A of norm 1, first, at most d_j − 1 indices i satisfy ‖φ_iA‖ < 2ε, and second, if ‖φ_iA‖ < 2ε for all i in a set I with d_j − 1 elements, then A is η-near to v_I. This is possible by compactness: if φ_iA = 0 for d_j indices, then A = 0 by (G1); and if φ_iA = 0 for all i in I, then the image of A lies in the line of v_I, so A = v_I ⊗ χ for some χ.
- n large, depending on all this and on F, such that (3.1), (3.3) and the estimates in Section 5 hold.

(3.1) *If ‖A‖ = 1 and ‖φ_iA‖ ≥ 2ε, then for large n ‖ρ_j(z_i)A‖ ≥ ε, and the multiple of ρ_j(z_i)A of norm 1 is η-near to v_i.* For ρ_j(z_i)A tends to v_i ⊗ φ_iA, uniformly in A.

(3.2) *If A is η-near to e ∈ 𝓔_j and b ∈ 𝓑, then the multiple of ρ_j(b)A of norm 1 is η_1-near to the normed vector ρ_j(b)e.*

(3.3) *If A is η-near to e, where e = v_i with i ≠ k, or e = v_I with any I, then for large n ‖ρ_j(z_k^{−1})A‖ ≥ δ/4, and the multiple of ρ_j(z_k^{−1})A of norm 1 is η_1-near to u_k.*

For (3.2) and (3.3) write A = e ⊗ χ + E with ‖E‖ ≤ η, so ‖χ‖ ≥ 1 − η. Then ρ(b)A = ρ(b)e ⊗ χ + ρ(b)E. And ρ(z_k^{−1})A tends to u_k ⊗ ψ_kA, uniformly in A, with ψ_kA = ψ_k(e)χ + ψ_kE, which has norm at least δ(1 − η) − d_jη ≥ δ/2 for small η.

## 4. Good indices, crowded elements, roles

Let y be in Ḡ. An index i is *good* for y if ‖φ_iρ_j(y^{−1})‖ ≥ 2ε for all j. By the choice of ε, for every j at most d_j − 1 indices violate this. So at most D indices are not good. We call y *crowded* if exactly D indices are not good. Then for every j exactly d_j − 1 indices violate the condition for j. Let I_j(y) be the set of them. So

- if y is not crowded, at least L − (D − 1) = |K| indices are good for y;
- if y is crowded, L − D = |K| − 1 indices are good for y, and ρ_j(y^{−1}) is η-near to v_{I_j(y)} for every j.

We use the proposition of [C] with "free" = good. A role for y is z̄_i with i good for y, or 1 if y is crowded, and the centre is γ = yρ^{−1} for the role ρ. (Here and in Section 5 a letter ρ without index is a role.)

(4.1) *Let γ be the centre for y and a role ρ. For every j let e_j = v_i if ρ = z̄_i, and e_j = v_{I_j(y)} if ρ = 1. Then ρ_j(γ^{−1}) is η-near to e_j for every j.* For ρ = 1 this was just said. For ρ = z̄_i we have γ^{−1} = z̄_iy^{−1}, and (3.1) applies.

(4.2) *If z̄_k ≠ ρ, then ρ_j(z_k^{−1}γ^{−1}) is η_1-near to u_k for every j.* This is (3.3), since e_j is v_i with i ≠ k, or v_I.

(4.3) *If y is crowded, t ∈ F̄ and t ≠ 1, then yt is not crowded.* Let b in 𝓑 be a preimage of t^{−1}. It is not in K. So there is a j with ρ_j(b) ≠ 1. If yt is crowded, then ρ_j((yt)^{−1}) is η-near to v_{I_j(yt)}. As (yt)^{−1} = t^{−1}y^{−1}, by (3.2) it is also η_1-near to ρ_j(b)v_{I_j(y)}, normed. This contradicts (G7) and the choice of η_1.

## 5. The conditions of the proposition

For large n the images z̄_i in Ḡ are different, since ρ_j(z_i^{−1}) is near to u_i and (G5) holds. They are not in F̄, since μ(z_i) → ∞. Let T = F ∪ {z_1, …, z_L}. The numbers of good indices are as the proposition wants.

**(b)** Let γ and γ′ be the centres for y, ρ and y′, ρ′, with vectors e_j and e′_j as in (4.1). Suppose γt = γ′t′ with t, t′ in T̄, t ≠ ρ, t′ ≠ ρ′, and γ ≠ γ′.

- *t, t′ ∈ F̄.* Then γ′^{−1} = t′t^{−1}γ^{−1}. Let b in 𝓑 be a preimage of t′t^{−1} = γ′^{−1}γ ≠ 1. It is not in K, so ρ_j(b) ≠ 1 for some j. By (3.2) and (4.1), ρ_j(γ′^{−1}) is η_1-near to ρ_j(b)e_j, normed, and to e′_j. These two are not proportional, by (G2) if both are of the kind v_i, by (G6) for b or b^{−1} if they are of different kinds, and by (G7) if both are of the kind v_I. A contradiction.
- *t ∈ F̄ and t′ = z̄_k.* (The other case is the same with the roles exchanged.) Let w = γt = γ′z̄_k, and let b in 𝓑 be a preimage of t^{−1}. For every j, ρ_j(w^{−1}) is η_1-near to ρ_j(b)e_j, normed, by (3.2), and to u_k by (4.2). If ρ = z̄_i, then e_j = v_i, against (G3). If ρ = 1, then t ≠ 1, so b is not in K. For a j with ρ_j(b) ≠ 1 this contradicts (G7).
- *t = z̄_k and t′ = z̄_{k′}.* By (4.2), ρ_j(w^{−1}) is η_1-near to u_k and to u_{k′}. By (G5) k = k′, so γ = γ′, a contradiction.

**(c)** Let μ be the function of Step 4 of [T], with d = d_1. It is bounded from below, and μ(gg′) = μ(g) + μ(g′) + d log‖AB‖ for lifts A, B of norm 1 of ρ_1(g) and ρ_1(g′). For y in Ḡ let N(y) = μ(y^{−1}). There is a constant κ, which depends only on F, with N(yt) ≥ N(y) − κ for all y in Ḡ and t in F̄. Let h(y) = N(y) if y is not crowded, and h(y) = N(y) − κ − 2 if y is crowded. As 1 ∈ F, κ ≥ 0. So N − κ − 2 ≤ h ≤ N, and h is bounded from below. Let γ be the centre for y and ρ, and y′ = γt with t in T̄, t ≠ ρ. We show h(y′) > h(y) + 1.

- *ρ = z̄_i.* By (3.1), N(γ) = μ(z_iy^{−1}) ≥ N(y) + μ(z_i) + d log ε. If t is in F̄, then N(y′) ≥ N(γ) − κ. If t = z̄_k, then k ≠ i, and by (3.3) N(y′) = μ(z_k^{−1}γ^{−1}) ≥ N(γ) + μ(z_k^{−1}) + d log(δ/4). As μ(z_i) and μ(z_k^{−1}) tend to infinity with n, we get h(y′) ≥ N(y′) − κ − 2 > N(y) + 1 ≥ h(y) + 1 for large n.
- *ρ = 1.* Then y is crowded and γ = y. If t is in F̄, then t ≠ 1, so y′ is not crowded by (4.3), and h(y′) = N(y′) ≥ N(y) − κ = h(y) + 2. If t = z̄_k, then N(y′) ≥ N(y) + μ(z_k^{−1}) + d log(δ/4) by (3.3), and h(y′) > h(y) + 1 for large n.

So T is a tile, with |F| + L = |F| + |K| + D − 1 elements. This proves part 1. ∎

## 6. Linear groups and examples

*Part 2.* (In [T] the letter K is used for the field of the matrices in this part.) Let G be an infinite linear group whose largest amenable normal subgroup A is finite. Steps 7 to 9 of [T] fix a finitely generated subgroup Γ_0 of G and numbers d_O ≥ 2 for at least one index O, and show for every finite nonempty F ⊂ G: the group Γ generated by Γ_0 and F has representations ρ_O into PGL_{d_O} over local fields, which are strongly irreducible and have contracting sequences, and their common kernel has at most |A| elements. By part 1, F lies in a tile of Γ with at most |F| + |A| + Σ_O (d_O − 1) − 1 elements. A tile of Γ is a tile of G. ∎

*Part 3.* For d ≥ 2 the action of SL_d(ℤ) on ℝ^d is strongly irreducible, since subgroups of finite index are Zariski dense in SL_d (Borel). There are contracting sequences: the powers of a matrix in SL_d(ℤ) with positive entries, by Perron's theorem; for instance of the product of an upper and a lower triangular matrix with ones on the diagonal and positive integers above, respectively below, the diagonal. The kernel in PGL_d(ℝ) consists of the scalar matrices, so it is {1} for odd d and {1, −1} for even d. Part 1 gives k ≤ 1 + (d − 1) − 1 = d − 1 for odd d and k ≤ 2 + (d − 1) − 1 = d for even d.

For F_2 × SL_3(ℤ) embed F_2 into SL_2(ℤ) as a subgroup of finite index that does not contain −1, and take the two actions on ℝ² and ℝ³. A subgroup of finite index in F_2 × SL_3(ℤ) projects onto subgroups of finite index in SL_2(ℤ) and SL_3(ℤ), so both actions are strongly irreducible. They have contracting sequences, since a power of every matrix in SL_2(ℤ) lies in F_2. The common kernel is trivial, so k ≤ 1 + (1 + 2) − 1 = 3.

*Lower bounds.* k(SL_3(ℤ)) ≥ 1 and k(F_2 × SL_3(ℤ)) ≥ 2 by parts 1 and 2 of `completing-finite-sets-counts-direct-factors` with trivial K: both factors have elements of infinite order. ∎
