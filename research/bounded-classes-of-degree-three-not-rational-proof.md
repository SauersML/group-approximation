---
rg: 2
id: bounded-classes-of-degree-three-not-rational-proof
kind: route
title: Suspend the Euler class of SL_2(ℤ[1/2]) into an amalgam of two groups without third bounded cohomology and fill a torus
target: bounded-classes-of-degree-three-not-rational
requires: []
---
All chains and cochains are in the bar complex. C_n(G) is spanned by the symbols [x_1|…|x_n], with ∂[x|y] = [y] − [xy] + [x] and ∂[x|y|z] = [y|z] − [xy|z] + [x|yz] − [x|y]. For a bounded cochain c and chains that depend on m, O(1) means bounded independently of m.

## 1. The groups Λ and B and the element τ

**The representation.** For k in GL_2 let R(k) = det(k)⁻² · Sym⁴(k), on the space V of dimension five. Then det R(k) = det(k)^{−10+10} = 1, and scalars act trivially. So R is a homomorphism PGL_2 → SL_5. It is injective over ℚ and over 𝔽_7. It maps GL_2(ℤ[1/2]) to SL_5(ℤ[1/2]).

**The group B.** B is the group of all b in SL_5(ℤ[1/2]) with b mod 7 in R(PSL_2(𝔽_7)), where PSL_2(𝔽_7) ⊂ PGL_2(𝔽_7) is the subgroup of elements whose determinant is a square. It has finite index in SL_5(ℤ[1/2]).

**B ∩ R(PGL_2(ℚ)) = R(Λ).** Let k be in PGL_2(ℚ) with R(k) in SL_5(ℤ[1/2]). For every odd prime p the elements of PGL_2(ℚ_p) that preserve the lattice Sym⁴(ℤ_p²) form a compact group that contains the maximal compact group PGL_2(ℤ_p), so they are equal to it. So k is in PGL_2(ℤ_p) for all odd p, and k is represented by a matrix in GL_2(ℤ[1/2]). Its determinant is ±2^j. Now R(k) is in B if and only if this is a square mod 7. Since 2 = 3² and −1 is not a square mod 7, this means that the determinant is positive.

**Facts about Λ.** PSL_2(ℤ[1/2]) has index two in Λ. Λ acts on the circle ℝP¹ and preserves the orientation. Let e be the Euler class and e_b the bounded Euler class of this action.

- (Λ1) Λ is finitely presented, H_i(Λ; ℤ) is finitely generated for all i, H_1(Λ; ℚ) = 0, and there is an integral 2-cycle z_0 on Λ with ⟨e, z_0⟩ = E ≥ 1.
- (Λ2) H²_b(Λ; ℝ) = ℝ · e_b.

For SL_2(ℤ[1/2]) instead of Λ this is in Proposition 3.1 of Heuer and Löh and its proof. It passes to the quotient by ±1, because the kernel is finite. PSL_2(ℤ[1/2]) is an amalgam of finitely generated virtually free groups, so it is of type F_∞, and so is Λ, which contains it with finite index. This gives the finite presentation and the finitely generated homology. The other statements pass to Λ, because the restriction to a subgroup of finite index is injective in cohomology and in bounded cohomology with real coefficients, and e and e_b restrict to e and e_b. (If e is defined by the action on rays instead of lines, it changes by a nonzero factor only.)

**Facts about B.**

- (B1) B is finitely presented, and H_i(B; ℤ) is finitely generated for all i (Borel and Serre).
- (B2) H³_b(B; ℝ) = 0. Monod (arXiv 2407.01709, Theorem on discrete groups with isotropic Archimedean places, and the remark on general irreducible lattices after it) proves Hⁿ_b(B; ℝ) ≅ Hⁿ_cb(SL_5(ℝ); ℝ) for n < 2(4 + 4) = 16. One can also combine the corollary on irreducible lattices in arXiv 0710.5361 with the vanishing for SL_5(ℚ_2) in arXiv 2407.01709. And H³_cb(SL_n(ℝ); ℝ) = 0 for all n ≥ 2: for n = 2 by Burger and Monod, for general n by Monod's *Stabilization for SL_n in bounded cohomology*, Theorem 1.2. Both are stated together in [arXiv 2301.00476](https://arxiv.org/abs/2301.00476), Theorem 6.3.2.
- (B3) H_1(B; ℚ) = H_2(B; ℚ) = H_3(B; ℚ) = 0.

*Proof of (B3).* B acts on the Bruhat–Tits building of SL_5(ℚ_2), which is contractible, and preserves types. By strong approximation B is dense in SL_5(ℚ_2). So it acts transitively on the chambers, and the quotient is one closed chamber Δ, a simplex. The stabilizer B_σ of a face σ of Δ is the intersection of B with a compact open subgroup of SL_5(ℚ_2). It contains with finite index a group GL_5(ℚ) ∩ K, where K is a principal congruence subgroup of some level ≥ 3 in the finite adeles: a rational matrix in K has determinant ±1 and ≡ 1 modulo the level, so determinant 1. So B_σ is a congruence subgroup of GL_5(ℚ) in the sense of Li and Sun. They (Theorem 1.8 and the example for GL(n)) show for such groups H^q(B_σ; ℂ) = H^q_ct(°G; ℂ) for q ≤ 5 − 2 = 3, where °G is the group of real matrices with determinant ±1. This is contained in H^q_ct(SL_5(ℝ); ℂ), which is an exterior algebra on generators of degree 5 and 9. So H^q(B_σ; ℝ) = 0 for q = 1, 2, 3. In the spectral sequence E_1^{p,q} = ⊕_{dim σ = p} H^q(B_σ; ℝ) ⇒ H^{p+q}(B; ℝ) the rows 1, 2, 3 are zero, and the row q = 0 is the cochain complex of the simplex Δ. So Hⁱ(B; ℝ) = 0 for i = 1, 2, 3. ∎

**The element g.** g has determinant 1, trace 1/2 and the eigenvalues λ^{±1} with λ = (1 + √−15)/4. We write g also for R(g). As in `simplicial-volumes-of-one-group-accumulate-at-zero-proof`, the rotation number ρ of g on ℝP¹ is irrational. The space V over ℚ is the sum of g-invariant subspaces V_2, V_1, V_0 of dimensions 2, 2, 1, on which g has the eigenvalues λ^{±4}, λ^{±2}, 1.

**The element τ.** Let m_0 be the matrix with rows (0, 1) and (1, 0). Then m_0 g m_0⁻¹ = g⁻¹ and det m_0 = −1. Let m_1 = 1 + g. It commutes with g, its determinant is 1 + 1/2 + 1 = 5/2, and the quotient of its eigenvalues is (1 + λ)/(1 + λ⁻¹) = λ. So R(m_1) has the eigenvalues λ^{±2}, λ^{±1}, 1 on V_2, V_1, V_0. Let s be the linear map that is 1 on V_2, 4 on V_1 and 1/16 on V_0. Its determinant is 4² · 1/16 = 1. Let y = R(m_1)s, let N = 15^M with M ≥ 1 large, and

τ = R(m_0) y^N.

Since y commutes with g, we have τ g τ⁻¹ = g⁻¹. Also det τ = 1. We show that τ is in B.

- *Primes p other than 2, 3, 5.* The three characteristic polynomials of g on V_2, V_1, V_0 are pairwise coprime mod p: up to units, the differences of eigenvalues from different V_j are λ − λ⁻¹ = √−15/2, λ² − λ⁻² = √−15/4, and λ³ − λ⁻³ = (√−15/2)(1/4 − 1). Only 2, 3, 5 divide their norms. So V_2 ⊕ V_1 ⊕ V_0 is also a decomposition of the lattice over ℤ_p, and s is in SL_5(ℤ_p). Since det m_1 = 5/2, also R(m_1) is in SL_5(ℤ_p). So τ is in SL_5(ℤ_p).
- *p = 3 and p = 5.* Both are ramified in K = ℚ(√−15). Let 𝔭 be the prime over p. Then √−15 is in 𝔭, so 4λ = 1 + √−15 ≡ 1 mod 𝔭. The eigenvalues of y are λ^{±2} on V_2, 4λ^{±1} on V_1 and 1/16 on V_0. All of them are ≡ 1 mod 𝔭, because 16 ≡ 1 mod 15. (For 4λ⁻¹ note λλ̄ = 1, so λ⁻¹ = λ̄ and 4λ⁻¹ = 1 − √−15.) So their powers with exponent 15^M tend to 1 for M → ∞. Since y is diagonalizable, y^N tends to the identity of V ⊗ ℚ_p. For large M it is in SL_5(ℤ_p), and so is τ. (An exact calculation shows that M = 1 is enough.)
- *Mod 7.* The order of 4 and of 16 mod 7 is 3, which divides N. So s^N ≡ 1 and τ ≡ R(m_0 m_1^N) mod 7. The determinant of m_0 m_1^N is −(5/2)^N, and 5/2 ≡ −1 mod 7. Since N is odd, it is ≡ 1, a square. So τ mod 7 is in R(PSL_2(𝔽_7)).

So τ is in B. No odd or even power τ^b with b ≠ 0 is in R(Λ): V_0 is spanned by the square of the quadratic form that g preserves, so every element of R(PGL_2(ℚ)) that normalizes ⟨g⟩ acts on V_0 as 1, but τ^b acts as 16^{−bN}. In particular τ is not in R(Λ). An element g^aτ^b is in R(Λ) only if τ^b is. So D = ⟨g, τ⟩ is a semidirect product ⟨g⟩ ⋊ ⟨τ⟩ of two infinite cyclic groups with D ∩ R(Λ) = ⟨g⟩.

## 2. A bounded class on L

L = B_1 *_Λ B_2, where B_1 and B_2 are copies of B.

**Invariant measures.** *For every b in B outside Λ the group Λ ∩ bΛb⁻¹ preserves a probability measure on ℝP¹.* Let K be this group. If K is Zariski dense in R(PGL_2), then so is b⁻¹Kb ⊂ Λ, and b normalizes the algebraic group R(PGL_2). Every automorphism of PGL_2 over ℚ is inner, and V is absolutely irreducible, so b is a scalar times an element of R(PGL_2(ℚ)). The scalar c is rational with c⁵ = 1, so c = 1, and b is in B ∩ R(PGL_2(ℚ)) = Λ. This is excluded. So the Zariski closure of K is a proper algebraic subgroup of PGL_2. Such a group is virtually solvable, so K is amenable and preserves a probability measure on the compact space ℝP¹.

Let S = B ×_Λ ℝP¹, a bundle of oriented circles S_C over the cosets C in B/Λ. For distinct cosets C, C′ choose a probability measure μ_{C,C′} on S_C with bμ_{C,C′} = μ_{bC,bC′} for all b in B. This is possible, because the stabilizer of the pair (C, C′) is conjugate to a group as above. Choose also a point ξ in S_Λ. For x in B and a coset C let m_C(x) be the point measure at xξ if x is in C, and μ_{C,xΛ} otherwise. Let or be the orientation cocycle on triples of points of an oriented circle. It takes the values 0, 1, −1, is alternating, and satisfies the cocycle identity. Put

a_C(x_0, x_1, x_2) = ∫∫∫ or dm_C(x_0) dm_C(x_1) dm_C(x_2),

and P(x_0, x_1, x_2) = Σ a_C(x_0, x_1, x_2), where C runs over the different cosets among x_0Λ, x_1Λ, x_2Λ. We use homogeneous cochains here; the symbol [x_1|x_2|…] corresponds to the tuple (1, x_1, x_1x_2, …). Each a_C is alternating and satisfies δa_C = 0. P is B-invariant and |P| ≤ 3.

**The cocycle c = δP.** Let x_0, …, x_3 be in B, and sum δa_C(x_0, …, x_3) = 0 over all cosets C among the x_iΛ. The terms that are not in δP are those where C = x_iΛ contains only x_i and x_i is omitted. So

c(x_0, …, x_3) = −Σ_i (−1)^i a_{x_iΛ}(…, x̂_i, …), the sum over all i for which x_i is alone in its coset.

In these terms m_C(x_j) = μ_{C,x_jΛ} for j ≠ i. So c depends only on the four cosets. If two of the cosets are equal, then c = 0: in each term the two equal cosets give the same measure twice, and or is alternating. So c is a bounded B-invariant alternating cocycle on (B/Λ)⁴ that vanishes unless the four cosets are different. And P restricted to Λ is the cocycle or(x_0ξ, x_1ξ, x_2ξ), which represents 2e_b up to sign.

**The cocycle Ω on L.** Let 𝒯 be the Bass–Serre tree of L. Its edges are the cosets xΛ, and its vertices of the first type are the cosets of B_1. For a vertex v of the first type and an edge ε let π_v(ε) be the edge at v in the direction of ε (it is ε if ε contains v). The edges at v = hB_1 correspond to B/Λ, up to the action of B, so c defines a cocycle c_v on quadruples of edges at v. Put

Ω(x_0, …, x_3) = Σ_v c_v(π_v(x_0Λ), …, π_v(x_3Λ)).

For four edges in a tree there is at most one vertex at which they have four different directions. So the sum has at most one nonzero term, Ω is bounded and L-invariant, and δΩ = 0.

**A value of Ω.** By (B3) there are rational 3-chains X_i on B_i with ∂X_i = z_0, i = 1, 2. Then v_0 = X_2 − X_1 is a rational 3-cycle on L. *We have Ω(v_0) = ±2E ≠ 0.* For x in B_1 all edges xΛ contain the vertex v = B_1. At any other vertex of the first type they all have the same direction. So Ω(X_1) = c(X_1) = P(∂X_1) = P(z_0) = ±2E. For x in B_2 all edges xΛ contain the vertex B_2, which is of the second type. At a vertex of the first type they again have the same direction, also if one of them contains this vertex. So Ω(X_2) = 0.

## 3. All bounded classes on L, and the torus

**The factor x.** Let ω be a bounded 3-cocycle on L. By (B2) there are bounded 2-cochains ψ_i on B_i with δψ_i = ω on B_i. On Λ the difference ψ_2 − ψ_1 is a bounded cocycle. Let ε be a bounded integral cocycle on Λ that represents e_b; an explicit one is given below. By (Λ2) there are a real number x and a bounded 1-cochain η on Λ with

ψ_2 − ψ_1 = xε + δη on Λ.

So ω(v_0) = ψ_2(z_0) − ψ_1(z_0) = xE. In particular x depends only on the class of ω in H³(L; ℝ).

**The torus.** t = τ_1⁻¹τ_2 commutes with g. It acts on 𝒯 without a fixed point, because τ_1⁻¹ is in B_1 and τ_2 in B_2, both outside Λ. So T = ⟨g, t⟩ ≅ ℤ². For m ≥ 1 let

Z_m = [t|g^m] − [g^m|t], A_{i,m} = [τ_i|g^m] − [g^{−m}|τ_i], Y_m = [τ_1|t|g^m] − [τ_1|g^m|t] + [g^{−m}|τ_1|t].

From τ_1t = τ_2, τ_ig^m = g^{−m}τ_i and tg^m = g^mt one gets

∂A_{i,m} = [g^m] − [g^{−m}] and ∂Y_m = Z_m − A_{2,m} + A_{1,m}. (1)

Z_1 represents a generator of H_2(T; ℤ), and Z_m represents m times this class.

**Fillings.** By (Λ1) there is a rational 2-chain F_1 on Λ with ∂F_1 = [g] − [g⁻¹]. Put

G_m = −Σ_{k=1}^{m−1} ([g|g^k] − [g⁻¹|g^{−k}]), F_m = mF_1 + G_m. Then ∂F_m = [g^m] − [g^{−m}]. (2)

By (1) and (2) A_{i,1} − F_1 is a 2-cycle on B_i. By (B3) it is ∂W_i for a rational 3-chain W_i on B_i. Put W = W_2 − W_1 + Y_1. By (1) ∂W = Z_1.

The chain A_{i,m} − mA_{i,1} − G_m is a 2-cycle on D_i = ⟨g, τ_i⟩. This is the group of a Klein bottle, so H_2(D_i; ℚ) = 0, and the cycle is ∂U_{i,m} for a 3-chain U_{i,m} on D_i. So

∂(mW_i + U_{i,m}) = A_{i,m} − F_m. (3)

Finally Z_m − mZ_1 = ∂S_m for a 3-chain S_m on T. Let W^{(m)} = (mW_2 + U_{2,m}) − (mW_1 + U_{1,m}) + Y_m. By (1) and (3) ∂W^{(m)} = Z_m. The 3-chain

W^{(m)} − mW − S_m = U_{2,m} − U_{1,m} + Y_m − mY_1 − S_m

is a cycle on the subgroup of L that is generated by g, τ_1 and τ_2. Since D_i ∩ Λ = ⟨g⟩, this subgroup is D_1 *_{⟨g⟩} D_2 = ⟨g⟩ ⋊ F, where F is free on τ_1 and τ_2. It has cohomological dimension two, so its third homology is 0. So this cycle is a boundary, and

ω(W^{(m)}) = mω(W) + ω(S_m). (4)

**The value on the filling.** T is amenable, so there is a bounded 2-cochain κ on T with δκ = ω on T. Every bounded 2-cocycle on T is zero on Z_1, so κ(Z_1) does not depend on the choice of κ. Put Θ(ω) = ω(W) − κ(Z_1).

**Lemma.** Θ(ω) = xΘ_0, where Θ_0 is irrational and does not depend on ω.

*Proof.* We have ω(S_m) = κ(Z_m) − mκ(Z_1), so by (4) mΘ(ω) = ω(W^{(m)}) − κ(Z_m) = ω(W^{(m)}) + O(1). By (3)

ω(W^{(m)}) = ψ_2(A_{2,m} − F_m) − ψ_1(A_{1,m} − F_m) + ω(Y_m) = −(ψ_2 − ψ_1)(F_m) + O(1) = −xε(F_m) − η([g^m] − [g^{−m}]) + O(1) = −xε(F_m) + O(1),

since A_{i,m} and Y_m have two and three terms. So Θ(ω) = −x · lim ε(F_m)/m.

Now let Λ~ be the group of pairs (y, f), where y is in Λ and f is a lift of y to the universal cover of ℝP¹. Let z be the translation by 1, and rot~ the translation number. For y in Λ let σ(y) be the lift with rot~(σ(y)) in [0, 1). Define ε by σ(x)σ(y) = z^{ε(x,y)}σ(xy). It is an integral cocycle, and we fix the sign of e by e = [ε]. It is bounded, because rot~ is a quasimorphism, and it represents e_b. From this definition σ(g)^m = z^{n}σ(g^m) with n = Σ_{k=1}^{m−1} ε(g, g^k). So n = m · rot~(σ(g)) + O(1), and the same holds for g⁻¹. So by (2)

lim ε(F_m)/m = ε(F_1) − rot~(σ(g)) + rot~(σ(g⁻¹)).

Here ε(F_1) is rational, and rot~(σ(g^{±1})) is ±ρ modulo ℤ. So the limit is a rational number minus 2ρ, and this is irrational. ∎

## 4. The group H

Let L and L′ be two copies of L, and H = L *_T L′. It is finitely presented, and its homology is finitely generated in every degree, by (Λ1), (B1) and Mayer–Vietoris. Let v_0, W and v_0′, W′ be the chains of Section 3 in L and L′. Then v_0, v_0′ and u_0 = W − W′ are rational 3-cycles on H, since ∂W = Z_1 = ∂W′ on T.

Let ω be a bounded 3-cocycle on H, with the factors x on L and x′ on L′. The same κ can be used for both sides. So

ω(v_0) = xE, ω(v_0′) = x′E, ω(u_0) = Θ(ω|L) − Θ(ω|L′) = (x − x′)Θ_0.

*Rational bounded classes.* If the class of ω is rational, then these three values are rational. So x and x′ are rational. Since Θ_0 is irrational, x = x′, and ω(u_0) = 0. So every class in the ℝ-linear span of the rational bounded classes is zero on u_0.

*A bounded class that is not zero on u_0.* By Section 2 there is a bounded class on L with x ≠ 0. H is the fundamental group of a graph of groups with countable vertex groups L, L′ and amenable edge group T. By Theorem 1 of Bucher, Burger, Frigerio, Iozzi, Pagliantini and Pozzetti the restriction H³_b(H; ℝ) → H³_b(L; ℝ) ⊕ H³_b(L′; ℝ) is surjective. So there is a bounded class on H with x ≠ 0 and x′ = 0. Its value on u_0 is xΘ_0 ≠ 0. So it is not in the span of the rational bounded classes. ∎
