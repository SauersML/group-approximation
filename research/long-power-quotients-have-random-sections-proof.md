---
rg: 2
id: long-power-quotients-have-random-sections-proof
kind: route
title: Window conditions on exact projections cut out a transversal of the kernel, and random windows give the section
target: long-power-quotients-have-random-sections
requires: [peelable-tiles-survive-random-sections]
---
## 0. Projections

Let 𝒴 be the set of left cosets gE, and V = 𝒴 ∪ H; so elements of H are treated as points. E acts on ℤ by isometries with finite kernel, and x acts as a translation by some t ≥ 1. For Y = gE let ℓ_Y = (Y × ℤ)/E, where (he, m) ~ (h, em). This is a copy of ℤ, each h in Y has an image [h, 0] in it, and each l in H induces an isometry ℓ_Y → ℓ_{lY}. The element gxⁿg⁻¹ acts on ℓ_Y as a translation by T := nt.

For h in H let π_Y(h) ⊂ ℓ_Y be the image of the set of points of Y that are nearest to h, and π_Y(Z) = ∪_{h∈Z} π_Y(h) for Z ≠ Y in 𝒴. The subgroup E is quasiconvex, and gEg⁻¹ ∩ E is finite for g outside E. It is standard that the axioms (P0)–(P4) of Bestvina, Bromberg, Fujiwara and Sisto ([arXiv 1711.08722](https://arxiv.org/abs/1711.08722), Section 4) then hold for V, where a point h has only the trivial projection to itself. (For cosets this is their standard example. For points: when π_Y(h) and π_Y(Z) are far apart, a geodesic from h to Z passes first near π_Y(h) and then near π_Y(Z); so it meets a neighbourhood of Y before it comes to Z, and the points of Z nearest to h are close to π_Z(Y). This is (P1). For (P2) choose a point in a and a point in b; a coset Y with d_Y(a, b) large comes close to a fixed geodesic between these two points, along a long piece, and there are only finitely many such Y.) Their Theorem 4.1 and Lemma 4.13 replace π by projections π' with π'_Y(a) in a bounded neighbourhood of π_Y(a), still H-equivariant, that satisfy an exact rule, (a) below. The projections π' do not depend on n.

By Osin's theorem ([arXiv math/0510195](https://arxiv.org/abs/math/0510195), Theorem 1.1 and Corollary 1.2), applied to H, which is hyperbolic relative to {E} (Bowditch; see Lemma 5.5 in Osin's paper, with the trivial subgroup as the only H_λ), for all large n the group H/N_n is hyperbolic and E ∩ N_n = ⟨xⁿ⟩. We fix such an n and write N = N_n. The stabilizer of Y = gE in N is then ⟨gxⁿg⁻¹⟩, and it acts on ℓ_Y by translations. So we can choose an orientation on each ℓ_Y such that N preserves these orientations. Let r_Y be the generator of the stabilizer of Y in N that moves ℓ_Y by +T. Then r_{lY} = l r_Y l⁻¹ for l in N.

Let pos_Y(a) be the smallest element of π'_Y(a), for a in V, a ≠ Y. This is a point of an oriented copy of ℤ, so differences pos_Y(b) − pos_Y(a) are integers with a sign. Write d_Y(a, b) for the absolute value. The orientations, and with them pos_Y, may depend on n. But two choices change d_Y(a, b) by at most the diameters of π'_Y(a) and π'_Y(b), and these are bounded. So there is θ ≥ 2, independent of n and of the orientations, such that:

- (a) If Y ≠ Z in 𝒴, a in V \ {Y, Z} and d_Y(a, Z) > θ, then pos_Z(a) = pos_Z(Y).
- (b) For a, b in V only finitely many Y in 𝒴 \ {a, b} have d_Y(a, b) > θ.
- (c) d_Y(h, ha) ≤ θ for h in H, a in A and all Y. And |d_Y(a, b) − d_{gY}(ga, gb)| ≤ θ for all g in H.
- (d) pos_{lY}(la) = l pos_Y(a) for l in N.

We suppose that T > 100θ, and write D_Y(u) = pos_Y(u) − pos_Y(1) for u in H.

## 1. Order

Let a, b in V, and let Y ≠ Z in 𝒴 \ {a, b} with d_Y(a, b) > 2θ and d_Z(a, b) > 2θ. *Then exactly one of the following holds.*

- Y is before Z: pos_Z(Y) = pos_Z(a) and pos_Y(Z) = pos_Y(b).
- Z is before Y: pos_Y(Z) = pos_Y(a) and pos_Z(Y) = pos_Z(b).

Indeed d_Y(a, Z) > θ or d_Y(Z, b) > θ. In the first case pos_Z(a) = pos_Z(Y) by (a), so d_Z(Y, b) = d_Z(a, b) > θ and pos_Y(b) = pos_Y(Z), again by (a). The second case is symmetric. Both together are impossible, as pos_Z(a) ≠ pos_Z(b). This is a total order on the set of such Y: if Y is before Z and Z before X, then d_Z(Y, X) = d_Z(a, b) > θ, so pos_Y(X) = pos_Y(Z) = pos_Y(b), and X is not before Y.

Put f(d) = |d − ¼| for integers d with |d| ≥ T/4, and f(d) = 0 for the others. Define

κ(a, b) = Σ f(pos_Y(b) − pos_Y(a)), summed over Y in 𝒴 \ {a, b}.

The sum is finite by (b). By (d), κ(la, lb) = κ(a, b) for l in N.

**Lemma 1.** Let a, b in V and Y in 𝒴 \ {a, b}.

1. If d_Y(a, b) > 2θ and a, b lie in H, then κ(a, b) = κ(a, Y) + κ(Y, b) + f(pos_Y(b) − pos_Y(a)). If a lies in 𝒴, the same holds when the term of a is left out of κ(Y, b).
2. Always κ(a, b) ≤ κ(a, Y) + κ(Y, b) + f(pos_Y(b) − pos_Y(a)) + T/2 + 3θ. If a lies in 𝒴, the term of a may be left out of κ(Y, b).

*Proof.* (1) Let X ≠ Y, a, b. If d_X(a, b) ≥ T/4 and X is before Y, then pos_X(Y) = pos_X(b): the term of X in κ(a, b) equals its term in κ(a, Y), and its term in κ(Y, b) is 0. Similarly if X is after Y. Conversely let d_X(a, Y) ≥ T/4. By (a), pos_Y(a) = pos_Y(X), so d_Y(X, b) = d_Y(a, b) > θ and pos_X(b) = pos_X(Y), again by (a). So X has the same term in κ(a, b) and is before Y. Similarly if d_X(Y, b) ≥ T/4.

(2) Let 𝒜 be the set of X ≠ Y, a, b with d_X(a, b) ≥ T/4. If pos_X(Y) is equal to pos_X(a) or to pos_X(b), then the term of X in κ(a, b) equals its term in κ(Y, b) or in κ(a, Y). Call the other X in 𝒜 exceptional. Let X_1 be before X_2, both in 𝒜. If X_2 is exceptional, then d_{X_1}(Y, X_2) ≤ θ: otherwise pos_{X_2}(Y) = pos_{X_2}(X_1) = pos_{X_2}(a). As pos_{X_1}(X_2) = pos_{X_1}(b), this says d_{X_1}(Y, b) ≤ θ. In the same way, if X_1 is exceptional, then d_{X_2}(Y, a) ≤ θ. So three exceptional elements X_1, X_2, X_3 in this order would give d_{X_2}(a, b) ≤ 2θ, which is false. So there are at most two. If X is the only one, then d_X(a, b) ≤ d_X(a, Y) + d_X(Y, b). A summand that is at least T/4 is counted in κ(a, Y) or κ(Y, b), up to ¼; the others are smaller than T/4. So the term of X is at most its terms in κ(a, Y) and κ(Y, b) plus T/2 + 1. If there are two, X_1 before X_2, then d_{X_1}(Y, b) ≤ θ and d_{X_2}(a, Y) ≤ θ, so each of them contributes at most T/4 + θ + 1 more than its terms in κ(a, Y) and κ(Y, b), hence both together at most T/2 + 2θ + 2. Since θ ≥ 2, the claim follows. ∎

## 2. A transversal

Let u in H and Y in 𝒴 with D_Y(u) ∉ (−T/2, T/2]. There is exactly one k ≠ 0 such that D_Y(r_Y^k u) = D_Y(u) + kT lies in (−T/2, T/2]. Call u → r_Y^k u a *reduction* at Y. If g and g' lie in the same orbit of ⟨r_Y⟩, then they reach a common element by at most one reduction each.

**Lemma 2.** A reduction lowers κ(1, ·) by at least ½.

*Proof.* Let ρ = r_Y^k, D = D_Y(u), D' = D_Y(ρu) = D + kT. We have |D| ≥ T/2, and κ(Y, ρu) = κ(Y, u) because ρY = Y. By Lemma 1(1), κ(1, u) = κ(1, Y) + κ(Y, u) + f(D).

If |D'| > 2θ, the same formula holds for ρu with f(D'). And f(D') ≤ f(D) − ½: if D > T/2 then D' ≤ T/2, D' > −T/2, and |D' − ¼| ≤ D − ¾; if D ≤ −T/2 then |D − ¼| = |D| + ¼, while |D' − ¼| ≤ T/2 − ¼ if D' > 0 or |D'| + ¼ with |D'| < T/2 if D' ≤ 0.

If |D'| ≤ 2θ, then f(D') = 0 and |D| ≥ T − 2θ. By Lemma 1(2), κ(1, ρu) ≤ κ(1, Y) + κ(Y, u) + T/2 + 3θ, which is smaller than κ(1, u) by at least T/2 − 5θ − 1. ∎

**Proposition 3.** M_0 = {u ∈ H : −T/2 < D_Y(u) ≤ T/2 for all Y in 𝒴} contains exactly one element of each coset Nu.

*Proof.* M_0 is the set of elements without a reduction. The values of κ lie in ¼ℤ and are at least 0. So by Lemma 2 every sequence of reductions ends, and it ends in M_0, in the same coset. It remains to show uniqueness.

*Claim.* For every u all sequences of reductions from u end at the same element nf(u). We use induction on κ(1, u). Let u → u_1 = ρu and u → u_2 = σu be two different reductions, at Y and Z, with ρ = r_Y^k and σ = r_Z^j. Then Y ≠ Z, and we may assume that Y is before Z, for a = 1 and b = u. Put w = ρσu and Z' = ρZ. We show κ(1, w) < κ(1, u). This proves the claim: w = (ρσρ⁻¹)u_1 lies in the ⟨r_{Z'}⟩-orbit of u_1, and in the ⟨r_Y⟩-orbit of u_2. So u_1 and w reach a common element by at most one reduction each, and nf(u_1) = nf(w) by induction; similarly nf(u_2) = nf(w).

(i) *Suppose |D_Z(u_2)| > θ.* As pos_Z(1) = pos_Z(Y), this says d_Z(Y, u_2) > θ. So pos_Y(u_2) = pos_Y(Z) = pos_Y(u), and u_2 → ρu_2 = w is a reduction. By Lemma 2, κ(1, w) < κ(1, u_2) < κ(1, u).

(ii) *Suppose |D_Y(u_1)| > θ.* Since pos_Y(Z') = ρ pos_Y(Z) = ρ pos_Y(u) = pos_Y(u_1), we have d_Y(1, Z') > θ. So pos_{Z'}(1) = pos_{Z'}(Y) = ρ pos_Z(Y) = ρ pos_Z(1), and D_{Z'}(u_1) = D_Z(u). So u_1 → r_{Z'}^j u_1 = w is a reduction, and again κ(1, w) < κ(1, u).

(iii) *Suppose that both are at most θ in absolute value.* Then |D_Y(u)| ≥ T − θ and |D_Z(u)| ≥ T − θ. Let S = κ(1, Y) + κ(Y, Z) + κ(Z, u). By Lemma 1(1), first for 1, u and Y, then for Y, u and Z,

κ(1, u) = S + f(D_Y(u)) + f(D_Z(u)) ≥ S + 2T − 2θ − 1;

the term of Y in κ(Z, u) is 0 since pos_Y(Z) = pos_Y(u). On the other side, let S' be the term of Y in κ(Z, u_2). By Lemma 1(2) for Y, u_2 and Z, and because f(D_Z(u_2)) = 0,

κ(Y, w) = κ(Y, u_2) ≤ κ(Y, Z) + κ(Z, u_2) − S' + T/2 + 3θ, and κ(Z, u_2) = κ(Z, u).

Next, pos_Y(w) = ρ pos_Y(u_2), so |D_Y(w)| ≤ d_Y(u_2, u) + |D_Y(u_1)| ≤ d_Y(Z, u_2) + θ, and f(D_Y(w)) ≤ S' + T/4 + θ + 1. By Lemma 1(2) for 1, w and Y,

κ(1, w) ≤ κ(1, Y) + κ(Y, w) + f(D_Y(w)) + T/2 + 3θ ≤ S + 5T/4 + 7θ + 1 < κ(1, u).

This proves the claim. Now nf(u) = nf(r_Y u) for all u and Y, since u and r_Y u reach a common element. The elements r_Y generate N. So nf is constant on each coset Nu, and an element of M_0 is its own normal form. ∎

## 3. Other windows

For u in H let R(u) be the set of Y with |D_Y(u)| ≥ T/4, in the order of Section 1 for a = 1, b = u.

**Lemma 4.** Let R(u) = {Y_1 < … < Y_q} and let k_1, …, k_q be integers with |D_{Y_i}(u) + k_iT| ≥ T/4. Put p_i = r_{Y_1}^{k_1} ⋯ r_{Y_i}^{k_i} and u' = p_q u. Then R(u') = {Y'_1 < … < Y'_q} with Y'_i = p_{i−1}Y_i, and D_{Y'_i}(u') = D_{Y_i}(u) + k_iT. Moreover u = r_{Y'_1}^{−k_1} ⋯ r_{Y'_q}^{−k_q} u'.

*Proof.* Consider first one step u → ρu with ρ = r_Y^k, Y = Y_i and |D_Y(ρu)| ≥ T/4. As in the proof of Lemma 1(1), the elements X of R(u) before Y are those with d_X(1, Y) ≥ T/4, and D_X(u) = pos_X(Y) − pos_X(1). The same holds for ρu. So these X and their values D_X are the same for u and ρu. The elements X of R(u) after Y are those with d_X(Y, u) ≥ T/4, with D_X(u) = pos_X(u) − pos_X(Y); the map X ↦ ρX sends them to the corresponding elements for ρu, with the same values. The order is preserved. For X_1, X_2 before Y it is given by the equality pos_{X_2}(X_1) = pos_{X_2}(1), which does not involve u. For X_1, X_2 after Y it is given by pos_{X_1}(X_2) = pos_{X_1}(u), and ρ carries this to the same equality for ρX_1, ρX_2, ρu. And X before Y stays before Y, since pos_X(Y) = pos_X(ρu); similarly ρX is after Y. Apply this for i = q, q − 1, …, 1. For the last statement, r_{Y'_i}^{k_i} = p_{i−1}r_{Y_i}^{k_i}p_{i−1}⁻¹ = p_i p_{i−1}⁻¹, so the product of the elements r_{Y'_i}^{−k_i} = p_{i−1}p_i⁻¹ is p_q⁻¹. ∎

Choose for each N-orbit 𝒪 in 𝒴 an integer c_𝒪 with T/3 ≤ c_𝒪 ≤ 2T/3, and write c_Y = c_𝒪 for Y in 𝒪. Let

M_c = {u ∈ H : c_Y − T < D_Y(u) ≤ c_Y for all Y in 𝒴}.

**Proposition 5.** M_c contains exactly one element of each coset Nu. If u is the element of M_0 in this coset, then the element of M_c is u' = p_q u, as in Lemma 4, with the unique k_i for which D_{Y_i}(u) + k_iT lies in (c_{Y_i} − T, c_{Y_i}].

*Proof.* For u in M_0 and |D_{Y_i}(u)| ≥ T/4 this k_i is 0, or the new value lies in [−2T/3, −T/2] or in (T/2, 2T/3]. So Lemma 4 applies. The orbits of Y'_i and Y_i are equal, so all Y in R(u') satisfy the condition of M_c. The other Y satisfy it because |D_Y(u')| < T/4. So u' lies in M_c. Conversely let u' lie in M_c. For Y in R(u') let k be such that D_Y(u') + kT lies in (−T/2, T/2]. If k ≠ 0, then T/2 ≤ |D_Y(u')| ≤ 2T/3, so the new value has absolute value at least T/3. By Lemma 4 we get an element u of M_0 in the same coset, and by its last statement and the uniqueness of the numbers k_i the construction above leads from u back to u'. As M_0 has only one element in the coset, M_c has only one. ∎

## 4. The random section

Choose one integer c uniformly in [T/3, 2T/3], put c_𝒪 = c for all orbits 𝒪, and let s(ḡ) be the element of M_c over ḡ in Ḡ = H/N. Fix ḡ and a in A. Let u be the element of M_0 over ḡ, and u' = s(ḡ). If s(ḡā) ≠ u'a, then u'a is not in M_c. So there is Y with D_Y(u') in (c_Y − T, c_Y] and D_Y(u'a) not in it. By (c) these two numbers differ by at most θ, and they are different. So |D_Y(u')| ≥ T/3 − θ ≥ T/4, and Y lies in R(u').

*Y is the last element of R(u').* Suppose that Z in R(u') is after Y. Then pos_Y(Z) = pos_Y(u') and pos_Z(Y) = pos_Z(1). So d_Z(Y, u'a) ≥ |D_Z(u')| − θ > θ, and by (a) pos_Y(u'a) = pos_Y(Z) = pos_Y(u'), a contradiction.

By Proposition 5, R(u) is not empty; let Y_q be its last element. Then Y lies in the N-orbit 𝒪 of Y_q, and D_Y(u') ≡ D := D_{Y_q}(u) modulo T. The orbit 𝒪 and D depend only on ḡ. Since D_Y(u') lies within θ of an end of the window, c_𝒪 is congruent modulo T to one of at most 2θ + 1 numbers that are determined by D. The at least T/3 − 1 integers in [T/3, 2T/3] are pairwise incongruent modulo T. So the probability is at most (2θ + 1)/(T/3 − 1) ≤ 12θ/T. As T = nt ≥ n, this proves part 1.

## 5. The quotient is not virtually cyclic

H is not amenable. So there is ε > 0 with |BA \ B| ≥ ε|B| for all finite B ⊂ H. Suppose that Ḡ is amenable. Then there is a finite nonempty B̄ ⊂ Ḡ with |{(g, a) ∈ B̄ × A : gā ∉ B̄}| ≤ (ε/4)|B̄|. Let B = s(B̄). If s(g)a does not lie in B, then gā ∉ B̄ or s(gā) ≠ s(g)a. So the expected value of |BA \ B| is at most (ε/4 + |A|C/n)|B̄|, and |B| = |B̄|. This is a contradiction for n > 4|A|C/ε. So for large n the group Ḡ is not amenable, and in particular not virtually cyclic.

## 6. No finite normal subgroups

Suppose that H has no nontrivial finite normal subgroup. Two elements of infinite order are called commensurable if nonzero powers of them are conjugate. Choose u in H of infinite order that is not commensurable with v. (There are two elements of infinite order that are not commensurable with each other, by Lemma 3.8 of Arzhantseva, Minasyan and Osin, [arXiv math/0601590](https://arxiv.org/abs/math/0601590), and commensurability is an equivalence relation.) There are finitely many conjugates u_1, …, u_p of u such that the intersection of all E(u_i) is trivial: the intersection of all E(gug⁻¹) is a normal subgroup, contained in the finite group E(u) ∩ E(gug⁻¹) for any g outside E(u), so it is trivial, and finitely many of them suffice. There is C_1 with d_Y(1, u_i^m) ≤ C_1 for all Y in 𝒴, all i, all integers m and all choices of the orientations, because quasi-axes of u_i and cosets of E have bounded overlap. These choices do not depend on n. Let T > 100(C_1 + θ).

Let K̄ be a finite normal subgroup of Ḡ, k̄ in K̄, and let k be the element of M_0 over k̄. We show that k lies in E(u_i) for each i. Then k = 1, and K̄ is trivial. Write u for u_i and let P ≥ 1 be such that ū^P commutes with K̄. For m ≥ 1 the elements x_m = ku^{Pm} and y_m = u^{Pm}k lie in the same coset of N. By (c),

- d_Y(x_m, k) ≤ C_1 + θ, so |D_Y(x_m)| ≤ T/2 + C_1 + θ for all Y;
- d_Y(y_m, u^{Pm}) ≤ T/2 + θ, so |D_Y(y_m)| ≤ T/2 + C_1 + θ for all Y.

For an element z with these bounds let k_i be the integers that bring D_{Y_i}(z) into (−T/2, T/2], for R(z) = {Y_1 < … < Y_q}. If k_i ≠ 0, the new value has absolute value at least T/2 − C_1 − θ ≥ T/4. By Lemma 4 this gives the element nf(z) of M_0, and R(nf(z)) has q elements, the first of which is Y_1. Now nf(x_m) = nf(y_m). So R(x_m) and R(y_m) are both empty, or they have the same first element Y_1.

If Y lies in R(x_m), then d_Y(1, k) ≥ T/4 − C_1 − θ > θ, so Y belongs to a finite set Φ that does not depend on m. If Y lies in R(y_m), then d_Y(u^{Pm}, u^{Pm}k) ≥ T/4 − C_1, so u^{−Pm}Y belongs to a finite set Φ' that does not depend on m. If for every m ≥ 1 there were Y in Φ with u^{−Pm}Y in Φ', then for two different m this would happen with the same Y and the same image, and a nontrivial power of u would stabilize a coset gE. Then u would be commensurable with v. So for some m both sets R(x_m) and R(y_m) are empty. Then x_m and y_m lie in M_0 and in the same coset, so x_m = y_m. So k commutes with u^{Pm}, and k lies in E(u). ∎
