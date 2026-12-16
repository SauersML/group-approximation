---
rg: 2
id: completing-finite-sets-counts-direct-factors-proof
kind: route
title: A hole over a finite normal subgroup needs one added element for each point, every further element is thin in a commuting direction, and different points of a coset leave through different long elements
target: completing-finite-sets-counts-direct-factors
requires: [tile-cost-counts-the-factors]
---
**Notation.** If K is a finite normal subgroup of G, we write Ḡ = G/K, and x̄, F̄ for the images of x ∈ G and F ⊂ G. The *preimage* of Q ⊂ Ḡ is the set of all x with x̄ in Q. If F is the preimage of Q, then cF is the preimage of c̄Q for every c in G, because K is normal. If T is a tile, a set C with G = ⊔_{c ∈ C} cT is called a set of *centres*; then gC is one too, for every g in G.

## 1. Finite normal subgroups

**Lemma 1.** Every group with at least three elements contains a nonempty finite set Q with 1 ∉ Q such that for every f in Q there is f_2 in Q with ff_2 ∈ Q.

*Proof.* If there is an element a of order at least 3 or of infinite order, let Q = {a, a^{−1}, a², a^{−2}}. The products a·a, a^{−1}·a^{−1}, a²·a^{−1} and a^{−2}·a are in Q. Otherwise all elements have order at most 2. Then the group is abelian and contains {1, a, b, ab} with four different elements. Let Q = {a, b, ab}. The products a·b, b·a and ab·a are in Q. ∎

**Part 1.** Let |Ḡ| ≥ 3, take Q ⊂ Ḡ as in Lemma 1, and let F be its preimage. Let T = F ∪ Z be a tile with F ∩ Z = ∅, and C a set of centres. We may assume 1 ∈ C. We show |Z| ≥ |K|.

*(i) No element of K lies in cF for a centre c.* Suppose κ = cf with κ in K, c in C, f in F. Then c̄ = f̄^{−1}. Choose f_2 in Q with f̄f_2 ∈ Q. Then f_2 = c̄(f̄f_2) lies in Q and in c̄Q. So the preimages F and cF meet. As 1 and c are centres, c = 1. So κ = f ∈ F, but 1 ∉ Q, a contradiction.

*(ii)* So for every κ in K there are a centre c_κ and z_κ in Z with κ = c_κz_κ. Suppose z_κ = z_λ. Then c_κ and c_λ have the same image in Ḡ, so c_κF = c_λF. As F is not empty, c_κ = c_λ, and κ = λ. So the elements z_κ are different, and |Z| ≥ |K|. ∎

(The number 0: by the same Lemma 1, with K = 1, a group with at least three elements has k(G) ≥ 1. In a group with one or two elements every nonempty set is a tile.)

## 2. Thin sets

**Rulers.** For r ≥ 1 let R_r = {0, 1, …, r − 1} ∪ {r, 2r, …, r²}. It has 2r elements. Every number from 1 to r² is a difference jr − i of two of its elements, with 1 ≤ j ≤ r and 0 ≤ i ≤ r − 1. Throughout, w = r² + 1.

**Lemma 2.** Let N be an amenable subgroup of a group G, with a finitely additive probability measure μ on N that is invariant under right multiplication. Let C ⊂ G, t ∈ G, b ∈ N and a = tbt^{−1}. Suppose that there are no c in C and e with 1 ≤ e ≤ r² such that ca^e ∈ C. Then μ(N ∩ Ct) ≤ 1/w.

*Proof.* Let E = N ∩ Ct. For x in N and 0 ≤ e ≤ r² the element xb^e is in E exactly if xb^et^{−1} = (xt^{−1})a^e is in C. By assumption this holds for at most one e. So the w sets Eb^{−e}, 0 ≤ e ≤ r², are disjoint. They are subsets of N, and all have the measure μ(E). ∎

**(R)** Let C be a subset of a group and Q a finite set such that the sets cQ, c ∈ C, are pairwise disjoint for different c. Let a have order at least w or infinite order, and let a^i ∈ Q for all i in R_r. Then there are no c in C and e with 1 ≤ e ≤ r² such that ca^e ∈ C. Indeed, c ≠ ca^e, and if e = i − j with i, j in R_r, then ca^i = (ca^e)a^j would lie in cQ and in (ca^e)Q.

**Part 2.** Let N_0 ⊂ Ḡ be the normal subgroup in the statement, the direct sum of the subgroups H_s, s ∈ S. If S is infinite, let n ≥ 1 be any number; otherwise n = |S|. We show k(G) ≥ |K| + n − 1. Suppose that this is false. (For |K| = n = 1 this is already absurd, since F need not be a tile by part 1.) Then every nonempty finite set lies in a tile with at most |K| + n − 2 more elements.

Choose n elements 1, …, n of S. Let r = 2n + 1, so w = 4n² + 4n + 2. Choose a_s in H_s of order at least w or of infinite order, for s = 1, …, n. Let Q ⊂ Ḡ be the set of all a_s^e with 1 ≤ s ≤ n and e in R_r. It has at most 2nr elements, and they commute with each other. Let F be the preimage of Q, let T = F ∪ Z be a tile with F ∩ Z = ∅ and |Z| ≤ |K| + n − 2, and let C be a set of centres.

*(i)* Different centres c, c′ have different images in Ḡ, and the sets c̄Q and c̄′Q are disjoint. Otherwise the preimages cF and c′F would meet. So (R) holds for C̄ and Q in Ḡ, with a = a_s for every s.

*(ii)* Let y ∈ Ḡ be in none of the sets c̄Q, c ∈ C. Then there are |K| different z in Z with y ∈ C̄z̄. Indeed, each of the |K| elements x over y has the form x = cz with c in C and z in Z. Two different x over y cannot have the same z: if x = cz and x′ = c′z, then c̄ = c̄′, so c = c′ and x = x′.

*(iii)* Let l be the smaller one of the numbers |Z| and n − 1, and choose l different elements z_1, …, z_l of Z. There are at most |K| − 1 other elements in Z. Conjugation by z̄_i permutes the subgroups H_s. We choose s_1, …, s_l in {1, …, n}, one after the other, such that H_1, z̄_1^{−1}H_{s_1}z̄_1, …, z̄_l^{−1}H_{s_l}z̄_l are different summands of N_0. This is possible, because at the choice of s_i only i ≤ l < n summands are forbidden, and the n summands z̄_i^{−1}H_sz̄_i, 1 ≤ s ≤ n, are different. Let b_0 = a_1 and b_i = z̄_i^{−1}a_{s_i}z̄_i for 1 ≤ i ≤ l. These elements lie in different summands, so they commute, and they generate an abelian group N. It is amenable. Let μ be an invariant measure on N as in Lemma 2.

For q in Q we have qb_0q^{−1} = a_1. By (i) and Lemma 2, μ(N ∩ C̄q) ≤ 1/w. For 1 ≤ i ≤ l we have z̄_ib_iz̄_i^{−1} = a_{s_i}, so in the same way μ(N ∩ C̄z̄_i) ≤ 1/w. All these sets together have measure at most (2nr + n − 1)/w = (4n² + 3n − 1)/(4n² + 4n + 2) < 1. So there is y in N that is in none of the sets C̄q, q ∈ Q, and in none of the sets C̄z̄_i, 1 ≤ i ≤ l. By (ii) there are |K| different z in Z with y ∈ C̄z̄. But only at most |K| − 1 elements of Z are left. This is a contradiction. ∎

*Wreath products.* A ≀ H is the semidirect product of ⊕_{h ∈ H} A_h, with copies A_h of A, and H, which permutes the copies. So k(A ≀ H) = ∞ if H is infinite and A has elements of large order.

## 3. A way to tile, coset by coset

Let K be a finite normal subgroup of G and Ḡ = G/K. Let F ⊂ G be finite with 1 ∈ F, and let z_1, …, z_L be elements of G whose images z̄_i in Ḡ are different and not in F̄. Let T = F ∪ {z_1, …, z_L}. So z_i is the only element of T over z̄_i.

Suppose that for every y in Ḡ a set of indices i ∈ {1, …, L} is given, which we call *free for* y, and that some elements y of Ḡ are called *crowded*. A *role* for y is an element ρ of T̄ of one of two kinds: ρ = z̄_i with an index i that is free for y; or ρ = 1, if y is crowded. The *centre* for y and ρ is γ = yρ^{−1}. So y = γρ ∈ γT̄.

**Proposition.** Suppose that the following holds, with a function h : Ḡ → ℝ that is bounded from below.

- At least |K| indices are free for y if y is not crowded, and at least |K| − 1 if y is crowded.
- **(b)** Let γ and γ′ be the centres for y, ρ and y′, ρ′. If γt = γ′t′ with t, t′ in T̄, t ≠ ρ and t′ ≠ ρ′, then γ = γ′.
- **(c)** If γ is the centre for y, ρ, and y′ = γt with t in T̄, t ≠ ρ, then h(y′) > h(y) + 1.

Then T is a tile of G.

*Proof.* The numbers h(y) are bounded from below. So there is a well-ordering of Ḡ in which y comes before y′ whenever ⌊h(y)⌋ < ⌊h(y′)⌋. We go through all y in Ḡ in this order and choose copies cT. When it is the turn of y, let U be the set of all elements of G over y that are not covered yet.

- *Step A, only if y is crowded and U has |K| elements.* Choose x_0 in U and add the copy x_0T. We call x_0 its *root* and 1 its role. It covers x_0, since 1 ∈ F.
- *Step B.* Let U′ be the set of all elements over y that are still not covered. If y is crowded, U′ has at most |K| − 1 elements; if not, at most |K|. So we can choose different free indices i(x) for the elements x of U′. For every x in U′ add the copy xz_{i(x)}^{−1}T. We call x its root and z_{i(x)} its role. It covers x.

In the end all of G is covered. We show that two different copies cT and c′T in this construction are disjoint. Let x, x′ be their roots, over y and y′, and ϱ, ϱ′ their roles, so x = cϱ and x′ = c′ϱ′. (So ϱ is an element of T, and its image ϱ̄ is a role in the sense above.) The image c̄ is the centre for y and the role ϱ̄, in the sense above, and c̄′ is the centre for y′ and ϱ̄′. Suppose that u = ct = c′t′ with t, t′ in T.

*Case y ≠ y′.*

- *t̄ ≠ ϱ̄ and t̄′ ≠ ϱ̄′.* By (b), c̄ = c̄′. So y = c̄ϱ̄ = c̄′ϱ̄, and ϱ̄ ≠ ϱ̄′ because y ≠ y′. By (c), h(y) > h(y′) + 1. In the same way h(y′) > h(y) + 1, a contradiction.
- *t̄ = ϱ̄* (the case t̄′ = ϱ̄′ is the same). Then u lies over c̄ϱ̄ = y. As y ≠ y′, we have t̄′ ≠ ϱ̄′, and (c) gives h(y) > h(y′) + 1. So y′ came before y, and u was covered by c′T before the turn of y. If ϱ = z_i, then t = z_i, since this is the only element of T over z̄_i. So u = x, but a root is not covered before its copy is added. If ϱ = 1, then cT was added in step A, and at that time no element over y was covered. In both cases we have a contradiction.

*Case y = y′.* In step A at most one copy is added for y, and the indices in step B are different. So ϱ̄ ≠ ϱ̄′ and c̄ = yϱ̄^{−1} ≠ c̄′. By (b), t̄ = ϱ̄ or t̄′ = ϱ̄′. Then u lies over y, and so both hold. If both roles are among z_1, …, z_L, then t = ϱ and t′ = ϱ′ as before, so x = u = x′. But different copies of step B for the same y have different roots. If one role is 1, say ϱ = 1, then t′ = ϱ′ and u = x′. So x′ lies in cT, the copy of step A. But x′ is in U′, so it was not covered after step A. A contradiction. ∎

## 4. The upper bound

Let K be a finite normal subgroup of G and Ḡ = H_1 × … × H_n with all H_s in 𝓗. Loxodromic elements have infinite order, so part 2 gives k(G) ≥ |K| + n − 1. We show the other inequality. Let L = |K| + n − 1, and let F ⊂ G be finite and not empty. We may assume 1 ∈ F: otherwise take f in F and treat f^{−1}F; if T is a tile that contains f^{−1}F, then fT is a tile that contains F.

This section follows Step 2 of the proof of `tile-cost-counts-the-factors`, with L in place of n long elements. What is new is the proposition above, on the cosets of K. We write the whole argument, since the numbers are different.

**What we use.** A lower index s means the s-th coordinate, or a number measured in H_s. From Step 1 there: every H_s has a left-invariant pseudometric d; let |x| = d(1, x), and let (x|y) = ½(|x| + |y| − d(x, y)) be the Gromov product at 1. There is δ ≥ 0 such that for all x, y, u and b in H_s

- (1) (x|y) ≥ min((x|u), (u|y)) − δ, and (bx|by) differs from (x|y) by at most |b|;
- (2) if g = xz^{−1}, then (x^{−1}|z^{−1}) + (g^{−1}|z) = |z|, |g| = |x| + |z| − 2(x^{−1}|z^{−1}) and |x| = |g| + |z| − 2(g^{−1}|z).

Let 𝓑 = F̄F̄^{−1}. It is finite, 1 ∈ 𝓑 = 𝓑^{−1}, and it contains F̄ and F̄^{−1}, since 1 ∈ F̄. By Lemma 1 there, applied in every factor, there is M ≥ 1 such that for every ℓ there are z̄_1, …, z̄_L in Ḡ with the following properties. For every s, let Z_s be the list of the 2L elements z̄_{1,s}, z̄_{1,s}^{−1}, …, z̄_{L,s}, z̄_{L,s}^{−1} of H_s.

- (P1) (bz|z′)_s ≤ M for all b in the image of 𝓑 in H_s and all members z, z′ of the list Z_s, except if b = 1 and z, z′ are the same member;
- (P2) |b|_s ≤ M for all b in 𝓑;
- (P3) |z̄_i|_s ≥ ℓ for all i.

We take the same δ and M for all factors, M′ = 3(M + δ) and ℓ > 20(M + δ). The z̄_i are different, since (z̄_i|z̄_j)_s ≤ M < ℓ ≤ |z̄_i|_s = (z̄_i|z̄_i)_s for i ≠ j, and they are not in F̄ by (P2) and (P3). Choose z_i in G over z̄_i, and let T = F ∪ {z_1, …, z_L}. It has |F| + L elements. We check the assumptions of the proposition.

**Bad indices.** The index i ∈ {1, …, L} is *bad for* y ∈ Ḡ *in the coordinate* s if (y^{−1}|z̄_i^{−1})_s > M′. By (1) and (P1) at most one index is bad for y in the coordinate s. An index is *free for* y if it is bad for y in no coordinate. We call y *crowded* if n different indices are bad for y. Then in every coordinate exactly one index is bad, these n indices are different, and exactly |K| − 1 indices are free for y. If y is not crowded, at most n − 1 indices are bad for y, and at least |K| indices are free.

**(a)** *If y is crowded and b ≠ 1 is in 𝓑, then yb is not crowded.* Choose s with b_s ≠ 1, and let i be bad for y in the coordinate s. By (1), (b^{−1}y^{−1}|b^{−1}z̄_i^{−1})_s > M′ − M. If some j were bad for yb in the coordinate s, then (b^{−1}y^{−1}|z̄_j^{−1})_s > M′, and by (1) (b^{−1}z̄_i^{−1}|z̄_j^{−1})_s > M′ − M − δ > M, against (P1). So no index is bad for yb in the coordinate s, and yb is not crowded.

**Centres.** Let γ = yρ^{−1} be the centre for y and a role ρ. We define a member e_s of the list Z_s for every s: e_s = z̄_{i,s} if ρ = z̄_i, and e_s = z̄_{j,s}^{−1} if ρ = 1 and j is the bad index for y in the coordinate s. Then

- (3) (γ^{−1}|e_s)_s > M′ for all s.

For ρ = 1 this is the definition of a bad index. For ρ = z̄_i we have (γ^{−1}|z̄_i)_s = |z̄_i|_s − (y^{−1}|z̄_i^{−1})_s ≥ ℓ − M′ > M′ by (2). Now let z̄_j ≠ ρ and v = γz̄_j. Then z̄_{j,s} and e_s are different members of the list. By (P1), (1) and (3), (γ^{−1}|z̄_j)_s ≤ M + δ. With (2) we get

- (4) |v|_s ≥ |γ|_s + ℓ − 2M − 2δ and (v^{−1}|z̄_j^{−1})_s ≥ ℓ − M − δ, for all s.

**(b)** *Let γ and γ′ be the centres for y, ρ and y′, ρ′. If γt = γ′t′ with t, t′ in T̄, t ≠ ρ and t′ ≠ ρ′, then γ = γ′.* Let v = γt, and let e_s, e′_s belong to y, ρ and y′, ρ′. Suppose γ ≠ γ′.

- *t and t′ in F̄.* Then b = γ′^{−1}γ = t′t^{−1} ≠ 1 is in 𝓑. Choose s with b_s ≠ 1. By (3) and (1), (γ′^{−1}|be_s)_s = (bγ^{−1}|be_s)_s > M′ − M, and (γ′^{−1}|e′_s)_s > M′. So (be_s|e′_s)_s > M′ − M − δ > M, against (P1).
- *One of them in F̄*, say t in F̄ and t′ = z̄_j (the other case is the same with the roles exchanged). By (4), (v^{−1}|z̄_j^{−1})_s ≥ ℓ − M − δ > M′ for all s. As v^{−1} = t^{−1}γ^{−1}, (3) and (1) give (v^{−1}|t^{−1}e_s)_s > M′ − M. So (t^{−1}e_s|z̄_j^{−1})_s > M′ − M − δ > M for all s. If ρ = z̄_i, then e_s = z̄_{i,s} is another member of the list than z̄_{j,s}^{−1}, against (P1). If ρ = 1, then t ≠ 1, and a coordinate with t_s ≠ 1 gives a contradiction to (P1).
- *t = z̄_i and t′ = z̄_j.* By (4) and (1), (z̄_i^{−1}|z̄_j^{−1})_s ≥ ℓ − M − 2δ > M. So i = j by (P1), and γ = vz̄_i^{−1} = γ′.

**(c)** *Let h(y) = |y|_1 if y is not crowded, and h(y) = |y|_1 − M − 2 if y is crowded. If γ is the centre for y, ρ, and y′ = γt with t in T̄, t ≠ ρ, then h(y′) > h(y) + 1.*

- *ρ = z̄_i.* By (2), |γ|_1 = |y|_1 + |z̄_i|_1 − 2(y^{−1}|z̄_i^{−1})_1 ≥ |y|_1 + ℓ − 2M′. If t is in F̄, then |y′|_1 ≥ |γ|_1 − M; if t = z̄_j, then |y′|_1 ≥ |γ|_1 by (4). So h(y′) ≥ |y|_1 + ℓ − 2M′ − 2M − 2 > |y|_1 + 1 ≥ h(y) + 1.
- *ρ = 1.* Then y is crowded and γ = y. If t is in F̄, then t ≠ 1, so y′ = yt is not crowded by (a), and h(y′) = |y′|_1 ≥ |y|_1 − M = h(y) + 2. If t = z̄_j, then h(y′) ≥ |y|_1 + ℓ − 3M − 2δ − 2 > h(y) + 1 by (4).

**End of the proof.** The assumptions of the proposition in Section 3 hold: for the numbers of free indices see the definition of crowded elements; (b) and (c) are proved above; and h is bounded from below, since |y|_1 ≥ 0. So T is a tile with at most |F| + |K| + n − 1 elements, and k(G) = |K| + n − 1. ∎

*The examples.* PSL_2(ℤ) is the free product of a group of order 2 and a group of order 3. It acts on the tree of this free product with trivial edge stabilizers, and the action is of general type. An element that fixes a nonempty open subset of the limit set fixes at least three ends, hence an edge, so it is trivial. So PSL_2(ℤ) is in 𝓗. The kernel of SL_2(ℤ) → PSL_2(ℤ) is {1, −1}. So k(SL_2(ℤ)) = 2 and k(PSL_2(ℤ)) = 1, and k(SL_2(ℤ) × SL_2(ℤ)) = 4 + 2 − 1 = 5. SL_2(ℤ) has nonabelian free subgroups of finite index; for them k = 1. No subgroup of finite index in SL_2(ℤ) is a product of two infinite groups, since such a subgroup would contain a subgroup ℤ × ℤ or an infinite torsion group, and a group with a free subgroup of finite index contains neither.

## 5. Homeomorphisms of the line and the circle

**Lemma 3.** Let n ≥ 1, and let n families be given, each of them consisting of n pairwise disjoint nonempty open intervals of the line. The families are indexed; some of them may coincide. Then one can choose one interval from each family such that the chosen intervals are pairwise disjoint. On the circle the same is true for n families of n + 1 pairwise disjoint nonempty open arcs.

*Proof.* Induction on n; for n = 1 there is nothing to show. Among all intervals of all families let I be one with the smallest right end b (it may be +∞). Choose I for its family. If an interval of another family meets I, then its left end is smaller than b, and its right end is at least b. Two intervals with this property meet each other. So in every other family at most one interval meets I. Remove it, or any interval if there is none. We are left with n − 1 families of n − 1 intervals that are all disjoint from I, and the induction hypothesis applies. On the circle fix a point o. In every family at most one arc contains o. Remove it, or any arc if there is none. The other arcs are intervals of the circle without o, which is a line. ∎

**Part 4.** Homeomorphisms act from the left, and the support is the set of points that are moved. Suppose that k = k(G) is finite. Let m = k + 2, and choose r with r² + 1 > 2rm + k. Let a_1, …, a_m be nontrivial elements of G with supports in pairwise disjoint open intervals or arcs I_1, …, I_m. Since m ≥ 2, on the circle no I_j is the whole circle. The I_j are nonempty, because the a_j are nontrivial. Every a_j has infinite order: it maps I_j to itself and preserves the order of its points, so if a_j moves a point p, then the points a_j^e(p), e = 0, 1, 2, …, are strictly monotone.

Let F be the set of all a_j^e with 1 ≤ j ≤ m and e in R_r. It has at most 2rm elements. By assumption F lies in a tile T = F ∪ {z_1, …, z_k} (some of the z_i may be equal or lie in F). Consider the k + 1 families

{I_1, …, I_m}, and {z_i^{−1}(I_1), …, z_i^{−1}(I_m)} for 1 ≤ i ≤ k.

Each of them consists of m = k + 2 pairwise disjoint intervals or arcs. By Lemma 3 (on the line, first drop one interval from each family) there are j(0), j(1), …, j(k) such that I_{j(0)}, z_1^{−1}(I_{j(1)}), …, z_k^{−1}(I_{j(k)}) are pairwise disjoint.

Let b_0 = a_{j(0)} and b_i = z_i^{−1}a_{j(i)}z_i for 1 ≤ i ≤ k. The support of b_i lies in z_i^{−1}(I_{j(i)}). So these k + 1 elements have pairwise disjoint supports. They commute, and they generate an abelian group N. Let μ be an invariant measure on N as in Lemma 2, and C a set of centres for T. For t in F we have tb_0t^{−1} = a_{j(0)}, since the elements of F commute with each other. For t = z_i we have tb_it^{−1} = a_{j(i)}. All powers a_j^e with e in R_r are in T. So by (R), with T in the place of Q, and by Lemma 2, μ(N ∩ Ct) ≤ 1/w for every t in T, where w = r² + 1. As N is the union of these sets, 1 ≤ |T|/w ≤ (2rm + k)/(r² + 1) < 1, a contradiction. ∎

*The examples.* Every dyadic interval inside (0, 1) carries a rescaled copy of a nontrivial element of Thompson's group F, extended by the identity. So for every m there are m nontrivial elements with supports in disjoint intervals. The same elements lie in Thompson's group T. The groups of Lodha and Moore contain the group generated by t ↦ t + 1 and the map b with b(t) = t for t ≤ 0, t/(1 − t) for 0 ≤ t ≤ ½, 3 − 1/t for ½ ≤ t ≤ 1 and t + 1 for t ≥ 1; it is Thompson's group F, in an action on the whole line that is conjugate to the standard one.
