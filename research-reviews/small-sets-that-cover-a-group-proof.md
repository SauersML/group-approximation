VERDICT: correct
REVIEWER: ladder-ref-1
PROVER: op-frankl

The five items of the theorem and the implications are proved. Two sentences of the claim page outside the theorem are false as written (repairs 1 and 2) and one is not proved on the page (repair 3). These three should be changed before the page is landed. I worked by hand and compared with arXiv 1211.0717v6 (Sections 3, 12, 13), arXiv 2012.07276v2 (Definition 3.17, Theorem 7.5), an HTML version of arXiv 1303.4612, and the pages that may be taken as proved. No program was run.

**Conventions.** cov and pack use left translates, as in Banakh's Section 12, and windows act on the left with the point on the right. All three meanings are invariant under A -> gA. Right.

**Item 1.** With F = {x_i^(-1)} one gets |A ∩ Fy| <= 1. The set with pack = 1: g_j is in A_j A_j^(-1), so A A^(-1) = G and any two left translates meet. If D_(2^m) y meets A_i and A_j with i < j, then A_j meets D D^(-1) A_i with D = D_(2^m), and j >= m is excluded by the choice of h_j. So all indices that are met are below m as soon as two are met; at most 2m points among 2^m. Right. The choice needs countability, and the claim says so.

**Item 2.** (g·z)(x) = z(xg) is a left action. Minimality gives (g·z)(e) = z(g) = i, compactness gives one finite S, and z = g·c' gives sg in A, so G is the union of the left translates s^(-1)A. On a finite set A looks like A_i x^(-1), a right translate, and this is the side on which sup_y is taken. For pack two points are enough. Left and right are used correctly for all three meanings.

**Item 3.** Formula (1) is right. Each coset of N is infinite, so N_j different points exist, F is a true set, and the equality holds for every A. The passage to larger groups uses right cosets Gt and windows in G. Right. Theorem 7.5 holds for discrete groups of any size.

**Item 4.** U depends on H and O only, not on ε, so one set A serves all ε. Minimality gives finitely many g_i O' that cover X, and g_i A is the return set of g_i U. Minimax: the pay-off is bilinear and continuous on a simplex times a compact convex set, and point masses give the bound for every z. Counting: if g_j z is in O, then all of H_j g_j x misses A; the other places number at most M p{g : gz not in O} <= εM. H is infinite, so the sets H_j g_j can be made disjoint. Right. The negation of the condition is exactly topological mixing, so the sentence about a counterexample is right.

**Item 5.** Both directions are right, with inverses for the change of side.

**Examples.** B x Z: right for free groups of rank 2 (see repair 1). For Thompson's group F: two commuting copies, hence F x Z in F, hence item 3 applies if F is not amenable. That F is not amenable I did not check; I only saw that the cited paper exists and that later preprints use it. The theorem does not depend on it.

**Parts (a) to (e).** A yes to (x) means: every group that is not amenable has a partition into n cells that all fail (x). With this reading (e) gives (b) and (d), and each of them gives (a), with the same partition. A yes to (c) refutes Problem 13.44 in every such group, so both cannot be answered yes. Problem 12.6 and its page are quoted correctly, and Problem 10.11 is the same list with σ_R.

**Attempts to break it.** Amenable groups: every row is excluded by subadditivity. Empty cells: harmless; the k pieces made from a set with cov(A) = k are never empty. Free group: consistent with items 3, 4 and 5. Finite N: item 3 fails, and the proof uses that N is infinite at the right place.

**Repairs.**

1. Claim, below the first table. "But it has no free subgroup" is false: B x Z contains Z. Write: "But it has no free subgroup of rank 2, so it is not a union of two sets with pack = ∞."
2. Claim, "Open", first point. "Item 3 does not apply to them" is false without "simple". There are torsion-free groups that are not abelian, whose proper subgroups are all cyclic and any two non-trivial ones of which meet non-trivially (abstract of arXiv 2208.02859). Such a group has an infinite cyclic centre, and if it is not amenable, item 3 applies. Write: "First cases to try: the simple groups of A. Yu. Olshanskii that are not amenable and whose proper subgroups are all cyclic. Item 3 does not apply to them: a proper subgroup is amenable, and the only infinite normal subgroup is the whole group."
3. Claim, Attempt 2. "two sets with σ_R = 0 are not enough by themselves" does not follow from one set B. It is true, and here is a proof. Replace the last sentence by: "Even a partition into two sets with σ_R = 0 is not enough by itself. Let σ_R(A) = σ_R(G \ A) = 0, and choose α_i with α_i(Ay) <= 1/i² for all y. In the proof of weights-count-differently-off-amenable-groups use the measures α_i * μ_0^(*n) in place of μ_0^(*n) for μ_i. The norms are still at most ρ^n, so the proof gives a set B with σ^R(B) >= 1 - ε and μ_i(By) <= 1/i. Now μ_i = α_i * β_i for some β_i, so μ_i(Ay) <= 1/i² as well. So A ∪ B and its complement have σ_R = 0, but σ^R(A ∪ B) >= 1 - ε."
4. Claim, Attempt 1. "The weights p for O_N can be smaller than 1/N, and then N places are not enough" is not the obstacle: with k equal weights 1/k one place for each is enough. Write: "If p for O_N has k places, rounding its weights needs a number of elements h of the order k/ε. But k may grow faster than N."
5. Claim, first table, middle row. The two families are not separate. Write: "all groups in item 3; every group with a free group of rank 2 is one of them, since the free group of rank 2 maps onto the free product of Z/2 and Z/3 with an infinite kernel, and this quotient is not amenable". The column heads could read "two sets are enough for".
6. Claim, second table and the text below it. Two facts from the sources are missing. Add: "A yes to (c) gives a yes to (b), since cov(A A^(-1)) <= pack(A) (Banakh, Proposition 12.1). Problem 13.44 has the answer yes for n <= 3 (Theorem 13.9 there), so a partition for (c) needs at least four cells." In the row of (b) add: "for n = 2 see item 5".
7. Claim, same place: "the free groups included" should be "the free group of rank 2 included", since Z is amenable.
8. Claim, "What was known". Add: "Item 5 follows in a few lines from the theorem of Jónsson and Dekker. The argument for item 2 is the usual one with minimal subshifts; we do not claim that it is new."
9. Proof, Item 4. Fix v once, before κ: "Take a point of O and a continuous function v with values in [0,1] that is 1 at this point and 0 outside O. Then for every κ there is g with ∫ v d(gκ) > 1 - ε." Then finitely many different g_j are enough and "Let v be the largest of the functions v_j" can go. As it stands, one g_j may occur with two functions, and p(g_j) = N_j/M would need a word.
10. Proof, last paragraph of Item 4. "So item 4 contains item 3" is too strong, since item 3 also has the equality of the densities. Write: "So item 4 gives the second statement of item 3 again, but with more than two sets."
11. Proof, header. The Lemma of subadditive-density-forces-amenability (minimax) is used in Item 3. Add that page to `requires`.
