VERDICT: correct
REVIEWER: ga-actions-ref-29
PROVER: ga-actions

I read the claim page and the proof page completely and checked every step by hand. I tried to break each step and found no gap. After some small changes of wording I read both pages again, and this verdict describes the present text.

What the verdict rests on. The proof uses Theorems 1 and 3 of arXiv:math/0406126 as published. I compared the statements used with the statements in the paper. I looked at parts of the proof of its Theorem 1, but I did not re-prove that theorem. For the conjugacy and centraliser statements (its parts 4 and 5), that paper itself refers to Ol'shanskii's earlier proof for finite sets and says which one lemma replaces the finiteness. I accept this as a published result. The claim page says openly that the two theorems are used as published and that their proofs were not checked. The proof also uses standard facts, which I accept: a free product of two hyperbolic groups is hyperbolic, a finite union of products of quasiconvex subgroups is quasiconvex, and textbook facts on permutation groups (a 2-transitive action is primitive, and a nontrivial normal subgroup of a faithful primitive group is transitive). Two remarks on the claim page, which the theorem does not need, use that a non-elementary hyperbolic group is never simple, and that there are no infinite sharply k-transitive groups for k >= 4 (Tits).


1. SECTION 0, THE TOOL

Theorem M is a faithful special case of the source.
- Hypotheses. In a torsion-free group every non-elementary subgroup K has E(K) = E(G) = 1, so it is a "G-subgroup" by the criterion quoted in the paper; the paper also says this directly. The index condition is exactly the hypothesis of Theorem 3 there, for all g in the big group and all members. Its conclusion is exactly the smallness needed in Theorem 1.
- (a) is parts 1 and 3. Torsion-freeness follows from part 7, because the only class of elements of finite order is that of 1.
- (b) is part 2, (c) is one direction of part 4, (d) is part 5. In the paper these hold for all elements of Q, and Q may be any quasiconvex set that is small relative to K. Nothing more is asked of Q, such as symmetry or being a subgroup. So the sets used later (subgroups together with finitely many left cosets) are allowed.
- Consequence (e): I recomputed it. From (c) one gets c with c^-1 a c = b. The element z = phi(c)g^-1 commutes with phi(a), so by (d) z = phi(d) with d commuting with a, and g = phi(d^-1 c) with d^-1 c H fixed by a. Both a and b lie in H, hence in Q, as (c) and (d) require. Correct.


2. SECTION 1, THE FREE STEP

- Construction. Each new piece is a free orbit of G, attached by one edge at its base point. The two t-edges at a base point are different edges, one of them is the attaching edge, and t becomes a bijection. The stabiliser of o in G is still H, and the old set embeds.
- (1.1) At the base point q, going back through the attaching edge needs g_j q = q, so g_j = 1, and then the edge is passed in the opposite direction, which reducedness excludes. If g_j = 1 and the exponent keeps its sign, the path uses the other t-edge at q, which leads to a later piece. Correct.
- (1.2) follows. It also covers loops (a_i = b_i) and tuples that overlap or coincide, since nothing is assumed about how the a_i and b_i are related.
- Lemma 1. In a conjugate with the fewest letters t, all powers are reduced. For m = 1 there is nothing to cancel, because e_1 = -e_m is impossible. The path of the powers from a fixed point is periodic, so the depth is constant, so only edges inside the old set are used, and the fixed point is some a_i (or some b_i). This gives at most k fixed points, and N >= k is used exactly here. For m = 0 all fixed points are in the old set. The second statement (k = 0 forces w to be conjugate into G, with a fixed point in the old set) is also proved. H = 1 causes no problem: the old set is then a free orbit of depth 0. The lemma is stated for every group G, and the proof indeed needs no assumption about torsion.
- Lemma 2. A geodesic word over X and t is reduced. By (1.2) each syllable g_j moves a point of the finite set P to a point of P, so g_j lies in one of finitely many double translates of H, and its geodesic stays close to gamma_z H. Translating by the prefix u, with u z = o, puts the nearby points into H'. The constant does not depend on w. Correct, also for k = 0 and for H = 1.


3. SECTION 2, THE STEPS

- Lemma 3, before the quotient. For k different from l there are no edges, so H'^k = H^k. (S2) for G' is Lemma 1 with N = k; for the index l the number of edges is l = N. For (S3), one of two different indices is not l, so the element is conjugate into G, and an element of G has no fixed points in new pieces. This contradicts (S3) for G. Correct.
- Hypotheses of Theorem M. G is a non-elementary subgroup of G'. The intersection of G with a conjugate of H'^k is the stabiliser in G of a point. All G-orbits are infinite: the old set by (S1), the new pieces because they are free. So all indices are infinite. The set {1} is part of Q, with the trivial group as a member; its index in the infinite group G is infinite, so this is allowed and it changes nothing else. B is finite, so Q is a finite union.
- Infinite A. For k outside B the group H'^k is trivial and stays trivial, the action stays free, and (S1)-(S3) hold trivially for these k. If a set E^k is prescribed for an index with trivial H^k, then k is in B, the member is the trivial group, and its index in K is infinite. Correct.
- After the quotient. Injectivity on E^k holds because different points give disjoint cosets inside Q. (S2) is consequence (e), applied to G' and H'^k in place of G and H; its hypothesis holds because H'^k lies in Q. (S1) follows from at least k+1 points, (S2) and torsion-freeness. (S3) follows from (c), because both elements lie in Q. The inclusion psi(H^k) <= H_1^k holds, because H^k lies in H'^k. phi(t) moves the tuple as required.
- Lemma 4. A subgroup of a torsion-free hyperbolic group that is not cyclic is non-elementary, so K is allowed. The rest is the same check with G' = G.


4. SECTION 3, BOOKKEEPING AND LIMIT

- The number of tasks is countable, also for infinite A. Points that are distinct in the limit are distinct at every stage, so a task that matters for k-transitivity is never skipped. A task needs to be treated only once, because the equation g a_i = b_i survives in all later quotients.
- The k+1 chosen points can be protected, since at each stage only finitely many H^k are nontrivial.
- The limit of the coset spaces is the coset space of the limit. (3.1)-(3.3) are correct. For "not cyclic" one uses that a finitely presented limit is reached at a finite stage.
- (3.5) If Lemma 4 was applied to the image of S, then D = M. Otherwise the failing hypothesis is the index condition, because K is not cyclic (D is not), and this gives a subgroup of finite index in D with a fixed point. Correct.


5. SECTION 4, THE THEOREM

- Part 5. For subgroups that are not finitely generated, the argument with the directed family of finitely generated non-cyclic subgroups is correct. The index k(D) is constant, the sets P_k(D) decrease, one of least size is constant from D_0 on, and L is the union of the groups above D_0. That members of the family are infinite and torsion-free is used and true.
- Part 3. The k+1 points p_0, ..., p_k are handled correctly, also for k = 2.
- Part 4, first case. An abelian transitive group acts with trivial stabilisers modulo its kernel, so only the identity fixes two points, and an element exchanging two points would be an involution. Correct.
- Part 4, second case. Maximality gives L = Stab(P), and X is the set of all d-element subsets. For d >= 2 the size of the intersection with P is an invariant with at least two values on the other subsets (d-1 >= 1 and 0). This also covers k = d = 2. So d = 1.
- Exactly one k: correct by part 3.
- Part 1, simplicity. If N is not locally cyclic, normality spreads the finite N-orbits over all of Omega_k, against the bound by k points for a finitely generated non-cyclic subgroup of N. If N is locally cyclic, it is regular on Omega_k, the point stabiliser acts faithfully on N by automorphisms of a subgroup of the rational numbers, so it is abelian. I checked that the first case of part 4 uses nothing about the point stabiliser except that it is abelian, as the page says; the other things it uses (the action is faithful and 2-transitive, M is torsion-free) hold for Omega_k. So it gives the contradiction. Correct.
- Part 2 is (3.2)-(3.4). Two generators: M is a quotient of the free group of rank 2 and is not cyclic.


6. THE CLAIM PAGE

- Corollaries 1, 2 and 3 follow as stated. A highly transitive faithful action is in particular 2-transitive, so it would be one of the Omega_k, which is not (k+1)-transitive. The set A can be read off from M, and there are 2^aleph_0 infinite sets A.
- The questions. I compared the wording and the definitions with Section 6 and the introduction of arXiv:1501.04182. The transitivity degree is defined there by faithful actions, as here. The first question asks for every natural number k; the theorem gives all k >= 2, and the page says that k = 1 was known, for instance for the infinite cyclic group. This is right: a faithful 2-transitive action of an abelian group is regular, which is possible only for the group of order 2. The second question is answered negatively by Corollary 2. The groups M are countable, as the questions require.
- Consistency with known theorems. (i) For k >= 4, Tits's theorem forces the pointwise stabiliser of k points to be nontrivial. This is the case here: when a task repeats a pair of tuples that can already be moved to each other, the new letter times the inverse of the old element is a nontrivial element that fixes a whole k-tuple, and it survives because the quotient maps are injective on the stabilisers. (ii) Non-elementary torsion-free hyperbolic groups are highly transitive, so every group in the sequence is highly transitive. This does not contradict the result, because the property need not pass to direct limits. (iii) M is simple, so it is not acylindrically hyperbolic, and the theorem of Hull and Osin on such groups does not apply. (iv) By arXiv:2003.11116 (Theorem B), a countable group with a faithful minimal action of general type on a tree and transitivity degree at least 4 is highly transitive. So if A contains a number k >= 4, the group M has no such action. I see no conflict with the construction.
- Literature sentences. I looked at the introductions of arXiv:2605.14159 and arXiv:2003.11116. The first says that the existence of an infinite group of transitivity degree 4 is an open question, and it bounds the degree by 3 for groups with a general type action on a hyperbolic space that is faithful but not topologically free on the limit set. The second says that it is unknown whether infinite transitivity degree implies high transitivity, and it gives the equivalence for countable groups with a faithful minimal action of general type on a tree. The page describes both correctly. For arXiv:2502.11166 I saw only a summary of the abstract, and it agrees with the page.
- "The groups M are not finitely presented": correct. If M were finitely presented, the kernel of F -> M would be the normal closure of finitely many elements. These die at some finite stage n, so M = G_n, a non-elementary hyperbolic group, and such a group is never simple.
- I do not know of an earlier publication of this result. I did not search for one, and I cannot confirm the page's account of its own searches.


REAL GAPS

None found.


SMALL MATTERS

None that needs a repair.
