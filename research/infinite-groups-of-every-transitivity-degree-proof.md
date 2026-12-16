---
rg: 2
id: infinite-groups-of-every-transitivity-degree-proof
kind: route
title: Add a free letter that moves one k-tuple to another, then absorb it by a quotient that keeps the point stabiliser and all conjugations between its elements
target: infinite-groups-of-every-transitivity-degree
requires: []
---

All actions are from the left. A is a nonempty set of integers ≥ 2. Hyperbolic groups are finitely generated. A torsion-free group that is virtually cyclic is cyclic, so in a torsion-free hyperbolic group "non-elementary" means "not cyclic".

## 0. The tool

Let G be a hyperbolic group. A subset Q is *quasiconvex* if for some ε every geodesic between two points of Q stays in the ε-neighbourhood of Q. Let F_1, …, F_l be quasiconvex subgroups. A finite union of sets g_0F_(i_1)g_1F_(i_2)…F_(i_n)g_n is called here a union of products with *members* F_1, …, F_l. Such a set is quasiconvex (quoted in Minasyan's paper before his Theorem 3).

**Theorem M** (Minasyan, arXiv:math/0406126, Theorems 1 and 3, for torsion-free groups). *Let G be a torsion-free non-elementary hyperbolic group, K a non-elementary subgroup, and Q a finite union of products with members F_1, …, F_l, such that |K : K ∩ gF_jg⁻¹| = ∞ for all g ∈ G and all j. Then there is a surjective homomorphism φ: G → G_1 such that*

- (a) *G_1 is a torsion-free non-elementary hyperbolic group, and φ(K) = G_1;*
- (b) *φ is injective on Q, and φ(S) is quasiconvex for every quasiconvex S ⊆ Q;*
- (c) *if a, b ∈ Q and φ(a), φ(b) are conjugate in G_1, then a, b are conjugate in G;*
- (d) *for a ∈ Q the centraliser of φ(a) in G_1 is the image of the centraliser of a in G.*

In a torsion-free group every non-elementary subgroup is a "G-subgroup" in the sense of that paper (stated there after Lemma 1.2). His Theorem 3 says that the condition on the indices implies that Q is "small relatively to K". G_1 is torsion-free because φ induces a bijection between the conjugacy classes of elements of finite order (part 7 of his Theorem 1).

**Consequence (e).** *Let H ≤ G be a subgroup with H ⊆ Q, and let 1 ≠ a ∈ H. Every point of G_1/φ(H) that is fixed by φ(a) is the image of a point of G/H that is fixed by a.*

Proof. Let φ(a) fix gφ(H). Then g⁻¹φ(a)g = φ(b) with b ∈ H. By (c) there is c ∈ G with c⁻¹ac = b. Put z = φ(c)g⁻¹. Then zφ(a)z⁻¹ = φ(c)φ(b)φ(c)⁻¹ = φ(a). By (d) z = φ(d) with d ∈ G that commutes with a. So g = z⁻¹φ(c) = φ(d⁻¹c), and (d⁻¹c)⁻¹a(d⁻¹c) = c⁻¹ac = b ∈ H. So a fixes the point d⁻¹cH, and its image is gφ(H). ∎

## 1. A free step

Let G be a group, H ≤ G, Ω = G/H, o = H ∈ Ω. Let k ≥ 0, and let a_1, …, a_k be distinct points of Ω, and b_1, …, b_k distinct points of Ω. Put G' = G ∗ ⟨t⟩, where t has infinite order. We construct a G'-set Ω' ⊇ Ω in which t·a_i = b_i for all i.

At the beginning t is the partial injective map a_i ↦ b_i on Ω. For every point p where t is not yet defined add a copy of the G-set G (a *new piece*), with a base point q, and put t·p = q. For every point p that is not yet in the image of t add a new piece with a base point q, and put t·q = p. Repeat this with the new points, infinitely often. In the union Ω' the letter t acts as a bijection, so Ω' is a G'-set. It is transitive, since every piece is connected with Ω. Let H' be the stabiliser of o in G'. Then Ω' = G'/H'. The G-orbits of Ω' are Ω and the new pieces, and on the new pieces G acts freely. In particular H' ∩ G = H, and Ω → Ω' is injective.

Join p and t·p by an edge, for every p ∈ Ω'. By construction every new piece is attached to an earlier one by exactly one edge, at its base point. All other edges at points of this piece lead to pieces that are attached to it later. The edges with both ends in Ω are the k edges from a_i to b_i. The *depth* of Ω is 0, and a piece attached to a piece of depth n has depth n + 1.

A word g_0t^(e_1)g_1…t^(e_m)g_m with g_j ∈ G, e_j = ±1 is *reduced* if there is no j with 1 ≤ j < m, g_j = 1 and e_j = −e_(j+1). We apply it to a point p letter by letter, from the right, and get a path.

**(1.1)** *If a path of a reduced word enters a piece of depth n ≥ 1 through its attaching edge, then with every later letter t^(±1) it enters a piece of larger depth, again through its attaching edge.* Indeed it arrives at the base point q. Let g_j be the next element of G. The next edge starts at g_jq. If it is the attaching edge, then g_jq = q, so g_j = 1, because G acts freely on the piece, and the edge is passed in the opposite direction, against reducedness. So the next edge leads to a piece attached to this one.

**(1.2)** *If w = g_0t^(e_1)…t^(e_m)g_m is reduced and p, wp ∈ Ω, then the whole path lies in Ω, and all its edges are among the k edges a_i → b_i.* This follows from (1.1), since a path that leaves Ω enters a piece of depth 1 through its attaching edge.

**Lemma 1.** *Suppose that every g ≠ 1 in G fixes at most N points of Ω, where N ≥ k. Then every w ≠ 1 in G' fixes at most N points of Ω'. If w ≠ 1 has a fixed point in Ω', then w is conjugate in G' to an element of G that has a fixed point in Ω, or k ≥ 1.*

Proof. Conjugate elements fix equally many points. So we may assume that w has the smallest number m of letters t^(±1) in its conjugacy class. If m = 0, then w ∈ G, and w has no fixed points in the new pieces. So all fixed points are in Ω, and there are at most N of them. Let m ≥ 1. After a conjugation by an element of G we have w = g_0t^(e_1)g_1…g_(m−1)t^(e_m), and by minimality all powers of w, written out, are reduced. (Otherwise m ≥ 2, g_0 = 1 and e_1 = −e_m, and conjugation by t^(e_m) makes m smaller; or the word for w itself is not reduced.) Let wp = p. The path of w, w², … from p is periodic. If it ever entered a piece of depth ≥ 1 through its attaching edge, its depth would increase forever by (1.1), which is impossible. So the depth never increases, and as the path is periodic, it is constant. Every edge outside of Ω changes the depth by 1. So the path lies in Ω and uses only edges a_i → b_i. In particular k ≥ 1, and p, where the first letter t^(e_m) is applied, is one of the points a_i if e_m = 1, and one of the points b_i if e_m = −1. So there are at most k ≤ N fixed points. ∎

**Lemma 2.** *If G is hyperbolic and H is quasiconvex in G, then G' is hyperbolic and H' is quasiconvex in G'.*

Proof. A free product of two hyperbolic groups is hyperbolic. Let X be a finite generating set of G, and use X ∪ {t} for G'. A geodesic word for w ∈ G' is a reduced word g_0t^(e_1)…t^(e_m)g_m in which the g_j are written as geodesic words over X. As H' is a subgroup, it is enough to look at geodesics from 1 to w ∈ H'.

Let P = {o, a_1, …, a_k, b_1, …, b_k}, and for p ∈ P choose γ_p ∈ G with γ_p·o = p, where γ_o = 1. By (1.2) the path of w from o to o stays in Ω and uses only edges a_i → b_i. So every g_j moves a point y_j ∈ P to a point z_j ∈ P, and g_j = γ_(z_j)hγ_(y_j)⁻¹ with h ∈ H. Let g' be a prefix of the geodesic word g_j. The geodesic from 1 to g_j has its ends at bounded distance from the ends of a geodesic from γ_(z_j) to γ_(z_j)h, and this one is contained in a bounded neighbourhood of γ_(z_j)H. So there are h' ∈ H and a constant C, which does not depend on w, such that g' has distance at most C from γ_(z_j)h'. Let u = g_0t^(e_1)…t^(e_j) be the part of w to the left of g_j. Then u·z_j = o. So uγ_(z_j)h' ∈ H', and ug' has distance at most C from it. All vertices on the geodesic are of this form ug'. ∎

## 2. Stages

A **stage** consists of a torsion-free non-elementary hyperbolic group G and of quasiconvex subgroups H^k ≤ G, one for every k ∈ A, such that for Ω^k = G/H^k:

- (S1) H^k ≠ 1 only for finitely many k. For these k the set Ω^k is infinite.
- (S2) Every g ≠ 1 in G fixes at most k points of Ω^k.
- (S3) Every g ≠ 1 in G has fixed points in Ω^k for at most one k ∈ A.

If H^k = 1, then Ω^k = G is infinite, too. The first stage is G = F, a free group with two generators, with H^k = 1 for all k.

A **step** leads from a stage (G, H^k) to a stage (G_1, H_1^k), with a surjective homomorphism ψ: G → G_1 such that ψ(H^k) ≤ H_1^k for all k. So we get maps Ω^k → Ω_1^k. There are two kinds of steps. In both we may prescribe for finitely many k ∈ A finite sets E^k ⊂ Ω^k on which the map Ω^k → Ω_1^k is to be injective.

**Lemma 3 (moving a tuple).** *Let l ∈ A, and let (a_1, …, a_l) and (b_1, …, b_l) be two l-tuples of distinct points of Ω^l. There is a step such that some element of G_1 moves the image of a_i to the image of b_i for all i.*

Proof. Let G' = G ∗ ⟨t⟩. Let Ω'^l = G'/H'^l be the set of Section 1 for Ω^l and the two tuples (with k = l there). For k ≠ l let Ω'^k = G'/H'^k be the set of Section 1 for Ω^k without any edges in Ω^k (with k = 0 there). G' is torsion-free, hyperbolic and not cyclic, and all H'^k are quasiconvex by Lemma 2. For k ≠ l we have H'^k = H^k by (1.2).

(S2) and (S3) hold for G' and the sets Ω'^k: (S2) is Lemma 1. For (S3) let w ≠ 1 have fixed points in Ω'^k and in Ω'^(k'), k ≠ k'. One of these two is not l. So by Lemma 1 w is conjugate to an element g ∈ G. As G acts freely on the new pieces, g has fixed points in Ω^k and in Ω^(k'), against (S3) for G.

Let B be the finite set of all k with H'^k ≠ 1 or E^k ≠ ∅. For k ∈ B enlarge E^k to a finite subset of Ω^k with at least k + 1 points. Let Q be the union of the sets H'^k and xH'^k, where k ∈ B and x ∈ G runs over representatives of the points of E^k, together with {1}. This is a finite union of products whose members are the H'^k, k ∈ B, and the trivial group. For g ∈ G' the group G ∩ gH'^kg⁻¹ is the stabiliser in G of the point gH'^k of Ω'^k. All G-orbits in Ω'^k are infinite. So the index of this group in G is infinite, and we can apply Theorem M to G', K = G and Q. We get φ: G' → G_1 with φ(G) = G_1. Let ψ be the restriction of φ to G, and put H_1^k = φ(H'^k). For k ∉ B we have H'^k = 1 = H_1^k.

We check that this is a stage. The groups H_1^k are quasiconvex by (b), and only finitely many of them are not 1. Let k ∈ B. If x, y represent different points of E^k, then xH'^k ∩ yH'^k = ∅, and φ is injective on Q. So φ(x)H_1^k ≠ φ(y)H_1^k. So the map Ω^k → Ω_1^k is injective on E^k. (S2) for k: let 1 ≠ w ∈ G_1 have a fixed point in Ω_1^k. After a conjugation w ∈ H_1^k, that is, w = φ(a) with 1 ≠ a ∈ H'^k. By (e), applied to G' and H'^k in place of G and H, the fixed points of w are images of fixed points of a, and there are at most k of those. For k ∉ B the action on Ω_1^k is free. (S1): Ω_1^k has at least k + 1 points, k ∈ B. If it were finite, some power g^n ≠ 1 of an element g ≠ 1 would fix all of them, against (S2). (S3): let 1 ≠ w ∈ G_1 have fixed points in Ω_1^k and in Ω_1^(k'), k ≠ k'. Then w is conjugate to φ(a) and to φ(b) with 1 ≠ a ∈ H'^k and 1 ≠ b ∈ H'^(k'). Here k, k' ∈ B, so a, b ∈ Q, and by (c) a and b are conjugate in G'. So a has fixed points in Ω'^k and in Ω'^(k'), a contradiction.

Finally φ(t) ∈ G_1 moves the image of a_i to the image of b_i. ∎

**Lemma 4 (enlarging a subgroup).** *Let K ≤ G be a subgroup that is not cyclic, such that |K : K ∩ gH^kg⁻¹| = ∞ for all g ∈ G and all k ∈ A. There is a step with ψ(K) = G_1.*

Proof. Let B be the set of all k with H^k ≠ 1 or E^k ≠ ∅, enlarge the sets E^k as before, and let Q be the union of {1} and of the sets H^k and xH^k, k ∈ B, x as before. Apply Theorem M to G, K and Q, and put ψ = φ, H_1^k = φ(H^k). (The trivial group is a member, and K is infinite.) The rest is the same as in the proof of Lemma 3, with G' = G and H'^k = H^k. ∎

## 3. The group M

There are countably many tasks of the following two kinds: a pair of l-tuples of elements of F, for some l ∈ A; and a finite subset S of F. We number them and build a sequence of stages (G_n, H_n^k), n ≥ 0, and steps, starting with G_0 = F. In the n-th step we deal with the n-th task.

- *Two l-tuples (x_1, …, x_l), (y_1, …, y_l).* If the points x_iH_n^l, i ≤ l, are distinct in Ω_n^l, and the points y_iH_n^l, too, then we apply Lemma 3 to them.
- *A finite set S.* Let K be the subgroup of G_n generated by the image of S. If K satisfies the assumptions of Lemma 4, then we apply it.

If the condition is not satisfied, we do nothing: G_(n+1) = G_n. If in some step H_(n+1)^k ≠ 1 for the first time, we choose k + 1 points of Ω_(n+1)^k, and in all later steps we prescribe that the images of these points stay distinct. This concerns only finitely many k in each step.

Let M be the direct limit of the groups G_n, let H^k be the union of the images of the H_n^k in M, and Ω_k = M/H^k. So Ω_k is the direct limit of the sets Ω_n^k. As all maps G_n → G_(n+1) are surjective, M is a quotient of F and every element of M comes from F. In a direct limit two elements are equal if and only if they are equal at some finite stage.

**(3.1)** *M is torsion-free, not cyclic and infinite.* If w ∈ M and w^n = 1, then this holds at a finite stage, and w is 1 there. If M were cyclic, it would be finitely presented. Then M = G_n for some n, but G_n is not cyclic.

**(3.2)** *Every w ≠ 1 in M fixes at most k points of Ω_k, and it has fixed points in Ω_k for at most one k ∈ A.* Suppose that w fixes k + 1 distinct points of Ω_k. Represent w and these points at some stage. At a later stage all k + 1 equations hold; there the points are distinct and w is not 1. This contradicts (S2). The second statement follows from (S3) in the same way.

**(3.3)** *Ω_k is infinite, and the action of M on it is faithful.* If H^k = 1, then Ω_k = M is infinite. If not, then Ω_k has at least k + 1 points by our choice. If it were finite, a power w^n ≠ 1 of an element w ≠ 1 would fix all of them, against (3.2). An element that acts trivially fixes infinitely many points, so it is 1 by (3.2).

**(3.4)** *The action on Ω_k is k-transitive.* Take two k-tuples of distinct points of Ω_k. They are represented by k-tuples of elements of F. This pair is a task, and in the step where it is dealt with the points are distinct, since they are distinct in the limit. After this step there is an element that moves one tuple to the other.

**(3.5)** *Let D ≤ M be a finitely generated proper subgroup that is not cyclic. Then there is a k ∈ A such that a subgroup of finite index in D fixes a point of Ω_k.* D is generated by the image of a finite set S ⊂ F. Look at the step for this task, and let K ≤ G_n be generated by the image of S. K is not cyclic, since D is not. If the step was made by Lemma 4, then the image of S generates G_(n+1), so D = M, a contradiction. So for some k ∈ A and g ∈ G_n the group K ∩ gH_n^kg⁻¹ has finite index in K. It fixes a point of Ω_n^k, and its image in M has finite index in D and fixes a point of Ω_k.

## 4. Proof of the theorem

**Part 5.** Let L < M be a proper subgroup that is not locally cyclic. Let 𝓕 be the set of all finitely generated subgroups of L that are not cyclic. 𝓕 is not empty, and if D ∈ 𝓕 and D ≤ D' ≤ L with D' finitely generated, then D' ∈ 𝓕, since subgroups of cyclic groups are cyclic. All members of 𝓕 are proper subgroups of M, and they are infinite. For D ∈ 𝓕 and k ∈ A let P_k(D) be the set of points of Ω_k whose D-orbit is finite. Then:

- P_k(D) is not empty for exactly one k = k(D). There is at least one by (3.5). If there were two, a subgroup of finite index in D would have fixed points in both sets, against (3.2), as this subgroup is not 1.
- |P_k(D)| ≤ k. Given k + 1 points in P_k(D), a subgroup of finite index in D would fix all of them, against (3.2).
- If D ≤ D' are in 𝓕, then P_k(D') ⊆ P_k(D), so k(D) = k(D').

Any two members of 𝓕 are contained in a third one. So k = k(D) is the same for all D ∈ 𝓕. Choose D_0 ∈ 𝓕 such that P = P_k(D_0) has as few points as possible. Then P_k(D) = P for all D ∈ 𝓕 with D ≥ D_0. Every such D preserves P_k(D) = P, and L is the union of these D. So L preserves P, and 1 ≤ |P| ≤ k. This is part 5.

**Part 3.** Suppose that the action on Ω_k is (k+1)-transitive. Take distinct points p_0, …, p_k. There is τ ∈ M that exchanges p_0 and p_1 and fixes p_2, …, p_k. Then τ² fixes k + 1 points, so τ² = 1. As M is torsion-free, τ = 1. This is a contradiction.

**Part 4.** Let M act faithfully and 2-transitively on a set X. X is infinite, because M is. Let L be the stabiliser of a point x ∈ X. As a 2-transitive action is primitive, L is a maximal subgroup of M.

*First case: L is locally cyclic.* Then L is abelian. It acts transitively on X∖{x}. If an element of L fixes one point of X∖{x}, it fixes all of them, because L is abelian and transitive there. So it fixes X, and it is 1. Hence only the identity of M fixes two points of X. There is τ ∈ M that exchanges two points of X. Then τ² = 1, so τ = 1, a contradiction.

*Second case: L is not locally cyclic.* By part 5 there are k ∈ A and a set P ⊂ Ω_k with d = |P| elements, 1 ≤ d ≤ k, that is preserved by L. The stabiliser Stab(P) of the set P is a proper subgroup of M, since M is transitive on the infinite set Ω_k. As L is maximal, L = Stab(P). So X is isomorphic to the orbit of P. As the action on Ω_k is d-transitive, this is the set of all subsets of Ω_k with d elements. Suppose that d ≥ 2. Then there are such sets P' and P'' with |P ∩ P'| = d − 1 ≥ 1 and P ∩ P'' = ∅. No element of L = Stab(P) moves P' to P'', and both are different from P. So the action on X is not 2-transitive, a contradiction. So d = 1, and X is isomorphic to Ω_k.

*Only one k.* Let k < k' be in A. The action on Ω_(k') is (k+1)-transitive, and the one on Ω_k is not, by part 3. So they are not isomorphic.

**Part 2** is (3.2), (3.3) and (3.4).

**Part 1.** It remains to show that M is simple. Let N be a normal subgroup of M, N ≠ 1 and N ≠ M.

If N is not locally cyclic, then by part 5 there is a k ∈ A for which the set of points of Ω_k with a finite N-orbit is not empty. As N is normal, this set is preserved by M, so it is Ω_k. Take D ≤ N finitely generated and not cyclic. All points of Ω_k have finite D-orbits, and as above there are at most k points with this property. But Ω_k is infinite. This is a contradiction.

If N is locally cyclic, choose k ∈ A, and let H be the stabiliser of a point o ∈ Ω_k. The action on Ω_k is faithful and 2-transitive, hence primitive, and so N is transitive on Ω_k. As N is abelian and acts faithfully, only the identity of N fixes a point. So n ↦ n·o is a bijection from N to Ω_k, and it carries the action of H on N by conjugation to the action of H on Ω_k. So H acts faithfully on N by conjugation. N is torsion-free and locally cyclic, so it is isomorphic to a subgroup of the rational numbers, and every automorphism of it is the multiplication by a rational number. So H is abelian. The first case of part 4 used only that the point stabiliser L is abelian. So it applies to X = Ω_k and L = H, and it gives a contradiction. ∎
