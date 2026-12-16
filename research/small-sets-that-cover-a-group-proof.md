---
rg: 2
id: small-sets-that-cover-a-group-proof
kind: route
title: Minimal colourings give one set, an infinite kernel turns weights into numbers of places, and so do infinitely many moves that keep an open set of the boundary away from another
target: small-sets-that-cover-a-group
requires: [subadditive-density-forces-amenability, weights-count-differently-off-amenable-groups, two-translates-three-disjoint-iff-free-subgroup]
artifacts: []
---
cov(A) <= k means that k left translates gA cover G. For finite F we have |gA ∩ Fy| = |A ∩ g^(-1)Fy|, so σ^R(gA) = σ^R(A), and in the same way σ_R(gA) = σ_R(A). Also pack(gA) = pack(A): if the sets xA, x in E, are disjoint, so are the sets xg^(-1)(gA). Subsets of small sets are small, for each of the three meanings.

## Item 1

Let x_1 A,...,x_n A be disjoint and F = {x_1^(-1),...,x_n^(-1)}. If x_i^(-1) y and x_j^(-1) y lie in A, then y is in x_i A ∩ x_j A, so i = j. So |A ∩ Fy| <= 1 for all y, and σ^R(A) <= 1/n. The second implication holds because the uniform measure on F is one of the measures μ, and sup_y μ(Ay) = sup_y |A ∩ Fy^(-1)|/|F|.

*A set with pack(A) = 1 and σ^R(A) = 0.* Let G = {g_1, g_2, ...} be countably infinite, and let D_m be the set of its first m elements. Choose h_1, h_2, ... one after the other and put A_j = {g_j h_j, h_j}, so that no element of A_j lies in D D^(-1) A_i for i < j, where D = D_(2^j). Each time only finitely many h_j are forbidden. Let A be the union of all A_j. As g_j is in A_j A_j^(-1), we have A A^(-1) = G, so any two translates xA, yA meet, and pack(A) = 1. Let m >= 1 and y in G. If D_(2^m) y contains elements u of A_i and v of A_j with i < j, then v is in D D^(-1) A_i for D = D_(2^m), so j < m. So D_(2^m) y meets only one of the sets A_j, or only sets A_j with j < m. In both cases it contains at most 2m elements of A. So σ^R(A) <= 2m/2^m for every m, and σ^R(A) = 0.

The statement about σ_R(A) = 0 < σ^R(A) is weights-count-differently-off-amenable-groups.

## Item 2

If finitely many translates of a small set A cover G, then G is a union of small sets. Conversely let G = A_1 ∪ ... ∪ A_n with small sets, where we may assume that they are disjoint. Let c: G -> {1,...,n} be the colouring with c = i on A_i. G acts on the compact space of all colourings by (g·z)(x) = z(xg). Let Z be a minimal closed invariant set in the closure of the orbit of c, let c' be in Z, let i be a colour that occurs in c', and A = {x : c'(x) = i}.

*Finitely many translates of A cover G.* The set of all z in Z with z(e) = i is open in Z. It is not empty, since c'(g_0) = i gives (g_0·c')(e) = i. As Z is minimal, every z in Z has some g with (g·z)(e) = z(g) = i. By compactness there is a finite set S such that every z in Z has z(s) = i for some s in S. For z = g·c' this says that sg is in A for some s in S. So G is the union of the sets s^(-1)A, s in S.

*A is small.* On a finite set K the colouring c' agrees with some x·c. So A ∩ K = A_i x^(-1) ∩ K. For a finite set F and y in G this gives |A ∩ Fy| = |A_i ∩ Fyx| for some x. So σ^R(A) <= σ^R(A_i). For σ_R the argument is the same, with the support of μ in place of F. If the sets eA_i, e in E, are disjoint for a finite set E, then so are the sets eA: a common point ea = e'a' with a, a' in A would give, for K = {a, a'}, a common point of eA_i and e'A_i. So pack(A) >= pack(A_i). ∎

## Item 3

Let A be a subset of Q = G/N and A~ = π^(-1)(A). For a finite set F in G let μ be the image of the uniform measure on F under π. Then for y in G

    |A~ ∩ Fy| / |F| = μ(A π(y)^(-1)).                                                       (1)

So σ^R(A~) >= σ_R(A). Conversely let μ be a finitely supported probability measure on Q with μ(Aq) <= c for all q in Q. By a small change we may assume that all weights are rational, μ(q_j) = N_j/M with natural numbers N_j, at the price of c + ε in place of c. Since N is infinite, we can choose N_j different elements in each coset π^(-1)(q_j). Together they form a set F with M elements whose image is μ. By (1), |A~ ∩ Fy| <= (c + ε)|F| for all y. So σ^R(A~) <= σ_R(A).

If Q is not amenable, Theorem 7.5 of Kennedy, Raum and Salomon (arXiv 2012.07276v2) gives a set A in Q with σ_R(A) = σ_R(Q \ A) = 0; see subadditive-density-forces-amenability for the translation into densities. So A~ and G \ A~ have σ^R = 0.

If G is a subgroup of H, choose T such that H is the disjoint union of the cosets Gt, t in T. For a subset A of G and a finite set F in G we have |AT ∩ Fgt| = |A ∩ Fg|. So σ^R(AT) <= σ^R(A), and a partition of G gives a partition of H.

*The examples.* Let B be the free Burnside group of rank 2 and odd exponent n >= 665. It is not amenable (Adian), and G = B x Z has the infinite normal subgroup Z with quotient B. A free subgroup of rank 2 in B x Z would have commutators that generate a free group of rank 2 inside B, which is a torsion group. For Thompson's group F: the elements with support in [0,1/2] and those with support in [1/2,1] are two commuting copies of F with trivial intersection. As F has elements of infinite order, F contains F x Z.

## Item 4

Let H be an infinite set of elements g with gO ∩ O' = ∅. Let U be the complement of the union of all sets hO, h in H. It is closed and contains O'. As the action is minimal and X is compact, finitely many translates g_i O' cover X, and so do the sets g_i U. Fix x_0 in X and let A = {g in G : g x_0 in U}. Then g_i A = {g : g x_0 in g_i U}, so these finitely many translates of A cover G. We show that σ^R(A) = 0.

Let 0 < ε < 1. *There is a finitely supported probability measure p on G with rational weights such that p({g : gz in O}) >= 1 - ε for every z in X.* Take a point of O and a continuous function v with values in [0,1] that is 1 at this point and 0 outside O. Let κ be a Radon probability measure on X. The closure of its orbit contains a point mass, and by minimality all point masses. So ∫ v d(gκ) > 1 - ε for some g. This inequality holds in a neighbourhood of κ. By compactness there are finitely many elements g_j such that every κ has an index j with ∫ v(g_j z) dκ(z) > 1 - ε. By the minimax theorem there are weights p_j >= 0 with sum 1 and Σ_j p_j v(g_j z) >= 1 - ε for every z in X. Small changes make the p_j rational, if ε is made a little larger. This proves the claim.

Write p(g_j) = N_j/M with natural numbers N_j. As H is infinite, we can choose sets H_j in H with |H_j| = N_j, one after the other, such that the sets H_j g_j are disjoint. Let F be their union; it has M elements. Let x be in G and z = x x_0. If g_j z is in O, then h g_j z is in hO for every h in H_j, so it is not in U, and h g_j x is not in A. So |A ∩ Fx| is at most the sum of the N_j over all j with g_j z not in O, and this is at most εM. So σ^R(A) <= ε. By item 2, or directly by the sets g_i A, G is a union of finitely many sets with σ^R = 0. ∎

*Two sets from an infinite subgroup.* Let K be an infinite subgroup with KO ∩ O' = ∅. Put U = KO and V = X \ closure(U). Both sets are open and K-invariant, and neither is empty, since V contains O'. Fix x_0 in X and let A = {g in G : g x_0 in U}. *Then σ^R(A) = 0.* Use the measure p from above for V in place of O, and choose all the sets H_j in K. If g_j z is in V, then h g_j z is in V for every h in K, so it is not in U, and h g_j x is not in A. So |A ∩ Fx| <= εM for all x, as above. *And σ^R(G \ A) = 0.* Use p for U in place of O. If g_j z is in U, then h g_j z is in U for every h in K, so h g_j x is in A. So |(G \ A) ∩ Fx| <= εM for all x. ∎ (Added on 2026-12-16 after the review; found by a second AI agent.)

(For an infinite normal subgroup N with G/N not amenable one can take a boundary X of G/N. Two disjoint non-empty open sets O, O' and all g in N satisfy the condition. So item 4 gives the second statement of item 3 again, but with more than two sets.)

## Item 5

If G is a union of two sets with pack = ∞, it is a disjoint union of two such sets, and this is item 4 of two-translates-three-disjoint-iff-free-subgroup, where right translates are used; replace the sets by their inverses. If G contains the free group with generators a and b, let A be the set of its reduced words that begin with a or a^(-1), and B the set of the others. The sets b^k A are disjoint, and so are the sets a^k B. With T as at the end of item 3, for right cosets, the sets AT and BT form a partition of G, and the translates b^k AT are disjoint, and so are the translates a^k BT.

## The implications between the parts

Let G be not amenable. A partition with pack(A_i) = ∞ for all i also has pack(A_i) > n and, by item 1, σ^R(A_i) = 0 for all i. If pack(A_i) > n for all i, then σ^R(A_i) <= 1/(n+1) < 1/n by the proof of item 1. So a yes to (e) gives a yes to (b) and (d), and a yes to (b) or to (d) gives a yes to (a). If a set A satisfies cov(A) = k < pack(A), then G is a disjoint union of k subsets of translates of A, all with more than k disjoint translates; so the claim of one-set-paradox-in-every-nonamenable-group gives a yes to (b). In amenable groups all these partitions are impossible, since σ^R is subadditive there and σ^R(G) = 1.
