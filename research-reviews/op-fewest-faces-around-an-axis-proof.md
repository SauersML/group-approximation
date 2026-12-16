VERDICT: correct
REVIEWER: op-convex-referee-19
PROVER: op-convex

A fresh reader saw only the statement, the proof and the quoted pages, and was given no opinion about them. One round. The remarks 1 to 9 below, all on wording, are repaired in the present version. The reader did not see the repaired text.

proof.md proves statement.md, parts (a), (b), (c), given the results in the given- files. I found no real error. There are some unclear places (wording), listed below. Everything was done by hand; no program was run.

[K] = given-K-common-line-proof.md. "Exception" = a group excluded in given-common-line-statement.md (b).

## 0. The table in the statement

w(m) recomputed from the classes of ordered block triples (e = free sets, g = large classes, s = small classes), n = m-1:

| m | e = 2^m - 1 | large classes, orbit length x members | small classes | A = e+g/3 | B = e+s+g/3 |
|---|---|---|---|---|---|
| 3 | 7 | none | (1,1,1): 6x1 | 7 | 13 |
| 4 | 15 | (1,1,2): 12x3 | none | 27 | 27 |
| 5 | 31 | (1,1,3): 20x3 | (1,2,2): 30x3 | 51 | 141 |
| 6 | 63 | (1,1,4): 30x3; (1,2,3): 60x6 | (2,2,2): 90x1 | 213 | 303 |
| 7 | 127 | (1,1,5): 42x3; (1,2,4): 105x6 | (1,3,3): 140x3; (2,2,3): 210x3 | 379 | 1429 |

These agree with (3^m - w(m))/2 and w(m) and with the values printed in the statement. A_1: (9-3)/2 = 3 and w(2) = 3. I_2(3) = A_2: 7 and 13 in both rows. I_2(4) = B_2: 9 = 3^2 in both rows. A_3 = D_3: 27 in both.

## 1. Part (a)

**Replacing only B_n (all n) and D_n (n even).** These contain n pairwise perpendicular mirrors. A = B = 3^n is the product of n factors 3, so the claimed number does not change. The components without -1 are untouched, so the new group is an exception iff W is one.

**Components I_2(p) (p even), H_3, F_4, H_4 that stay, with free N_i.** I went through [K] with this change:

* Section 0: the pairs, (2), (3), (4) use no type. theta = -w_0 exists for every finite reflection group and permutes the omega_a; for a component with -1 it is the identity there.
* Lemmas 1, 2: no type used.
* States and Lemma 3: if |N_i| <= 1, then x_a y_a = 0 forces x^i = 0 or y^i = 0, so there is no state and the component contributes 0 to both sides.
* Lemma 4: uses only that the average over W of a vector of H is 0.
* Lemma 5 (a), (b): uses only that N' has at most one node in each component (for <Y_T,x_T> = <Y,x>).
* Section 4 (Lemmas 6, 7, Corollary): only components in T are moved; stabilisers are products over the components, so the others are unaffected.
* Lemma 8: type A_1 is used in one place, the case "i not in T" of (9). There N_i is empty, and both vectors are 0, or N_i is one node and g_i = -1 in W_i gives -<y,-x'> = <y,x'>. This is valid for every component that contains -1. Such components are not moved by the slides, so the second equation of (9) is trivial for them. The derivation of (10) uses only that g fixes e.
* Lemma 9 concerns P_T with T one component of type A; unchanged.
* Proposition: (i) and (ii) use Lemma 5, which is free of type; (iii) uses Lemma 8. So (iii) holds with "components which contain -1".

If none of (i), (ii), (iii) applies: some i in T has k != l, so m >= 2(k+l) >= 6 and the type is A_n, n >= 5; a second j in T is A_n with n >= 3 or D_n with n odd; and N' has a node in a third component without -1. So W is an exception. Hence s(N) >= 3 for all N needed.

**Odd polygons as cross pairs.** -w_0 is an isometry that maps the plane chamber to itself. It is not the identity, because -1 is not in W_i, so it exchanges the two rays and |omega_1| = |omega_2|. Then g = |omega_2|^2 - <omega_2,omega_1> > 0, strictly, since the two vectors have equal length and are different. The states are again omega_a -> omega_a'. The inequality of Lemma 3 becomes 2 x_0 y_0 >= sum u_i v_i g_i > 0, with g_i of any of the three kinds. So (2) of proof.md holds, also for N that mix polygon pairs, small and large pairs of type A, and pairs of type D.

**Weights.**

* Type A: a small class consists of cross pairs only, so s_i + g_i is the number h_i of [K], and e + (s+g)/3 = 3^{m-1}. The cross pairs are the small ones and the members of the large classes with the big block in the middle (2 of 6, or 1 of 3). So w(m) = e + s + g/3. Then 2(e + g/3) + w(m) = 3e + s + g = 3^m. Correct.
* I_2(p), p odd: e = 1 + p + p, s = 2p, so A = 2p+1, B = 4p+1.
* D_n, n odd: e = 3^n - n 2^{n-1}, g = 3n 2^{n-1}, A = B = 3^n. Check for n = 5: e = 1+10+40+80+16+16 = 163, g/3 = 80, sum 243.
* A_1: 1 + 2 = 3. I_2(p), p even: 1 + 2p. H_3: 1+12+20+30 = 63. F_4: 1+24+96+96+24 = 241. H_4: 1+120+720+1200+600 = 2641.

**The count.**

* V empty: this is (12) of [K] with T = U and N' free elsewhere; it includes N = empty set, where c >= 3 (P and the top and bottom faces).
* V not empty: N is not empty, and the share 3^{-|U|} of the members has cross pairs in all i in U; each has c_N >= 1.
* Nothing is counted twice. A set N in some family determines its choice: in each component it has at most one node, or it is one small pair, or it lies in exactly one large class. Extended sets have three nodes in some component, so they are in no family. Leaving out the middle node (type A; k < k+l, r < m-l) or node 1 (type D) gives back N. They are used only for V empty.
* Sums: 3 prod(e+g/3) = 3 prod A, and prod(e+s+g/3) - prod(e+g/3) = prod B - prod A. Total 2 prod A + prod B. Correct.

**Examples by hand.**

* A_2 x A_2, d = 5. V empty: 3*49 = 147. V not empty: 169 - 49 = 120. Total 267 = 2*49 + 169. In the twisted prism over triangle x triangle, I sorted the faces by cones: each N with both N_i free has c_N = 3 (one face each from the top, the bottom and the middle), each other N has c_N = 1. So every inequality in the count is an equality.
* Other polytopes with this symmetry have more faces, as they must: octahedron x hexagon 27*13 = 351; the section {sum x = sum y} of the 6-cube 303; the section {sum x = 2 sum y} 423.
* A_2 x A_3, d = 6: 2*7*27 + 13*27 = 729 = 3^6. For octahedron x cube the 12 cube edges are the cross pair of A_3 and its neighbours have no face; so s(N) = 3 for free N_1 and c_N = 1 for the small pair, equality again.
* A_4, d = 5, cube [-1,1]^5: each free N has c_N = 3, each two-node N has c_N = 1; 3*31 + 60 + 90 = 243.
* A_2 x A_5, d = 8: 3*7*213 + (13*303 - 7*213) = 4473 + 2448 = 6921 = 2*1491 + 3939.
* I_2(p), p odd, d = 3: the bound is 8p + 3. Independent check with Euler's formula and orbit sizes: every orbit off the axis has length divisible by 2p, exactly one of V, F contains the two axis elements, so V + F >= 4p + 2 and the number is 2(V+F) - 1 >= 8p + 3. The antiprism has it.

## 2. Part (b)

* Products: correct.
* Twisted prisms: Q = -Q, dimension k+1, all vertices at height 1 or -1. A face not in t = 1 or t = -1 has vertices at both heights, so its relative interior meets t = 0. The bijection with the faces of the section is right: relint(F) in {t = 0} is the relative interior of the section face, and a point lies in the relative interior of one face only. The section is (K + (-K))/2. So f(Q) = 2f(K) + f(K + (-K)). Checks: K a point gives 3; K a triangle gives 14 + 13 = 27 (octahedron); K a p-gon gives 8p + 3 (antiprism).
* Odd polygons: for odd p the normals of K_j and of -K_j are disjoint sets, so the sum is a 2p-gon with 4p+1 faces.
* First case. Q lives in L plus the planes of the odd polygons, R in the remaining V_i, so the dimension is d. W_i preserves K_j and -K_j and fixes L, so Q x R is invariant under W. It is centrally symmetric: Q = -Q, and each factor of R is (for the p-gons because p is even). Faces: segment 3, cube 3^n, A_3 as D_3 on the 3-cube 27, p-gon 2p+1, icosahedron 63, 24-cell 241, 600-cell 2641. All these have A_i = B_i. The product is 2 prod A + prod B. No group without A_n, n >= 4, is an exception, so (a) applies.
* Second case. The cube [-1,1]^{n+1} spans L + V_1 with the diagonal as axis, and 3^{n+1} = 2A_1 + B_1. All other components have A_i = B_i. Correct; "exact minimum" is claimed only where (a) holds.
* The two cases are exactly those in the statement.

Example: I_2(5) x A_2: 2*11*7 + 21*13 = 427, equal to the count for the twisted prism over pentagon x triangle.

## 3. Part (c)

* *If*: with no A_2 and no A_n, n >= 4, the components are A_1, A_3, B_n, D_n, all with A_i = B_i = 3^{n_i}; the polytope is a segment times cubes. With one such component, use the cube [-1,1]^{n+1}, also for n = 2. Dimension d and 3^d faces in both cases.
* *Only if*: with h = A + (B-A)/3 and x = (B-A)/(3h) one gets A = h(1-x), B = h(1+2x). B - A = s >= 0 and A > 0 give 0 <= x < 1. The coefficient 2(-1)^j + 2^j is 3, 0, 6, 6, 18, ... for j = 0, 1, 2, 3, 4, ..., and positive for all j >= 2. So the number is at least 3 prod h_i, with equality iff at most one x_i is not 0.
* h = 3^{n_i} for A_n (3^{n+1}/3), B_n, D_n. Otherwise h is larger: (8p+3)/3 >= 43/3 > 9 for odd p >= 5; 2p+1 >= 13 > 9 for even p >= 6; 63 > 27; 241 > 81; 2641 > 81.
* For A_n, x = 0 iff w(n+1) = 3^n iff n = 1 or n = 3.
* With (a): 3^d >= 2 prod A + prod B >= 3 prod h >= 3^d, so equality holds everywhere, and this is the condition in (c).

Check of the expansion with A_2 x A_4 (d = 7): directly 2*7*51 + 13*141 = 2547. By the formula x = 2/9 and 10/27, and 2187*(1 + 2*(2/9)*(10/27)) = 2187*283/243 = 2547.

## 4. Errors and unclear places

**Real errors:** none found.

**Wording (none affects the truth of the claim):**

1. Section 1, "only for the types B_n and D_n with even n": it must mean B_n for all n and D_n for even n. Read as "both with even n", B_n with odd n would be missing from the list of weights.
2. Same paragraph: it speaks of sections 1 to 3 and 5 of [K], and not of section 4. Section 4 is also needed. It does hold, since only components in T are moved there, but this should be said.
3. Same paragraph: it should say that the components without -1 are the same before and after the replacement, so that "not an exception" carries over.
4. "Odd polygons": |omega_1| = |omega_2| supposes simple roots of equal length, as in [K]; it follows from the isometry -w_0. One clause would help.
5. "Small" for the pair {1,2} of a polygon, and "large class" for D_n, are used in the count but explained only in the list of weights or in [K].
6. "V empty": the case N = empty set (c >= 3) is covered by (6) and (12) of [K], but is not mentioned.
7. (b): the polygons and the other regular polytopes must be centred at 0 and placed so that the mirrors of W_i are mirrors of them. This is meant, not said.
8. (c), "only if": the use of part (a) is not stated in the last step. x_i >= 0 rests on B_i - A_i = s_i >= 0, also not said. The case p = 3 (which is A_2) is not mentioned next to p = 4.
9. Formula numbers (1), (2), (3) of proof.md differ from those of [K]; (1) here is (2) there.

## 5. What I did not check

* The proofs of the results in the given- files, except the steps of [K] listed in section 1, which I read under the changed assumptions. In particular I did not re-prove Lemma 2, Lemma 9 or the parts of Lemma 8 that do not depend on the type of the components of N'.
* The other results quoted from the given- files (table of w(m) beyond m = 7, ray numbers of H_4 and F_4 other than by the known face numbers of the regular polytopes).
* Computer check of face numbers for examples: not run.
* Whether the result is new, and anything about the exceptions or the groups with components E_6, E_7, E_8, about which nothing is claimed.
