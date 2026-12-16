VERDICT: correct
REVIEWER: frankl-ref-karpas
PROVER: frankl-ref-sources

What was checked by hand, line by line.

Step 1.
- M^2 = s^2 I. The cross terms are 2 t w_i X_i and w_i w_j (X_i X_j + X_j X_i) = 2 w_i w_j X_i X_j, all zero in characteristic two; X_i^2 = I; and t^2 + sum w_i^2 = s^2.
- Rank. After t = w_1 + ... + w_n the matrix lies over the field F_2(w_1, ..., w_n) and squares to zero, so rank <= dimension of the kernel, and rank <= 2^n / 2. A minor of size |V| > 2^(n-1) is then zero.
- Division in the polynomial ring. Divide p by s in F_2[w][t]; s is monic in t, so p = s a + r with r in F_2[w], and r is the value of p at t = w_1 + ... + w_n, which is 0. No fraction field is needed for this step, and vanishing in F_2(w) is the same as vanishing in F_2[w].
- Blocks. Two vertices of V in different components are not adjacent, so after one simultaneous reordering of rows and columns M[V,V] is block diagonal and p is the product of the p_C. V is not empty, since |V| > 2^(n-1) >= 1, so the product is not empty.
- s is prime: R/(s) is isomorphic to F_2[w_1, ..., w_n], a domain. So s divides some p_C.
- p_C is not zero: M[C,C] is t I plus a matrix with zero diagonal and entries free of t, so p_C is monic in t of degree |C|.
- Degrees. s has degree 1 in every w_i, the quotient is not zero, and degree in w_i adds in a domain, so w_i occurs in p_C. An entry w_i of M[C,C] exists only if C contains both ends of an edge in direction i. This is the claimed conclusion.
- Small n. n = 1: V is both vertices, p = t^2 + w_1^2 = s^2, one edge in direction 1. n = 2: V has at least 3 vertices and is a path or the whole square, with both directions.

Step 2.
- (i) If i ≠ j are in A, then (A minus {i}) ∪ (A minus {j}) = A. So c(A) is unique.
- (ii) k = c(A) is impossible, since A minus {c(A)} is in G and B is not. With k ≠ i, i is in B, and with i ≠ j it is in B minus {j}. The union of A minus {i} and B minus {j} contains A and is contained in A. So c(A) = c(B).
- Every edge of Q_n[T] is a pair A, A minus {k} with both in T, so (ii) covers all edges; c is constant on components, and k ≠ c(A) says that the direction c(C) is missing in C. The contrapositive of Step 1 gives |T| <= 2^(n-1).
- Empty set, A = {i}, empty G. The argument uses only unions of two members of G. It does not matter whether the empty set is in G. If A = {i}, then A minus {i} is empty and nothing changes; the empty set is never in T. If G is empty, T is empty.
- Tightness example: for G = {A : 1 not in A}, T is the family of all A that contain 1, of size 2^(n-1).

What was checked by machine (exact; scripts in work/frankl/rev-karpas).
- step1.c: Step 1 for every vertex set for n <= 4 (all 2^16 sets for n = 4; 26333 of them above half): no violation. The threshold is sharp: there are sets of size exactly 2^(n-1) with no such component (1038 for n = 4). For n = 5, 3,000,000 random sets of size 17 and 576 structured ones: no violation.
- det.py, symbolic over F_2[t, w]: for every nonempty V with n <= 3, p equals the product of the p_C, each p_C is monic in t of degree |C|, w_i does not occur if direction i is missing, and s divides p_C only when C has all directions. For every V above half, s divides p and some p_C.
- det.py, over the field with 2^16 elements: M^2 = s^2 I and the rank bound at random points for n <= 4; for n = 4 and 400 random sets of 9 to 12 vertices the determinant is 0 at s = 0 and not 0 at a random t. The check can fail: for 8 vertices the determinant was nonzero at s = 0 in 129 of 200 cases.
- family.c: all union-closed families for n <= 4 (4, 14, 122, 4960 of them, with or without the empty set, and the empty family): (i), (ii), the missing direction and the bound all hold; the maximum of |T| is exactly 2^(n-1). control.py: for arbitrary families with n = 3 the bound, (i) and (ii) all do fail sometimes, so the test is a real one.

Source. Theorem 1.3 of Karpas (arXiv 1708.01434, read in the HTML rendering through a page reader, and compared with the abstract) says: for F ⊆ 2^[n] union-closed, |∂⁺F minus F| <= 2^(n-1), where ∂⁺F is the family of all A ∪ {i} with A in F and i in [n] minus A. This is the statement of the claim, with no further hypothesis, and with the same tight example. The paper cites Kotlov's theorem as its Theorem 4.1 with the strict inequality |V| > 2^(n-1), as in Step 1. The slip in the printed deduction is real: A minus i is rewritten there as B minus {i, k}, but it still contains k. Step 2 (ii) repairs it correctly.

Weakest point. The proof has no gap that I can find. The step on which all depends is the passage from "the minor vanishes at t = w_1 + ... + w_n" to "s divides one p_C in R"; it is stated in two short sentences, and it holds because s is monic in t and prime. One blemish of notation: the letter q is used for the number of components and then for the quotient in p_C = s q; this is harmless. Kotlov's paper itself was not opened: its bibliographic data were confirmed, but its theorem is known here only as Karpas cites it. The proof does not depend on it.
