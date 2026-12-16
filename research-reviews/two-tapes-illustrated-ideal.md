VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

# Review of "A group with no finite matrix imitation" (ideal.tex)

**What was refereed.** `research/artifacts/two-tapes-illustrated/ideal.tex`, SHA-256 `b004fd35145ff8b1530c7a8a15e3b95eb81c246f02877294c61e51f7b9522d72`, all sections: Theorem 1 in its general form, the counting inequality (1), Proposition 2 and its proof. The figures were not checked. (Added 2026-12-16: the reviewer has since compared both figures and both captions with the text. They are correct.)

**Independence.** I am not an author. I first read this same text line by line for my review of `two-tapes-choi-game.md`, before I had heard an opinion about it. That review mentions it as a second argument but gives no verdict on it. For this review I worked through everything again. By then I had refereed several neighbouring files, so this second reading is not blind.

## Statement

**Theorem 1.** Let A be a product of matrix algebras of finite sizes, restricted to bounded families, and J a proper two-sided *-ideal of A, not necessarily closed. Every homomorphism from Brin's group 2V to the unitary group of A/J is trivial.

**Inequality (1).** For a finite generating set S of involutions there are finitely many identity words R and an integer C such that, for unitary tuples of every size and all t >= 0, the number of singular values of U_s - I above Ct is at most C times the largest number of singular values of w(U) - I above t, w in R.

**Cases covered.** Operator norm (not MF, in the sense of norm matrix coronas), normalized Hilbert-Schmidt norm (not hyperlinear), permutations as a special case of the second (not sofic), and vanishing relative rank, for unitary matrices only.

## Line by line

**Section 1, from (1) to Theorem 1.**

1. A representative x = u|x| of a unitary of A/J satisfies x - u = u(x*x - I)(|x| + I)^{-1}, which lies in J. Correct. So all generators lift to unitaries, and each rule error lies in J.
2. By (1) the j-th singular value of U_s - I is at most C times the j-th entry of the sorted list made of C copies of all rule errors. Correct: put t equal to that entry.
3. Matching nonzero entries writes U_s - I as a sum of at most C|R| terms P(w(U) - I)Q with |P| <= C and |Q| <= 1, uniformly over the coordinates. So U_s - I lies in J. Correct. This is why J need not be closed.
4. The three cases are ideals, and each kind of approximation gives a nontrivial homomorphism. Correct.

**Section 3, from Proposition 2 to (1).**

5. Compactness gives finitely many tests and gamma > 0. Rounding to signs costs at most q singular values above t, since the distance to the nearer sign is at most |z^2 - 1|. Telescoping gives at most Lq singular values above Lt for each test. Correct.
6. On the span of the (-1)-eigenspaces, of dimension k, some switch moves normalized distance at least 2/sqrt r. So gamma^2 k <= (Lt)^2 k + 4Lq, and k <= 8Lq/gamma^2 for t <= gamma/(2L). For larger t the left side of (1) is zero if C >= 4L/gamma. Correct, also at t = 0.

**Section 4, copies and smoothing.**

7. The table in Lemma 3 gives the action of s behind every address of length m, with word length O(m+1). I followed the six rows by hand, including repeated a and variable b. Correct.
8. Fixed words with the same action differ by o(1) on bounded lists, uniformly in the number of entries, because both marginals are bounded. Correct.
9. Lemma 4. The formal identity Q(B - I) = P(A - I) is right. The parallelogram identity gives |(P z)| <= O(m+1)e + o(1). The average R_i satisfies |R_i(I - P_is)| <= 2 sqrt(|S|/p). Averaging over the N = 2^m addresses gains 1/sqrt N. Choosing m first and then p gives any rho > 0. Correct.

**Section 5, leaving one room out.**

10. The supports are as claimed, so p_j^{-1} p_0 D p_0^{-1} p_j lies in A, and pulling back by p_i^{-1} leaves U_D outside the whole product. Correct.
11. The energy after both averages is at most 3 C_n rho^2 alpha + o(1), and the distance is O(alpha) + o(1). C_n is fixed before rho. Correct.
12. Completion: the squared distance is at most 1 - |Z|^2 + 2 eta, and squared energy grows by at most r^2 + r^4/eta <= 1/eta. With eta = 1/(128 n^2) the total distance is below 1/n. Correct.

**Section 6, the score.**

13. The minimizing fit, the formula for the score, and the identity m_X(D) + m_D(X) = 1 for symmetric full lists. Correct.
14. The score is 2-Lipschitz along segments in the unit ball: the normal equation gives |PD| <= |D|. Correct. This is simpler and sharper than the corresponding step in the note.
15. Picking a side: finitely many tests cover the compact set, and a minimizer of the sum of squared positive parts gives a winning mixture for the other side. Correct. It replaces the minimax theorem.
16. Removing one room from every occurrence of Y costs 3 sqrt(2/n) in list distance, so m_Y(D_*) <= 1/2 + o(1). Correct.

**Section 7, the contradiction.**

17. Identity (2) for m_Y(D_*) - 1/2 as a sum of squares. The left multiplications commute with R and A_0, the separate minimizers are L_z F, and their costs add to m_Y(Y) = 1/2. Correct.
18. The penalty terms give L_B F^ close to F^ L_B, where F^ is the weighted fit. Its columns nearly commute with H, so K F^ and then C T^ tend to zero. Correct, with K = HB - BH and C = K*K.
19. The weighted Bessel inequality holds because a_l a_h^2/(a_h + a_l)^2 <= a_h/4. Exchanging the two pairs and taking adjoints gives the complementary weight, and the two weights add to one. Correct.
20. tau(P)^2 <= tau(P^2) gives KW -> 0. The splitting (3), v_i v_h = W_ih + W_hi*, then gives C Y^2 -> 0, and fullness gives C -> 0. This contradicts the separation of K, which does not depend on n. Correct.

## Relation to the reviewed note

Both texts prove the collapse in normalized HS norm. They share the linear-cost copies, the comparison between halves and the completion of lists. The smoothing lemma, the continuity bound, the choice of a side and the ending are different. Theorem 1 and inequality (1) are not in the note.

## Trying to make it prove something false

- **Thompson's group V, one tape.** Lemma 3 needs the second tape to hold the address. The text makes no claim for one tape.
- **Invertible matrices.** Step 5 rounds eigenvalues on the unit circle. The text claims unitaries only.
- **J = A.** The quotient is zero, and the statement is empty. The text assumes J proper.
- **J of finitely supported families.** The theorem then says that 2V has no nontrivial finite-dimensional unitary representation. That is true, because an infinite finitely generated simple group is not residually finite and hence not linear.

## Computer checks (evidence only)

Pure Python, matrices of size 3 to 8.

- The score for random symmetric full lists: m_X(D) + m_D(X) = 1 with error 8e-16. Six changes of the input list moved the score by at most 0.10 times the list distance (the bound is 2). The weighted Bessel inequality held in six cases, with largest ratio 0.45.
- Step 5 and the span in step 6, for 12 random pairs of near-involutions of size 8: no violation.
- The formula for permutations: exact for one random permutation of 12 points.
- From the first review: the five-line word of Lemma 3 equals the product of the copies in 180 random cases, the support claims behind step 10 hold for both orientations, and identity (2) holds with error 3e-15.

The limits in Sections 5 to 7 cannot be tested this way.

## Problems

None that affects the statements.

1. The status paragraph says that the argument "is submitted for independent scrutiny". Now that a review exists, the text could say so. It has still not been formally verified.
2. "MF" should be defined where it is first used, since some authors include a trace condition.
3. In Section 7 the letter C is K*K, while in Sections 1 and 4 it is a constant.
4. Step 16 uses that the score depends only on covariances twice, once for the padded lists and once for the doubled ones. The text says so in one dense sentence. Two sentences would help.

**Weakest point.** Steps 11 and 12: C_n, rho, m, p, alpha and the model must be chosen in this order, for both orientations at once. The text does it correctly.

## Not checked

The figures. The published facts that 2V is finitely generated and simple. The theorem of Sauer and Schesler cited under "Context", which is not used. Novelty.
