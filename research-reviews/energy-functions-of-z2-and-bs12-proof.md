VERDICT: correct
REVIEWER: ga-frobenius-ref-10
PROVER: ga-frobenius

**Later changes.** After this review the corrections listed below were applied. The hashes are those of the reviewed texts. Item 5 of the statement was added, following
correction 1; its proof is three lines, and it was not reviewed again as text.

The four items of the Statement and their proofs are correct. Two sentences under "Limits" of the claim are false and must be changed (corrections 1 and 2).

Files read (sha256):
- 4256c7fb94e679958fe6e01c4508c2248eb70b55c6caa5d52a87f76e425821ef  energy-functions-of-z2-and-bs12.md
- 598e18400a10717b12e78f746de13bbdad04941e65eb7224c2ebb381cfe183f4  energy-functions-of-z2-and-bs12-proof.md
- 6fcf82c29a85c85957cc97c70b14a7dfd60796125ba8aa5cb5a2adac2135fefc  frobenius-stability-is-a-ground-state-trace-bound.md (statement, taken as given)
- bed940e70b51ad3a9e7e6f786579e6b960cdea96771a0aec850476014a4105ec  bs12-explicit-matrix-below-the-twisted-laplacian.md (for the matrices a, t, u)

## What I checked

**Item 1.** Weights p = n_1 k_1/(n_1 k_1 + n_2 k_2) take all rational values in (0,1). D and E are additive (E by the cited item 1). Rational concavity plus monotone plus
finite gives concave. E <= 4|S|k is right (2|S|k is also true). Change of presentation: ||phi(r) - 1|| is at most a sum of boundedly many ||phi'(r') - 1||, inverse letters cost the
same, and the second comparison (word of s' against s') is a relation of the group, so it is a product of conjugates of R'. The minimum E is attained, by the cited claim. The
inequality e'(x) <= C e(Cx) + Cx follows. By concavity e(Cx) <= C e(x) for C >= 1, so it can be written e' <= C(e(x) + x).

**Item 2.** E(phi) <= k e(D/k) <= C D <= C |R| def^2 for all phi with D > 0; for D = 0 E = 0. This is (b) of the cited claim, so the group is Frobenius stable, with representations of the
same size. *The claim is right.* By concavity it is enough to have e(x) <= Cx for small x. Free groups, finite groups (any presentation): right.

**Lemma A.** W is an isometry. (Psi(s) W v)(x) = h(s^(-1)x) phi(w_(s^(-1)x))^* v. If both values are nonzero: the norm is at most |h - h'| k^(1/2) + h(x) N def, and the
two unitaries differ by a conjugate of phi(s w_(s^(-1)x) w_x^(-1)) - 1. If x or s^(-1)x is outside the support, one term is left, at most k|h - h'|^2, and no word is needed there. The sum of
h(x)^2 over x is 1, for each s. The second term has no factor k, because def is not normalized. Correct.

**Upper bound, Z^2.** For a the words agree freely. For b: b a^i b^(-1) a^(-i) costs |i|. Energy of the tent C/r^2. r = x^(-1/4). Correct.

**Upper bound, BS(1,2).** t^(-q) a^i t^r = (2^(-q) i, r - q). Correct. Left t: q -> q - 1, same i, words agree in the free group. Left a: i -> i + 2^q; the word is conjugate to t^q a t^(-q) a^(-2^q), of area
2^q - 1 by induction (A(q) = A(q-1) + 2^(q-1)). Boundary: 2^q points at each end, 2 * 2^q in all, a fraction 2 * 2^(-n)/r^2 <= 2/r^2. At n = r and n = 0 the step of t leaves the support;
there the change is g(r) or g(0), small for a tent. Checked by a count for r = 1, 2, 3, 4 (`t2.py`): exact agreement. Then C(r^(-2) + 4^r x). Correct.

**Lower bound, Z^2.** D/n = |1 - exp(2 pi i/n)|^2, E/n >= pi/n, monotone in x. Correct.

**Lower bound, BS(1,2).** I tried hardest here.
- T is unitary and as displayed. D = |1 - c_0|^2 <= 45 * 4^(-m) for m >= 4, so 71 is safe. D/k <= D, so e(71 * 4^(-m)) >= E/k. Correct.
- (3): S P_J(A) S^* = P_J(A^2) = P_(sqrt J)(A). Correct for Borel sets.
- J_(m-3) ends at angle (pi/2) 2^m/(2^m - 1) <= 8 pi/15 < pi. sqrt(J_j) = J_(j-1) with -J_(j-1). Correct for all j <= m-3, also negative j.
- (i): the nearest point of the complement of J_(m-3) to c_(m-3) is at angle at least pi/8, chord 0.3902, 1/0.3902 = 2.563 <= 2.6. T e_j = e_(j-1) for 1 <= j <= m-3 is used only there.
  dist(-J_(j-1), c_(j-1)) >= 2 cos(pi/15) = 1.95. The numbers b_(e_0..e_(m-3)), d_(e_1..e_(m-3)) are different, so Cauchy--Schwarz gives (6.76 + 2(m-3))^(1/2) e^(1/2) = (2m + 0.76)^(1/2) e^(1/2) <= 1.5 (me)^(1/2),
  true for m >= 3.04. Correct.
- (ii): c_(m-1) has distance at least 1.25 from N for m >= 4. -J_(-1) does not meet N, as x_0 <= 2 pi/15. q_1 <= 2^(1/2) * 2 eps + 0.7072 eps = 3.536 eps. Correct.
- (iii): the recursion uses T f = s f + s e_(m-1) and the same two sets. q_2 <= 6.424, q_3 <= 10.511 (times eps). J_(-1) = [x_0/4, x_0), J_(-3) = [x_0/16, x_0/4): disjoint. 3.54^2 + 10.52^2 = 123.2 < 125. Contradiction. Correct.

*Infinite dimensions.* Only two facts about the representation are used: A, S are unitary and S A S^* = A^2. The projections are Borel functions of A. So the bound holds for every
representation, also those with continuous spectrum of A near 1, where one could fear a counterexample: W f may spread over many scales, but e_0 sits at one scale, and (ii) ties W f to it.

*No conflict with the upper bound.* For this phi, D/k is about 4^(-m)/m, so Lemma A gives E <= C k/m^2 = C/m, and the lower bound is 1/(125 m). A descent over isometries W into l^2(Z/255) (x) C^2 for m = 4 found
E(phi) <= 0.471, against 1/(125 m) = 0.002; each inequality of (i)--(iii) held on the W found.

## Corrections

1. **False sentence (claim, Limits):** "it says nothing about representations of the same size". W = 1 is allowed, so sum_s ||phi(s) - psi(s)||^2 >= E(phi) for every psi of the same size.
   So each lower bound for e is a lower bound for the distance to representations of the same size; and item 2 is itself a statement about the same size. Only *upper* bounds for e say nothing there.
   In fact item 4 gives more than the page says: in the normalized norm, unitaries with defect delta in BS(1,2) can be at distance at least c/log(1/delta) from all true pairs, so no polynomial rate is possible.
2. **False sentence (claim, Limits):** "`e` compares with compressions of representations". E is the error in Psi(s) W = W phi(s). For the compression Phi(s) = W^* Psi(s) W one has only sum ||Phi(s) - phi(s)||^2 <= E(phi), and this can
   be much smaller. For clock and shift matrices with angle theta = 2 pi/n there are commuting unitaries with W^* Psi(s) W = phi(s)/c, c = 4/||u + u^* + v + v^*|| (Gerhold--Shalit, arXiv:1902.10362, Theorem 6.3). Then
   the squared distance to the compression is 2n(1 - 1/c)^2, about n theta^2/8, that is about D/8, while E = 4n(1 - 1/c) is about n theta. So with compressions Z^2 would show no effect. Write: "e measures how far phi is from the restriction of a
   representation to a subspace that is almost invariant".
3. `requires` has only the ground-state claim. Part 4 also takes the matrices from `bs12-explicit-matrix-below-the-twisted-laplacian`, and "As before D(phi) = ..." from its proof. Add it, or write a, t, u and the one line for D here.
4. Item 2: say "for small x is enough".
5. Definition: "the mean squared error" is summed over the generators, and the defect is summed over the relators.
6. Upper bound for BS(1,2): "r >= 1, g a tent on [0, r]": say that g > 0 on 0, ..., r and that g(0), g(r) are at most C r^(-3/2) (for example g(n) proportional to min(n+1, r+1-n)); a tent that vanishes at the ends is 0 for r = 1.
7. Lemma A: "support" should be {h not 0}. In part 4 of the proof e is the energy, the function e(x), and the name of the basis e_j. Use another letter for the energy.
8. Literature (claim, Limits). A function of the defect with the same invariance (F_1(d) <= F_2(Cd) + Cd) is defined for permutations by Becker and Mosheiff, arXiv:1811.00578, Definitions 1.4--1.12. For the normalized Hilbert--Schmidt norm there are stability rates by Dogon, Levit and
   Vigdorovich (arXiv:2407.11608) and Dogon and Vidick (arXiv:2607.20135). Best dilations of q-commuting unitaries to commuting ones: Gerhold and Shalit, as above, and their relaxed dilation distance, arXiv:2406.05864. These should be cited. I found neither e itself nor
   a rate for BS(1,2).

## Searches (topic words only)

dilation distance between tuples of unitaries / dilations of q-commuting unitaries; quantitative stability almost commuting matrices normalized Hilbert-Schmidt norm; quantitative stability amenable groups stability rate function Baumslag-Solitar;
almost representations of amenable groups compression inverse and stability theorems; twisted group Laplacian ground state energy almost representation; Baumslag-Solitar group BS(1,2) unitary matrices quantitative Frobenius norm stability;
stability rate of groups polynomial stability solvable groups BS(1,n); isometry intertwining approximate representation Frobenius norm dilation amenable averaging. Opened: 1811.00578, 1902.10362, 2406.05864, 2607.20135, 2608.31000 (first pages and the definitions).
2407.11608 I know only from search results and from the introduction of 2607.20135.

## Weakest point

The numerical chain in part 4 (ii)--(iii): 123.3 against 125 leaves little room, so any change of a constant there has to be recomputed. As written it closes.
