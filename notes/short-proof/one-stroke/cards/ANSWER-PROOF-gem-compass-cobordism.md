correct

Text: PROOF-gem-compass.md, sha256 53ab93452a82bd8fbbd0b8ba5ed0b8abd68b3886ec1ce3956be59d9b660ff5cc (the version of 01:04)
Reader: moon-cobordism, 17 December 2026. One reader, by hand, every line. I have not seen the notes of gem-frost or of ref-curv-algebra.
I find no gap in 1 => 2 => 3 => 1. The four remarks at the end are about wording; none changes the proof.
I first read the version eac2f929... in full, then this one in full. What changed between them is correct: one fixed choice of coordinates and pairs per element; the free
coordinates in (iii), n - 2J >= n/3 of them; the clause M(s;t/3) = m in (i'); the paragraph on 12 C0; the constants c and D (6 pi C0 with 2C1; 18 pi C0 with 4C1 in
case A and 2C1 in case B); the remark in case B on small t_1.

## The input TC
Quoted correctly: it is 1 => 2 of research/artifacts/total-collapse/finite-collapse.md (page total-collapse-finite-test on main), with the sum over the generators replaced by one
generator, and singular values of w - 1 read as distances of eigenvalues from 1, which is right for unitary w. It holds for all t >= 0 and is used for the tuple Ad h, whose zero weights
give the eigenvalue 1. I also went through its proof (the cut, the telescoping with L^2 a, the opposite edit on the retained eigenspaces) and find it correct.

## Step 1 and FIN
FIN: min(1, j/m) is an invariant length and the limit kills every trivial word, so the image is a weakly sofic quotient. The passage to profinite groups by compactness is right.
Step 1: x_i lies in w_i H0 with conjugators from H, and (0) makes r(h) short. The h_i need not generate H0; the proof never assumes that they do.

## Step 2
- The centre. z = B^-1 h is a central tuple, so p_i(z) = z_i by the exponent vector, and (0) turns p_i(z) into p_i(h) times conjugates of the B_j^(+-1). p_i is in R, so z_i is short.
  No information about the size or the connectedness of Z(C) is needed, and tori are included.
- One pattern. A product of <= N blocks with any sequence of relators fits into N rounds r_1..r_q, one block from each round and 1 elsewhere. The conjugators are chosen factor by factor;
  this is also fine for infinitely many factors, since only elements of the product are needed.

## Step 3
- 3a. C0 w bounds all roots of h_i, by (1) at t = C0 w. The Weyl orbit of one root spans because P is simple; T has the simple roots as coordinates because P is centreless. Rank < 12 and
  n >= 12 together cover every type.
- (i), (ii). Right, with room: in (ii) the roots come in pairs +-, so a factor 2 is unused. (2) follows by letting 2t rise to t_l(h_i).
- (iii). s is a scalar times D on each pair, in SU(n), Sp(n) and SO(2n). Since J <= n/3 there is a coordinate with angle 0 for the second sign change in SO(2n).
- (iv). In one residue class j -> ceil(j/D) is injective, so the class is a block after a permutation; the count cDq is right.
- Angles. Outside the first l-1 pairs the bound 3t_l holds, also for the coordinate left over when n is odd. |2a|* = |a|* |a - pi|* gives the factor 2.
- Three copies. 12p >= n, 2p <= floor(n/3) and p <= n/6 for all n >= 12. The identity [A,V] = [h_a,v_b] + 1 + 1 is exact, det A = det V = 1, and conjugation by U(n) is conjugation by SU(n).
- SO(2n+1). (i') and (ii') are right, (ii') with t <= 1/2 as stated. Case A gives all rotations of one plane, since |a| >= pi/2 and the SU(2) fact gives rotations by 2y. Case B gives
  2 ceil(3 pi C0) <= 24 C0 blocks for one rotation. k = -Ref, so [k,v] is a product of two reflections.

## A test by machine
2400 torus elements, n = 12..17, types SU, Sp, SO(2n), SO(2n+1), among them clusters at 0 and at pi, few large angles, and angles in {0, pi, +-pi/2}: no violation of (i), (ii), (i'),
(ii'), of |a_i - z|* <= 3t_l, or of the bound for the j-th largest angle. This tests the counting, not the group theory.

## Remarks on wording (no gap)
1. SU(2) fact: D^-1 g D g^-1 has the inverse first. It is a block because xy = y (y^-1 x y).
2. Corollary B: Schupp's theorem is for countable groups. Replace A and B by finitely generated subgroups first; both properties are local.
3. "What is used": for Corollary B add the existence of a group that is not hyperlinear, with its source.
4. In the paragraph on 12 C0 the letter T is also the torus; another letter would be clearer.

## Not checked
That a group that is not hyperlinear exists (used only in Corollary B, taken as known), Schupp's theorem, and whether the Theorem is new.
