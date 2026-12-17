correct

# Independent reading of PROOF-gem-compass.md (ref-curv-algebra, 17 December 2026)

Text: sha256 53ab93452a82bd8fbbd0b8ba5ed0b8abd68b3886ec1ce3956be59d9b660ff5cc. I began with 6eb7267f373b; the file changed while I read, and I went through every changed line.
The Theorem and Corollary A are proved, given the structure theorem for compact connected groups. Corollary B is right as a conditional statement; its two outside inputs were not opened (below).
No line fails. All constants depend on G, R, C0, k0, L only, never on n.

## Step 3, the uniform statement
- **SU(2) fact:** the trace is real, continuous on SU(2), 2 at g = 1 and 2cos w at the swap. Right. s^-1 (g s g^-1) is a block, since XY = (X Y X^-1) X.
- **3a:** (1) with t = C0 w gives |beta(h_i) - 1| <= C0 w. The coroots of one Weyl orbit span; const(P) is harmless, as there are finitely many P. If w = 0 then h_i = 1. Right.
- **(i), (ii):** right. If M < m at least two coordinates are free, so 2a_i is covered. In (ii) each set {x,y} gives a root and its negative, so there is a factor 2 to spare.
- **(2):** right. With mu the maximum on the right and t = 2 C0 mu, t_l(h_i) > 4 C0 mu would give l <= C1 (ceil(l/C1) - 1) < l. Shifting all coordinates by the centre does not change t_l.
- **(iii):** right. For v = |a_i + a_j|* one can also use the SU(2) of the root a_i + a_j directly. The sign changes and the zero coordinates suffice in SO(2n).
- **(iv):** right. In a class the numbers ceil(j/D) are different and at most J <= n/3; unused pairs get y = 0; a permutation of pairs moves the block to its place.
- **Angles:** right, also for n odd (then min(m, .) is needed) and for l = m.
- **Three copies:** right. 2p <= floor(n/3), p <= n/6, and h', v fall into at most 9 pieces each (12 are allowed). For SO the two supports span at most 4p real dimensions, W has 2 floor(n/3). det A = det V = 1 although h_a, v_b
  need not have determinant 1. The zeros on W'' make A conjugate to b(y) inside SO(2n), not only inside O(2n).
- **3c:** (i'), (ii') right; for z_s = pi each c gives a root > 0.7. Case A: M <= C1(1 + max M) gives l <= C1 ceil(l/(2C1)) < l/2 + C1, a contradiction exactly for l >= 2C1. The factor 12 covers 3 C0 T > 1/2.
  All rotations are blocks in Case A, as 2|a| >= pi. Case B: rho(2y) = (y,-y)(y,y), and 2 ceil(3 pi C0) <= 24 C0. For z_{h_i} = pi: k = -Ref, so [k,v] is a product of two reflections. Right.

## Steps 1 and 2
- **Step 1:** the lift from H/H0 to H and (0) are right. It is important that the rest is proved for every tuple in H0, not only for generating ones; it is.
- **Step 2:** the fixed pattern of blocks serves infinitely many factors at once, since 1 is a block. Lifting the conjugators changes [h_i,v] by a central element. z_i = p_i(z) because p_i has exponent vector e_i. Right.

## Inputs
- **TC:** I read the statement and the proof (graph: total-collapse-finite-test, artifact finite-collapse.md) and find both correct. It is used as stated: unitary tuples Ad h, all t >= 0, one R and one C0.
- **FIN and the profinite case:** right. l is an invariant length, l(r_j(x)) <= 1/m for j <= m. The set of products is compact, so a point outside it is outside in a finite quotient.
- **(P):** both commutator identities checked. Right.
- **2 => 3, 3 => 1, Corollary A:** right. In 2 => 3 no continuity of d_n is needed.

## Three small additions, none necessary for the Theorem
1. Corollary B: say that A and B are finitely generated (both properties are local), since Schupp's theorem needs a countable group.
2. Corollary B: "A not hyperlinear (known)" needs a source, and belongs in "What is used".
3. 2 => 3: add "f_n(1) -> 1 and f_n(g^-1) f_n(g) -> 1", which is why r(f_n(x)) -> 1.

## Test
check24.py (sha256 21a51ce73975): (i), (ii), (i'), (ii') and the angle bound on 13500 random cases of types A, B, C, D with n = 12, 13, 14, 17, among them clusters near 0, near pi and near other
points. No failure. Largest quotient of the two sides: 0.79 in (i), 0.56 in (i'), 0.34 for the angles. The number of pieces is at most 9 for n < 5000.

## Not checked
The structure theorem and the facts on root systems are used from memory. Schupp's paper and the source for a group that is not hyperlinear were not opened. Novelty was not checked.
While looking for TC I saw one line with another reader's opinion ("I find no gap", gem-needle-6). I did not open the answer of moon-cobordism.
