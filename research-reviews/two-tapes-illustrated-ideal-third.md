VERDICT: correct
REVIEWER: ref-ideal-break
PROVER: two-tapes authors

File: ideal.tex, 217 lines, SHA-256 b004fd35145ff8b1530c7a8a15e3b95eb81c246f02877294c61e51f7b9522d72 (starts with b004fd35145f as announced).
I followed the whole proof, lines 26-206. No attack succeeded.
Part 1 below is the text saved before the file was opened (own SHA-256 ffb49b94c5074bd79c55c6f25a7ee60b9a19bbc4b229b697d2e0976594e0183f, kept as part1.md).

# Part 1. What any proof has to overcome (written before opening the proof)

Written from the statement alone. The file ideal.tex had only been hashed and line-counted at this point (217 lines), not read.

Notation. G = 2V. A = product of M_{d(i)}(C), bounded families. J = proper two-sided *-ideal. tr = normalised trace.

**1.1 The claim is very strong.** Take J = the families with tr(x_i* x_i) -> 0 along an ultrafilter. Then the claim says that 2V is not hyperlinear, so not sofic. Take J = the norm-null families. Then it says that 2V is not MF. As far as I know, no group is known (outside this manuscript) to be non-sofic or non-hyperlinear. So the proof has to contain a real new idea, and a short proof has to be treated with suspicion. I should be able to point at the line which carries that idea.

**1.2 A trace alone cannot be enough.** The left regular representation maps 2V faithfully into the unitary group of the von Neumann algebra L(2V). This algebra is finite. It has a faithful normal tracial state, polar decomposition, spectral projections, comparison of projections, and every isometry in it is unitary. So every argument that uses only these tools must fail, because it would prove that the regular representation is trivial. A proof must therefore use something that matrix algebras have and L(2V) does not have. Candidates:
  - ranks are integers, or there is a smallest dimension (a descent, or a minimal counterexample);
  - a statement of the kind "approximate representations are near exact ones", followed by Malcev's theorem for exact ones;
  - a count of dimensions against the size of a finite group (for example an elementary abelian group of order 2^n with n much larger than log d).
  In the second and third case the size d of the matrices comes in, and the error has to be controlled independently of d. This is the first thing to look for: THE LINE WHERE THE PROOF USES MORE THAN A TRACE.
  In other words: an inequality that is true in all matrix algebras with one constant, that involves finitely many unitaries, and that contradicts the regular representation, is a concrete counterexample to the Connes embedding statement. It must be false in L(2V), so its proof cannot carry over to L(2V).

**1.3 Exact against approximate.** Exact finite-dimensional unitary representations of 2V are trivial for a soft reason. 2V is finitely generated, infinite and simple; finitely generated linear groups are residually finite. This says nothing about approximate representations. For a unitary tuple that satisfies the finitely many defining relations up to eps, a word of length n is controlled only up to about n*eps. The dimension d is arbitrary and is not bounded in terms of eps. An argument which goes down n ~ log d scales would lose eps*log d. So the errors must not add up along the scales. THE HARDEST OBSTACLE, in my view: a descent or induction over scales whose error does not grow with the number of scales, that is, with d. Equivalently: a self-improving step, with an error constant that is strictly contracting or is summed only finitely often.

**1.4 Groups close to 2V that do have finite approximations.** The proof must not apply to them.
  - The subgroup of 2V of the elements that preserve the Bernoulli measure. It contains the baker's map (0u,v)->(u,0v), (1u,v)->(u,1v) and all permutations of the dyadic grids. This is a group of reversible Turing machines with a moving tape. Such groups are known to be locally embeddable into finite groups (Barbieri, Kari, Salo), so they are sofic. So "two tapes" plus "simulates computation" is not enough. The proof must use elements that change the measure, that is, compressions.
  - Finite groups Sym(2^n x 2^n) and the locally finite group which is their union.
  - Thompson's group V (one tape). It has compressions and it has the same formal self-similarity: V is isomorphic to the stabiliser of a proper clopen set, V contains commuting copies of itself, V is simple and finitely presented. If it is sofic, then every purely formal argument with compressions fails. So the second tape has to enter with something which V cannot do. What V cannot do: a copy of the whole group acting on tape one that commutes with a copy acting on tape two, where BOTH act on every point of the space and not on disjoint supports; and the baker's map, which moves digits from one tape to the other, so that a copy "at depth n" on one tape is conjugated by one fixed element to depth n-1 or n+1.
  - F and T, F x F, V x V, right-angled Artin groups: subgroups of 2V. The proof must need a finite set of elements that generates a group which is not inside one of these.
  - Note that 2V does not have to have property (T), so a proof by spectral gap must say where the gap comes from. A gap could come from a finite or compact subgroup, or from an expander inside the grid permutations.

**1.5 Characters do not help on their own.** For groups of this type one expects that the only extreme characters are the trivial one and delta_e. So a homomorphism into the unitary group of a tracial ultraproduct has trace c*1 + (1-c)*delta_e. The regular character is exactly the hyperlinear case. It is not excluded by any positivity.

**1.6 Arbitrary ideals are harder than norm-null sequences.**
  - A/J need not have a norm, let alone be complete. No limits may be taken in A/J. Everything must be finitely many algebraic steps, or be carried out coordinate by coordinate in A with uniform bounds.
  - Good news. A is a von Neumann algebra. If 0 <= y <= x and x is in J, then y^{1/2} = c x^{1/2} with a contraction c in A, so y = c x c* is in J. So J is hereditary. By polar decomposition |x| is in J if and only if x is in J.
  - Bad news. x^2 in J does not give x in J for x >= 0. (For example, bounded sum of squares of singular values against bounded sum of singular values.) So "the defect is small in 2-norm" cannot be turned into "the defect is in J" without care.
  - Bad news. In the ideal generated by one element, one may use only a number of terms that is bounded over all coordinates. A sum over a group whose size grows with d is not allowed, unless it is an average that is dominated by a bounded number of terms. An average of unitary conjugates of j in J need not be in J when J is not closed. In norm-closed J it need not be in J either: the average over all unitaries of a rank one projection is (1/d)*1. So averaging over groups of unbounded size is dangerous in every case except for ideals like the 2-norm ones.
  - Bad news. "The defect has small normalised trace" is not enough for small ideals. A homomorphism may be trivial on most of the space and nontrivial on a small part. Then all quantities u_g - 1 have small normalised trace although u_g - 1 is not in J. A non-hyperlinear group is therefore not automatically non-MF by a soft argument. The proof needs a LOCALISED inequality: rank of the nontrivial part <= C * rank of the errors, in each coordinate, with C not depending on the coordinate.
  - How a correct passage could look. Let e_i be projections in coordinate i, r_i >= 0 the sum of the squares of the defects, and let p_i be the spectral projection of r_i for [c, infinity). Then p <= r/c, so p is in J. If rank(e_i) <= K rank(p_i) for all i with one integer K, then e is a sum of at most K subprojections which are equivalent to subprojections of p, so e is in J. This is valid for every ideal. Any other passage must be checked with ideals such as "bounded rank" or "rank <= C * f(i)".
  - Lifts: a unitary of A/J has some lift x with x*x-1 and xx*-1 in J. It has to be corrected to a unitary of A. This needs polar decomposition and dim ker x = dim ker x* in each matrix size, and it needs that the kernel projection is in J.

**1.7 Where the size of the matrices could sneak in.** Number of terms in a sum. Number of steps of an iteration. An o(1) that depends on d. An averaging over a finite group that grows. An ultrafilter or a subsequence chosen after d. A constant from a "stability of approximate representations" theorem (for finite groups and the normalised 2-norm the constant is uniform; for the operator norm and unbounded groups it need not be; for the passage to general ideals it is a separate question). Integrality used after dividing by d.

**1.8 Trivial representations must survive.** The trivial homomorphism exists in every dimension. So the proof must not derive a contradiction from the relations alone. It must use a nontrivial element in a quantitative way. Direct sums (trivial plus approximate) show that the inequality has to be homogeneous in the nontrivial part.

**1.9 Tests that I plan.** (i) replace M_d by L(2V) in each line and look for the first false line; (ii) replace 2V by V; (iii) replace 2V by its measure-preserving subgroup; (iv) replace the unitaries by invertible matrices or by permutations over another field; (v) replace J by nonclosed ideals.

---

# Additions to Part 1, made after reading (the text above is unchanged)

- 1.1 said that I know of no group that is known to be non-sofic. A search excerpt about V mentioned that other recent work claims such a group. I did not follow this up. The paper cited in line 208 claims the three exclusions for nV with n large; I read only its abstract page.
- V: a preprint of October 2026 (Chaudkhari, Juschenko, Muliarchyk, arXiv 2610.25415, one version) claims that F, T and V are sofic. I read only the abstract page. I found no confirmation by others. Test (a) below does not use it. It uses only that V has the Haagerup property (Farley 2003).
- The three obstacles named in Part 1 are all met, and at lines that can be named:
  - "more than a trace" (1.2): lines 131 and 171, compactness of the set of covariances in M_d;
  - "errors must not add up over the scales" (1.3): lines 81-125, one scale m is chosen once, and N = 2^m copies cost only O(m) letters;
  - "localised inequality" (1.6): lines 61-67, rounding to exact involutions and cutting down to the span of the minus eigenspaces.

# Part 2. The attacks

All line numbers refer to ideal.tex with the hash above. "(38)" means the counting inequality in lines 36-38 (label count, equation 1 of the text). "(180)" means the identity in lines 179-181 (label square, equation 2).

## a. Thompson's group V. The attack fails. The argument stops at lines 82 and 89-94.

- The first line that needs the second tape is Lemma 3 (line 82). Its proof uses the transfer F(cu,v)=(u,cv) in lines 85, 90, 92, 93, 94. V has no such element.
- The need is real. It cannot be avoided. I give two independent reasons.
  1. *Counting.* In V, if f and g have tables with r and r' rows, then fg has a table with at most r+r' rows, because the common refinement of two partitions of ONE Cantor set into cylinders has at most r+r' pieces. So a word of length l has at most c*l+1 rows. For s = the exchange (00 01), the program B_s needs at least 2^m rows: a row that covers two addresses i, i' would have to be the identity. So the length of B_s in V is at least c*2^m. Then line 123 gives 2^m/sqrt(2^m) in place of (m+1)/sqrt(2^m), and nothing contracts. In 2V the count is different: the common refinement of two partitions of a SQUARE can have r*r' pieces, and F^m has 2^m rows.
  2. *Lemma 4 is false for V, whatever proof one tries.* Lemma 4 without U_A says: there are m and a convex average L' of words in A with (displacement of L'x under the copy of A behind the address 0^m) <= rho*E_A(x) and |L'x-x| <= C*E_A(x). Its proof works for every unitary representation. Suppose it held for V with rho = 1/2. Take a unitary representation of A = V whose matrix coefficients vanish at infinity and which has almost invariant unit vectors (this is the Haagerup property). Take x with E_A(x) = eps. Apply the lemma to A, then to the copy A_1 behind 0^m, then to A_2 behind 0^{2m}, and so on. One gets x_k with |x_{k+1}-x_k| <= C*2^{-k}*eps, and the generators of A_k move x_k by at most 2^{-k}*eps. The limit y has |y-x| <= 2C*eps < 1/2, so y is not 0. The generators of A_k move y by at most (4C+1)*2^{-k}*eps, which tends to 0. But these generators run through infinitely many different elements, because their supports shrink. So <gy,y> -> 0 along them. Contradiction.
- So the proof does not prove too much here. Everything else in the text (t, U_A, the maps q_j, Sections 6 and 7) is available for V. The whole weight of "two tapes" lies on Lemma 3. This agrees with line 208, "We make no assertion for one tape".

## b. Exact infinite-dimensional representations. The attack fails. The argument stops at line 131 (used in line 171).

- *Koopman representation, in B(H).* It stops earlier, at line 56 and line 100. There is no normalised trace, and "cycling trace" is not available.
- *Regular representation, in the finite von Neumann algebra M = L(2V) with its trace.* This is the serious test. I went through the text with M in place of M_d.
  - Section 4 works word for word. All identities are exact.
  - Lemma 5 works. It uses marginals, square roots, spectral calculus and the trace only.
  - Section 6: covariances are positive trace class operators on L^2(M). They can be diagonalised by Hermitian columns. The formula for the score, reciprocity (line 165) and the Lipschitz bound (lines 167-169) work.
  - Section 7 works. The last Cauchy-Schwarz step needs tau(1)=1 only.
  - **It stops at line 131, "These covariances form a compact convex set".** This is false in infinite dimension. Mass can escape by spreading. Line 171 needs it twice: for the finite set of tests D_i and for the existence of a minimiser.
  - The conclusion of line 171 is really false there, and not only its proof. Let X be any good list on side A with squared lengths a_h. Let D_k be the list u_g/sqrt(k), g in a finite symmetric set of k elements of the group A. It is symmetric and full, and E_D(D_k)=0 since A and D commute. Then m_X(D_k) = sum_h a_h^2/(a_h+1/k) -> sum_h a_h = 1. So EVERY X loses against some D_k, by almost 1/2. The same holds in the other orientation. The game is "name the larger number". In M_d the spread is bounded: a full list has a covariance of rank at most d^2 and trace one. This is where the matrices enter.
- *Is finite dimension used honestly?* Yes. It is used once in an essential way (131/171), without any rate in d. No constant depends on d afterwards: the Lipschitz constant 2 in line 167 does not see the smallest weight, and this is exactly what is needed. The trace is used in lines 99-104, 149-151, 163-169, 184-206, always in M_d with the normalised trace, and it is available there. Line 39 uses finite sizes to extend the polar factor to a unitary.

## c. Sofic, residually finite and locally finite pieces. The attack fails. It stops at line 106 (the map t) and at line 141 (the maps q_j).

*Model 1: the measure-preserving part.* Take the subgroup of 2V whose rows satisfy |p|+|q|=|a|+|b|. It acts exactly on cyclic bit strings of length l with a head, so on C^(2^l), as long as the words are short against l. F is the cyclic shift. I followed this model with real permutation matrices (l = 6, 8, 11).
  - Lemma 3 holds: Y, H, X, F preserve the measure if s does. 15000 random tests, with tables of variable shape and also with rows that do not preserve measure, gave no failure.
  - Line 119 holds with the constant 1: sum_i |P_i z_i|^2 / |(B-1)z|^2 = 1.0000. Without the projections P_i the ratio is up to 1.30, so the P_i do matter. (It is exactly 1 for a clear reason: a matrix entry (x,y) is moved by at most two copies, so the sector B=-1 is the sector with exactly one minus sign.)
  - Line 123 holds. Averaging over N = 2, 4, 8 copies: displacement 4.95 <= 6.80, then 2.47 <= 4.86, then 2.45 <= 6.91 (first number measured, second number N^{-1/2}|(R_i z_i)|; matrix sizes 64, 64, 256, random lists).
  - It stops at line 106. The map t (0->00, 10->01, 11->1) changes the measure. It does not act on strings of fixed length. So nothing magnifies the small copy back to the whole half.
  - It stops again at line 141. The projection onto one half has trace 1/2. Unitary conjugates of it on n+1 >= 3 disjoint rectangles would need trace (n+1)/2 > 1.

*Model 2: bounded depth, the grid, qubits.* Let room j be a tensor factor M_2, j = 0..n. Let D_i be room i and A_j be all the other rooms. Then D_i lies in A_j for i != j. Take H = Z_0, B = X_0, so |K| = 2. **All of Lemma 5 (1),(2) then holds with error 0, in ONE orientation.** So this is the sharpest test for Sections 6 and 7. It stops at line 173, "Choose the winning orientation". The list X (four Pauli matrices, weight 1/4 each) loses against the full algebra of the other n rooms: m_X(D) = 0.80, 0.94, 0.985, 0.996, 0.999 for n = 2..6, and winning needs <= 0.5. Accordingly m_Y(D_*)-1/2 = 0.237, 0.281, 0.302, 0.314, 0.321, which does not tend to 0. The other orientation wins, but there the maps p_j do not exist (three disjoint conjugates of the large piece inside the small one). So the words "for each orientation separately" in line 134 and "common to both orientations" are essential.

*A wider version of this attack: groups with a scaled measure.* Let a group act so that every element multiplies some measure on the rooms by a constant (mapping tori, ascending HNN extensions of residually finite groups; many of these are sofic). Then line 141 cannot hold in both orientations. If q_j scales by c_j, the first orientation needs c_j*mu(A) >= sum_{i != j} c_i*mu(D) for all j. With the smallest c_j this gives mu(A) >= n*mu(D). The other orientation gives mu(D) >= n*mu(A). Contradiction for n >= 2. So the hypotheses of Section 5 exclude all these sofic groups at line 141.

*Exact finite-dimensional sanity check of the whole idea.* In an exact finite-dimensional model let D'' and A'' be the generated algebras. The inclusions of line 141 in both orientations give dim D'' = dim A'', so all inclusions are equalities. Then D_0 = A_1 = D_2 and D_0 = A_2 = D_1, and D_1 commutes with D_2. So D_0 is commutative and K = 0. Section 6 is the approximate form of this dimension count. This explains why matrices behave differently from L(2V), where proper inclusions of conjugates exist.

## d. Invertible matrices and other fields. The attack fails. It stops at lines 61, 102 and 114.

- *Invertible matrices.* The text claims nothing here (line 33, last sentence). Line 61 needs normal matrices: singular values of U-V are compared with those of U^2-I through eigenvalues. Line 102 needs |uZu*| = |Z|. Line 114 needs the parallelogram identity, so A_js must be an isometry. Line 121 needs contractions. For invertible matrices words of length l can have norm c^l, and then line 104 (a bound linear in l) is lost as well. Lemma 3 and the inclusions in Section 5 are pure group theory and survive; nothing analytic survives.
- *Other fields.* There is no positivity. Line 164 divides by a_h+b_i, and line 204 is a Cauchy-Schwarz inequality. Both have no meaning over a finite field. The argument does not seem to work there anywhere beyond Lemma 3.

## e. Extreme choices. No attack succeeds.

- J = A: A/J is the zero ring, the unitary group has one element, the claim is true. The text excludes the case (line 27). Line 39 never uses that J is proper.
- J = 0: line 38 at t = 0 with right side 0 gives U_s = I. So the text reproves that exact finite-dimensional unitary representations are trivial, without Malcev's theorem. Correct.
- J = finite support: at every coordinate outside a finite set all test errors are 0, so U_s = I there. Correct.
- Sizes bounded, or all sizes 1: Proposition 2 is for "varying dimensions" and does not say that d tends to infinity. I checked that no line uses d -> infinity. "Sufficiently late" only means that finitely many errors are small. For d = 1 one has K = 0 at once.
- One index: A = M_d is simple, so J = 0.
- d -> infinity along a subsequence only: nothing changes. The constant C in (38) is one constant for all d, because line 59 argues by contradiction over tuples of all sizes at the same time.

# Part 3. Ideals

J is used in one place only: line 39. Everything after it is about inequality (38), which is a statement about one tuple of matrices in one size. This is a very clean separation. I checked each use.

1. *Lift.* Let x be bounded with x*x-I and xx*-I in J. In each coordinate write x = u|x| with u unitary (possible for square matrices). Then x-u = u(|x|-I) = u(x*x-I)(|x|+I)^{-1}. The factors u and (|x|+I)^{-1} have norm <= 1 in every coordinate. So x-u is in J. No closure and no kernel projection is needed. Correct.
2. *Rule errors.* For an identity word w, w(U) has the class of 1 in A/J, where inverse letters use U_s^{-1}=U_s^*. So w(U)-I is in J. Correct.
3. *Counting to singular values.* Let e_1 >= e_2 >= ... be the sorted list of C copies of all singular values of all w(U)-I, w in R. It has C|R|d >= d entries. Put t = e_j. At most j-1 entries exceed t. Their number is C*sum_w N_t(w(U)-I) >= C*max_w N_t >= N_{Ct}(U_s-I). So the j-th singular value of U_s-I is <= C*e_j. This includes e_j = 0. Correct. (Checked on 16245 random data sets, no failure.)
4. *Singular values to membership.* Write U_s-I = sum_j sigma_j |x_j><y_j|. Let e_j belong to copy c of rule w, with singular vectors w(U)-I = sum e |xi><eta|. Put P_{w,c} = sum (sigma_j/e_j)|x_j><xi_j| and Q_{w,c} = sum |eta_j><y_j|, over the j matched to (w,c). Inside one copy the xi_j are orthonormal, so |P| <= C and |Q| <= 1. Then U_s-I = sum_{w,c} P_{w,c}(w(U)-I)Q_{w,c}. This has C|R| terms. The number does not depend on the coordinate or on d. The P and Q are bounded families, so they are elements of A. So U_s-I is in J, for every two-sided ideal. Correct.

**Examples of ideals that are not closed**, run through steps 1-4:

| ideal J | lift (1) | rule errors (2) | step 3-4 gives |
|---|---|---|---|
| J1: finite support | x-u is 0 where x is unitary | 0 outside a finite set F | t=0: U_s = I outside F |
| J2: sup_i rank(x_i) < infinity | rank(x-u) <= rank(x*x-I) | rank <= r for all i | t=0: rank(U_s-I) <= C*r for all i |
| J3: norm of x_i = O(1/i) | norm(x-u) <= norm(x*x-I) | norm <= c/i | t=c/i: norm(U_s-I) <= C*c/i |
| J4: sup_i Tr abs(x_i) < infinity, ordinary trace | Tr abs(x-u) <= Tr abs(x*x-I) | Tr abs <= c | sum sigma_j <= C*sum e_j <= C^2*abs(R)*c |
| J5: generated by j_i = diag(1,1/2,...,1/d_i), so sigma_m(x_i) <= c/m | same | sigma_m <= c/m | sigma_m(U_s-I) <= C*c*(C*abs(R)+1)/m |

J2 is not of the form "null along a filter", and it is not closed: its closure contains diag(1/k)_k cut off. J4 and J5 are not closed and are not determined by ranks. J3 is not generated by projections: it contains no projection except those with finite support. All five are proper as soon as the sizes d_i are unbounded (J1 and J3 as soon as the index set is infinite).

*Would a weaker inequality have been enough?* No. For J2 an inequality between traces would not give bounded rank. For J4 the 2-norm inequality "Tr|U_s-I|^2 <= C*sum Tr|w(U)-I|^2" would not give a bounded trace norm. The text has the right strength: an inequality for all thresholds t with one constant.

*Uniformity in (38).* gamma and R come from Proposition 2 by contradiction over ALL tuples of all sizes (line 59). So they are absolute. L depends on R only. C >= max(1+8L/gamma^2, 4L/gamma) is absolute. Correct.

# Part 4. The delicate places, derived in full

## 4.1 From one scale to all thresholds (lines 58-68)

- *Finite tests.* Suppose no finite set of tests and no gamma works. Enumerate the identity words. For each n there is a tuple that satisfies the first n tests up to 1/n and has a switch with |U_s-I| >= 2/sqrt(r). This sequence contradicts Proposition 2. Adding the words s^2 does no harm.
- *Rounding.* For |lambda|=1 one of |lambda-1|, |lambda+1| is >= sqrt(2) >= 1, so min|lambda -+ 1| <= |lambda^2-1|. U_s and V_s commute, so singular values are compared one by one. N_t(U_s-V_s) <= N_t(U_s^2-I) <= q.
- *Telescoping.* w(V)-I is the sum of w(U)-I and at most L-1 terms (unitary)(V_s-U_s)^{(*)}(unitary). Each is (rank <= q) + (norm <= t). So N_{Lt}(w(V)-I) <= Lq.
- *Localisation.* E = span of the ker(V_s+1). Its orthogonal complement is the intersection of the ker(V_s-1), because the V_s are exact self-adjoint unitaries. So E is invariant and all V_s are I on the complement. THIS is the step that treats a homomorphism which is trivial on most of the space. It is exact, so no error arises from the cut. On E, of dimension k, some minus space has dimension >= k/r, so |V_s-I|^2 >= 4/r in the normalised norm of E. A test fails there: gamma^2*k <= Tr|w(V)-I|^2 <= (Lt)^2*k + 4Lq. For t <= gamma/(2L): (3/4)gamma^2*k <= 4Lq, so k <= 8Lq/gamma^2.
- Then N_t(U_s-I) <= q+k. For larger t, Ct > 2 and N_{Ct} = 0.
- It is important that the generators are involutions. For other generators the rounding step would not give an exact fixed space. The text provides this in line 44.

## 4.2 No loss over scales (lines 81-125): the hardest obstacle of Part 1

*Lemma 3.* I followed the table with F(cu,v)=(u,cv), i = i_1...i_m, j = i_m...i_1. Refining rows makes |q| constant and |a| constant at the same time (extra bits on tape two fix |q|, extra bits on tape one fix |a|). So the q's are all words of one length, and so are the a's. Y^m: (i p u, q v) -> (pu, q j v). s -> (au, b j v). H^{-m} pops i_m first and puts it behind a: (a i u, b v). X^m -> (au, j b v). F^{-m} -> (i a u, b v). H needs the full output rectangle, because |b| is not constant. Y, H, X, F do not depend on m. Length <= (|Y|+|H|+|X|+|F|)m+|s|. Correct.

*Lemma 4.* Let e = E_A(Z), Z a bounded list.
  1. Each A_js acts as an isometry (conjugation by a unitary), so |(1+A)v/2|^2+|(1-A)v/2|^2 = |v|^2. After N splittings the 2^N outputs have total square |v|^2. No commutation is used.
  2. Q_i = ((1-A_i)/2)*prod_{j != i}(1+A_j)/2, P_i = prod_{j != i}(1+A_j)/2. If the A_j are commuting involutions and B = prod A_j, then BQ_i = -Q_i, so Q_i(B-1) = -2Q_i = P_i(A_i-1).
  3. Put v = (B-1)Z with the short word for B. Then sum_i |Q_i(B-1)Z|^2 <= |(B-1)Z|^2 <= (c(m+1)e)^2. The short word enters the norm bound BEFORE any relation is used. This is the point where exponentially many copies cost only linearly.
  4. Replace Q_i(B-1)Z by P_i z_i. These are 2^N group words in a fixed finite list, so the cost is o(1) on bounded lists, for fixed m. So |(P_is z_is)| <= c(m+1)e+o(1). No factor N appears.
  5. One average for all s: M_i = av_s P_is, R_i = p^{-1}sum_{k<p}M_i^k. For w = R_i^*u: (1-M_i^*)w = p^{-1}(1-M_i^{*p})u has norm <= 2/p. av_s|w-P_is^*w|^2 <= 2Re<w,(1-M_i^*)w> <= 4/p. So |R_i(1-P_is)| <= 2sqrt(|S|/p) in operator norm. This uses contractions only, so it is exact in the model.
  6. |(R_i z_is)| <= |(P_is z_is)| + 2sqrt(|S|/p)*C_m*e.
  7. L_A = av_i U_A W_i R_i. R_i formally commutes with A_is, and U_A W_i a_i(s) = s U_A W_i in the group. So (s-1)L_A Z = av_i U_A W_i R_i z_is + o(1). An average of N vectors has norm <= N^{-1/2}(sum of squares)^{1/2}. This gives line 123.
  8. Drift: L_A Z-U_A Z = av_i U_A(W_i R_i-1)Z, with internal words, so <= C*e.
  - Order: rho, then m, then p, then "late". The o(1) is uniform over lists (step 4 uses the two marginals, line 102). There is one scale and one use. The number of scales does not grow with d. So the loss eps*log d of Part 1 (1.3) does not occur.

## 4.3 Lemma 5: order of choices (lines 133-154)

The order is n -> q_0..q_n (both orientations) -> C_n -> eta = 1/(128n^2) -> rho with 3*C_n*rho^2 < sqrt(eta)/2 -> m -> p -> alpha -> late. C_n does not depend on m, because g_t = q_i^{-1}q_{j_t} does not contain U_A. The first smoothing gives E_D(prod g_t L_A X_t) <= 3C_n*rho*alpha+o(1). The second gives 3C_n*rho^2*alpha+o(1). Both are PROPORTIONAL to alpha. So alpha can be chosen after m and p without a circle. The final energy before completion is < sqrt(eta)*alpha, and completion multiplies energy by at most 1/sqrt(eta). So the result is good with the SAME alpha. This is the self-improving step.

Supports: q_i(D) and q_j(D) are disjoint, so q_j^{-1}q_i(D) lies in the A half, so g^{-1}Dg is in A. U_A(D) is inside D and U_A^{-1}(A) is inside A (computed: D -> 1^{m+1}, A -> 0^{m+1}, and mirrored). So p_j^{-1}p_0 D p_0^{-1}p_j is in A.

Completion: with equal marginals M <= I and r^2 = 1-eta, the list (rZ,(I-r^2M)^{1/2}) is symmetric and full. Distance^2 = (1-r)^2|Z|^2+1-r^2|Z|^2 = 1+|Z|^2(1-2r) <= 1-|Z|^2+2eta. Energy^2 factor r^2+r^4/eta = (1-eta)/eta <= 1/eta. With |Z| >= 1-eta the total is <= eta+2sqrt(eta) < 0.19/n for n >= 2.

K: |HB-BH| = |hb-bh| for two fixed switches, so the lower bound does not depend on n, m, alpha. Correct.

## 4.4 The score and the choice of a side (lines 159-171)

- For orthogonal d_i the minimisation splits over (i,h): min_y |d_iv_h-y|^2+(a_h/b_i)|y|^2 gives y = b_i/(a_h+b_i)*d_iv_h and the value a_h/(a_h+b_i)*|d_iv_h|^2. Since v_h and d_i are Hermitian, |d_iv_h| = |v_hd_i|. The two scores add to sum|d_iv_h|^2 = 1.
- Lipschitz: with G' = R-F, P = G'^*G', normal equation G'DD^* = A_0F: |PD|^2 = Re<PD,R^*G'D>-Tr(PF^*A_0F). The last trace is >= 0 since both P and F^*A_0F are positive. |R^*G'D| <= |G'D| <= |D| by comparison with F=0. So |PD| <= |D| <= 1, and the derivative of the score is at most 2|D'|. No weight enters. Without this step the limit n -> infinity could not be taken, because the weights of X are not controlled.
- Minimax: s(X,D) is convex and lower semicontinuous in X, concave and continuous in D, on compact convex sets. So either some X has s(X,D) <= 0 for all D, or some D has s(X,D) > 0 for all X, and then s(D,X) < 0. The proof in line 171 is complete. The weights w_i are not all 0, because the D_i cover. It needs that "good" means the same alpha on both sides, which line 134 gives.

## 4.5 Hiding a move (lines 173-182)

- Dropping room i: |Y-Y^{(i)}|^2 = 2-2sqrt(1-1/n) <= 2/n; at most three factors; so <= 3sqrt(2/n). Then m_{p_iX}(D_*) <= m_X(p_i^{-1}D_*^{(i)})+6sqrt(2/n) <= 1/2+2/n+6sqrt(2/n). Convexity in the first covariance gives the same for Y.
- Identity (180): R L_z = L_z R, since right and left multiplication commute. sum L_zL_z^* = I splits the penalty of T. For each z the separate optimum is L_zF, since L_z(R-F)YY^* = L_zA_0F = A_0L_zF. sum L_z^*L_z = I gives the sum of optima m_Y(Y) = 1/2. The remainder is the exact square. Checked with matrices, both sides equal to 10 digits.

## 4.6 Why the weights disappear (lines 184-206)

- z = 1, v_l, v_lB in the penalty give L_B F^ ~ F^ L_B after cancelling the isometry (L_{v_l})_l. The columns f of F^ are sqrt(a_ia_h)/(a_i+a_h)*v_iv_h, coefficient <= 1/2, so sum|[H,f]|^2 <= |[H,Y^2]|^2/4 -> 0. The same holds for the columns of F^L_B, since the Hilbert-Schmidt norm does not depend on the basis. [H,Bf]-B[H,f] = Kf. So L_K F^ ~ 0 and L_C T^ ~ 0.
- Data term for z = v_lv_j: C T_h(v_lv_jv_i) ~ v_lv_j C W_ih. The commutator costs |[C,Y^2]|, because sum W W^* <= I.
- <u,v_lv_jv_i> = <u v_iv_j,v_l>. Bessel for v_l/sqrt(a_l), and a_l*b_hl^2 = a_h*(a_ha_l)/(a_h+a_l)^2 <= a_h/4. The sum over i,j is |u|^2. So sum b_hl^2|C T_h(v_lv_jv_i)|^2 <= |L_C T^|^2/4 -> 0. The factor a_h is exactly the weight in the penalty.
- So b_hl*W_jl^* C W_ih ~ 0. Exchange (j,l) with (i,h) and take adjoints: b_lh*W_jl^* C W_ih ~ 0. Here C = C^* is used. b_hl+b_lh = 1. Add.
- |KW|^4 = tau(P)^2 <= tau(P^2) = sum|W_jl^*CW_ih|^2 -> 0. Then CW ~ 0, CW_hi^* ~ (CW_hi)^* ~ 0, so C v_iv_h ~ 0, so |C| = |CY^2| -> 0, and |K|^2 = tau(C) <= |C|. Contradiction with 4.3.
- All sums are over all free indices. All errors are o(1) as n -> infinity along the diagonal, with no dependence on d.

# Computer checks

Pure Python, seconds of run time, folder checks/.

- t1_lemma3.py: Lemma 3 on 300 random programs, m = 0..4: 15000 tests, 0 failures. Magnification and the inclusions for U_A: all true for m = 1..5.
- t2_cyclic.py: finite model with diagonal lists. This test turned out to be trivial for the projections P_i (disjoint supports). I keep it for the record only.
- t2b_cyclic_full.py: the same model with full matrices of size 64 and 256. Lines 119 and 123 hold, numbers in attack c.
- t3_fit.py: sizes 2 and 3. Closed formula, reciprocity (error about 1e-15), Lipschitz ratio at most 0.38 even with weights down to 3e-8, identity (180), line 189, lines 194-195, line 204: all hold.
- t4_game.py: the qubit rooms and the regular representation, numbers in attacks b and c.
- t5_ideal.py: counting inequality to singular values, no failure.
- t6_completion.py: lines 149-153 on 400 random lists: all three constants hold (0.998 <= 1, 0.61 <= 1, 1.93 <= 2).

These are checks of single steps. They do not test the o(1) statements.

# Problems found

**Gaps:** none.

**Routine repairs:** none that a reader needs in order to complete the proof. Three places are short and could get one more sentence:
- line 131: say that compactness uses dim M_d < infinity, and that this is the only essential use of finite size. Say that it fails in L(2V). A reader will ask this first.
- line 110: the constant C depends on rho (through m and p) and not on the model or the list. It is said only in line 124.
- line 141: the q_j and C_n are chosen for both orientations, with the larger C_n. It is only implied by "common to both orientations".

**Wording:**
- Letters are used twice or more: C (integer in (38), drift constant in Lemma 4, K*K in Section 7), D (group, half, input list), H (program in Lemma 3, unitary in Lemma 5), F (transfer, fit), A (algebra, group, half), N (count, 2^m). Each use is clear from the context, but it slows the reader.
- line 173: "Choose the winning orientation": the orientation may depend on n. This is harmless, since all bounds are for both orientations.
- line 208: the arXiv page lists Fournier-Facio as one of three authors.

# Weakest point

No step looks doubtful to me. The step that carries the most weight, and that I would ask others to read first, is the chain line 131 -> 171 -> 175: the side is chosen by compactness in dimension d, with no information about d, and only the weight-free Lipschitz bound (167-169) makes it usable in the limit. If any constant there depended on the smallest weight, the proof would collapse. I derived it (4.4) and found no such dependence. Second is Lemma 4, because the statement is of the strength of property (T), and all of "two tapes" rests on it.

# What I did not check

- The two published facts: 2V is finitely generated (used in line 44, to get a finite set S) and simple (used in line 44 and line 77). I took them as known. Finite presentability is not used.
- Theorem 1.4 of the paper cited in line 208. I saw only the abstract page. The proof does not depend on it.
- The proof that V is sofic. Attack a does not depend on it.
- The figures (the files tape.pdf and room.pdf were not in my folder). The captions agree with the text.
- No formal verification.

Blindness: I read no other review, note or discussion of this text. A web tool stored the PDF of the paper cited in line 208 in a folder that I must not read. I did not open it.
