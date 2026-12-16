VERDICT: correct
REVIEWER: referee-16
PROVER: ga-stability

Scope: `two-orbifold-gap-attachment` (claim) and `two-orbifold-gap-attachment-proof`, with `two-orbifold-representations-with-gap-and-given-edge` ("the input") taken as true and the Setting of `two-orbifold-heat-flow-newton-step`. The input itself was not refereed. I found no error that affects the statement. The slips are listed at the end.

## What I checked, line by line

**Set-up.** e commutes with b~(B), so j_0 b~ j_0^* is a representation of B on C^m, and input part 1 gives s_q(x) v_0 = v_0 b~(x) with v_0 = v j_0 e. Replacing r_2 by U r_2 U^* and U by 1 changes neither the S_j, nor (H), nor the defects, nor the unitary whose winding is taken.

**1, choice of q.**
- Pigeonhole on a: if every q_i fails, each i has its own a and its own X_i. One a serves at least P/2 indices. The q found then works for both a. Correct.
- Signs: |a(g) X s(g)| = s(g)^*|X|s(g), so a disappears, and input part 2 is needed only for a = 1. The case where w is trivial on G_1 needs no extra argument here.
- Powers-Stormer: ||h-k||_2^2 <= ||h^2-k^2||_1 <= ||A-B||_2(||A||_2+||B||_2) = 2k_1 with the trace normalised by nm. Correct. The scalar is tr|X_i| >= 0 and || |X_i| ||_2 = 1, so it is within C k_1^(1/2) of 1.
- Rank U_i = nm ||U_i||_2^2 >= nm(1 - C k_1^(1/2))^2 >= nm/2 for small c_2.
- Y = U_{i'}^*U_i: taking the adjoint of the relation for U_{i'} gives s_{i'}(g)U_{i'}^* = a(g)U_{i'}^*r_1(g) + O(k_1^(1/2)), hence s_{i'}(g)Y = a(g)^2 Y s_i(g) + O(k_1^(1/2)). Input part 3 is used only for a = 1. Different q_i differ by at least 1/P. Correct.
- Counting: Tr R_iR_{i'} = Tr|U_{i'}^*U_i|^2 = nm||Y||_2^2. The factor d is Cauchy-Schwarz on H. After division by |I|nm: |I|nm/4 <= d(1 + |I| C P^2 k_1) <= d(1 + C P^3 k_1). With |I| >= P/2 >= C_1d/(2m) this gives C_1 n <= 16, a contradiction for C_1 > 16. The sizes m, nm, d are kept apart correctly, although m/d may be tiny.
- P <= (C_1+1)d/m because m <= d, so k_1 >= c(m/d)^3.
- Order of constants: C_1 first, then c_2. C does not depend on c_2, so there is no circle.

**2, rotation.**
- v_0(b~(x)+s(x)) = v_0b~(x) = s(x)v_0 = (b~(x)+s(x))v_0, and the adjoint relation follows from x^-1. So K = v_0 - v_0^* and R commute with b~+s on B. Correct.
- R = 1 off eH + L_0, so rank(R-1) <= 2m.
- Amalgam defect: R((b_2-b_1)+0)R^* + (R(b_1+s)R^* - (b_1+s)). The second bracket is that of (b_1-b~)+0, hence <= 2z in operator norm and so in ||.||_2. The first is <= def, and <= def_2 for the norm normalised by the larger dimension d+nm.
- HNN defect: b is r|B = b_2 here, and R stands to the right of U+s(t), so it meets b_2+s first. The s-parts cancel exactly because s is a representation of G. Correct.
- Winding: for z = 0 the unitary is R(b_2b_1^*+1)R^*, respectively Ub_2U^*b_1^*+1. It has the same spectrum as before up to eigenvalues 1, and def+ <= def < 1, so the same branch of log applies.
- Undoing the conjugation gives U+ = R(U+1) and U+-(U+1) = (R-1)(U+1), of rank <= 2m.

**3, gap.** I recomputed all blocks.
- R^*: xi -> (xi - v_0xi)/sqrt2 on eH. So the H-to-L block of R^*y_0R is -2^(-1/2)v_0 e y_0((1-e)+2^(-1/2)e), and the L-to-H block is -2^(-1/2)((1-e)+2^(-1/2)e)y_0 e v_0^*. For R y_0 R^* (HNN) the signs become +. All as claimed.
- Check with d = m = 1: R^*diag(y,0)R = (y/2)[[1,-1],[-1,1]] and R diag(y,0)R^* = (y/2)[[1,1],[1,1]]. Agrees.
- The factor 2^(1/2)2^(1/2) in ||e y_0||_2 <= 2||Z||_2 is right: one from the prefactor, one from inverting (1-e)+2^(-1/2)e.
- Amalgam: s(g_2)Z has range in s(g_2)L_0, orthogonal to L_0, and ZS_g has range in L_0. So ||Z||_2 <= C d_1. For the other block, multiply by the projection onto L_0 on the right: Z's(g_2)1_{L_0} = 0 and S_gZ' = S_gZ'1_{L_0}. The sign a(g_2) plays no role.
- l contributes (1-a(g)) l (S_g+s(g)), which is block diagonal, so it does not enter the off-diagonal blocks, also for a = w.
- R^*y_0R - y_0 involves y_0 only through ey_0 and y_0e, since v_0^*y_0 = 0 = y_0v_0. So it is O(d_1).
- HNN: R x R^* = a(t)(U+s(t))^*x(U+s(t)) + O(d_0) is the relation for U+ multiplied on the left by (U+s(t))^* and on the right by R^*. Correct.
- Normalisation: all the inequalities used are homogeneous and are applied to operators between fixed spaces. Extension by 0 with one common norm on H+L is legitimate. No factor (m/d)^(1/2) is lost or hidden.
- End, a = 1: (H) is applied to y_0, not y. That is right, since e y itself need not be small. |l| <= ||x-l||_2 from tr x = 0.
- End, a = w not 1: some generator has a_j = -1, so ||l1_L||_2 <= C d_1. Then ||l e||_2 <= ||l1_L||_2 uses exactly m <= nm. This step is indispensable, because l itself need not be small: ||1_L||_2 is of order (nm/(d+nm))^(1/2).
- Exponent: d_0 >= c k k_1||x||_2 and k_1 >= c(m/d)^3. The exponent 3 comes from k_1 only.

## Special cases

- *HNN, w(t) = -1, w = 1 on G_1, a = w.* On E_1 the relations do not see w, and the L-block of x is only near a scalar l, possibly large. The L-block of the relation for t gives 2l1_L = O(d_1). The H-block gives Uy = -yU + O(d_1), which is (H) for a = w. Works.
- *Amalgam, [G_2:B] = 2* (for example G_2 = B x Z/2, a mirror parallel to l). Only input part 4 for one g_2 outside B is used. Works for both signs of w(g_2). If w is trivial on G_1, l is killed by the L-block of the relation for g_2.
- *x = 1_L, a = 1.* Here y = 0, l = 1, y_0 = -1_H, so ||ey_0||_2 = (m/(d+nm))^(1/2). In the HNN case the unnormalised norm of [U+,1_L] = (U+s(t))[R,1_L] is exactly m^(1/2). The normalised commutator is of order (m/d)^(1/2), above the claimed gap. (H) for x = 1 forces k <= 2(m/d)^(1/2), which is consistent.
- *a = w = 1.* The two cases coincide. The last paragraph correctly assumes w not 1 in its second half.

## Numerical test

`research/artifacts/ga-stability/two_orbifold_attachment_check.py` treats an HNN toy case (G_1 = <p,q> free, tpt^-1 = q, w(t) = -1) and an amalgam toy case (G_2 = B x Z/2, w(g_2) = -1), with m = 1, d = 3, dimension 6 and 7, z = 0 and z = 0.05, 12 random samples. These groups are not 2-orbifold groups; sections 2 and 3 use only the algebra that they share. Finished in about 1 second of processor time.
- ||[R, b~+s]|| and the difference between computed and claimed off-diagonal blocks (R y_0 R^* for HNN, both blocks of R^*y_0R for the amalgam) are at most 2e-15.
- For z = 0 the defect is unchanged to 4 digits; for z = 0.05 it grows by less than 0.01, within 2z.
- For both a, the exact gap was compared with (constant in (H)) x (constant in (1.1)) x min(1, constant in input part 2). The smallest quotient over all samples was 0.62. Here the maxima over generators were replaced by square sums, which changes constants only.
- For x = 1_L in the amalgam the largest unnormalised commutator is 1.225 m^(1/2), so of order m^(1/2) as expected.
Not tested numerically: section 1, the winding, and small m/d. These I checked by hand only. The verdict rests on the hand check.

## Slips (all harmless)

1. Claim, first sentence after "**Claim.**": the constant C is announced but never used. Only n and c occur.
2. Proof, (1.1) and the line after it: k_1 is defined twice, as c_1(m/d)^3 and as c_2P^-3. Only k_1 >= c_1(m/d)^3 holds for the second. Repair: "k_1 := c_2P^-3 >= c_1(m/d)^3".
3. Same paragraph: the order of choice (C_1, then c_2) is not said, and neither is that c_2 is also needed for rank U_i >= nm/2.
4. Displayed counting line: "Tr (sum R_i)^2" must be read as Tr((sum R_i)^2), while the term to its left is (Tr sum R_i)^2.
5. Section 2, *Part 1*: the def_2 bound is not mentioned. It holds for the reason given above (enlarging the space only decreases the normalised norm).
6. Section 2, HNN: "b = b_2" is correct, but the claim's phrase "the restriction to B of the representation of G_1" could be misread as b_1, which in the HNN case is also a restriction of r. One word in the claim would help.
7. Section 3, first line: that tr x = 0 may be assumed for a = 1 (commutators do not see scalars) is not said.
8. Section 3, *Amalgam*, "The block from L to H gives the bound for y_0e in the same way": the projection onto L_0 has to be applied on the right this time.
9. Notation: e is the projection here but the character in the definition of double gap. d_0, d_1 are errors, not dimensions. E_2 has no meaning in the HNN case. E_1, E_2 must be read as the enlarged sets, for which the input's inequalities persist.

## Remark, not an error

The exponent 3 is not optimal for this argument. Since ||U_{i'}^*U_i||_2^2 <= C P^2k_1/|i-i'|^2 and the sum over i' of |i-i'|^-2 converges, k_1 = c_2P^-2 already suffices, which would give c k (m/d)^2.

## Weakest point

The proof stands or falls with the input: parts 2, 3 and 4 with constants independent of m, b and q. Within the proof itself, the most delicate step is the counting in section 1, because it is the only place where m, nm and d compete. It is correct.

**After this reading** the slips listed above were repaired in the text.

---

# First reading, by referee-14, of an earlier version: a gap

The earlier version bounded the scalar l in the wrong normalisation. Section 3 was then rewritten along the lines of Repair 1 below and given to the new reader above, who was not told about this.

Read in full: the Setting of `two-orbifold-heat-flow-newton-step`, the claim, the proof, and the cited claim with its proof. All steps were checked by hand; the block formulas for R were also checked numerically on small random matrices (errors about 1e-16).

One step is false as written, and with it the exponent 3 in part 3 is not proved by the text. The claim itself is true: a repair of a few lines is below. Parts 1 and 2 are proved.

## The gap: the scalar l when a = w (section 3)

It concerns the case a = w, w trivial on G_1, w not trivial on G. (Example: three crosscaps cut along the boundary of a Moebius band, with G_1 the group of a one-holed torus.)

The text derives "(1 - a(g)) l = O(d_1)" from a compression to L ("the L-block of the relation for x'") in the amalgam case, and to L minus L_0 in the HNN case. ||.||_2 is normalised on H + L, of dimension d + nm. So these compressions only give

|1 - a(g)| |l| (nm/(d+nm))^(1/2) <= C d_1, that is |l| <= C (d/m)^(1/2) d_1.

The factor (d/m)^(1/2) is not a constant. The remark "changes of normalisation only cost constants, as d <= d + nm <= (n+1)d" compares H with H + L, not L with H + L.

The loss is real. Take x = 1_L, so l = 1 and y = -1. For a unitary T = S + s and g+ = RTR^*, the norm of g+x + xg+ is of order (m/d)^(1/2), not of order 1. (Numerically, m = 1, n = 4: d = 16, 36, 100, 144 gives 0.84, 0.60, 0.37, 0.31.)

The false bound is then used on H, where nothing was compressed:
- "the relations give S_j y - a_j y S_j = O(d_1) for all j": the H-block contains the extra term (1 - a_j) l S_j of norm |1 - a_j| |l|, for g in E_2 and for t;
- "so l = O(d_1), and ||x||_2 <= C d_1/k".

Followed literally with the correct bound on l, the text gives only the gap c k (m/d)^(7/2), not c k (m/d)^3.

**Repair 1 (mine, not in the text).** Do not subtract l on H. Put y' = y + l, the H-block of x. The H-blocks of the relations give S_j y' - a_j y' S_j = O(d_1) for all j, without any bound on l. Moreover ||ey'||_2 + ||y'e||_2 <= C d_1 + 2|l|(m/d)^(1/2) <= C d_1, because |l|(m/d)^(1/2) <= C d_1 is exactly what the compression to L gives. So (H) gives ||y'||_2 <= C d_1/k. The L-block is l 1_L + O(d_0), and ||l 1_L||_2 <= C d_1. Hence ||x||_2 <= C d_1/k, and the exponent 3 is saved.

**Repair 2 (mine).** Keep the text but bound l with d_0 instead of d_1. The L-block of x is l + O(d_0), and R is 1 on L minus L_0. In the HNN case compress to L minus L_0; in the amalgam case compress (S_g+s(g)) x' (S_g+s(g))^* = a(g) x' + O(d_0) to the intersection of L minus L_0 with its image under s(g), of dimension at least (n-2)m > 0. This gives |l| <= C (d/m)^(1/2) d_0 <= C d_1, since k_1 <= C (m/d)^(1/2).

For a = 1, and for a = w not trivial on G_1, there is no problem (1 - a = 0, respectively l = 0).

## Checked and correct

**Section 1 (choice of q).**
- |r_1(g)X| = |X| and |X s(g)| = s(g)^*|X|s(g). Powers-Stormer with ||A||_2 = ||B||_2 = 1 gives the bound 2k_1.
- |X_i| is near a scalar, and the scalar is near 1 because ||X_i||_2 = 1. So U_i has rank at least nm/2.
- The relation for Y = U_{i'}^*U_i uses that E_1 is symmetric and a^2 = 1. Part 3 of the cited claim is used with a = 1 and |q_i - q_i'| >= 1/P.
- The Cauchy-Schwarz count is right, with normalisations: |I|nm/4 <= d(1 + C P^3 k_1) <= 2d against |I| >= C_1 d/(2m), so C_1 > 16 is enough. The constants are chosen in the order C, C_1, c_2. One q serves both characters, by the pigeonhole step.

**Section 2 (rotation).** v_0 b~(x) = s(x) v_0 holds because e commutes with b~(B). So R commutes with b~ + s, and R is the 45 degree rotation, with R - 1 of rank 2m.

**Part 1.** Amalgam: the difference is R((b_2-b_1)+0)R^* plus a term of norm at most 2z. HNN: the same with b = b_2, compared with b_1 + s(t . t^-1). For def_2, padding by 0 does not increase the normalised norm. Winding: for z = 0, R commutes with b + s, and the unitary is R(b_2b_1^* + 1)R^* (amalgam) or Ub_2U^*b_1^* + 1 (HNN); the principal logarithm is defined for def < 1.

**Part 2.** U+ minus (U + 1), respectively U+ minus (U + s(t)), has rank at most 2m.

**Section 3, the rest.**
- The L-block and the two off-diagonal blocks (the second through its adjoint): correct. Extending l over H is only a definition.
- Block computations: the block of R^*(y+0)R from H to L is -2^(-1/2) v_0 e y((1-e) + 2^(-1/2)e); for R(y+0)R^* the sign is +. The scalar l does not enter. ||ey||_2 <= 2||Z||_2 is right.
- Amalgam: s(g_2)L_0 is orthogonal to L_0 by part 4 of the cited claim. For ||ye||_2 one uses s(g_2)^*L_0, also orthogonal to L_0.
- HNN: the relation R x R^* = a(t)(U+s(t))^* x (U+s(t)) is right. The right side has no block from H to L, so ||ey||_2 and ||ye||_2 are O(d_1) independently of l.
- R(y+0)R^* and R^*(y+0)R are y + 0 up to O(d_1).
- For a = 1 the end of the proof is correct.

**Test cases.** Genus 2 with a non-separating curve (HNN, w = 1): only a = 1 occurs and the proof is complete as written. Right-angled pentagon cut along an arc: w is not trivial on G_1, so l = 0 for a = w and the proof is complete as written. Three crosscaps cut along the boundary of a Moebius band, with G_1 orientable: here the gap occurs (g = c, w(c) = -1).

## Harmless slips

1. Section 3, HNN: "L minus L_0 has dimension at least nm/2" needs n >= 2. The cited claim only states n >= 1; its proof gives n = 2|Q| or 4|Q|. State n >= 2 there.
2. Claim, part 2 says rank at most 4m; the proof gives 2m.
3. Section 2, winding: "conjugate to the old one plus 1, up to the order of the factors" is vague; the exact formulas are above.
4. e_0 is a unitary eH -> C^m here and a vector of C^2 in the cited proof.

## Weakest point

The normalisation of the scalar l in section 3, as described. Everything else is sound.
