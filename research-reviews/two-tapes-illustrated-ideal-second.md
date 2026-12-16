VERDICT: correct
REVIEWER: ref-ideal-line
PROVER: two-tapes authors

# Referee report on ideal.tex

SHA-256 of the file: `b004fd35145ff8b1530c7a8a15e3b95eb81c246f02877294c61e51f7b9522d72` (same before and after the work).

## 0. What I read, and what I did not check

Read: all 217 lines, in order. I derived every mathematical step from line 27 to line 206 again.

Figures and PDF: these files were not in my folder during the first round. They were given to me later. I have now checked both figures and the PDF against the source. See section 6. The verdict did not change.

Not checked:
- The cited papers. I did not open them. I take as known that 2V is finitely generated and simple.
- The remark about the paper of Sauer and Schesler (line 208). The proof does not use it.
- I looked at no other review, note or formalisation, and I made no web search.

Where the published facts are used, and in which form:
- "2V is finitely generated and simple" gives a finite generating set S of nontrivial involutions (line 44).
- "2V is simple" gives: if g is not 1 and s is in S, then s is a fixed finite product of conjugates of g and g^-1 (line 77).
- Nothing else is imported. Finite presentability is not used.
- Brin defines 2V by partitions that come from repeated halving. The text allows any finite partition into rectangles (line 44). The groups agree. Refine the input to a grid, then cut every output piece so that the output becomes a grid. The input pieces are only halved further. So both sides then come from repeated halving.

Notation below: |Z| is the list norm, ||x|| the normalized Hilbert-Schmidt norm, H the space of d x d matrices with <x,y> = tau(x* y).

## 1. Steps with my own derivation

### Section 1 (lines 26-39)

**1. Lifting unitaries (39). OK.** Let x be a representative. Then x*x - 1 is in J. In each coordinate x = u|x| with u unitary. So x - u = u(|x|-1) = u(x*x-1)(|x|+1)^-1, and (|x|+1)^-1 has norm at most 1. So x - u is in J. No closure is needed. For an inverse letter use u*. It represents the inverse class. So w(U) - 1 is in J for every identity word w.

**2. From (1) to singular values (39). OK.** Let l_1 >= l_2 >= ... be the union of C copies of the singular lists of all w(U)-1, w in R. Suppose the j-th singular value of U_s-1 is above C l_j. Put t = l_j. Then N_{Ct}(U_s-1) >= j. But at most j-1 list entries are above t, so C max_w N_t(w(U)-1) <= j-1. This contradicts (1). The list has at least d entries because R is not empty and C >= 1.

**3. From singular values to J (39). OK.** Write U_s-1 = sum_j s_j x_j y_j*. Entry j is matched to one triple (w, copy c, index k), and l_j is the k-th singular value of w(U)-1 with vectors e_k, f_k. For fixed (w,c) the map j -> k is injective. Put P = sum (s_j/l_j) x_j e_k* and Q = sum f_k y_j*. Then ||P|| <= C and ||Q|| <= 1 in operator norm, and the sum of the P(w(U)-1)Q over the C|R| pairs is U_s-1. If l_j = 0 then s_j = 0. The bounds do not depend on the coordinate, so P and Q are elements of A. Hence U_s-1 is in J. J need not be closed, and the index set may be arbitrary. A coordinate of size 0 contributes nothing.

**4. The immediate cases (33). OK.** Null sequences in operator norm, null sequences in normalized HS norm, and sequences with rank/d -> 0 are two-sided *-ideals of the bounded product. For a permutation matrix, ||P-1||^2 is twice the fraction of moved points.

### Section 2 (lines 41-51)

**5. Group facts (44-45). OK.** Conjugates of one nontrivial involution generate a nontrivial normal subgroup, so all of G. Each of the finitely many generators uses finitely many conjugates. Two disjoint rectangles can be exchanged, since the complement is a finite union of rectangles. A partial replacement extends if both complements are nonempty, since one cut raises the number of pieces by one.

**6. Counts in line 47 and the captions. OK.** 3+1+3 = 7 moves, 8 switches. 20+1+20 = 41 moves, 2^20 > 10^6. Column 110 becomes row 011. (1100,01) goes to (1101,01).

### Section 3 (lines 54-68)

**7. Finite tests (59). OK.** If no finite set and no gamma work, take the first n identity words and gamma = 1/n. This gives a sequence that contradicts Proposition 2. There are countably many words. Adding the words s^2 keeps the property.

**8. Rounding (61). OK.** |z-1|^2+|z+1|^2 = 4, so the larger of the two is at least 1, and min|z±1| <= |z^2-1|. U_s-V_s is normal. So N_t(U_s-V_s) <= N_t(U_s^2-1) <= q. A sum of l matrices, each of the form (rank <= q) + (norm <= t), has at most lq singular values above lt. Telescoping gives w(V)-1 as a sum of at most L such terms. So N_{Lt}(w(V)-1) <= Lq.

**9. Restriction (63). OK.** V_s is self-adjoint. The complement of the span W of the (-1)-eigenspaces is the common (+1)-space. So W is invariant and all w(V)-1 vanish on the complement. If k = dim W > 0, one eigenspace has dimension at least k/r. On W its V_s satisfies ||V_s-1||^2 = 4 dim/k >= 4/r.

**10. Inequality (64-67). OK.** gamma^2 k <= (Lt)^2 k + 4Lq. If t <= gamma/(2L), then (3/4) gamma^2 k <= 4Lq, so k <= (16/3)Lq/gamma^2. The text says 8. Then N_t(U_s-1) <= q+k. For larger t, Ct > 2 kills the left side. So any integer C >= max(4L/gamma, 1+8L/gamma^2) works for all t >= 0. At t = 0 this is the statement about ranks.

### Section 4 (lines 75-125)

**11. Separation (77). OK.** If s = prod g_i h^{±1} g_i^-1 with k factors, then ||U_s-1|| <= k||U_h-1|| + o(1).

**12. Halves (79). OK.** A and D are copies of G. A row that maps into the half 0 has an output word that begins with 0, so stripping the bit is possible.

**13. Lemma 3, cheap copies (81-98). OK.** First make |q| constant (this lengthens q and b), then |a| (this lengthens a and p). The two do not interfere. Then all words q, and all words a, of the given length occur. The fixed programs are Y(cu,qv)=(u,qcv), H(acu,bv)=(au,bcv), X(acu,v)=(au,cv), F(cu,v)=(u,cv). By hand, with j the reverse of i:
(ipu,qv) -> (pu,qjv) -> (au,bjv) -> (aiu,bv) -> (au,jbv) -> (iau,bv).
So B_s = F^-m X^m H^-m s Y^m. It has 4m+1 factors out of five fixed ones. The constant does not depend on m or on the half.

**14. Lists (100). OK.** For products, sum (xy)*(xy) = sum y*(sum x*x)y <= 1, and the same on the other side. |XZ|^2 = tau(sum z*(sum x*x)z) <= |Z|^2, with equality if X is full. For multiplication from the right cycle the trace.

**15. Word comparison (102). OK.** uZu*-vZv* = (u-v)Zu* + vZ(u-v)*. The first part has squared norm tau((u-v)*(u-v) sum zz*) <= ||u-v||^2. The second uses sum z*z <= 1. So the bound is 2||u-v||, whatever the number of entries. This is the source of all uniformity in the paper.

**16. Energy telescoping (104). OK.** Conjugation is isometric on lists. So a literal internal word of length l moves Z by at most l E_A(Z), without any o(1).

**17. Magnifier (106). OK.** t^-1 sends 00->0, 01->10, 1->11. So t^-m sends 0^{m+1}u to 0u, and t^m sends 1^{m+1}u to 1u. W_i exchanges two address cylinders inside A. I checked U_A W_i a_i(s) W_i^-1 U_A^-1 = s_A on all points, inside and outside the half.

**18. Lemma 4, smoothing (108-125). OK.** In detail:
- Splitting by (1±A_js)/2 in a fixed order preserves the total squared norm, since each A_js acts as a unitary. No commutation is needed.
- In the group, Q_is B_s = -Q_is, so Q_is(B_s-1) = -2Q_is = P_is(A_is-1). In the model this costs o(1) on the bounded list Z for fixed m. The short word gives |(B_s-1)Z| <= O(m+1)e. Hence sum_i |P_is z_is|^2 <= (O(m+1)e+o(1))^2.
- For a contraction P, ||w-P*w||^2 <= 2Re<w,(1-P*)w>. With w = R_i* u one has (1-M_i*)w = (1-M_i*^p)u/p, of norm <= 2/p. So the average over s is at most 4/p, and ||R_i(1-P_is)||_op <= 2 sqrt(|S|/p). This is an exact operator bound, so it may be applied to z_is.
- (s_A-1)U_A W_i R_i Z = U_A W_i R_i z_is + o(1). This uses step 17 and the fact that R_i uses only the other addresses.
- Cauchy-Schwarz over the N = 2^m addresses gives E_A(L_A Z) <= 2^{-m/2}(O(m+1) + 2 sqrt(|S|/p) C_m)e + o(1). Choose m first, then p.
- The drift |L_A Z-U_A Z| <= C e has no o(1), since W_i R_i is an average of literal internal words. Here C depends on m and p.

### Section 5 (lines 126-154)

**19. Covariance (129-131). OK.** XX* determines both marginals linearly. The covariance of a product is mult(XX* tensor YY*)mult*. Good covariances satisfy: positive, trace 1, both marginals 1, commuting with the adjoint, and Tr((s-1)XX*(s-1)*) summed over s at most alpha^2. In a fixed finite size this set is convex and compact. It contains the list (1). A symmetric covariance is a real symmetric operator on the Hermitian matrices, so orthogonal Hermitian columns exist.

**20. Rooms (141). OK.** Let g = q_i^-1 q_j with i, j different. Then g^-1 D g is supported on q_j^-1(q_i D), which is disjoint from D. So it lies in A, and E_D(gZ) <= C_n E_A(Z)+o(1). C_n depends only on the q's, so it is fixed before rho, m and p.

**21. Item 1 of the lemma (141-143). OK.** U_A(D) lies in D and U_A^-1(A) lies in A, for both orientations. So p_j^-1 p_0 D p_0^-1 p_j lies in A for j >= 1. So |[H,p_jX]| <= O_{n,m}(alpha)+o(1), and the same for B. K is a unitary conjugate of hb-bh, and ||hb-bh|| is the distance of a fixed nontrivial commutator from 1. This is bounded below independently of n. Q = p_0 X_0, where X_0 = (b,b*)/sqrt2 is symmetric and full, and E_A(X_0) = o(1).

**22. Pullback (145-147). OK.** p_i^-1 of a product is exactly U_D(prod g_t U_A X_t), since conjugation is multiplicative and U_D = U_A^-1. Here it matters that m is common to both orientations. L_A X_t is again a bounded list, by convexity. The energy on D of prod g_t L_A X_t is at most 3C_n(rho alpha)+o(1). After L_D it is at most 3C_n rho^2 alpha+o(1). The distance is at most 3C alpha + C(3C_n rho alpha+o(1)) = O_{n,m,p}(alpha)+o(1). Only finitely many index patterns occur (at most three factors, rooms 0..n). Squared errors average over a mixture. So the number of labels does not matter.

**23. Completion (149-151). OK.** After averaging with the adjoint list both marginals are M <= 1. The new list has marginals r^2M+(1-r^2M) = 1 and is symmetric. Squared distance: 1-|Z|^2+2(1-r)|Z|^2 <= 1-|Z|^2+2eta. For the energy: ||sM-M|| <= 2|sZ-Z|, 1-r^2M >= eta, and the square root is 1/(2 sqrt eta)-Lipschitz there. So the squared energy grows by at most r^2+r^4/eta = (1-eta)/eta <= 1/eta.

**24. Constants (153). OK.** The leading term is below sqrt(eta)alpha/2, and the o(1) is made smaller than sqrt(eta)alpha/2. So the final energy is at most alpha. With |Z| >= 1-eta the total distance is at most eta+sqrt(4eta-eta^2) <= eta+2sqrt(eta) < 1/n for eta = 1/(128n^2).

### Section 6 (lines 156-175)

**25. The fit (159-165). OK.** R is an isometry because sum v_h^2 = 1. In the directions d_i/sqrt(b_i) the problem splits into scalar problems. Minimum a_h b_i/(a_h+b_i), optimizer factor b_i/(a_h+b_i). The minimizer is unique since all a_h > 0. A singular DD* is harmless, because the normal matrix is DD*+a_h. Reciprocity: ||v_h d_i|| = ||d_i v_h|| by taking adjoints, and the two weights add to 1. So m_X(D)+m_D(X) = |DX|^2 = 1. Concavity in DD* is clear from the infimum of affine functions. Convexity in XX* follows by reciprocity. It needs X and D symmetric and full, and they are where it is used.

**26. Lipschitz bound (167-169). OK.** G'DD* = A_0F. Hence |PD|^2 = Re<PD,R*G'D> - Tr(PF*A_0F), and the last trace is >= 0. Also |G'D| <= |RD| = |D| by comparison with F = 0. So |PD| <= |D|. The derivative along a segment is 2Re<PD,D'>. F depends smoothly on D. So the score is 2-Lipschitz on the unit ball, with no dependence on the smallest a_h.

**27. Picking a side (171). OK.** s(X,D) is convex and lower semicontinuous in X. So {s(.,D)>0} is open and the minimum exists. At the minimizer some w_i > 0, by the cover. The right derivative is 2 sum w_i(s(X,D_i)-w_i) >= 0. Terms with s(X_0,D_i) <= 0 have derivative 0. So the mixture of the D_i with weights w_i/sum w has s(X,.) > 0 for all X. By reciprocity it wins in the other orientation. It is good by convexity, since alpha is common.

**28. Hiding a move (173-175). OK.** D_* = ZY is symmetric by reversal, and full. Removing room i changes Y by sqrt(2-2sqrt(1-1/n)) <= sqrt(2/n), and D_* by at most 3sqrt(2/n). By steps 22-24 the pullback has the covariance of a list within 1/n of a good list on D. So m_{p_iX}(D_*) <= 1/2+2/n+6sqrt(2/n). The invariance under conjugation is exact. The covariance of Y is the average of those of the p_iX, so convexity gives the same bound for m_Y(D_*).

### Section 7 (lines 177-206)

Put eps = m_Y(D_*)-1/2, e = sqrt(eps), and delta = max(|[H,Y]|,|[B,Y]|) <= 1/n. I redid this section with explicit constants. No comparison of group words occurs here. The only small quantities are eps and delta.

**29. Identity (2) (178-182). OK, exact.** RL_z = L_zR. The penalties add up because sum L_zL_z* = 1. For each z the fit of L_zR on Y is L_zF, because L_z commutes with A_0. Its costs sum to m_Y(Y) = 1/2, because sum L_z*L_z = 1. Completing the square gives (2).

**30. Penalty terms (184-186). OK.** The terms z = 1, v_l, v_lB give ||T^-F^|| <= 2e and ||L_BF^-F^L_B|| <= (sqrt8+2)e. The columns of F^ are c v_iv_h with c <= 1/2, so their commutator with H has norm at most delta. Hence ||L_KF^|| <= 2(sqrt8+2)e+2delta, and ||L_CT^|| <= (4sqrt8+16)e+4delta. Also |[C,Y]| <= 16delta and |[C,Y^2]| <= 32delta.

**31. Data terms and Bessel (188-197). OK.** v_iv_h = W_ih+W_hi*. The terms z = v_lv_j give sum ||T_h(v_lv_jv_i)-v_lv_jW_ih||^2 <= 4eps. sum W_ihW_ih* <= 1. <u,v_lv_jv_i> = <uv_iv_j,v_l>, and a_l b_hl^2 = a_l a_h^2/(a_h+a_l)^2 <= a_h/4. Summing over rows and over h, the weighted list b_hl CT_h(v_lv_jv_i) has squared norm at most ||L_CT^||^2/4. So |b_hl v_lv_jCW_ih| <= kappa := ||L_CT^||/2+8e+32delta.

**32. The two weights (198-201). OK.** Multiply by b_jl <= 1 and use W_jl* = b_jl v_lv_j. This gives |b_hl W_jl*CW_ih| <= kappa. Exchange (j,l) with (i,h) and take adjoints. The weight becomes b_lh = 1-b_hl. The sum gives |W_jl*CW_ih| <= 2kappa.

**33. End (202-206). OK.** tau(P)^2 <= tau(P^2) = sum ||W_jl*CW_ih||^2. So |KW|^2 <= 2kappa and |CW| <= 2sqrt(2kappa). |CW_hi*| <= |CW|+32delta. By fullness ||C|| = |CY^2| <= 4sqrt(2kappa)+32delta. Finally ||K||^2 = tau(C) <= ||C||. With delta <= 1/n and eps <= 6sqrt(2/n)+2/n this tends to 0. That contradicts step 21.

## 2. Order of the choices

1. S, and one pair h, b for each of the two orientations. This fixes a lower bound for ||K||.
2. The number of rooms n.
3. The elements q_0,...,q_n for both orientations. Then C_n.
4. eta = 1/(128n^2).
5. rho with 3C_n rho^2 < sqrt(eta)/2.
6. The address length m (common to both orientations).
7. The averaging length p. Now L_A, L_D, p_j, and the constant C of the smoothing lemma are fixed.
8. alpha, small in terms of n, m, p (for the distance bound and for the commutation errors).
9. The model, late in terms of n and alpha. All o(1) are from finitely many words, now fixed. They are uniform in the number of entries by step 15.
10. In that model: the winning orientation and X. The model is finite dimensional, so the minimum exists. No bound on d is needed.
11. Y, Z, D_*, F, T. Then n tends to infinity along the diagonal.

No choice depends on a later one. The inner lists of step 22 may have any number of entries. The o(1) never depends on X or on alpha.

For the counting inequality: S, then Proposition 2, then (R, gamma), then L, then C, then t, U and d.

## 3. A test for "too strong"

I asked whether the argument would also exclude the group von Neumann algebra of 2V. That would be false, since the regular representation is an exact tracial model with separated elements. The argument does not do this. Steps 11-26 work there. Step 27 fails: the set of good covariances is not compact. The lists (u_g/sqrt N), with g in an N-element subset of one half, are good and lose all mass in the weak limit. Against them the score of every fixed X tends to 1, so no side has a winner. So finite matrix size enters at line 171 through compactness, and this use is necessary.

## 4. Computer checks

Plain Python, less than a second each, in my folder. They are evidence only.
- `group_check.py`: Lemma 3 for 60 random involutions with words of variable length and m = 0..4, tested on random points. Also every line of the table on line 87, the intertwining by U_A W_i, U_A(D) in D, U_A^-1(A) in A, the supports of g^-1Dg and p_j^-1p_0Dp_0^-1p_j, and the noncommuting pair. Both orientations, n = 2,3,4, m = 1,2,3. No failure.
- `linalg_check.py`: d = 2, 3. Reciprocity and closed formula (error 2e-15), minimality, the 2-Lipschitz bound, identity (2) (error 1.3e-15), the Bessel step, and the whole chain of steps 30-33 with my constants. Also the completion step (marginals, distance, energy factor). No failure.
- `smooth_check.py`: the operator steps of Lemma 4 on a tensor power with four commuting copies, the splitting identity for operators that do not commute, and the numerical constants of steps 24 and 28. No failure.
- `figure_check.py` and `stream_check.py`: the figures against the maps, and the supplied figures against their scripts. See section 6. No failure.

## 5. Problems found

**Gaps:** none.

**Routine repairs (nothing in the argument changes):**
- Line 110. The constant C and the o(1) depend on rho through m and p. The lemma should say so, because the order of choices relies on it. Line 147 uses it correctly.
- Line 153. "Take alpha small" must also cover the commutation errors O_{n,m}(alpha) of line 143, so that item 1 holds with 1/n. It is compatible with the other conditions.
- Line 44. One sentence should say why arbitrary partitions give the same group as Brin's patterns (section 0 above).
- Line 56. The Proposition needs d >= 1. Size 0 is trivial in (1) and in the Theorem.
- Line 119. The constant includes a factor sqrt|S|. Harmless.

**Wording:**
- Line 27-30. A/J is only a *-algebra when J is not closed. Say that U(A/J) means the elements with x*x = xx* = 1.
- Several letters have two or more meanings. A: algebra, half, group. D: half, group, list. C: constant and K*K. F: transfer and predictor. H: program and unitary. Q: list and Q_is. t: threshold, group element, index. r: |S| and sqrt(1-eta).
- Line 137. Say that different factors may use different good lists X and may repeat a room.
- Line 165. "Depends only on covariances" and "convex in the first covariance" are for symmetric full lists. The next paragraph uses general second arguments. Say which is meant.
- Line 175. The sentence on padded and doubled coordinates is very short. Step 28 shows what it means.
- Line 186. The constants from the mixture weights (4 and 8) are left out. This is harmless.

**Figures:** no figure is wrong, and none is used in the proof. Suggested changes, in order of use to the reader (details in section 6):
- Figure 1, line 50: say that "transfer, act, undo" works only because a flip does not read the spare tape.
- Figure 1: add a colour key and tint a second column.
- Figure 2: say that a coloured line is reversed, not fixed. Name the x- and y-axes.
- Embed the font of Figure 1.

## 6. Figures and PDF

I looked at rendered images of all nine pages of `figures/ideal.pdf`, and at larger images of both figures. I computed positions from the maps in the text, not from the drawing scripts.

### Figure 1 (tape.pdf, page 2, lines 48-51): agrees with the text

Convention: a top-tape prefix p is the horizontal interval of length 2^-|p| that starts at 0.p. A spare-tape prefix is the same, upward from the bottom. Colour follows the point: it is the fourth top bit of the original input. The strong colours mark the inputs with address 110.

Outlined box, by hand with F(cu,v) = (u,cv):

| Panel | Prefixes | Horizontal | Vertical | Colour |
|---|---|---|---|---|
| upper left | (1100, 01) | 12/16 to 13/16 | 1/4 to 1/2 | teal, left part of column 110 |
| upper right | (0, 01101) | 0 to 1/2 | 13/32 to 14/32 | teal, left part of row 011 |
| lower right | (1, 01101) | 1/2 to 1 | 13/32 to 14/32 | teal, right part of row 011 |
| lower left | (1101, 01) | 13/16 to 14/16 | 1/4 to 1/2 | teal, right part of column 110 |

The box has area 1/64 in every panel. The picture shows these four boxes, and the "Top" and "Spare" words printed at each panel are these prefixes.

Three further inputs, (top, spare) = (0010,10), (1101,11), (0111,00), each followed by 10000. Position as (right, up):

| Input | Upper left | Upper right | Lower right | Lower left | Colour in all four |
|---|---|---|---|---|---|
| (0010,10) | (.156,.625) | (.250,.578) | (.750,.578) | (.219,.625) | pale teal |
| (1101,11) | (.844,.875) | (.750,.484) | (.250,.484) | (.781,.875) | amber |
| (0111,00) | (.469,.125) | (.750,.766) | (.250,.766) | (.406,.125) | pale amber |

The picture has the right colour at all twelve places. `figure_check.py` did the same for 16000 random points on the image of page 2. No point had a wrong colour. 2052 points fell on a white line, an outline or a colour edge and were not judged. All four outlines are where the table says.

Labels: columns 000 to 111 from left to right, rows 000 to 111 from bottom to top. Both are right. The highlighted labels are 110, 011, 011, 110. Arrows: right, down, left. They agree with "clockwise from the upper left", and their texts are right.

Caption, sentence by sentence: "eight jobs" (eight columns), reading order, directions, colours, "column 110 becomes row 011", "divides every row at the same line", "swaps the two sides of every row", "restores the spare tape and swaps the two sides of every original column", and the outline from (1100,01) to (1101,01). All true.

### Figure 2 (room.pdf, page 3, lines 70-73): agrees with the text

A(x,y,z) = (-x,y,z) and B(x,y,z) = (y,x,z).
- A sends (1,0) to (-1,0). B sends (1,-1) to (-1,1). These are the tips of the teal and of the amber arrow. A fixes (0,1), B fixes (1,1), and both fix (0,0,1).
- Right panel, measured on page 3: teal tips at (-1.03,0) and (1.03,0), amber tips at (-1.02,1.02) and (1.02,-1.02). The arrowheads go slightly past the ends. The four printed coordinates are right and stand level with their tips.
- Left panel: x runs right and slightly down, y runs right and up, z runs up. This is a right-handed view from above. The tips (1,0), (-1,0), (1,-1), (-1,1) are where this projection puts them. The z-axis is dashed where the plane hides it.
- Caption, sentence by sentence: all true. A then B: (1,0) -> (-1,0) -> (0,-1). B then A: (1,0) -> (0,1) -> (0,1).
- The picture fits line 63. The arrows are the two minus eigenspaces. Their span has dimension k = 2, the dropped line is fixed by both, and r = 2. Each minus eigenspace has dimension 1 = k/r, so ||V-I||^2 = 2 = 4/r.

### What a reader of the pictures alone could get wrong

None of this is an error in a picture. The text or the caption corrects the first three.
1. Figure 1 suggests "transfer, act, undo" as a method for every switch. This is false for a switch that reads the spare tape. Example with one address bit and s = "flip the first top bit if the spare tape begins with 1". On the input (0010..., 10...) the true simultaneous program gives (0110..., 10...). But F^-1 s F gives back (0010..., 10...), because s then reads the transferred address bit. That is why Lemma 3 needs Y, H and X. Line 77 says "not just a bit flip", but far from the figure. Fix: add to the caption "This works because a flip does not read the spare tape. Lemma 3 treats arbitrary switches."
2. Figure 1 has no colour key. A reader may take teal for "the fourth bit is 0 now". In the lower panels teal stands at 1. Fix: a key "colour = original fourth bit".
3. Figure 2 does not say what a coloured line means. A reader may take it for a mirror line that stays fixed. Then A would be (x,y) -> (x,-y), which is wrong. Fix: write "A reverses this arrow", or draw the two mirror lines thin and dashed.
4. Figure 1 follows only one address. The pale strips are all alike, so one cannot see that, for example, column 001 becomes row 100. Fix: give a second column its own tint.
5. Figure 2 has no names on the x- and y-axes, although the caption uses x and y. The coordinate labels stand outside the square, whose edge is at 1.23 and not at 1. Fix: name the axes and put the labels at the tips.

Cosmetic: the white guide lines in Figure 1 look like gaps but have no meaning. In the left panel of Figure 2 the solid part of the lower z-axis starts about 1 pt above the edge of the plane. Neither figure is cited by number in the text. The font of Figure 1 (Helvetica-Bold) is not embedded, neither in `tape.pdf` nor in `ideal.pdf`, so the labels depend on the viewer. Here they appear in a lighter substitute font, and all are legible.

### The PDF against the source: confirmed

- `figures/ideal.tex` is byte for byte the file that I reviewed.
- I built it again in `build/` with Tectonic 0.17.0, with the two supplied figure files, and with the clock set to the creation time stored in the PDF (`SOURCE_DATE_EPOCH=1797353351`, that is 2026-12-15 10:49:11 CST). The result is byte for byte equal to `figures/ideal.pdf`. Both have SHA-256 `ba10e59c316b778f20f687330fafed7a8d7eadcf5f81a2b89f2b268bd431d87c`.
- So there is no difference at all. As a double check, the text of all nine pages (`pdftotext -layout`) and the images of all nine pages at 150 dpi are also equal.
- I ran `tape.py` and `room.py` again in `regen/`. The new files are not byte for byte equal to the supplied figures. `tape.pdf` was compressed after the script wrote it, and `room.pdf` has another packing and another date. The drawing commands of each page are byte for byte equal (11566 and 6999 bytes, up to white space at the end), and the images at 72, 200 and 300 dpi are equal.

What this shows: the supplied PDF is exactly what this source and these two figures give. No sentence, formula or picture was changed afterwards. What it does not show: who built the file or when (a stored date can be set freely), that the copy on any web page is this same file (I compared only the copy in my folder), or that the mathematics is right (that is sections 1 to 3).

## 7. Weakest point

Lemma 5 (lines 133-154) with its use on lines 173-175 is the most delicate part. It carries all the uniformity: the energy must return below the same alpha, the constant C_n must be fixed before the magnification, m must be common to both orientations, and all errors must be independent of the number of entries. I checked each of these and they hold. The text is very dense there, and a reader can easily miss that the order of choices is essential. The compactness step on line 171 is the only place where finite matrix size is needed.
