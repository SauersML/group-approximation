# Reports on version 14 of "A group that finite matrices cannot imitate"

Two AI agents of the same project read the whole draft of version 14 on 16 December 2026. Neither had seen the paper before. One was asked to break it, the other to read it once as a student. These are not outside reviews, and no human expert has read the text. Both reports are printed word for word.

They read a draft with sha256 `8ff3a4027726a935f816fbd800cf1e9e877f65c45b7b8e7939be487d0102b13e`. It is not kept in this repository, so the line numbers in the reports do not fit the present text. Most of the places named below were changed after the reports; the [README](README.md) says who read the changes. The reports on version 11 are in [referee-report.md](referee-report.md).

---

# The referee

````text
NOT BROKEN. I derived both proofs and Details A to E again by hand, with all constants, and found no wrong step, no missing hypothesis that matters, no circular choice; there is one unstated one-line fact (finding 1) and some wording that is false or loose if read literally.

File read: read14.tex, version 14, draft 2 (all lines). Line numbers refer to it.

======================================================================
FINDINGS, WORST FIRST
======================================================================

1. Line 160 and line 218. GAP, trivial, closed by one sentence.
   Words (160): "Column by column and row by row we also see |mv| <= ||m|| |v| and |vm| <= ||m|| |v|".
   Words (218): "|wvw^{-1} - w'vw'^{-1}| <= 2||w-w'|| |v|".
   What is missing: ||m|| is defined (line 159) by how m stretches columns. The bound for |vm| needs the same factor for rows, that is ||m^*|| = ||m||. Line 218 uses the same fact for w^{-1}-w'^{-1} = (w-w')^*. The text states |m^*| = |m| (line 157), but never ||m^*|| = ||m||.
   Repair: add at line 159: "Also ||m^*|| = ||m||, since |<m^*a,b>| = |<a,mb>| <= ||m|| |a||b|." Nothing else changes.

2. Line 94, and line 1051 in the word list. WORDING, false as a definition.
   Words (94): "Programs are the moves that work outside room 0." (1051): "program: a move that works outside room 0".
   The switch x_k (k>=1) is a move of G that works outside room 0 and is not a program: it changes the number of lit lamps. The precise definition follows directly in line 94 (rearrange, then count) and only that one is used, so no proof is affected. Repair: "Programs are certain moves that work outside room 0"; in the list "rearranges lamps outside room 0, then flips the sign by a parity".

3. Line 515. WORDING, false as stated.
   Words: "Rotating changes nothing that we have used so far".
   "Symmetric" has been used so far (Lemma 6) and is not kept by a rotation: the list (1) rotated by the number sqrt(-1) is the list (sqrt(-1) 1), which is not symmetric. What the sentence then lists (both sums, length, energies) is right. No harm later: wherever a symmetric list is rotated (score, (b), Proposition 7, Lemma 8 Step 3) the text takes self-adjoint pieces, which Detail C3 allows. Repair: "Rotating keeps the two sums, the length and the energies (but not symmetry in general)".

4. Lines 773 and 780 (table). WORDING.
   Words (780): "The energy of the view is at most eta lambda. Filling up multiplies it by at most 1/eta." (773): "the energies of a basis of U add up to less than lambda D/12".
   Both are statements about SQUARED energies: E(V)^2 <= eta lambda, factor 1/eta for E^2, and sum_j E_i(Lambda_i e_j)^2. With E as defined in line 225 they are not what is proved, and 780 disagrees with line 511, which correctly says "a factor 1/sqrt(eta) in its energy". Also in 773 it is the energy in room i of Lambda_i e_j, not of the basis itself. The text (lines 387, 843 to 849) is right. Repair: write "squared energy".

5. Line 345. WORDING, does not say what is used.
   Words: "then the average room gets less than 1/12 of what all rooms get together".
   Read literally this is only 1/n < 1/12. What is used is: all rooms together get at most about K lambda D, so the average room gets less than (1/12) lambda D, that is, 1/12 of what is ALLOWED. Repair: say that.

6. Line 59. WORDING, stronger than true.
   Words: "All words and signs are listed on page ...".
   Not listed: lambda, eta, n, C, l (ell), O_i, M_i, tau, share, weight, cost, rule B_h, good/bad row, Y, Q, H, Y_i, V, F, Sigma_X. Repair: "The main words and signs".

7. Line 788. WORDING.
   Words: "All constants, in the order in which they are chosen".
   The constants inside Lemma 4 (ell, gamma, epsilon, q) are not in the table. They are chosen correctly in lines 303 to 319. Repair: "All constants outside the proof of Lemma 4".

8. Line 870. WORDING.
   Words: "Not always, as any group shows that is not hyperlinear."
   The group without a radical is the larger product in which the given group is embedded, not the given group. The next sentences say it correctly. (The embedding is true; I checked it independently, see below.)

9. Lines 833 to 835: the sign "avg" is never explained. Lines 505 to 508: "Re" is never explained. In a text that explains complex conjugation and the transpose, one word each would do. WORDING.

======================================================================
ORDER OF THE CHOICES
======================================================================
Lemma 4: S -> ell -> K = (ell^2+1)|S|. Then n, delta -> gamma(n) and N(n) = number of moves in O_i -> epsilon = min(delta, 1/(2 n^2 gamma^2)) -> q(epsilon, N) -> late term. K contains neither n nor delta. gamma does not depend on epsilon or q. Not circular.

First proof: K -> n > 12K -> Lambda_i (n, delta=1/20) -> C(Lambda) -> lambda = 1/(100 C^2) -> late term -> U, D, basis, room i, U_1, k. The o(1) are divided by nothing that depends on the term; they are compared with lambda(1/12 - K/n) > 0 and lambda(9/10 - 8/9) > 0 and 76/100 - 75/100, all fixed before the term. Not circular.

Second proof: K, eta = 10^-10 -> n (36K < eta n, n >= 800/eta^2 = 8*10^22) -> Lambda_i (n, delta=1) -> C(Lambda, the five checks) -> lambda = (eta/(20C))^2 -> late term -> X from Lemma 8 for this lambda and this term. Claim 1 needs the o(1) below lambda(eta - 36K/n) > 0, fixed before the term. Not circular.

Uniformity where the number of matrices grows with d:
- Step 1 of Section 4: D inequalities are added, one o(1) serves all e_j, so the error is o(1) D, and it is compared with lambda D. Correct.
- Lists: the bound 2|w-w'| for |wZw^{-1} - w'Zw'^{-1}| holds for every bounded list of any length. The rule is applied to Z, s_iZ, Lambda_iZ, X, Lambda_iX, H(Y_i), all bounded. Correct.
- Proposition 7 and (d) have no d in the constants. Correct.

======================================================================
DERIVED AGAIN COMPLETELY
======================================================================
Section 1: rules (1) to (5); (bb')_k, (bb')_inf; b in A gives b_k, b_inf in A; p_k, x_k, c in G; the warm-up; the argument in the example with a and a^2 (the group is an amalgam of two amenable groups over the cyclic group of a^2, so xa differs from ax).

Section 3 (Lemma 4): O_i has square 1 and commutes with all s_i; the three inner products; (bar); the forgetting estimate, 4N/(2q+1); the principle with errors (the factor 1/2 gives epsilon gamma^2 E^2); n(n-1) + 2n = n^2+n <= 2n^2 errors; (ell^2+1)|S|. The averages act through products of the matrices of the moves in O_i. Each of these has square exactly 1 by B2, as M_i needs. s_i Lambda_i = Lambda_i s_i + o(1) is an identity in the group ring for fixed q. (i) holds exactly at every term.
Lists in models that are not strict: the forgetting estimate holds for all lists with no rule, also for v_i = (1-s_i)Z, which need not be bounded; the rule itself is only used on bounded lists.

Section 4: dimension 2D without errors; (near); Step 1, basis to subspace: compression of L to U, trace = inner sum, N < D/4 also for N = 0; Step 2: |r| <= 2/20, half of it 1/20, 81/100 - 5/100 = 76/100 > 3/4; Step 3: 2*(1/3)*(4/3) = 8/9 < 9/10; Step 4. A room k different from i exists, since n > 12.

Section 5: (keep), (bounded), averages and moves of bounded lists, the rule for lists. Lemma 6: M between 0 and 1; (i) with |r| <= (1-eta) nu/sqrt(eta) and total (1-eta) nu^2/eta; (ii) with 2 - 2(1-eta)^{3/2} <= 3 eta. Hypotheses at its one place of use: V is bounded and exactly symmetric, F is full.

Section 6: the score as a minimum; independence of the rotation of Z and of the choice of pieces of X; (a); (b), which needs both lists full and symmetric, and has it at every use; (c) in both places, the second only for Z full and symmetric, true at both uses (sigma Z_j, and H); (d), see D; (e), also with parts that depend on h and are not perpendicular.

Section 7 (Proposition 7): marginals and reversal of the row; tau(R) >= 1/2, tau(R^2) >= 1/4; bad and reverse-bad exclude each other, so bad <= 3/8 and good >= 5/8; the three cases of the table; 3/32; the projections: r_I = P5P4P3P2P1 r and u' = P1P2P3P4P5 u are adjoint to each other, so no commuting of the checks is needed; 7 epsilon, 7/2 epsilon, 35/2 epsilon <= 20 epsilon; change of the good sum <= 40 epsilon; (32/35)(5/8) = 4/7; 6 sqrt(20) = 26.83 < 27; 40 epsilon <= 2 sqrt(epsilon) for epsilon <= 1/400. The remarks on k = 3, 4, 5 switches and on one copy are right.

Section 8 (Lemma 8): antisymmetry by (a) and (b); mixture by (c); the set of lists with d^2 self-adjoint members is closed and bounded; each L_Z is closed by (d) for lists of equal length; finite intersections. The final chain, each line with the rule named there, using sigma^2 = 1 and p_i^2 = 1 exactly; 6 sqrt(2 sqrt(eta)) = 0.02683 < 0.03. Claim 1: factor 6, then 36/n. Claim 2: <Y,Y'> = sqrt(1-1/n), 6*(eta/10) + o(1) <= eta. Claim 3: all three conditions with epsilon = eta; 4/7 - 0.0003 = 0.5711 > 0.57.

Detail A: composition of programs; the bijection 2k o 2l = 2^k(2l-1)-1; iota is an involution defined on all of T; ff' is one step to the right; Steps 1 to 3; 5 factors, then 12; K = 145*10 = 1450; 12K = 17400 < 20000. The ten programs are what is claimed, and Lemma 2 is proved.

Detail B: rounding; B2 (also keeps c = -1); B3; B4 with the factor sqrt(8)/delta; Hamming distance = half of the squared length.

Detail C: C1, C2, C3 and the example. Detail D: calm and wild directions, nu = 2 sqrt(delta) + delta, (13/6)(85/36) = 5.116 < 6. Detail E: the minimum of Phi.

Line 870: every group embeds in a product of two normal free subgroups. Own check: let M be free on letters x_g (g in G), mapped to G by x_g -> g, let G act by h: x_g -> x_{hgh^{-1}}, P = M semidirect G, N = kernel of (m,g) -> (image of m) g. N acts freely on the tree of M, so it is free, and P = MN contains G.

======================================================================
NOT CHECKED
======================================================================
- Everything about Lean: that Theorem 1 is proved there, the commits, the logs, and the list of differences (lines 28 to 30, 1093 to 1105).
- The cited sources themselves: exact numbers and wording in Pestov (Theorems 3.5, 3.6, question 11.1), Carrion-Dadarlat-Eckhardt (Definition 2.7), Elek-Szabo (Theorem 1), Baumslag-Kovacs-Neumann (p. 145), Bachner-Dogon-Lubotzky, von Neumann. No network was used. The two definitions agree with what I remember of them.
- "Earlier work": dates, priority, attributions, and the claim that G and the proofs are new.
- The companion text.
- The compiled PDF: page references, how the figures look. I compared only the TikZ source with the captions.
````

---

# The student

````text
VERDICT OF A STUDENT READER ON read14.tex (version 14, draft 2)
Read once from line 1 to the end, in order, with a pencil. Nothing was compiled or run.
(Written by an AI reading in the role of the student; no human student has read it.)

================================================================
1. PLACES WHERE I STOPPED, WORST FIRST
================================================================

1. Lines 815-821, "The view from a room" (with 791-799).
   Words: "let Y_i be the mixture of the lists p_j Lambda_i X with 1<=j<=n and j != i. Room i sees the
   list H(Y_i) ... V_i = sigma p_i H(Y_i), V = the mixture ... V^+ ... F".
   Why: seven new lists in a few lines (Y, H(W), Y_i, V_i, V, V^+, F), each built from the one before.
   I read it three times and drew my own table. Also "X, made ready to be looked at from room i" says
   nothing until one remembers that Lambda_i forgets the rooms OTHER than i.
   Suggestion: a small table with two columns, "without the two changes" and "with them":
       copies in the rooms   Y                      Y_i  (room i empty, Lambda_i X for X)
       with the switches     H                      H(Y_i)
       seen from room i      sigma p_i H            V_i = sigma p_i H(Y_i)
       all rooms mixed       F                      V, filled up: V^+
   Then Claims 1 to 3 speak about one corner each.

2. Lines 770-789, Table of constants, placed before "What hangs in the rooms".
   Words: "Filled up, the view is within 2 sqrt(eta) of F", "A room does not see its own copy; this
   changes Y by at most eta/20".
   Why: "the view", F, Y do not exist yet (they come at 791-821). I could not read the lower half at all
   and came back after Claim 3. The upper half repeats lines 343-353.
   Suggestion: put the table after Claim 3, or keep only the lower half there.

3. Lines 729-731, "lives in room 0" and "beats".
   Words: "Why sigma? At the end, Z will be a view from inside a room, and sigma will carry it back to
   where it was seen. For the moment only sigma^2=1 matters: it makes the comparison fair."
   Why: the explanation uses the end of the proof. I understood it only at line 833, where sigma cancels
   the sigma in F. Before that, a comparison of X in room 0 with sigma Z outside looked arbitrary.
   Suggestion: "The view will have the form Z = sigma(something), and sigma takes this sigma away again:
   sigma Z = something. Until then take it as a definition; we use only sigma^2=1."

4. Lines 530-536, the score. Words: "The number |u_i v_h|^2 is the weight of the pair."
   Why: the share a/(a+a') is well prepared; the weight falls from the sky. Why the length of a PRODUCT
   of two pieces? The text shows only that the weights add up to 1; other weights do that too.
   Suggestion: one sentence of reason before the formula, for example that pieces which live in
   different blocks have product 0, and so are not compared with each other.

5. Lines 538-549, "The score is also a least price".
   Words: "For each h we may use one rule B_h. It gets u and returns a matrix B_h(u), its guess for u v_h
   ... Nothing is kept secret".
   Why: why guess something that is known? I read the paragraph twice, and the reason (one rule must serve
   all lists of a mixture) comes only at line 579. Also "rule" is now used for a third thing, after the
   rules (1)-(6) of the hotel and "the rule for errors".
   Suggestion: begin with the use: "We want a formula in which Z enters only through a sum over its
   members. Then a mixture is easy." And call B_h a "recipe", not a "rule".

6. Lines 753-755, "All lists". Words: "that is, a compact set", "If closed subsets of a compact set have
   this property, then all of them together have a common member."
   Why: I do not know the word compact, nor this theorem, and no reason or source is given. It is the only
   step of the main text that I had to accept with no idea why.
   Suggestion: say "a known theorem", explain compact in half a sentence (every sequence in it has a
   subsequence with a limit in it), and give the reason: otherwise finitely many lists would already
   beat all of the compact set between them.

7. Line 625, plan of Proposition 7. Words: "the piece v_h is not smaller than all of the three".
   Why: two meanings: "v_h is at least as large as each of the three", or "at least one of the three is not
   larger than v_h". I took the first one, and then Step 1 did not fit. The second is meant.
   Suggestion: "at least one of the three is not larger than v_h".

8. Lines 567, 571, 583, 589, 600: the brackets "(Used in ...)" after the properties (a) to (e).
   Words: "the switches cut H so finely that most of its weight is in such parts", "where the view is a
   mixture, and so are the copies in the rooms", "it makes the game fair".
   Why: H, the view, the game, the copies are all still unknown. Each bracket made me look back for
   something I thought I had missed. Suggestion: delete all five; the later proofs say "by (c)" anyway.

9. Letters with several meanings, all through; the worst are
   z: the check (line 96), then z_1, z_2, ... are the members of a list Z (line 438), while z_1, z_2 are
      also the checks of rooms 1, 2. At line 762 "z_{n+1},...,z_{n+5}" are checks again.
   w: a unitary matrix (218), the matrix M_i^q v (294), a member of U (331), the rotation (w_ik) (513),
      the five checks (616).
   b: a program (98), an entry (211), the matrix Lambda_i w (400), a guess (542, 551), b_j in Detail E.
   a: an entry (211), Lambda_i v (400), a self-adjoint matrix (467), a size a_h (517), a_ij (745).
   y: y_i the kept disturbance (246), y the filling matrix (466), y in YYY (663).
   k: a room, a block size (427), the number of lists (573, 745), the number of switches (714).
   C: a number (353, 762) beside the script C, a space (145), and c, the sign.
   Suggestion: first of all rename the members of a list (m_1, m_2, ... is already used in Detail C and in
   the list of words: "sum mm^* = sum m^*m = 1").

10. Line 152, "Why this is not yet a proof".
   Words: "In the group <a,t,x | tat^{-1}=a^2, xa^2=a^2x> the same argument ... although xa != ax".
   Why: I do not know this notation for a group, so I cannot see what the group is or why xa != ax.
   Suggestion: "Take three moves a,t,x of which we ask only tat^{-1}=a^2 and xa^2=a^2x, and nothing that
   does not follow from this", or keep only: "There are groups for which the same argument works without
   errors and which can still be imitated with small errors [reference]."

11. Line 345. Words: "then the average room gets less than 1/12 of what all rooms get together".
   Why: does not match what is used; see part 2, item A. I went back and forth between 345, 387 and 388.

12. Lines 303 and 319, the order of the choices. Line 303 says "first n and delta, then epsilon <= delta,
   then q". Line 319 fixes epsilon with gamma, which appears only at 305. I went back to see whether gamma
   depends on epsilon (line 305 says it does not). Suggestion: give epsilon its value once, right after
   gamma, and in 303 say only "epsilon is chosen below; it depends on n and delta".

13. Line 305. Words: "The errors are small compared with the energy."
   Why: the o(1) stays in every line, and o(1) is NOT small compared with a very small energy. Only the
   errors with epsilon are. Suggestion: "The errors with epsilon are small compared with the energy."

14. Lines 294-301, the four-line estimate. The reasons for line 2 come after the display ("In the second
   line no term of the average is negative, and g is one of the h"), so I read down, stopped, and jumped
   back. Also "an average of projections, so ... eigenvalues in [0,1]": eigenvalues of a sum are not sums of
   eigenvalues; I needed <e,M_i e> for a unit eigenvector e.
   Suggestion: move the sentence before the display, and add "since <v,M_i v> lies between 0 and |v|^2".

15. Line 390. Words: "So E_i(Lambda_i v)^2 = <Lv,v> for all v in U, with a self-adjoint linear map L from
   U to U." No reason. That L goes back into U needs a projection onto U, which is not mentioned. "Trace"
   is used without a word. Suggestion: "(a sum of squares of lengths of linear images of v can always be
   written like this)" and "the trace, that is, the sum of the diagonal entries".

16. Line 386. Words: "(We ask for lambda/3 ... because the doubling below costs a factor 8/3 ...)".
   The factor appears 30 lines later. I looked for it above. Suggestion: move to the end of Step 3.

17. Lines 591-593, property (e). A condition with a sum, a clause "it may be another part for each h", a new
   constant, and the claim, all before the sentence that says what it means. "The condition says that all
   pieces of Z_h have size at most kappa a_h" is not proved there. Suggestion: first the meaning, then the
   formula: "Suppose all pieces of Z_h have size at most kappa a_h. In formulas: ..."

18. Line 631. Words: "Choose a row of four pieces l,j,i,h at random, with probability |v_l v_j v_i v_h|^2."
   Why this probability? The answer is at line 701 (it is the weight in the score). And l,j,i,h is an odd
   order. Suggestion: "(this will be the weight of the pair in the score)".

19. Lines 159-160 and 218: |vm| <= ||m|| |v|, "row by row". For rows one needs that the transpose of m
   stretches no more than m. The same is needed for ||w^{-1}-w'^{-1}|| = ||w-w'|| at 218. The text says it
   for the length (|m^*|=|m|) but not for ||m||. Suggestion: add "||m^*|| = ||m||" with half a line of reason.

20. Line 427. Words: "they can outnumber all the others". All other matrices? k^2 is much smaller than d^2.
   Meant are all other QUIET ones. Add the word.

21. Lines 219-221, the rule for errors. "An identity between finite linear combinations of elements of G,
   multiplied out as usual". New kind of object, no example. Suggestion: give the one used later:
   (1 - s_inf s_i) s_i = s_i - s_inf.

22. Line 303. Words: "Its eigenvalues are in [0,1]." The sentence before is about g; "its" means Lambda_i.

23. Line 209. Words: "we say that g moves v by its length |gv-v|". I first read "its" as the length of v.
   Suggestion: "the length |gv-v| of the disturbance is how far g moves v".

24. Line 628: "If we rotate Y, the lists ... and H are rotated too." For H, a product of six rotated factors,
   I had to think. Add: "the products of the entries of the rotations again form a unitary matrix".

25. Lines 609-610: |(Y-Y')Z| <= |Y-Y'|. "Bounded" was defined with one matrix r, here r is a list.
   Add "(add up over the members)".

26. Line 72, idea 5: "there it is quiet". I did not see why being IN room 0 means quiet. The sentence that
   explains it ("the programs work outside room 0, so a quiet list lives in room 0") comes at line 729.
   It belongs into the idea and into Section 4.

27. Line 70: "and these products are new". No reason in the idea. "since the check in that room tells them
   apart" would be enough.

28. Line 803 (figure) against 791: X lives in room 0, is carried to room j, and then room 0 is "empty".
   One word: we hang COPIES; room 0 itself is kept free for the view.

29. Line 870, "A question of de la Harpe". Radical, normal subgroup, free subgroup, embeds: none explained.
   I skipped it. It stands directly after the last QED and spoils the end. Move it to the last section.

30. Lines 924, 982: two facts are used without reason or name: every square matrix is m=ws; vectors with the
   same inner products are carried to each other by a unitary matrix. I believe both.

31. Lines 1130, not a matter of reading: "\par}\endgroup". The \begingroup of line 1042 is already closed
   at line 1088, so this \endgroup has no partner; LaTeX should complain ("Extra \endgroup").

================================================================
2. CALCULATIONS
================================================================
I redid all displayed calculations. None gives a wrong result. What is wrong or incomplete:

A. Line 345 (wording, not the proof). "less than 1/12 of what all rooms get together": all rooms together
   get at most (K lambda + o(1))D. The average room gets 1/n of it, less than 1/(12K) of it, not 1/12. What is
   true and used is: less than (1/12) lambda D, that is, 1/12 of the ALLOWED energy. Better: "then the average
   room gets less than 1/12 of the energy lambda that we allow".
B. Line 305 (heading). As written it is false for the o(1); true for the epsilon-errors only (item 13).
C. Line 1130: one \endgroup too many (item 31).

Steps that I could follow only by adding a reason of my own:
- 157, 160, 218: right multiplication and ||m^*|| = ||m|| (item 19).
- 213: <gv,w> = <v,gw>. I added: g keeps inner products, so <gv,w> = <v,g^{-1}w>.
- 294: eigenvalues of M_i in [0,1] (item 14).
- 310-314: the factor 2 on the left cancels the 2 in 2 gamma E(Z); I had to write it down.
- 390: the map L (item 15).
- 481: from <r,Mr> for MATRICES r to eigenvalues of M: I took for r a matrix with an eigenvector as its first
  column and zeros elsewhere.
- 658: tau(R^2)=|R|^2 needs R=R^*, not said; and |1|=1 in Cauchy-Schwarz.
- 755: the theorem about closed sets (item 6): not checked, only believed.

Checked in particular, and right:
- c = z_1 x_1 z_1 x_1; p_k and b_k from W_1k; warm-up; sigma p_i s_i = s sigma p_i.
- Lemma 5: n(n-1)+2n = n^2+n <= 2n^2; l^2+1; the bound 4N/(2q+1).
- First proof: N < D/4; 2/20 then 1/20; 81/100-5/100 = 76/100 >= 3/4; (2/3)(4/3) = 8/9 < 9/10.
- Lemma 6: (1-eta)nu^2 + (1-eta)^2 nu^2/eta = (1-eta)nu^2/eta; 2-2(1-eta)^{3/2} <= 3 eta.
- The plain-number case: b=1/3 costs 2/9+1/9 = 1/3; the single guess; (a), (b), (c), (e).
- Proposition 7: 1/4, 3/4, 3/8, 5/8; 3/32; 5*(7/2) = 17.5 <= 20; (32/35)(5/8) = 4/7; 6 sqrt(20) = 26.8 < 27;
  40 eps <= 2 sqrt(eps) for eps <= 1/400; k=3: 5/11, k=4: 10/19, k=5: 4/7.
- Table: 6 sqrt(2 sqrt(eta)) = 0.0268 < 0.03; 4/7-0.0003 = 0.571; 12K = 17400 < 20000;
  36K/eta = 5.2*10^14; 2/n <= (eta/20)^2 gives n >= 8*10^22.
- Claims 1 to 3 and the chain at 830-837, including which use of (c) goes which way.
- Detail A: the steps 3->1->2, g_inf, g_2, g_ev through iota, 5+1+5+1 = 12, K = 145*10.
- Detail B: rounding; |t-1||t+1|; the cut; delta^2/8. (The cited definitions I could not check.)
- Detail C: the map Sigma and v=v^*. Detail D: (13/6)(85/36) = 5.12 < 6. Detail E: the cross terms cancel.

================================================================
3. AFTER EACH SECTION: WHAT I NOW KNOW
================================================================
Opening and "The idea" (36-77). I know what "imitate" means and the plan: a largest quiet space, and the rooms
show a larger one. I believe it as a story; why the parts are perpendicular and the products new, I had not seen.

1. The hotel (79-152). I know the moves, the copies, the six facts, and why exact matrices must give c=1.
   Checked, all of it; only the group with a,t,x I did not understand.

2. Matrices and models (154-198). I know the two lengths, what a model is, and that we may suppose c-hat = -1.
   The lengths I checked; the reduction to c-hat = -1 I believed here and checked later in Detail B.

3. Copies are free (200-321). I know that the disturbances in single rooms, after Lambda_i, are perpendicular
   parts of one disturbance, so their squares have a bounded sum. Without errors checked with pleasure; with
   errors checked too, but slowly, with paper.

4. First proof (323-422). I know that a largest quiet space of dimension D leads to one of more than 3D/2.
   Checked line by line; only the map L I took on trust at first.

5. The average norm (424-519). I know why counting fails, what full, bounded and symmetric lists are, how to
   fill one up, and that a list has pieces. Checked, except pieces, which I believed until Detail C.

6. The score (521-600). I know a number that says which list is cut finer, and that it is also a least cost.
   The calculations are checked; why just these weights I do not know, and (d) I believed until Detail D.

7. Hidden switches (602-714). I know that five switches between copies of Y raise the score to about 4/7.
   Checked step by step, but I could not have found it and could not say it from memory.

8. The end (716-868). I know that an unbeaten quiet list exists and that the average view beats it.
   The chain of inequalities is checked; the existence rests on a theorem on compact sets that I believe.

Details A-E. A: checked and pretty. B: checked, but the quoted definitions are believed. C: checked.
   D: checked. E: checked, and a good surprise: it needs only that a continuous function has a minimum.

================================================================
4. ANSWERS
================================================================
Where would I have put the paper away?
   Not in the first proof. At the definition of the score, lines 530-549: a weight without a reason, then
   "guesses" and "rules". If I had survived that, then at lines 729-821, where "beats", the table with unknown
   letters and seven new lists follow each other. Until line 422 I would have read on in any case.

The three densest paragraphs:
   1. "The view from a room" (815-821).
   2. "The score is also a least price" with the cost formula (538-549).
   3. "With errors" in the proof of Lemma 5, from (forget) to the end (288-319).
   (Close behind: Step 3 of Proposition 7, lines 694-699.)

What is too long, or said twice, and could go?
   - The five brackets "(Used in ...)" in Section 6.
   - The upper half of the table (772-777): it repeats 343-353.
   - The plan of the second proof is told four times: 429-436, 625, 717-726, 823-828. The list at 429-436
     and the table at 717-726 are enough.
   - The meaning of the square root: 467 and again 924.
   - "The three copies on the left are there only to make H symmetric": 625 and again 795.
   - K=1450, n=20000, n=8*10^22: 788 and again 918.
   - "What we used" (321) and again 454 and 463. The second place is the right one.
   - The news about 2026: abstract, "What is new" and "Earlier work". One of the first two could go.
   - "Why five switches, and why three copies?" (714) and the question of de la Harpe (870): not needed for
     the proof; the first could be a footnote, the second should move to the end.
   - The errors-free argument comes twice (143-149 by equality, 329-335 by counting). I liked both, but if
     space is needed, the counting form could stand in the warm-up at once.

Could I explain the first proof to a friend? Yes, without errors on one sheet of paper, with the hotel drawn;
   and with errors the reason why it survives: Pythagoras, many rooms, 3/4 times 2 is more than 1.

And the second? Only the plan: weigh instead of count, take an unbeaten list, five switches cut it finer. I
   could explain the row of four pieces and the fair game. I could not explain, without the text, why the
   score has this form or how the view, its filling and F fit together.
````
