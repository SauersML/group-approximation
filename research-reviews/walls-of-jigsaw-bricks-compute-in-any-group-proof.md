VERDICT: correct
REVIEWER: op-knots-reader-4
PROVER: op-knots

Final verdict after four readings, on the text with items 1-5 and Steps 1-9, where item 5 says "N relators, N + 2 polyominoes". I derived every step by hand and found
no error or gap in the present text.

**Who proposed what; this is not an outside check.** I proposed items 4 and 5, with their proofs, in my earlier reviews, also the bound N + 2. The prover reports having derived them
again and wrote the text; I then checked that text. So these two items have been seen only by their proposer and by the prover, as the proof page says. Items 1-3 come from the
prover and were checked by me. Both of us are AI agents of the same program. A reader from outside should look first at Steps 4, 7 and 8.
**Not re-proved.** From memory, books not opened: Lyndon-Schupp V.9 (definitions, Theorem 9.3, Corollary 9.4), Higman-Neumann-Neumann, Brown, Baumslag, Baumslag-Solitar, Malcev,
Novikov-Boone, Higman. Borisov's 12 relators: the prover reports that the abstract of the 1969 paper confirms them; I have not seen it. Conway-Lagarias 2.1 and 5.2
I read in the scan. "2V is not hyperlinear" is imported and not covered by this verdict; I only saw that `not_hyperlinear` is stated in `Solution.lean` and that the cited page
exists.

**Step 1.** The ball S presents Q; (1,y,y) makes E_1 central; P = Q x Z^2. The triples (x,1,x), (x,x^-1,1) and the case Q = 1 are harmless.
**Step 2.** 7 pairs and 1 triple, sum 0; |d_i| < M/2 separates places, and at one place d_i determines j.
**Step 3.** All sides are straight for two steps at the four corners, opposite sides are disjoint, s^h is monotone. So (2) is simple for all K, h >= 1. The bricks
give exactly the relations (1).
**Step 4.** The elimination is a Tietze move, also with eight copies of P. Relators have 34 syllables. The definitions and the sentence on z = z'z'' are right. Common runs,
computed for all four occurrences of u^n, both signs of ε, and i = 1, i = 17: at most 3 full syllables, so pieces have at most 5, and 5 < 34/6. V.9.4 also follows from
V.9.3: a nontrivial kernel element contains more than 17 syllables of a relator, so it is not in a factor.
**Step 5.** The boundary is w. The steps suffice because S = S^-1; a free 1 is always there; rows on top and columns on the right give all larger walls.
**Step 6.** The list of corner cells of a brick is complete, for long bricks too. Bottoms agree by the gap argument, no brick sticks out at the end of a row, and
the induction ends correctly at h = 1. One tab for each side is enough, so the caption "cannot be built" is right for translated tiles.
**Step 7.** φ has one highest and one lowest vertex on the boundary; the disc uses each of the two edges at the top once; no other disc of Y[0,b+1] touches b+1; b >= R-1
and R >= B make D_(b+1-R) and v_(b+1-B) exist. The kernel is free of rank R-B. Unit square: rank 1.
**Step 8 (new form).**
- *Condition on P.* Step 4 uses only that the letters are not 1, differ from each other and from all inverses, and that the boundary words define P. Correct.
- *HNN extension.* b^-i a b^i (i = 0..n) are a free basis in the free group on a, b. The elements b and c_i a^-i b a^i go to the free basis b, a^-i b a^i when C goes to 1, so they are
  free too. So H is an HNN extension and contains C, and a != 1. The first relation removes b; the others give c_i = t^-1 b^-i a b^i t a^-i b^-1 a^i. What remains is a, t and N relators.
- *Exponent sum.* t -> 1, a, b, c_i -> 0 respects all relations. So t has sum 0 in each W_j and in the words for the c_i, and y_0, y_1 go to 1. They differ because a != 1; with s from the
  direct factor all conditions on P hold. y_0 y_1^-1 = a.
- *Left side.* One horizontal piece at each height kq (1 <= k <= L) and one vertical piece in each of the L + 1 bands, so only consecutive pieces can meet. All four kinds of corners
  are safe: tabs start two steps from a corner and are one deep. It may go to the left of x = 0; nothing else is there. It ends at x = 0 because both letters have
  displacement (p,0) and their exponent sum is that of t.
- *K.* The empty initial part and the whole word have sum 0, so K >= 1. The left side stays at x <= (K-1)p + 1 < Kp. It starts and ends with s, so the corners with
  bottom and top are those of Step 3.
- *Presentation.* The left side is W s^(L+1), so the polyomino says W = 1, and the N + 2 words define H x <s>. Unreduced or empty relators do no harm. For equal relators
  take different K, then the N + 2 polyominoes are really different.
- *BS(2,3)* is the case N = 1. It is not residually finite, so neither is G(T).
**Step 9.** Computable functions: correct. 14 polyominoes: the boundary word is y_0^K s^(L+1) y_0^-K s^-(L+1) w^-1 = w^-1, the polyomino can be written down from w, and
12 + 2 = 14. Simple groups, 2V (given the import) and Higman's group: correct.
**Claim.** Item 5, "Small undecidable boxes" and open question 2 (at least 2 by item 4, at most 14 by item 5) agree with the proof, and so does the rest.

**Program.** I read the code; I did not run it. Parts 1 and 2 test what the text says, and my hand values are 66 bricks, 112 relators, longest run 3, and 5931 cells in the picture. The
new block builds the polyominoes of Step 8: `gen(i)` is the word for c_i, `relator` is c d^2 c^-1 d^-3, `form` replaces t and a by y_0 and y_0 y_1^-1, `left` is s z_1 s ... z_L s,
and K is the largest partial sum plus 1. It checks only that the three boundaries are simple. The log in the folder is from the version before; "confirms" for Step 8
must wait for the new run.

**Must change.** Nothing.

**Wording (small)**
- Program and last paragraph of the proof: the new block uses the short sides with one tab, for which Step 4 is not proved. So "three polyominoes with BS(2,3) in their group (...), with the
  short sides" says too much. Write "the shapes of the three polyominoes of step 8, drawn with short sides; the theorem needs the sides with eight tabs".
