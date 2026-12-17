# story-quill-1: Three in a row are enough (the lists need four copies and three switches, not six copies and four switches)
1. IDEA. Three children stand in a row; the one at the end is taller than both others in at most 5 of 12 rows, because the row can be read backwards and
   because the middle one is the tallest (or as tall) in at least 1 of 6 rows. (The present paper uses rows of four, bound 3/8.)
2. PICTURE. A row of three children, and the same row seen from behind.
3. GROUP AND FINITE THING. The present ones. Only the lemma "One higher than the best of six wins" and the list H change:
   H(Y) = mixture of the 8 lists Y Y x_I Y Y, I inside {1,2,3}; label = min(L, 1 + the best of the four labels).
   Honest: 2 x 4 = 8 = number of patterns (before: 2 x 6 = 12 < 16).

4. **The lemma, exact.** Y full, symmetric, honest (words as in PAPER.tex). Draw a row a1,a2,a3 from Y with probability |a1 a2 a3|^2. Then
   P( j(a3) > j(a1) and j(a3) > j(a2) ) <= 5/12. So a member of H beats a member of Y with probability >= 7/12 - 1/1000, and the game pays >= 1/6 - 1/500.
   *Proof.* Call the probability m. Reading backwards (a3*,a2*,a1*) shows P( a1 higher than a2 and a3 ) = m, too. Both events exclude
   F: j(a2) >= j(a1), j(a2) >= j(a3), and each other. So 2m + P(F) <= 1, and we need P(F) >= 1/6.
   Let A_j = sum of b*b over the b in Y with label <= j; as Y is symmetric, this is also the sum of the bb*. Let B_j = A_j - A_(j-1) (label = j),
   C_j = 1 - A_j. Then 0 <= A_j <= 1, the C_j go down from 1 to 0, B_j = C_(j-1) - C_j. Adding up over a1 and a3,
      P(F) = sum over a in Y of tau(a* A a A),  A = A_(j(a)).
   From 0 <= |Aa + aA - a|^2:   tau(a* A a A) >= <a,Aa> + <a,aA> - ( |a|^2 + |Aa|^2 + |aA|^2 )/2.
   Add up over the a with label j: the right side gives tau( B_j (2A_j - A_j^2) ) - tau(B_j)/2 = tau(B_j)/2 - tau(B_j C_j^2).
   Add up over j: sum tau(B_j) = 1, so P(F) >= 1/2 - sum_j tau( (C_(j-1) - C_j) C_j^2 ).
   For positive P, Q: 3 tau(P Q^2) <= tau(P^3) + 2 tau(Q^3) (write both in their eigenbases; for numbers it is 3pq^2 <= p^3 + 2q^3).
   So 3 tau( (C_(j-1) - C_j) C_j^2 ) <= tau(C_(j-1)^3) - tau(C_j^3), and the sum over j is at most 1/3. P(F) >= 1/2 - 1/3 = 1/6. QED
   *Why not two in a row?* Then the bound is 1/2, reached when no ties occur, and the game pays nothing.

5. ERRORS. As in the paper, with smaller numbers: four factors in place of six, three checks in place of four. E(V)^2 <= (16/n) sum E_i^2.
   Final sum with the paper's numbers: 1/6 - 1/500 - 1/50 - 1/25 > 0.
6. WALLS. 1: d is used only in "there is an unbeaten list". The others as in the paper; this card changes nothing there.
7. MISSING. Nothing in the lemma; not read by anybody else yet. It is a trade: shorter rooms section, but the lemma needs the cube trick
   instead of tau(R^2) >= tau(R)^2. Is there a one-line reason for "the middle one is highest in at least a fixed share of the rows"?
8. LENGTH. The lemma stays at about half a page; H, the checks and the numbers get a little shorter. Not a new gem, a smaller stone in the old one.
