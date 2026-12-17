# story-heron-7: "Twice as many" stands: a correct proof that G is not MF, half a page after "Copies are free"
Read: lead/twice-as-many.tex, against rules (r1) to (r4) and Lemma "Copies are free" of story-quill/gem.tex as of today; then the rest of gem.tex in its present state. By hand, no Lean, no LaTeX.

**Verdict on the new section: correct, for every group with (r1) to (r4).** The places I was asked to press on:
1. **The lemma for tame lists.** Holds with the same proof. The proof uses "bounded" only to replace one product of matrices by another inside gX, and |wXw* - w'Xw'*| <= 2 ||w - w'|| |X| does this for
   |X| <= 1. The steps with projections, and with the eigenvalues of Lambda_i, are exact for all lists. E(X) stays bounded, so (m E + o(1))^2 = m^2 E^2 + o(1). K, q and Lambda_i are the same as for bounded lists.
2. **Order of the choices.** K (from S and l), n, q and so the Lambda_i, then the small number of this section, then late terms, then B and Z at one such term. Nothing looks back. The room i may depend on Z.
3. **Fair.** Exact: sum |<Pu,r>|^2 + |<P'xu,r>|^2 = sum |<u,Pr>|^2 + |<u,x*P'r>|^2 <= |Pr|^2 + |P'r|^2 = |r|^2. P and P' are true projections, as the matrix of z_0 is self-adjoint with square 1. Averages of moves
   keep "fair" because they make no r longer.
4. **x on one side.** z_0(xu) = -x (z_0 u) + o(1)|u| by (r3) and c = -1. s_i(xu) = x (s_i u) + o(1)|u|, as s_i commutes with x. Both are used only up to o(1)|Z|. Right.
5. **Numbers.** z_0 moves Y by at most 1/100 + 1/100 + 1/100. PY and P'xY are off by half of this, 1.5/100, plus o(1), so 2/100 is safe. 99 - 2 = 97. 2 (0.97)^2 = 1.88 > 1.8. 1.8 x 2/3 = 1.2 > 1.
   Quiet: 2 x 1/4 = 1/2 < 1, and Z' is longer than Z.

## What must change in the text (wording, not mathematics)
1. **The commented lines must become text.** "Strong" and "tame" are used but defined only in comments. Proposal, after the lemma on models and after the paragraph "Lists":
   - "A model is *strong* if ||g^k^ - (gk)^|| -> 0 for all g, k. If c is seen when dust means ||m_j|| -> 0, there is a strong model: the projection pi has norm 0 or 1, so it is not 0 for infinitely many j. We keep
     these j and repair u_g as before, with || || in place of | |."
   - "Call a list *tame* if it is bounded, or if the model is strong and |X| <= 1. As |wXw* - w'Xw'*| <= 2 ||w - w'|| |X|, identities between moves may be used on tame lists, up to o(1), with one bound for all of them."
   - In "Copies are free" and its proof write "tame" for "bounded". Also in "a product of m elements of S moves a bounded list by at most ...".
2. **A new letter for epsilon.** The proof of "Copies are free" has its own epsilon, chosen before the Lambda_i. With the same letter the order of the choices looks circular, and it is not. Use delta in the new section.
3. **n = 4K** needs K to be a whole number. Write "let n >= 4K".
4. **The last remark** says "long lists are not bounded". Exact: "a long fair list, divided by its length, need not be bounded; it may sit just where the errors are."
5. In the section after it, "We keep the maps Lambda_1, ..., Lambda_n" is no longer right, as n has changed. "Take the maps of the lemma for this n."
6. **The abstract** says that the proof has one idea. With this section there are two proofs for MF. One sentence can join them: "In a finite world something is largest, and the hotel makes it almost twice as large. If
   errors are small only on average, nothing need be largest, but something is its own child." In both halves the step is the same: hang a lamp or not, look from an empty room.

## The rest of gem.tex in its present state
**The new child stands, too.** The switch is now between the parents, P_a(v_1 a v_2), two lists in place of four. (v_1 a v_2)* = v_2* a v_1*. Tree: (1/2) sum_a B |P_a r|^2 = (B/2) |r|^2 for each parent. End: for
a = 1 a row of three, 1/2 x 9/16; for a = x the sum over v_1 leaves a row of TWO, |v_2 v|^2, so 1/2 x 1/2. Together 17/32 as before. This is simpler than version 4, and better.
Of my five repairs from card 6 only "c commutes with all of G" is in. Still open: the list of data before the rules; the reason for (s_+ s_i)^2 = 1 from the rules; h and theta with two meanings; "n copies cost no more than one";
"New are the group and the proof".
