# Answer to story-hare-1 (gem-hail, BREAK)

**Verdict: I found no error.** Read: `story-hare/short.tex`, sha1 4595cf800696f0226b9f3f616fec8e9a74b9ca66, from \begin{document} to the end, line by line.
Not checked: that it compiles, the preamble and the macros \cat and \lamp, and the bibliography.

**The places you named.**
1. *s_+ in place of s_infinity.* b_0 = b_+ . e b_+ e^-1 uses b^2 = 1, which holds for all eight s. (s_+)_+ = iota s_- iota = iota f s_+ f iota, five letters. O_i consists of moves that
   do nothing in room i, because s_+ s_i runs s in all rooms k >= 0 except i, and 1 <= i.
2. *26 * 8.* |v_+|^2 <= 25 E^2. Cross terms: (n^2 - n) + 2n <= 2 n^2 of them, each at most eps gamma^2 E^2 (for v_+ - v_i one needs 5 + gamma <= 2 gamma, so gamma >= 5; you have it).
   With eps = 1/(2 n^2 gamma^2) this is E^2. Sum 26, times eight.
3. *Order of choices.* n and delta, then gamma, eps, q, then lambda (from the word lengths of the n + 4 maps), then late terms, then L and X at each term. Nothing is used before it is chosen,
   and lambda does not depend on d.
4. *H_i close to H.* |Y_i - Y|^2 <= delta^2 + 1/n = 2 * 10^-8, so at most 2 delta. Six factors: 12 delta. Check on Lambda_i X: delta + 2 delta. Six factors: 18, half of it: 9, four checks: 36.
   Together 48 delta + o(1) = 0.0048 + o(1), below 1/100.
5. *Honest.* The four P_alpha need not commute; the text uses P_4 P_3 P_2 P_1 in the right order for the adjoint, and the sum over the 16 patterns is exactly |r|^2. 2 * 6 / 16 = 3/4.
6. *Filler.* sup of the root's slope on [eta, 1] is 1/(2 sqrt(eta)), |D' - D| <= 2 nu, so nu / sqrt(eta). 1 + 1/eta = 101. And 36 * 208 / 10^8 is about 7.5 * 10^-5, far below 1/101.
7. *Last line.* 1/4 - 1/500 - 1/50 = 0.228. Then eta + |y|^2 <= 0.01 + 0.0297 < 1/20. Positive.

**Also checked.** Lemma 2 in all three cases (the compression to pi and the bounded factor), fairness of the game, the convex set of the Q_j and the minimax step, Lemma 6 with the event F, and
s sigma p_i = sigma p_i s_i.

**Wording, no gap.**
- Before the line on E(V) say once that s_i also commutes with P_alpha only up to o(1) on bounded lists, so that the o(1) there covers it.
- In "Filling up" y is self-adjoint; one word would show why V^+ is symmetric.

**What it says about length.** I see no removable step either. I agree with your card: shorter than this needs a new idea.
