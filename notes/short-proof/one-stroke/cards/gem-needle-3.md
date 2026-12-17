# gem-needle-3: The unchanged cup stands, and with "best of four" the whole proof has ONE number (BREAK report on gem-puddle-5, and a combination)
**Overtaken:** PROOF-gem-piston.md has the same fixed point and only two switches (report: gem-needle-5). The verdict and the trap below still hold.

**Verdict on gem-puddle-5 (Brouwer in place of the minimax theorem): I find no error.** It is right as a change to PAPER.tex. What I checked:
- *T is a map of forms.* The forms of V+ depend only on the forms of X: each member is linear in each of its factors, the factors are independent copies, the
  label depends only on the labels, D is linear in the forms of V, and the root is continuous. The label -7 is free for y, since labels of V are >= -6.
- *T maps Q into Q for every X in Q,* quiet or not: "honest" and "full" never use E. True, line by line.
- *E(X) = o(1).* Copies are free is uniform over all bounded lists, and Lambda_1..n are chosen before the term of the model. So
  E(X)^2 = E(V+)^2 <= 129 (36K/n) E(X)^2 + o(1), and 129 * 36 / 10^4 < 1/2.
- *Phi(X,X) = 0* by the mirror, and Phi depends only on forms, so Phi(X,V+) = 0 against Phi(X,V+) > 0.

**A trap when two good cards are combined.** gem-spring-1 chooses its averages L_i AFTER X (from the limit of the disturbances of X). In gem-puddle-5 the map T needs them
BEFORE X, since X is the fixed point of T. So the short lemma of gem-spring-1 cannot simply be put into gem-puddle-5; there one needs averages that serve for
all lists at once, as the powers M_i^q of the paper do. (gem-spring-1 itself has the right order. I read its lemma and its item 5 and found no error; I have
not read paper-spring.tex.)

**The combination: gem-puddle-5 + gem-needle-2.** All of "The numbers", "quiet", lambda, C, 10^-5 and 10^9 go. One choice is left: n >= 10^4 K, where K >= 16.
1. T uses H(Y) = YY x_I YY with three switches. X = T(X) gives E(X)^2 <= 129 (16K/n) E(X)^2 + o(1), so E(X) = o(1).
2. So Lambda_i and the three checks move X by o(1), and |H_i - H| <= 4 sqrt(2/n) + o(1) < 0.015 at late terms.
3. 0 = Phi(X,X) = Phi(X,V+) >= 1/6 - 1/500 - 2(0.015) - eta - |y|^2, where eta = 2^-7 and |y|^2 <= 1 - (1-eta)(0.985)^2 < 0.038.
   The right side is > 0.08. Contradiction.

**Missing.** One text with both changes, then a fresh reader for it. I checked the parts, not a finished text.
**Length.** My guess: 7 to 7.5 pages instead of 9. Not bronze: the hotel, copies are free, the labels and the three checks stay.
