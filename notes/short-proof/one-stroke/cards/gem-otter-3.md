# Cut the cake: if the whole has few bad crumbs per cherry, one of the pieces does too. Keep cutting until the piece is one crumb.
STATUS: NO PROOF. 3 is family D of gem-frost-2, mostly shut there (C <= 1 fails for average rulers). 3b is family C, a restatement of the whole problem.
Kind FREE, gem-otter, card 3. (3b at the end is a different idea: infinitely many sweets, finitely many boxes.)

**Picture.** bad = number of cards where some rule fails. good = number of cards that the move w really moves. Not sofic means exactly:
there is c > 0 with bad >= c * good for EVERY choice of shuffles, on any number of cards. Prove it by induction on the number of cards (Fermat's descent).

**Group.** G contains <a> x G' with G' a copy of G and a of order 2. In an imitation, a cuts the cards (or the space) in two halves, G' lives on each.
Bad and good add up over the pieces, so one piece has ratio at most the old one: the ratio needs no luck and no averaging constant.

**Without errors.** N cards give N/2 cards, ..., one card, where nothing moves: good = 0. Contradiction.

**Errors.** Only one loss: the generators of G' are words, and they cross the cut a little, so bad(new) <= C * bad(old), and we need C <= 1.

**Missing.** A group in which the copy G' inside obeys its rules at least as well as G does: a rule that REPAIRS. That is what compression does for games.
**Length.** One page if there is such a rule. I do not have one.

## 3b. Infinitely many sweets, finitely many boxes
A finite group Q has finitely many elements, so among infinitely many words a_1, a_2, ... two have the same value: a_i = a_j. Suppose that from a_i = a_j
the rules give w = 1 after using rules at most C times, C the same for all i, j. Then w is within C * eps of 1 in every finite group with every invariant
distance, so G is not weakly sofic as soon as w is not 1 in G. This is all rulers at once, with no dimension and no matrix.
**Exact statement needed.** Finite R in a free group F, words a_i, w and C with: w is not in <<R>>, and for all i < j, modulo <<a_i a_j^-1>>, w is a product of at
most C conjugates of elements of R and inverses. (With t^n for all n in place of a_i a_j^-1: w has bounded area in <F | R, t^n>, uniformly in n, but w is not 1 in <F | R>.)
