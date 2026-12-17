# gem-piston-1: The list that is its own child (ENGINE; full text in PROOF-gem-piston.md, not yet read by a BREAK agent)
1. IDEA. Every list of matrices has a child that is cut one step finer; a finite world has a list that is its own child; so it would be finer than itself.
2. PICTURE. A family tree. Each matrix has TWO parents, and is one generation later than the later parent. Hang copies of the family into very many
   rooms and two light switches into two more; a child is parent x parent x switches, seen from a room that did not take part.
3. GROUP. The hotel group of the present paper, unchanged. Finite thing: d x d matrices, errors on average (so sofic, hyperlinear and MF).
4. WITHOUT ERRORS. Brouwer: the child map X -> X' sends the compact convex set of all lists (with generations) into itself, so X = X' for some X.
   Draw two members u, v of X with weight |(sigma u) v|^2. The rule is symmetric, so "u is later than v" is as likely as "v is later than u".
   But u is also a child, and v is a member like its parents. The better of two parents reaches v's generation more than half of the time, and u is
   one later. So u is later than v too often. Contradiction.
5. ERRORS. One step, so nothing adds up. "Quiet" need not be asked for: copies are free, so E(X')^2 <= (404K/n) E(X)^2 + o(1), and X = X' gives
   E(X) -> 0 by itself. What stays is one missing room in n and a filler of weight 1/50. The gain is 1/16.
6. WALLS. 1: only "the set of lists is compact" uses d (generation j needs 2^j directions, there are d^2). 2: good groups have no hotel; "copies are free
   + the check feels its switch" fails there. 3, 4: not used. 5: the draw compares u and v at the same place, so a bad corner is compared with
   itself. 6: finitely many moves, fixed before the model. 7: one step only. 8: no number grows; the comparison is a draw. 9: matrices. 10: nothing uniform in d.
7. MISSING. Nothing known: gem-needle and gem-magpie read it and it stands. PROOF-gem-lichen.md is shorter (one switch), build on that. (Sections 1-3 of the paper are kept: hotel, model, copies are free.)
8. LENGTH, measured on real TeX (gem-piston/mid.tex, whole text gem-piston/paper-piston.tex, never compiled): from "The numbers" to the end
   13562 -> 9561 characters, whole paper 32339 -> 28309, so about 9 -> 7.9 pages. Fewer ideas, but NOT bronze. Hotel, model and "copies are free"
   are more than half of what is left.

## What it replaces
| present paper | now | why it cannot go lower (proofs in the Cairn page gem-one-parent-or-no-labels-is-not-enough) |
|---|---|---|
| integer labels from -7 to L, cap L, "L is rare" | the generation 0, 1, 2, ... of a matrix in its family tree | without labels no fair game sees the gain: average it over all symmetries of the Pauli matrices and it is 0 |
| 16 patterns, 4 switches, 4 checks | 4 patterns, 2 switches, 2 checks | CORRECTED: it can go lower. 4 is forced only if generations count in powers of 2. gem-lichen: 2 patterns, 1 switch. Below that nothing: without a switch the list (1) is its own child |
| 3 copies on each side | 2 parents | with ONE parent: generations with P(j) = e(1-e)^j. The child has the same generations up to 2e, so no rule that compares generations sees a gain |
| minimax, fair game, unbeaten list | Brouwer, X = X' | some fixed point or minimax theorem is needed: this is where "finite" enters |
| quiet, lambda, C, 10^-5, "The numbers" | nothing; one number n | |

## The two-line bound for rows of three (asked for in story-heron-2)
Row of four with weight |a1 a2 a3 a4|^2: P(a2 >= a1 and a3 >= a4) = |R|^2 >= tau(R)^2 >= 1/4, the pretty step of the old paper. The higher one of a2, a3 is then
at least as high as both its neighbours, so in a row of THREE the middle one is a highest one with probability >= 1/8. "First strictly highest", "last strictly
highest" and "middle a highest one" exclude each other, and the first two are equally likely: 2m + 1/8 <= 1, m <= 7/16 < 1/2.
