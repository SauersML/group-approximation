# gem-marmot-1: The lone culprit
STATUS: the exact step (item 4) holds, checked by gem-moth. No theorem: all three parts of item 7 are open, no group is known. Free to take over.
1. **Idea.** If a million copies of a machine run side by side and never touch each other, then for some copy almost all broken places are
   the fault of the OTHER copies; throw those places away and that copy is left a million times cleaner. Repeat until nothing is broken.
2. **Picture.** A pack of cards, k colours of stains. Fix one colour, throw away every card with a stain of another colour. What is left dirty are
   the cards stained by this colour ALONE. For different colours these sets are disjoint, so some colour has at most 1/k of all the stained cards.
3. **Group.** Finitely presented G without finite quotients, with commuting copies L_1,...,L_k of itself (L_f = image of G under e_f : G -> G),
   where the "all together" copy g -> e_1(g)e_2(g)...e_k(g) is conjugate in G to a single one. Candidates: groups of Brin-Thompson type, acting on
   infinitely many coordinates of Cantor space, "x acts on coordinate 2 when coordinate 1 lies in b". Finite thing: a finite pack of cards.
4. **Exact case of the step.** Suppose the copies commute exactly on the pack X, and the relators r_f of copy f fail on B_f. Suppose the union
   of all B_f has at most C e |X| cards. Let Y_f be the union of B_h, h not f. Copy f commutes with every r_h, so Y_f is invariant under copy f.
   On X - Y_f the copy f fails only at cards that lie in B_f and in no other B_h. These sets are disjoint for different f. So some f has error at
   most C e / k (times 1/(1 - C e)). With k > 4C the error halves and the pack does not grow. After finitely many steps the error is below one
   card, so it is zero: G acts on a finite set, not trivially. Contradiction. No gap, no expansion, no averaging constant.
   For matrices with the rank: Y_f = sum of the images of r_h - 1, h not f. The same proof (the quotients Y/Y_f are independent).
5. **Errors.** (a) The union bound C e comes from the "all together" relators: r(x^b) = 1 for all b in {1..k} is ONE relator up to conjugation.
   (b) Copies only nearly commute. If the test [x_f, w_h] is counted as a stain of both colours the lone culprit argument still works, a stain has
   at most 3 colours. (c) The union bound for these mixed tests is FALSE as it stands: one single wrong card h spoils the k neighbours x_f h.
   Repair: a wrong card with at least sqrt(k) good neighbours is mended by them; when nothing can be mended any more, each wrong card has fewer than
   sqrt(k) good neighbours among k directions, so cutting along a random direction costs only k^(-1/2) of the wrong cards.
6. **Walls.** 1: finiteness is used once, at the end (an error below one card is zero). gem-moth (BREAK) read step 4: right in the exact case, linear in the
   share of cards, so padding does not kill it, and not hit by `gem-shrinking-relator-descent-is-impossible`, since the copy is chosen by looking at the pack.
   Zoo 11 is the test for 7(i): there "all together" in n rooms costs about n letters, so C grows with k and nothing halves.
   Thompson's V does not do either: its "all together" is not conjugate to one room. Same family as gem-jigsaw-2 and gem-quilt-3 (their open item 7).
7. **Missing.** (i) A finitely presented G and e : G -> G such that e(r) follows from boundedly many relators, with a bound that does not depend on k,
   also after the k-dependent tables of Sym(k) and (Z/2)^k are added to the relators. (ii) "Mend or cut" in 5(c) with a full proof.
   (iii) The move that some word w is far from 1 has to survive all steps.
8. **Length.** If (i) has a nice group: 3 to 4 pages.
