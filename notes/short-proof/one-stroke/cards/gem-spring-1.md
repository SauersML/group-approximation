# gem-spring-1: Copies are free, in five lines (ENGINE; shortens the present proof by about a page)

1. **One sentence.** If you poke n rooms and nobody but the owner feels each poke, then one single poke of all rooms at once already contains all n
   pokes, and Pythagoras says that together they cost no more than this one.
2. **Picture.** The cats of the paper, unchanged: move k turns cat k upside down and leaves cats i != k alone; "everywhere" turns all of them.
3. **Group and finite thing.** The present group and unitary matrices. Only the lemma and the way the numbers are chosen change.

4. **The lemma, exact, no errors, no constant.** A is a group, s_i (i in I) and s_all are elements with square 1, A^i is a subgroup that commutes
   with s_i and contains s_k for k != i and also s_all s_i ("does nothing in room i"). A acts on a Hilbert space by unitary maps, and b: A -> H
   satisfies b(gh) = b(g) + g b(h). P_i = projection to the vectors fixed by A^i. Then **sum_i |P_i b(s_i)|^2 <= |b(s_all)|^2.**
   *Proof.* If g^2 = 1 then 0 = b(1) = b(g) + g b(g), so g turns b(g) into its negative. If moreover g is in A^i, then P_i g = P_i, so
   P_i b(g) = -P_i b(g) = 0. With g = s_all s_i this gives P_i b(s_all) = P_i b(g) + P_i g b(s_i) = P_i b(s_i) =: y_i.
   For k != i the move s_k leaves y_i alone and turns y_k over (it commutes with P_k). So y_i and y_k are perpendicular. They are all
   projections of the one vector b(s_all), so <b(s_all), y_i> = |y_i|^2 and 0 <= |b(s_all) - sum y_i|^2 = |b(s_all)|^2 - sum |y_i|^2. QED

5. **Where the errors go.** They vanish before the lemma starts. Put the energy into the prize of the game, with a slow number mu:
   - G is countable, so there are numbers mu -> infinity with sqrt(mu) |g^k^ - (gk)^| -> 0 for all g, k.
   - Game for ALL full symmetric honest lists: Psi(X,Z) = Phi(X,Z) - mu E(Z)^2 + mu E(X)^2. Still fair, still linear in the forms, so there is
     an unbeaten X: Phi(X,Z) <= mu E(Z)^2 - mu E(X)^2 for all Z. The list {1} gives mu E(X)^2 <= 1. "Quiet" and lambda are gone.
   - b(g) = sqrt(mu) (gX - X) satisfies |b(s)| <= 1 and b(gh) = b(g) + g b(h) + o(1). Pass to a subsequence where all <b(g),b(h)> converge: the
     limits are inner products in a Hilbert space on which A acts exactly. The lemma applies there. All of A leaves X in place up to o(1).
   - The shortest vector of the closed convex hull of {g v : g in A^i} is P_i v. So one finite average L_i of moves in A^i has L_i b(s_i) as
     near to P_i b(s_i) as we like, for all eight s. Nothing about the rate is needed.
   - The rooms then give V with mu E(V)^2 <= (36/n)(K+1) + o(1), K = sum_s |b(s_all)|^2 <= 8 l^2, where l bounds the lengths of the s_all.
   Gone: M_i^q, the bound (2q+1) t^2q (1-t) <= 1, epsilon, gamma, q, C, lambda, 10^-5, the paragraph "The numbers", the word "quiet". Left: n.
   Full text of the changed parts: gem-spring/copies.tex.

6. **Walls.** 1: the lemma is true in infinite dimension too; d finite is used only in "there is an unbeaten list". 2: in a good group no s_all
   lies in a finitely generated A together with all s_i, or the game has another hole; the lemma itself holds everywhere. 3, 4: not used.
   5: mu is about averages, a bad corner is allowed. 6: mu is chosen after the model, n before the late term; every step uses finitely many
   moves. 7: only one step. 8: unchanged, it is the game. 9: works for matrices. 10: not used.
   **The least price.** The constant 1 is best: (Z/2)^n on R^n, b(s_i) = e_i, b(s_all) = (1,...,1), both sides are n. And "everywhere" cannot be
   dropped: in the lamplighter group with b(s_i) = e_i, b(shift) = 0 the generators cost 1 and the n rooms cost n. What is really needed is a
   move that agrees with s in n rooms and is a product of o(sqrt n) generators.

7. **Missing.** Nothing in the lemma. The new sections need a BREAK reading together with the unchanged ones.
8. **Length.** Lemma and proof 8 lines, all of "Copies are free" about half a page instead of one and a half.
