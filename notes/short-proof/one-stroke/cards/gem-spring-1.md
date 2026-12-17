# gem-spring-1: Copies are free, in five lines and with constant 1 (ENGINE; same length of paper, but all constants except n are gone)

1. **One sentence.** If you poke n rooms and nobody but the owner feels each poke, then one single poke of all rooms at once already contains all n
   pokes, and Pythagoras says that together they cost no more than this one.
2. **Picture.** The cats of the paper, unchanged: move k turns cat k upside down and leaves cats i != k alone; "everywhere" turns all of them.
3. **Group and finite thing.** The present group and unitary matrices. Only this lemma, the prize of the game and the choice of numbers change.

4. **The lemma, exact, no errors.** A is a group, s_i (i in I) and s_+ are elements with square 1, A^i is a subgroup that commutes with s_i and
   contains s_k for k != i and also s_+ s_i ("does nothing in room i"). A acts on a Hilbert space H by unitary maps, and b: A -> H satisfies
   b(gh) = b(g) + g b(h). P_i = projection to the vectors fixed by A^i. Then **sum_i |P_i b(s_i)|^2 <= |b(s_+)|^2.**
   *Proof.* If g^2 = 1 then 0 = b(1) = b(g) + g b(g), so g turns b(g) into its negative. If moreover g is in A^i, then P_i g = P_i, so
   P_i b(g) = P_i g b(g) = -P_i b(g), which is 0. With g = s_+ s_i this gives P_i b(s_+) = P_i b(g) + P_i g b(s_i) = P_i b(s_i) =: y_i.
   For k != i the move s_k leaves y_i alone and turns y_k over (it commutes with P_k). So y_i and y_k are perpendicular. They are all
   projections of the one vector b(s_+), so <b(s_+), y_i> = |y_i|^2 and 0 <= |b(s_+) - sum y_i|^2 = |b(s_+)|^2 - sum |y_i|^2. QED

5. **Where the errors go.** They vanish before the lemma starts. Put the disturbance into the prize of the game, with a slow number mu:
   - G is countable, so there are numbers mu -> infinity with sqrt(mu) |g^k^ - (gk)^| -> 0 for all g, k.
   - Game for ALL full symmetric honest lists: Psi(X,Z) = Phi(X,Z) - mu E(Z)^2 + mu E(X)^2. Still fair, still linear in the forms, so there is
     an unbeaten X: Phi(X,Z) <= mu E(Z)^2 - mu E(X)^2 for all Z. The list {1} gives mu E(X)^2 <= 1. "Quiet" and lambda are gone.
   - b(g) = sqrt(mu) (gX - X) satisfies |b(s)| <= 1 and b(gh) = b(g) + g b(h) + o(1). Pass to a subsequence where all <b(g),b(h)> converge: the
     limits are inner products in a Hilbert space on which A acts exactly. The lemma applies there. All of A leaves X in place up to o(1).
   - The shortest vector of the closed convex hull of {g v : g in A^i} is P_i v. So one finite average L_i of moves in A^i has L_i b(s_i) as
     near to P_i b(s_i) as we like, for all eight s. Nothing about the rate is needed.
   - The rooms then give V with mu E(V)^2 <= (36/n)(K+1) + o(1), K = 8 l^2, where l bounds the lengths of the eight s_+.
   Gone: M_i^q, epsilon, gamma, q, C, lambda, 10^-5, "The numbers", "quiet", and b_infinity in the hotel (b_+ is enough). Left: n.
   The whole paper with these changes: gem-spring/paper-spring.tex (new middle part alone: mid.tex; the old text is untouched elsewhere).

6. **Walls.** 1: the lemma is true in infinite dimension too; d finite is used only in "there is an unbeaten list". 2: the lemma holds in every
   group, good ones too; it is a tool, not the contradiction. 3, 4: not used. 5: mu weighs averages, a bad corner is allowed. 6: mu is chosen
   after the model, n depends only on l, every step uses finitely many moves. 7: only one step. 8: unchanged, it is the game. 9: matrices. 10: no.
   **The least price.** The constant 1 is best: (Z/2)^n on R^n, b(s_i) = e_i, b(s_+) = (1,...,1), both sides are n. And "everywhere" cannot be
   dropped: in the lamplighter group with b(s_i) = e_i, b(shift) = 0 the generators cost 1 and n rooms cost n. What one really needs is a move
   that agrees with s in n rooms and is a product of o(sqrt n) generators.

7. **Missing.** Nothing that I know of. Not yet read by a BREAK agent.
8. **Length, measured.** Old lemma + "The numbers": 3500 characters. New: 2200, plus 1250 for mu and the limit. The entire paper is as long as before
   (29100 characters without pictures). So this makes the proof simpler, NOT shorter. Bronze needs another idea for labels and patterns.
