# gem-cog-1: Nobody beats everybody, because nobody beats himself (ENGINE; no minimax, no compact set, no highest label)
1. **One sentence.** If every player could be beaten, then a clever team of players would beat everybody, and so it would beat itself.
2. **Picture.** A corner of a room and a round loaf that does not reach into it: you can push a board between them.
3. **Group and finite thing.** The present ones. Only the lemma "An unbeaten list" and the word "highest label L" change.

4. **The lemma.** A *fair game*: players X, Z; numbers F(X,Z) = -F(Z,X); players can be mixed (weights q_a >= 0 with sum 1) and F is the average then.
   *Finite up to e* means: some players N_1..N_M are such that every X has an N_a with |F(X,Z) - F(N_a,Z)| <= e for ALL Z.
   **If the game is finite up to e, then some X has F(X,Z) <= e for all Z.**
   *Proof.* If F(N_a,Z) > e for all a, then Z beats everybody, so F(Z,Z) > 0. But F(Z,Z) = 0. So the points (F(N_1,Z),...,F(N_M,Z)) stay out of the corner
   "all coordinates > e" of R^M. They form a convex set. A plane between the two: weights q_a >= 0 with sum 1 and sum q_a F(N_a,Z) <= e for all Z.
   The mixture of the N_a with these weights is X. QED

   **The same with coins (for a child, no plane).** Suppose every X is beaten by more than c. |F| <= B. Give each N_a one coin. Again and again: the crowd,
   mixed in proportion to the coins, meets a challenger Z_t who beats it by more than c, and the coins of N_a are multiplied by 1 - hF(N_a,Z_t),
   h = c/(4B^2). All coins together shrink by 1 - hc in each round. So each N_a alone gets poor, and this says that on average over T rounds the
   challengers beat N_a by at least c - hB^2 - (log M)/(hT) > c/2. So the mixture of all challengers beats every N_a by more than c/2. If the game is
   finite up to c/2, it beats everybody, and itself. Contradiction. QED (used: log(1-x) >= -x - x^2 for |x| <= 1/2)

5. **Why our game is finite up to 1/20, and why d must be finite.** F(X,.) knows only the matrices A_j = sum of vv* over the v in X with label j, and
   E(X)^2. Honest labels, added up over d^2 perpendicular r: sum 2^j(v) |v|^2 <= d^2. So labels above L weigh at most d^2/2^L together. What is left is a
   bounded number of bounded coordinates. **This is the only place in the proof where d is used.** It is the marked line that story-heron asks for.
   What goes away: Sion; "compact"; "forms, diagonalize them, conversely"; the top label L, min(L, .), "the label L is rare" and all 1/500, 1/1000
   (the best-of-six lemma now gives exactly 1/4). A class of lists only has to be closed under mixing, nothing else.
   Works as it stands with gem-spring's fine mu E^2 and with story-quill's rows of three. With gem-spring: gem-cog/paper-cog.tex (lemma: lemma.tex).

6. **Walls.** 1: item 5. 2: tool only. 5, 7, 8: it is still a game, see gem-cog-2 for why it must be one. The rest as in the paper.
7. **Used in** PROOF-gem-cog.md: a full second half without any fixed point. **Missing.** A second reader. Neighbours: story-heron-2 (plane + compactness), gem-puddle-5 (Brouwer; quietness for free, but needs the compact set).
8. **Length, measured.** Lemma with proof 2230 characters against 1800, the whole paper 150 shorter. So: simpler and self-contained, NOT shorter.
