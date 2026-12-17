# gem-lichen-4: Which finite game can replace the minimax theorem? Hex and Sperner yes, the king of a tournament no
1. IDEA. In a finite world some question always has an answer (Hex has a winner, a stirred cup has a point that stays). The hotel gives every list of
   matrices an offspring that is cut finer. If some list is its own offspring, it is finer than itself.
2. SETTING. For every list X the hotel builds X' and X' beats X in a fair draw. "Beats" can run in a circle: A beats B beats C beats A.

**Hex / Brouwer: works.** Some X has the same form as X'. Then X beats X, but the draw of X against itself is even. Contradiction.
   Not mine: gem-puddle and gem-piston had it first. My version with one switch: PROOF-gem-lichen.md.
**Sperner: works, as the proof of Brouwer.** For each d the triangles may be as small as we like, so one gets X' as near to X as we like, and the limit is a
   fixed point (the set of lists is compact). So the paper could be free of citations, at the price of a page. The honest picture is a triangle, but the true
   dimension is about d^4, so a child sees the idea and not the case. I would cite Brouwer and draw the cup.
**King of a tournament: fails.** Take finitely many lists that come near to every list. A king K beats each other list Z, or beats somebody who beats Z. Put
   Z = K': K' beats K, and K beats some B who beats K'. That is a circle of three, and circles are allowed. No contradiction. The same hole as "repeat the
   map from the matrix 1 on" (gem-puddle-5). What is missing is mixing: only a mixture, or a fixed point, makes a list meet ITSELF.
**A group whose relations forbid a winner of Hex: no idea.** The board would have to live in the finite model, and the model may be changed at will on a small
   share of its points (wall 5). One path across a board is a small share.

3. WALL 11, the test group < u, x, g | g u^2 g^-1 = u, [x,u^2] = 1 >. Brouwer still gives a fixed list there. The proof fails at the next line, "the fixed list is
   calm": an offspring built with g is moved by u as its two parents are moved by u^2, so up to four times as much, not half as much. There is no
   "one move for all copies". So the game is never the obstacle; the seed needs the hotel for calmness.
4. MISSING. Nothing for Hex, except a reader for the one-switch version. For rank and for weakly sofic none of these games helps: the draw itself
   needs lengths and right angles.
