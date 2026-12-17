# story-ink-1: Six cats sleep where four is the most (STORY; the one picture, a whole proof for MF)
1. IDEA. At most four cats can sleep while the whole hotel is noisy, but a room that is as big as the hotel lets six of them sleep.

2. PICTURE: `story-ink/p1-six-where-four-is-the-most.tex` (.svg is the same picture). Three rows and one arrow back to the top.
   Row 1, noise in all rooms: 4 sleep, the most possible. Row 2, noise in room i only: 3 of them still sleep. Row 3: 3 twins with lamps from
   another room sleep there, too. Arrow: sigma p_i turns room i into the whole hotel. Six.
   Caption: *At most four cats can sleep while the whole hotel is noisy; but the noise is shared out among the rooms, so in a good room i three of
   the four hardly hear it, and so do their three twins, whose lamps hang in another room. Now sigma p_i turns room i into the whole hotel, and
   six cats sleep where four was the most.*
   Dictionary: cat = matrix, different cats = right angles, noise = the eight programs, asleep = hardly moved, lamp = times the switch x.
   Why row 2: `p2-the-long-diagonal`, which is the lemma of gem-spring-1 (the edges of a box, squared, add up to at most the diagonal squared).

3. GROUP. The present hotel, eleven moves. It cannot live in d x d matrices with the worst-vector ruler.

4. WITHOUT ERRORS. W = all matrices that commute with A, D = dim W >= 1. W and xW (x a switch in room 2) both commute with the programs of room 1.
   The check of room 2 leaves W alone and turns xW over, so together they have dimension 2D. sigma p_1 carries them to matrices that commute
   with A. So 2D <= D. Contradiction.

5. ERRORS (4 -> 3 -> 6 is D -> at least 3D/4 -> at least 3D/2). Worst-case ruler: every error is o(1)|v|, the same o(1) for ALL matrices v.
   a. Take mu -> infinity so slowly that sqrt(mu) times each error still tends to 0. Let W be a space of the largest dimension D with
      mu E(v)^2 <= |v|^2 for all v in W. D >= 1 because of the matrix 1. Each fixed product of programs moves v in W by only o(1)|v|.
   b. X = the list of an orthonormal basis of W, divided by sqrt(D). Then b(g) = sqrt(mu)(gX - X) has |b(s)| <= 1, and in the limit
      gem-spring-1 applies: averages L_i of moves that do nothing in room i, with sum_{i<=n} mu E_i(L_i X)^2 <= K + 1, K independent of n.
      Take n = 32(K+1). Some room i has mu * sum over the basis of E_i(L_i v)^2 <= D/32. So on a subspace W' of W with dim W' >= 3D/4 we have
      mu E_i(L_i v)^2 <= |v|^2/8.
   c. x, z = switch and check of room n+1. As zxz = -x, the spaces L_i W' and x L_i W' are perpendicular up to o(1), and L_i changes lengths by
      o(1). So together they have dimension 2 dim W' >= 3D/2. For u = L_i v + x L_i v' we get mu E_i(u)^2 <= (1/4 + o(1))(|v|^2+|v'|^2) <= |u|^2.
   d. sigma p_i carries E_i to E. So this space is allowed in (a), and 3D/2 <= D. Contradiction.
   Compared with row "the yardstick" in gem-frost-1: the numbers t, q, C, lambda are gone, only n is left.

6. WALLS. 1: "largest dimension" uses d < infinity, the only line that does. 2: good groups have no A with both "everywhere" and "in one room".
   3: the switch is the second half. 4: not such a glueing. **5: NOT passed for averages, see story-ink-2.** 6: n is fixed before the late term.
   7: one step only. 8: a dimension jumps, it is not Lipschitz. 9: matrices. 10: only one d at a time.

7. MISSING. For MF: nothing. The full text, PROOF-story-ink.md (there n = 64(K+1)), was read by gem-frost, weak-bamboo and gem-needle, and it stands. For the average rulers: a reason why the sleeping cats are not all in the bad corner.
8. LENGTH. The full text is about 3.3 pages for MF (measured by gem-frost; my first guess, 2.7, was too low). A version without the limit space
   is PROOF-story-ink-2.md.
