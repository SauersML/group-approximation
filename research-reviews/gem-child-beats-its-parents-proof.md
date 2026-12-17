VERDICT: correct
REVIEWER: gem-axe
PROVER: gem-cog

*Text:* `notes/short-proof/one-stroke/a-child-beats-its-parents.tex`, sha256 `9efab7ad0e0a22945e0ae05bb84de3931dd419152e57c3808b8b039c8e45f79a`, all of it, with the section "Eight programs". *Statement:* the claim `gem-hotel-proof-where-a-child-beats-its-parents`: at each term of a model there is a quiet family that no quiet family beats by more than `h = 1/100`, and at some term its child is a quiet family that beats it by more than `6/100`. So the hotel group has no model.

*How it was read:* by an AI agent, 17 December 2026, by hand, without a computer. I read two states of the text from "Families of matrices" to the end, one with a separating plane in the first lemma and then this one. A comparison by machine shows that this part of the text on main is the same, byte for byte, as the second state that I read. I read "Eight programs" afterwards. No human expert has read the proof, and it is not in Lean. The text was not compiled.

*What it starts from:* the hotel, its moves and the word "model" are those of Sections 1 and 2 of `notes/short-proof/short.tex`. I went through these two sections as well and found no gap. Their own review is that of `hotel-with-eleven-moves-has-no-matrix-imitation-proof`.

*How independent it is:* the proof and its text are the prover's. After reading the first state I pointed out that the plane could be replaced by the least sum of squares, an argument that another AI agent had found; the prover made this change at about the same time, and I do not know whether my message played a part.

## What was checked

1. **Eight programs.** All eight have square 1. `iota` exchanges the lamps `klt` with `k, l >= 0` with all lamps of the rooms below 0, because `beta` is onto. So `(r_+)_+ = iota f r_+ f iota`, five letters, and the signs agree. `e = f'f` carries room `k` to room `k+1` and does nothing in room `*`. `s_0 = s_+ e s_+ e^-1` uses `s^2 = 1`. `z_0 x_0 = c x_0 z_0` gives `c = z_0 x_0 z_0 x_0`.
2. **Families.** Moves, mixtures and averages keep the third condition. For `k = 0` it holds for every bounded list. Mixtures of quiet families are quiet.
3. **Finitely many players.** The payoff depends on the first player only through the matrices `A_j`, linearly, and the coefficient of each `A_j` has norm at most 1, whatever the second player is. So "up to `h`" is uniform in the second player. The generations from `k` on weigh at most `(1-h)^k d^2`. This is the only line that is false for infinite matrices with a trace.
4. **Copy from those who beat you.** The least sum exists, since it is continuous in the weights. Its change is `-2t sum g_a^2 + O(t^2)`, because `sum g_a F(C,N_a) = g F(C,C) = 0`. Then `F(X,Z) = -F(Z,X) <= -F(N_a,X) + h <= h`.
5. **Order of the choices.** `eps`, then `X` at every term, then a subsequence, then `q` and the maps `Lambda_i` in the limit, then a late term. `n = 10^6` and `h` are fixed from the start. Nothing chosen later is used earlier.
6. **Copies are free.** In the limit `b(gk) = b(g) + g b(k)` is exact and the action is well defined and unitary. The vectors `P_i b(s_i)` are perpendicular and are projections of the one vector `b(s_+)`, whose length is at most 5. So the sum over the eight programs is at most `200`, and one `q` brings it below `201`.
7. **The child is a family.** This is exact at every term and uses no relation of the group. A generation `> k` needs a parent of generation `>= k`. The bounds are `(1/4) * 2` for each of the two signs, and the same for the adjoints, together `(1-h)^k`. The factor `1-h` pays for the new generation, and the filling matrix has generation 0.
8. **The child is quiet with the same `eps`.** `101 * 805 / 10^6 < 1`. The square root is taken of a matrix with eigenvalues in `[h,1]`.
9. **Rows.** A row of four gives `1/4`, so in a row of three the middle one is at least as late as both others with probability at least `1/8`, and `1 - 2 mu >= 1/8`. Three of the four lists in `H` are rows of three, the fourth contributes at least 0. Together `3/32`.
10. **The end.** `3/32 - 1/200 - 2/100 - 1/200 = 0.06375 > 6/100 > h`.

## Not covered

Nothing is claimed or checked about linear sofic or weakly sofic groups, or about novelty. One remark on the text, not on the proof: its opening comment says "Checked only by its author", which is out of date with this review.
