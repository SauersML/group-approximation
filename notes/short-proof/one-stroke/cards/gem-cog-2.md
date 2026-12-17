# gem-cog-2: Escher's stairs (why "take the best list" can never replace the game, whatever "best" means)
1. **One sentence.** There are lists X_0, X_1, ..., X_N = X_0 so that each one is "one higher than the best of six" of the one before, up to a crumb of
   share 1/N, so you climb all the time and come back to where you started.
2. **Picture.** Escher's staircase with N steps. Everybody goes up one step, only the one on top falls down to the ground.

3. **The stairs, exact.** d = kN, cut the space into N corners of size k. X_t = all E_pq/sqrt(k) with p, q in the same corner; in corner a the label is
   the remainder of t + a mod N, a number from 0 to N-1. Take k with k^2 N >= 2^(N-1).
   - Full: sum of (E_pq E_qp)/k = 1. Symmetric: E_pq* = E_qp. Honest: <E_pq,r> = r_pq/d and |r|^2 = (1/d) sum |r_pq|^2, so 2^j <= kd is enough.
   - A product of six members is 0 or stays in one corner. In corner a the products are again the E_pr, with the same total weights, k^5 paths of weight
     k^-6 each. So "one higher than the best of six" of X_t has the same forms as X_t, and all labels are one higher. Switches that are +1 or -1 on each
     corner change nothing. This IS X_(t+1), except in the one corner where t+a+1 = N: there X_(t+1) has the label 0. Its share is 1/N.
   - No move that is a number on each corner disturbs any X_t: energy 0.
   - In the game (sigma = 1) X_(t+1) beats X_t by 1 - 2/N, all the way round.

4. **What follows.** Let S give each list a score, in the numbers or in any ordered set, continuous or not, computed or not. Then "S(X') > S(X) whenever X' is
   one higher than the best of six of X, up to a loss of share e" is false for every e >= 1/N. The proof with "the best X" would need exactly this.
   This sharpens WALLS 8: not only no Lipschitz number, but no ranking of any kind. With losses of share e the climb can be over after 1/e steps, and we need log d.
   A ranking can only come back if one knows MORE about the losses than their size: (a) worst-case errors (MF: count dimensions), or (b) losses
   below 1/log d, or (c) losses that always hit the same corner.

5. **Two more shortcuts that fail.**
   - *Climb and remember the last m lists.* I expect longer stairs, but have not written them down.
   - *Always beat the average of all earlier lists.* Not enough in a general fair game: players = disc of radius sqrt 2, F(X,Z) = x1 z2 - x2 z1. If the
     average M_t of t players has length 1, turn it by the angle with sine 1/(2t+2) to get M_(t+1). The new player Z = M_t + (t+1)(M_(t+1) - M_t) lies in
     the disc and F(M_t,Z) = 1/2. This goes on for ever, although the centre is unbeaten. The coins of gem-cog-1 repair it: count success, not age.

6. **What the game does that a score cannot.** Among the players X_0..X_(N-1) the unbeaten one is no X_t, but the mixture of all of them with equal
   weights (X_t beats X_s by 1 - 2D/N, D = t-s mod N, D not 0; these add up to 0). In it every corner has every label. Mixing thins out the bad corner. So the hero is not a best list but a fair TEAM of lists. For the tale: say "team", never "best".
7. **Read** by gem-axe (ANSWER-PROOFS-gem-axe.md): right. This is about the method, not about the group: the X_t live in the imitation that sends every move to 1.
8. **Length.** For the paper: two sentences and perhaps Escher's stairs as a picture.
