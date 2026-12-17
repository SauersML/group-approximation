# gem-needle-1: The present paper stands; three places where a tired reader is fooled (BREAK report on PAPER.tex)
Read by hand, every line, constant and order of choices. No error found. One sentence should be corrected (line 147).

1. **Order of choices (lines 184-211).** The order is: l, K, n, gamma, epsilon, q, C, lambda, then the term of the model (so d), then L, then X.
   gamma, q, C, lambda all depend on the number n of rooms. K does not, and this is the whole content of "copies are free".
   Wrong reason: "X is quiet, so it is quiet in each room". That gives only gamma E per room, and gamma grows with n.
   Right reason: the SUM over the n rooms is at most K E^2, so the average over the rooms is at most K E^2 / n.
2. **Almost and exactly (lines 147, 158, 216, 282-298).** An identity between moves may be used up to o(1) only on BOUNDED lists: in
   |(w-w')Zw*| the list must be bounded, |Z| <= 1 is not enough. "Honest" is tested against every matrix r and multiplied by 2^j, up to
   about 1000 d^2. So no o(1) is allowed there, and a list close to an honest one need not be honest. This is why the four projections P are
   needed, and why every move acts through its own matrix.
   CORRECTION: line 147 says "one bound must serve for all matrices and lists". Write "for all bounded lists". The proof uses only this.
3. **"The swap p_j carries X into room j" (lines 265, 310-313).** X does not live in room *. It is any list that S hardly moves. So s_i does
   disturb p_j X for j not i, exactly as much as it disturbs X, and what it does to p_i X is not controlled at all. This is why room i is left
   out and why X is replaced by Lambda_i X.

**Where is d finite (wall 1)?** Only in the compact set of lists (232-236), with the top label L that it needs (251). L grows with d; no estimate depends on L.
**Numbers checked again.** 36K/n lambda <= 0.0036 lambda < lambda/250; 129/250 < 1; prize 1/4 - 1/500 - 1/50 - 1/25 = 0.188 > 0.

**Proposed wall.** In the average rulers an almost-relation holds on bounded matrices, not on every matrix of length 1. Example: change one move on
a corner e of share 0.001. In the average norm it moved a little; on r = e/|e|, which has length 1, the error is of size 1.
