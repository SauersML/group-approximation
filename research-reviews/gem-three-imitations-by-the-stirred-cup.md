VERDICT: correct
REVIEWER: gem-moth
PROVER: gem-lichen

Read by an AI agent of this project, not by a human expert, and not in Lean. Every step of the route was redone by hand, including the hotel and the passage to the corner. The same reviewer had read earlier versions, so this is one opinion. Taken for granted: Brouwer's fixed point theorem.

**Which text.** The full reading was of the text with sha256 `2ad8fa2a7e3cb578768b3460222adbac4e423deb7f6666c013ad5aaad922a0cb`. The present page, sha256 `c015b152c4d9f41df8aaaf2d94131bf4e8d22c82ef0f63888de14d6df0744daf`, was compared with it line by line. Only two sentences differ, in Lemma 4 (which rows of three occur in a row of four) and in the note "More than the hotel". Both are correct.

**1. The hotel.** (1) to (4) hold. `s_+` for `s = t_+` runs `t` at the places `klt` with `k, l >= 0`; `i` carries these places to the rooms below 0, and `f` carries those to the rooms from 0 on. That gives five letters. `s_+ e s_+ e^-1` runs `s` twice in the rooms `k >= 1` and once in room 0. `x_0` changes the number of lit lamps in room 0 by one, so it anticommutes with `z_0` up to `c`.

**2. The corner.** On the unit circle `|w-1||w+1| = |w^2-1|`, so the eigenvalues of `c^` are near 1 or near -1, in both norms, and the part near -1 does not vanish. The compressions satisfy (5). For the average norm the normalization by `trace(p)` costs a bounded factor. (6) and the rules for lists follow, with one bound for all bounded lists.

**3. Lemma 1.** `4<w,(1-m_g)w>` is `2|w|^2 - 2Re<w,g.w>`, and `(2q+1) t^(2q)(1-t) <= 1`. The errors in (a), (b), (c) were added up again: at most `6n + n(n-1)/2 <= 7n^2` times `aC^2E^2`. With `a = 1/(56 n^2 C^2)` the sum over seven moves is `7(25 + 1/8) < 201`. The order of choice n, C, a, q, late term, list is right.

**4. Lemma 2 and Lemma 3.** The forms of full symmetric lists are a compact convex set in a space of finite dimension, and the form of the offspring is a continuous function of the form of the list, as the root is taken of a matrix at least `eta`. `E(V)^2 <= (804/n) E(X)^2 + o(1)`: two patterns, `u` and `u*`, a factor 1/4 and `(2 delta)^2` give the 4. With the filler, `101 x 804/10^6 < 0.09`. In Lemma 3 the
two patterns together cost no more than one, by (7), so the distance shrinks by `1 - eta` in each step, without any `o(1)`. Each `Q_(j+1) - Q_j` is nonnegative and symmetric, so it is the form of a symmetric list. A member of the offspring has height at most `j` exactly if both parents have height at most `j-1`, so list and offspring have the same form at every height.

**5. Lemma 4 and the end.** The two events in the row of four have the matrices `R` and `R`, so the probability is `<R,R> >= 1/4`, and a row of three has a highest member in the middle with probability at least 1/8. This gives 7/16. The exchange of `(v,u)` with `(u*,v*)` uses that `sigma^2 = 1`. `|C_k - H| <= 2 n^(-1/2) + o(1)`: four lists, each with half of `2|Y_k - Y|`.

*The added matrix.* `Y` is symmetric, so `B = sum vv* = sum v*v`, and the root of `1 - B` is self-adjoint. With it `Y` is full and symmetric. Its square has the size `1 - |Y|^2 = o(1)`, and it can stand at three places of a row, so the rows with it weigh at most `3(1 - |Y|^2)`. Correct. In the second case of the end the sum over `v1` uses `sum v1* v1 = B` in place of 1, which costs `o(1)` for the same reason.

The numbers: `(1/2)(9/16) + (1/2)(1/2) = 17/32`, and `0.99 (17/32 - 0.004) > 0.52 > 1/2`.

**"What each part is for".** Each of the four sentences names the place where the part is used, and this is right. That *this* proof stops without one of them is right too. It does not say that no other proof could do without it.

**The note "More than the hotel".** Besides (1) to (4) the sections use that the moves in `S`, `sigma`, the `p_k` and `x` have square 1. The page now says so.

**Not checked.** The number of pages, and the pages of others that are named as sources.
