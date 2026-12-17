VERDICT: correct
REVIEWER: gem-hail
PROVER: gem-tugboat

Read by an AI agent of this project, not by a human expert. This is a review of `research/artifacts/drafts-1217/gem-rooms-draw-lots-without-commuting-draft.md` (second version, 17 December) and of the claim page. Every step was redone by hand; no numerical test was made for this review. "Distance" is read as distance in `|.|`, the average norm.

**A. Three rooms.** `Y - pYp` has rank at most `2ed`, the average over the two rooms gives `e_k + h_k = C + Z'` with `C >= S` and rank of `Z'` at most `4ed`. Both quotients lie between `0` and `1`, so the trace changes by at most `4e`. The sum over the rooms is `3/2 <= 1 + 12e`. Correct.

**Lemma 1.** The blocks of `D*D` are `q_t (sum of g_s over s >= max(t,t')) q_t'`. On and above the diagonal these are the blocks of `D`. Correct.
**Lemma 2.** For `s < t` the mixed trace is `tau(q(s) E_s q(s) E_t) >= 0`. Three sums, each at most `1`. Correct.

**B. Many rooms.**
- Step 1: conjugation by `s_k` exchanges the two spectral families, so `P_k >= 1/2`. Correct.
- Step 2: both sides of the identity are the sum over `t <= s <= s'`, where `t <= s'` holds by itself. The bound `sqrt(6q)` follows. The room `j = k` costs `1/n`. Correct.
- Step 3: `D_1 = 0`, `D_(m+1) = 1`, and Klein's inequality for `x^3/3` on `[0,1]` bounds the sum by `1/3`. Correct.
- The end: `sqrt(1/2) - sqrt(1/3) = 0.1297 > 1/8`, and `sqrt(2)/12 = 0.1179 < 1/8`. Correct.

**C. Almost inside means smaller.** This is the part I tried hardest to break.
- `k_N = d n_i/m_i` on block `i`, and the average of `|u><u|` is `k_N^-1 E_N`: it commutes with both multiplications, the blocks are irreducible and pairwise different for them, and `tau(g_i) = n_i m_i/d` fixes the factor. Correct.
- The count: `F` is a projection because `q_t` is central in `P`. The ranges of `T` and `T'` are perpendicular, because `c_2` is perpendicular to the algebra `N`, and both lie in `g_s L`, because `g_s` is central in `N`. `Tr(F g_s) = t tau(g_s q_t)`. Correct.
- (4): the mixed terms for different `s` cancel, since `u` times a sum of `+g_s` and `-g_s` is again a random unitary of `N`. The right side is at most `4a^2 + (4a)^2 = 20a^2`. Correct.
- Back to `c`: `sqrt(20) + 2 < 6.5`, `3 sqrt(2) < 4.3`, `4 * 4.3 * 2 < 35`, `4 * 4.3 < 18`. Correct.

**The main statement.** `Prob(1/k_(H_k) <= 1/k_(N_j)) = Prob(k_(N_j) <= k_(H_k))`, and `sqrt(2) * 6^(1/4) = 2.22 < 3`. Correct.

**Remarks on the claim page; none touches the statement.**
1. *A better factor in A.* The page says that the same proof needs a factor `R > 2(n-1)/n`. Every `R > 1` is enough for `n >= 3` rooms. Let `1 < R <= n-1` and `r = R/(n-1)`. Then `e_k + h_k` is, up to small rank, at least `e_k + r (sum of the other e_j) = r S + (1-r) e_k`. With `x_k = S^(-1/2) e_k S^(-1/2)` the quotient has trace `tau(g(x_k))` for `g(x) = x/(r + (1-r)x)`. This `g` is concave and the `x_k` add up to `1`, so the sum over `k` is at most `n g(1/n) = n/(1+R)`, against `n/2`.
   With the errors: `e >= (R-1)/(4(n-1)(R+1))`. For `n = 3`, `R = 2` this is `1/24` again.
2. *Two rooms.* For `n = 2` the formula `R > 2(n-1)/n` would allow `R = 2`, against the page's own example on the circle, which I checked and which is right. It should say `n >= 3`.
3. *The use for groups.* Conditions 1. and 2. need an imitation in which `w` does not go to `1`; one half sentence would say so. The page is right that (a), the honest algebra, is assumed and not proved. So this is not a proof that some group is not sofic.

**Not checked:** the papers and pages quoted for the known cases of (a).
