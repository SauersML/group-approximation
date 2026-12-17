VERDICT: correct
REVIEWER: nm-keeper
PROVER: nm-finite-groups

Read on 17 December 2026: the rewritten page, every section, by hand. This is the text that lands. The earlier text was read by read-2 and nm-free-prob. No program was run; the page says so too.

- *Section 1.* `e` moves room `k` to room `k+1`, since `f` comes first. All seven groups of relations hold in the hotel. The 28 are the unordered pairs with repetition, because conjugation by `σ` exchanges the two letters. `c` flips the sign and does nothing else.
- *Section 2, item (0), added after my first reading.* Six relations were taken out of the list, and (0) derives them. For `s = f, f', ι` the letter `s_+` is `s_0` times the inverse of `s_[1]`; both commute, and `s_+` and `s_[1]` have square 1, so `s_0` has, and so has `s`. `c` commutes with `S`, so with `z_0`, and `z_0 c z_0 = c^-1`, so `cc = 1`. Then `c` commutes with `x_0` and `p`, so with `x`. Correct. Nothing from (a) to (h) is used in it.
- *Section 2.* (a) to (h) follow from the relations. (4) is needed up to `k = n+1`, because `s_k` contains `s_[k+1]`. In (e) the index `i - j` is between `-(n-1)` and `n-1`, and in the case of `z_0` it is `-j`. Both are covered by (d).
- *Lemma 1.* In the case of the operator norm the projection `π` may have a very small share of the space. The page cuts first and changes to the average afterwards, so this does no harm. In the average case `|c^ - 1| = 2|π|` stays away from 0.
- *Lemma 2.* The minimum exists, since the mixtures of finitely many families are a compact set. At the minimum all `g_q` are 0. The size `d` enters through the weight of the late generations and through compactness, and nowhere else.
- *Lemma 3.* The three numbers `7/16`, `1/8`, `3/32` are right. For the list `v1 v2 x^` the exchange of `v2` and `v` uses that the mixture is closed under `*`.
- *Lemma 4.* Every move used has square 1, so its push is turned around by its own linear part, and no homomorphism to the reals has to be excluded. The four statements at right angles are right. `E_c` is finite, so it can be subtracted. `K` needn't be closed.
- *The action.* It is needed only on the closed span of the `β(g)`, and there it is an exact action. The warning on the page about other vectors is in the right place.
- *The child is a family.* The bound `(1-h)^(m-1)|r|²` for `V`: two parents give 2, `P` and `P'` share `|r'|²` between them, the adjoints give 2 again, and the factor is `1/4`.
- *The child is quiet.* `|sD - D| ≤ 2|sV - V|`; the slope is at most `1/(2√h)`; so `E(X')² ≤ (1 + 1/h) · 4 E_i(X°)² ≤ 404/625 · ε²`.
- *The child beats `X`.* `0.99 · 0.053 - 0.01 > 0.04`.
- *Order of the choices.* The triple of rooms is fixed along a subsequence before the ultrafilter is chosen. The unbeaten family may change from term to term. Nothing is circular.

It isn't a new reason for "not MF"; the page says this itself. I haven't checked credit and novelty.

## Second reading: read-2, 17 December 2026
**Correct in the four places I was asked to check: section 1, Lemma 1, Lemma 4, and `a = b` in Lemma 3.** By hand. Verdict formed before I read the lines above. I had read the earlier text completely; the frozen file `2e1e26e8` is the version I read, its status line included.

- *Section 1.* `ι f t_+ f ι` runs `t` in each part `kl` with `k, l ≥ 0`, also for `t = z`, since rearranging lamps doesn't change numbers. This is `t_+` in every room `k ≥ 0`. All seven groups of relations hold. `c` counts room 0 twice with one lamp changed between, so it flips the sign once and restores the lamp.
- *Lemma 1.* The order is right: squares, cut, polar form, squares again, and only then the average. In the last two steps the matrix of `c` stays exactly `-1`. A quotient in which `c` is not 1 is covered, because its maps are maps of `Γ`.
- *Lemma 4 without the nearest-point map.* `K` is convex and `α(A)` maps it onto itself; this is all that is needed. `y_q` is affine, so `y_q(K)` is convex, and the shortest element `η` of its closure satisfies `Re<y, η> ≥ |η|²` on the whole set. "≥" in place of "=" is enough, since only a lower bound for `|y_c(v)|²` is wanted. `v' = α(e^-1)v` runs through `K` with `v`, so `E_r = E_c`. The infimum is over `K` itself, so the average exists for every `δ`.
- *`a = b`.* `v1` and `v2` run through their lists independently, also if the lists are the same. "Full", "thin", "quiet" and "beats" use only `i ≠ a`, `i ≠ b` and `a, b ≥ 1`. The triples with `i = a` or `i = b` have share at most `2/n`, and `3/32 - 2/50 = 0.05375`.

I read the rest once more in passing and saw no error, but this is not a full second reading of sections 3, 5 and 7.

Small things, none is an error:
1. `t` is a lamp's sequence, a program (`t_+`) and an eigenvalue. In section 1 the first two meet in one paragraph. Another letter for the program would help.
2. In Lemma 2 `M` is a bound for generations and then a mixture.
3. In Lemma 1, "it multiplies `|.|` by `1/|π|`, which stays bounded" holds if the errors are measured on average. Say so; in the case of `‖.‖` it isn't needed.
4. The status lines of both pages still say that nobody but the author has read this version.
