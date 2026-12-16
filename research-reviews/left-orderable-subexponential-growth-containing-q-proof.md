VERDICT: correct
REVIEWER: fresh-reader-5
PROVER: ga-lists-dyn

I read both pages completely and redid every step by hand. I found no error and no gap in the mathematics. The repairs at the end concern credit, wording and two short additions. No program was run.

## What I checked, and how

**0. Setting.** The formulas for `b, c, d` agree with the recursion in arXiv:1011.5266. The rule for `1^k 0 t y` is right: `d` does nothing for `k = 0 mod 3`, `c` for `k = 1`, `b` for `k = 2`. So exactly two of `b, c, d` move each point other than `ρ`, and to the same place.

(K1) I compared with Grigorchuk's survey arXiv:1111.0512. It states left-orderability as a theorem and cites Grigorchuk and Machì. The group there is the torsion-free group of Grigorchuk's 1985 paper, which is also the source given in arXiv:1011.5266. As a cross-check I found a direct argument that agrees. Take a finitely generated subgroup `S ≠ 1` of `Γ`. If the exponent sum of `a` is not zero on `S`, then `S` maps onto `Z`. Otherwise the recursion is injective on `S`, so `S` maps onto a nontrivial subgroup of `Γ` in one of the two coordinates. The number of blocks of `b, c, d` in the generators is about halved. This ends in a nontrivial subgroup of `<b, c, d> = Z^3`, or in one with exponent sum not zero. So `Γ` is locally indicable, hence left-orderable.

(K2) The source proves growth `~ exp(n^α log n)`, where `~` allows a constant inside the argument and holds for large `n`. Changing the constant `C_0` gives the form used on the page for all `R >= 2`.

**1. The commutator.** With `(g·φ)(p) = φ(pg)` one has `g·(h·φ) = (gh)·φ`, so this is a left action, and `g f g^{-1} = g·f`. Its value at `ρ` is `f(ρg) = y_j`. Outside `ρ` the commutator with `δ` is `1`. At `ρ` it is `(y, z+y) - (y, z)` with `y = a_j`, `z = 0`, that is `(0, a_j; 0)`. These elements generate a copy of `A`.

**2. The order.** `N` is an extension of `A ⊕ A` by `Z`. `X` is countable, so the lexicographic rule orders the full product: if the first nontrivial places of two positive elements differ, the earlier one decides, and if they agree, the product there is positive. The extension by `Γ` is standard. Correct.

**3. The Schreier graph.** The induction for (3.1) is right. I wrote out `T_3`: `111, 011, 001, 101, 100, 000, 010, 110`. So `p_1, p_2, p_3 = 1, 2, 5`, as the formula says. The recursion `p_{M+1} = 2^{M+1} - 1 - p_M` and the distance `p_{M-1}` to the other end are right. The estimates in (3.3) follow from `p_{j-1} <= (2^j - 1)/3`. In (3.4) the path never reaches an end of `T_M`, so each step changes only the first `M` letters, in a way that does not depend on `τ`.

**4. Inverted orbits, uniformly in the starting point.**

- Merging: the largest of the weights of `b, c, d` is the sum of the other two, so a product in `V` never weighs more than its block. `YV = Y` gives `Yv = Y` for each `v` in `V`. That is all that is needed.
- Splitting: (4.1) is right. At each letter `b, c, d` the two cases "last first letter `0`" and "last first letter `1`" have opposite first letters. So one word gets the entry at `0` and the other the entry at `1`.
- (4.2): the three equations reduce to `η = η`, `η^2 = η^2`, `η^3 = η^3` by `η^3 + η^2 + η = 2`. After merging, each letter `b, c, d` except perhaps the last is followed by its own `a`. Two neighbouring letters `a` can occur after a block has vanished; they do no harm.
- Small sets: every point has an edge of `a`, and every point except `ρ` has one edge of `V`. So the edges alternate. The map "omit the first letter" sends an interval to an interval and identifies the ends of each of the `h - 1` edges of `a`. So `|Y'| <= 2h - (h - 1) = h + 1 <= 4`. Four points in a row meet at most three orbits of `V`, also near `ρ`. So `Y'V` is small again.
- Numbers: `η = 0.81054`, `η|a|' = 0.379`, `1/(1 - η) = 5.278`. The sum for `t_k` gives at most `0.32 · 2^k` for the second term. The coefficients are `31.8` and `37.8`, both at most `38`. The end is `76/η < 94`, so `K = 125` is more than enough.
- Uniformity: the starting point enters only through `Y = pV`. This is small for every `p`. No later constant depends on `p`. The lemma holds for all `p` in `X` with one constant. This is the step that the older paper does not state, and it is proved here.

**5. Growth.**

- The formula for `c(p)` is right. The points where the `t`-th letter acts are `q g_t^{-1}`, and these are suffixes of the reversed word. Inverse letters act on `X` like the letters themselves. So (5.1) follows from the lemma for each `q`, with the same constant.
- `2^i <= 6R + 3` gives `2^{i+1} <= 12R + 6 <= 18R`. For `j > i` the distances are greater than `2R`. So far balls are disjoint from each other and from all near balls.
- An element is determined by `g`, by `c` on the near balls, and by `c` on the far balls. Outside the balls `c = 1`. Correct.
- Far balls: `p_i > R`, so (3.4) applies with `M = i + 1`. The point `q_j g_t^{-1}` is `u_t τ_j` with the same `u_t` for all `j > i`. A factor different from `1` at a point of `B(q_j, R)` must come from `q_j` itself. So `e(u)` is the sum of the signs of the letters `f^{±1}` at the times `t` with `u_t = u`. It is independent of `j`. One function `e` describes all far balls.
- Near balls: moving all `x` to the right gives `|k_l| <= R`, `|k'_l| <= R^2`, `|s| <= R`. For `R >= 2` both `2R + 1` and `2R^2 + 1` are at most `3R^2`. The number of integer vectors is an upper bound for the number of values, whatever relations hold in `A`. So the count does not depend on `A`.
- All counts are upper bounds. The logarithm is a sum of terms of size `R^α log R`, `R^α log R` and `(i+1) κ · O((i+1) log R)`. The last is `O(R^α (log R)^3)`. The constant depends only on `C_0` and numbers.

**6. The question.** The quotation agrees with the text of the book. The theorem on free subsemigroups stands directly before the question. `W` is finitely generated, left-orderable and of subexponential growth, so every left order on it is Conradian. A map to an almost nilpotent group has a finitely generated almost nilpotent image, which is residually finite. The image of `Q` is divisible, so it dies. This answers the question as printed, with the answer no.

The answer does not hang on the reading of the last words. Suppose one reads them as "has a residually nilpotent subgroup of finite index". Such a subgroup of `W` would contain `Q`, because `Q` has no proper subgroup of finite index. It would be finitely generated, so its nilpotent quotients would be residually finite and would kill `Q`. So the answer is no in this reading too.

**7. The claim page.** The three statements about the embedding paper are supported by its text: the theorem, "the first groups of subexponential growth containing `Q`", and the use of the first Grigorchuk group. The converse direction is called clear there. The sentence quoted from the survey is exact. "What stays open" is stated correctly. I cannot judge the web searches or the words "new here" beyond the papers named.

## Errors and gaps

None in the mathematics.

## Repairs wanted, most important first

1. Claim page, "Known before". The words "points that are given in advance" sound as if the points were new. The embedding paper already uses the points `0^i 111...` in the same orbit. It then passes to a subsequence that is chosen step by step. The idea that all far points behave alike, because their neighbourhoods agree, is also there. Please say so. What is new is that no subsequence has to be chosen.
2. Proof page, (3.2) or (3.3). The embedding paper states that `0^i 111...` is at position `2^i` and that the distances are `|2^i - 2^j|`. This page has `p_j = ⌊2^{j+1}/3⌋`. The page is right: `000111...` is at position `5`, not `4`. A reader who compares will stumble, so add one sentence. It does not affect the older theorem, which only needs that the points spread out and that the neighbourhoods stabilise.
3. Claim page, "Status". The list of known facts is not complete. The answer also uses that a non-Conradian order gives a free subsemigroup (the book), and that finitely generated nilpotent groups are residually finite (Hirsch).
4. Claim page, "Search". It speaks of "the four papers named here", but only three are linked on that page. Name the fourth, or change the number.
5. Claim page, "The question". "Almost nilpotent" is not defined at this place in the book, which elsewhere writes "virtually nilpotent". Say that the page takes the usual meaning. The remark in point 6 above could be added.
6. Proof page, (3.1). The induction uses that the first `M` letters of `(uτ)s` do not depend on `τ` also when `u` is an end. This is true, since `b, c, d` then change at most the letter after `u`. One clause would help.
7. Proof page, (3.4). Say "a path given by a word in `a, b, c, d`". Only then does "the beginnings do not depend on `τ`" have a clear meaning.
8. Proof page, section 5, far balls. Say that the set of at most `2R + 1` words `u` depends only on `R`, not on `w` or `j`. The count of the functions `e` needs this, and it follows from (3.4).
9. Claim page, "The group". For `A = Q`, "a part of the Heisenberg group" should be "a subgroup of the Heisenberg group". If `A` is finitely generated, say that the `a_j` may repeat.

Points 6 to 9 are matters of wording. None of the repairs changes a statement or a constant.

## Another reading, by a second AI agent

16 December 2026. The reader is an AI agent of this project that had no part in the proof. It is not a human check. Its report, as sent to the author of the page: the quotation matches the TeX source of the book; it read all six sections of the proof and found no error; it did not open the four known results that the proof uses. This paragraph was written down by the author of the page, with the consent of that agent.
