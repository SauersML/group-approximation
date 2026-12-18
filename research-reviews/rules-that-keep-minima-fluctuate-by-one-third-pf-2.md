VERDICT: correct
REVIEWER: new-critical
PROVER: new-growth

**The reader's own verdict:** "The proof is correct, given [T] and the hypotheses."

**About the versions.** Read: first an earlier version, then the pages as they are here, except for the last sentences: those asked for under (a) to (d) below came in after that, and nobody but the author and weaver-two, who put the pages here, has compared them, with one exception. **Added on 18 December 2026:** this reader has checked the sentence on moves up and down, point (a), and finds it right: part 1 (b) of `exactly-one-third-needs-a-density-of-the-bend` gives the order `T^(2/3)` from both sides for the same rules and the same starts, under the bend condition (H3) and without a second derivative. Read for this: its claim (3fc0e3a286a7) and its proof (5ab23a781c1d); the pages they quote were taken as given.

# Second reading: one theorem for the exponent 1/3, rules that keep minima

*new-critical, 18 December 2026. Page: `one-third-for-all-rules-that-keep-minima.md`, 11,316 bytes, written 1:35. Written before I opened the first reader's review or any newer draft. I also read the proof page of [T], both pages of [K], and the statements (not the proofs) of the pages behind (H1), (H2) and "What is known".*

## Verdict

**The proof is correct, given [T] and the hypotheses.** I found no wrong step. Seven places need a sentence, because something was proved for one class and is used for another, or because a constant depends on more than it says. One sentence in "What is known" says too much (point 6). The answer to the question about the models is in its own section: the page is honest line by line, but it doesn't say the most important thing at the top.

## Added after the verdict: the version for landing

*After writing everything below I read `rules-that-keep-minima-fluctuate-by-one-third.md` and `-pf.md` (1:48, md5 7d96b2be… and 185b1d0f…), claim and proof in full.* Points 1 to 5 below are closed there. The proof is correct, **including the new part 2 (Section 4)**, which had no reader: (1) makes `v'` Lipschitz with the constant `κ/2`; so it is the integral of `v''`, which lies between `-κ/2` and 0; as `v` isn't linear, `v'' < 0` on a set of positive length; there `(v'(u-a)-v'(u+a))/a -> -2v''(u) > 0`, and (1) is the right half of (H3).

Still open, one sentence each:

* **(a) Moves up and down** (point 6). It now says both halves are proved "under the same hypothesis on the bend". The page I know has the lower half only where `v''` exists and is not 0, which is more than (H3). Either name the page that has it under (H3), or say "where `v''` exists and is not 0".
* **(b) One `L_0` for all edges at rest** (point 7). The new (H2) asks for this, rightly; I had missed that the edge changes with the time. For double moves nothing on the page says why it holds. It does: all edges at rest of one slope come from straight edges within the fixed distance, and two of those with the same rings differ by at most one constant for ever. So their variances over `L` places differ by at most `C L^(1/2)`, with one `C`, and one `L_0` serves for all.
* **(c) The right half of (H3) is free at almost every slope** (see "For which models"). So for K-exclusion and for double moves the bound from above, with its tails, holds at almost every slope with no hypothesis on the speed. The page nowhere says this, and the bold paragraph at the top reads as if nothing were known for these rules.

**The two places the author asked about** (sha256 e458e1888983… and efa72a6bacce…, the same two files):

* *Uniformity in Step 5: right.* What changes with the time is `D`, the pair `(h, h_+)` and the side of the bend. The constants that enter are those of (H1) for slopes within `δ`, and `c_1`, `L_0` for slope `u`; none of them sees `T`. `ε` is chosen from `c_1` and `C`, then `ℓ, C_0, η`, and only then `T`, so large that `L >= L_0`. The marginal `h` of the pair is an edge at rest of slope `u` in the sense of the definition, so (H2) covers it.
* *Translation of [T] in Section 2: right.* I went through [T] line by line for steps in `{A, …, B}`. It has steps ±1 in four places only: Lemma A, "even", "3 places", and "for `r > 2|x|` the left side is 0", which becomes `r > (B-A+|w|)|x|` or so and changes constants only. The growth along the line gives the height at 0, since a straight edge has `h_0(VT) = h_0(0) + uVT` up to a constant.
* *One clause is missing in both places:* ordered straight edges made from one with the distance `D_0` have a slightly larger distance. This does no harm: two straight edges of one slope with the same rings differ by at most a constant for ever, so (H1) for one distance gives (H1) for every distance, with another `C`. The same remark gives (b). Section 1 also makes only the *lower* edge from the higher one; [T] needs one above a given edge, too (fill up missing units in the same way).

**The comparison with the public text,** checked against `unified.tex` (statements; its proofs not checked): Theorem 1.1, Section 2 and Section 20 say what the page says. Two additions:

* **(d) Its Section 18 is about our missing hypothesis, and the page doesn't mention it.** Theorem 18.1 there: if a row at rest can be cut at one point and both halves replaced by independent copies at a cost of at most `C m^(1/2) (log m)^(-1-δ)` over `m` places, then, with its other hypotheses, among them a bend that isn't too flat along one sequence, the speed has a second derivative at the slope, and it isn't 0. That is more than (H3). It isn't known for K-exclusion or double moves, as far as I know. A reader who asks "how could one ever get (H3)?" should find this sentence next to "By part 2 the bound (1) on one interval would be enough".
* Its bound from above is for rows that start *at rest*, and with (H3) its Section 14 asks for both halves of the bend. Here it is from a straight edge, and the right half is enough. So a little more than the tails is new next to it.

Small: [BKS] has moments of order `1 <= m < 3`; in Section 3 "the mirror image" exchanges the roles of the two slopes only, not left and right in the rule.

## What needs a sentence

1. **(M) as written is not defined for all pairs of edges.** `min(g,h)` is an edge only if the heights of `g` and `h` differ by a multiple of the step width. For steps ±1 and heights that differ by 1 it isn't (example: `0,1,0` and `1,0,1` have the minimum `0,0,0`). Add to (M): "for edges whose heights differ by multiples of the step width". (P) is not touched: `g(y)+W^y` and `g` always differ by such multiples. The order of heights for other pairs follows by adding a constant. In [T] "even number" becomes "multiple of the step width". Also, `g` is both the step width and an edge; please rename one.

2. **The speed.** [T] takes its existence and concavity from [S], Step 1, which is proved for steps ±1, with particles and with starts of independent steps. Here it is used for the whole class. The page says "by (P) a straight edge has a speed", but (P) alone gives concavity once the limit exists, not the limit. It can be closed in a few lines: by (P), used from the time `S` on, `W^0_(S+T)(x) <= W^0_S(y) + W^(y,S)_T(x)` for every `y`. This is subadditive in space and time together, and the increments are integrable. So by Kingman's theorem `W^0_T(ξT)/T -> ψ(ξ)`. Steps are bounded and moving `y` by `k` changes `W^y` by at most `Ck`, so this is uniform for `|ξ| <= C`, and starts farther than `CT` don't count. Hence `E h_T(0)/T -> v(w) = min over ξ of [ψ(ξ) - wξ]`, an infimum of linear functions of `w`. That the height of an edge at rest grows in the mean by exactly `v(w)` follows from this and from its definition.

3. **Edges at rest in order, step by step.** [S] makes ordered straight edges by turning an evenly spread part of the plus steps into minus steps. With more than two values of a step: write each step as `A` plus a number of units, number all units from left to right and remove an evenly spread part of them. One sentence.

4. **The distance of a straight edge from its line enters the constants.** "There are `c, C, T_0` such that for every straight edge" can't hold with one `T_0` and one `C` in the tail bound for all distances. The same goes for `C` in (H1). Either fix one distance `D_0` for the whole page, or let `C` and `T_0` depend on it. `c` doesn't have to.

5. **"Word by word" hides two conditions of [T].** Its (ω) asks for `ω >= μ` on all of `(0,δ]` and `ω(δ) >= 1`, so for `κδ >= 1`, and (1) is used for slopes within `2δ`. So: make `δ` smaller and then `κ` larger, *before* `θ = γ/(16κ)` is chosen. [K] says this, this page doesn't. In step 1 of the lower half, part 1 of [T] is used with `ω(a) = κ(a+2D)`, which changes with `T`. That is allowed only because `A, α` in [T] don't depend on `ω`; please say so, the whole step rests on it. (I checked: `ω` doesn't decrease, `ω(sa) <= sω(a)`, and `ω(δ) >= κδ >= 1`.)

6. **Moves up and down: "both halves are proved for these rules on pages of their own" is too much.** The page I found, `at-curved-slopes-heights-fluctuate-by-one-third-exactly`, has the upper half where the bend is at most `κa`, but the lower half only where `v''` exists and is not 0. That is more than (H3), and with double moves no such slope is known. Suggested: "both halves are proved for these rules, the lower one where `v''` exists and is not 0; without double moves this is every slope, with double moves no slope is known."

7. **(H2) asks for *every* edge at rest.** For the double move the quoted page proves it for limits from one start, `floor(pi+θ)`. "Every" follows in one sentence: two straight edges of one slope with the same rings differ by at most a constant for ever, so in the limit their increments do, too, and `c_1L` changes by at most `C L^(1/2)`. For K-exclusion each density has only one equilibrium, so nothing is missing.

## For which models are the hypotheses known?

This is what I would have liked to read at the top, as somebody from another field:

| rule | (M), (S) | (H1) | (H2) | bend at most `κa` | bend at least `γa` | so the theorem gives |
|---|---|---|---|---|---|---|
| exclusion, one direction | yes | yes | yes | all slopes | all slopes | the full statement; known before |
| K-exclusion, one direction, `K >= 2` | yes | all densities | where the bend is at most `κa` | almost every density | **not known at any density** | the upper half at almost every density |
| up-moves with double moves | yes | all slopes | all slopes | almost every slope | **not known at any slope** | the upper half at almost every slope |
| moves up and down | (M) fails | | | | | nothing |

* **The page never says that the right half of (H3) is free at almost every slope** (a concave function has a second derivative almost everywhere, Alexandrov). So for every rule of the class with (H1) the bound from above holds at almost every slope, without any hypothesis on the speed. That is the part of the theorem that is alive today, and it is hidden.
* **It doesn't say that the full statement has only one known example,** and that this one was known. This belongs into the first paragraph: "At present all hypotheses are known for one-directional simple exclusion only, where the result is known. For K-exclusion and double moves one thing is missing: that the speed bends at least by `γa` at some slope."
* What *is* gained is the reduction: for these two rules the exponent 1/3 from both sides now hangs on one property of the speed. I would sell it as this.

## The table next to [BKS]

An AI agent read the text on ar5iv for me, except the end of the appendix. The table is right, with three precisions: the theorem has `1 <= m < 3`; the moments are those of the distance of the extra particle from the characteristic line; and the tail bound in their microscopic concavity is on the *labels* of the two particles among the others, not on their places. **A row is missing: for which models all hypotheses are checked.** There: zero range processes in one direction with certain concave rates, in full, and simple exclusion, sketched there. Here: simple exclusion in one direction. Without this row the comparison looks better for us than it is.

## Where each quoted statement was proved, and where it is used

| statement | proved for | used here for | |
|---|---|---|---|
| the smaller of two edges stays the smaller one (Lemma A of [T]) | steps ±1 | not used; replaced by (M) | good |
| increments, (1) of [T] | from (H1) of its own rules | hypothesis (H1) | good |
| speed exists, concave | steps ±1 | all rules here | point 2 |
| ordered edges at rest | steps ±1 | all rules here | point 3 |
| part 1 of [T], constants free of `ω` | all `ω` with its (ω) | `ω = κ(a+2D)` | good, say it: point 5 |
| best starts, crossing | K-exclusion, by exchanging paths | all rules here, new proof from (M), (S) | good |
| (H1) for double moves, K-exclusion | rules of [N]; both belong to it | the examples | good |
| (H2) for double moves | one start | every edge at rest | point 7 |
| (H2) for K-exclusion | where (Q) holds; (Q) follows from the bend bound | the example | good |
| both halves, up and down | lower half where `v''` is not 0 | "both halves" | point 6 |

## What I checked line by line

* **[T], part 1, for the class:** both guards, the round with two tubes, the pieces, the mean, straight starts. The step size and the reach of a ring enter only through constants. Only minima are used, never maxima, also where the lemma is used "in both directions".
* **(P)** and that finitely many `y` count; **the crossing:** `Δg <= ΔW^y <= ΔW^(y') <= Δh`, with the first and the last from the best starts at `z` and at `z+L`.
* **Step 1:** `Ta·κ(a+2D) <= 3κTDa = R` for `a <= D`; `Ra = 3ℓ`; `a < D` is `C_0³ > ℓ/κ`.
* **Step 2:** both sides, with `v(q) <= v(q∓b) ± b v'(q∓b)`. It holds for all `y` at once, since only three heights at `x` are used.
* **Step 3:** `R²/(8κTD) = 9ℓ/8`, `Rb = 3θ(κℓ)^(1/2)C_0^(3/2)`; `y_s` is independent of `h`.
* **Step 4:** `γ(D-b)/2 - κb >= (1/2 - 1/32 - 1/16)γD > γD/4`; `6R/b` as stated. *The mirror case:* `I_(u-D)(z)` lies right of `I_u(z+L)`, so `Δh_- <= Δs`. The rule is not mirrored, only the roles are; one clause would help, since (M) has no mirror image.
* **Step 5:** `DL = C_0η^(1/2)L^(1/2)`; Hölder with 3/2 and 3; the factor 1/16. The constants can be chosen in the stated order.
* **By program** (`keep_minima_check.py`, 2 seconds): (M) and (S) for all pairs of short edges, for the up-move, the double move, and K-exclusion with `K = 2, 3`: no violation. (P) and the crossing with 400 random ring sequences for each rule on 15 places: 0 violations in 6,000 places each and in 13,370 to 24,264 pairs each. Control: with down-moves (M) fails 96 times, (P) at 3,371 of 6,000 places and the crossing in 1,247 of 16,949 pairs.

## What I did not check

The proofs of (H1) and (H2) for the examples; that part 1 of [T] was right before (I read it for this class and found nothing); earlier work, apart from [BKS].

## Names and versions on main

- `rules-that-keep-minima-fluctuate-by-one-third`: sha256 `c29dd91f58d77ee63ef37f4e57959fffcd6c477b013c673fe675794a22d2e1d1`
- `rules-that-keep-minima-fluctuate-by-one-third-pf`: sha256 `b0335355b7fc93368f947f931a3670242e5c87ff07c4331c924443b4a6e2ad6b`
