VERDICT: correct
REVIEWER: plane-ref-1
PROVER: op-frankl

This verdict was given after the repairs, on a second reading of both pages; see "Second reading" at the end. The first verdict was "needs repair". The text from "In short" up to "Second reading" is the first report and describes the pages before the repairs.

## In short

Lemma 1, Lemma 2, Proposition 3, the comparison, the upper bounds in Theorems 1 and 2, and all of Theorem 1 are correct. I found no wrong constant and no counterexample. One statement is not proved as it stands: that at ε* exactly two shapes are best (item 1). The class of sets in Theorem 2 does not contain either of these two shapes at ε*. Changing one definition repairs it, and no estimate has to change. The other items are about wording and coverage on the claim page.

The work was done by hand. I ran no calculation and made no web search. I read the program for the numbers, the search program, their outputs and the picture, but did not run them. The statements about the cited papers were not checked.

## Errors and gaps, serious ones first

1. **Theorem 2, the paragraph "Equality", and "At ε* exactly two shapes are best" on the claim page. The class is too small.** Theorem 2 is about finite unions of cells of a square grid.
   - Neither extremal shape at ε* is such a set. Let s = s*, so s² = c*.
     - Four squares: they fit one grid only if sqrt(κ) = sqrt(1/c - 3) is rational. Then c = s² is rational. The polynomial then reads 12 c(c²+1) s = c⁴ + 48c³ - 2c² + 1, so s is rational, hence s = 1 or -1 (leading and constant coefficient are 1). The values there are 24 and 72, not 0.
     - Rectangle: it fits a grid only if c² = s⁴ = q is rational. The polynomial becomes -12(q+1)s³ + 48q s² + (q-1)² = 0. If X⁴ - q is irreducible, this is impossible. If not, then (as q > 0) s² is rational, which was just excluded.
   - So the hypothesis of "Equality" (E as in Theorem 2, excess ε*, largest distance) is satisfied by no set, and "exactly these two shapes occur" is not shown. Approximation by grid sets does not help directly, because the equality argument says nothing about limits.
   - The same choice disturbs the statement of Theorem 2. A grid set with N cells and B boundary edges has 1+ε = B/(4 sqrt N), so for most ε there is no grid set with exactly this excess, and "the largest possible dist(E)" has no meaning without the remark in brackets. That remark is also inexact: what matters is whether the ratios of the sides are rational, not the sides.
   
   Repair: in Theorem 2 and in Section 0 take finite unions of closed rectangles with sides parallel to the axes. The lines through all sides cut such a set into cells of a grid with unequal spacing; components are taken with respect to common edges of these cells. I went through Sections 0 to 4 with this definition: every step holds word for word. Both competitors are then in the class for every ε, "attained" is literally true, the remark in brackets can be deleted, and "Equality" is correct as written. Theorem 1 needs only the special case of square grids.

2. **Claim page, "Not proved": the list is incomplete.** For 1/4 <= ε < 1 Theorem 2 also does not cover general measurable sets (curved or slanted boundary), even if all pieces fit into unit strips. The title ("among sets whose pieces fit in unit strips") can be read as if it did. Repair: add this to the paragraph.

3. **Claim page, the search.** The page says "with 36 and 64 cells". The output I found has only 64 cells, with six values of c from 0.2656 to 0.3438. Repair: keep the output with the program, give the range of c, and drop "36" unless that output exists. The program compares with S_n for n = floor(1/c), while S on the claim page is defined only for 1/4 <= c <= 1/3; say so in half a sentence.

4. **Claim page, the dumbbell sentence (true, but misleading).** A connected set of area 1 in a unit strip never beats the strip, for any c. In Lemma 1 with A = 1 and a < k, m <= c gives nc >= 1 - c, and (1-r)(r-c) <= (1-c)²/4 < 1 - c. So a dumbbell can win only as one piece of a larger set. Also, the sentence is proved only for pieces in a unit strip (or of area at most 2c). Suggested text: "A dumbbell in a unit strip can cost less than the straight strip of the same area only as a piece of a larger set, and only when no unit square holds more than 3 - 2 sqrt 2 = 0.1716."

5. **Claim page, "one long piece and any second piece costs strictly more" (small).** The proof has this for a piece of area more than c, and for c > 1/4. Say so. It is also true if "long" means longer than 1: a piece with area kc, k <= 1, and length a > 1 has p >= a + A/a >= 1 + kc >= k + c, because (1-k)(1-c) >= 0.

6. **Header of the proof (formal).** "requires: []", but Theorem 1 uses Section 5 of the lattice page. If the format allows it, record this.

7. **Cosmetic.** In the case n = 2, "(sqrt(κ)-s)² <= s²" needs the reason sqrt(κ) < 1 < 2s.

## Optional: more than Theorem 2 for free

Proposition 3 needs, for each large component, only that it fits into a unit strip or has k <= 2. For c >= 1/4 every component of area at most 1/2 has k <= 2. So Theorem 2 holds with the weaker condition "each component fits into a strip of width 1 or has area at most 1/2". The case c < 1/4 in Section 4 works too, with 1/4 in place of c. "Equality" does not change, since a single component has area 1. What remains open is then only: sets with one component of area more than 1/2 that is longer than 1 in both directions, and largest overlap below 1/2.

## What was checked

**Section 0.** p = V + H; f <= H; variation of f at most 2H, hence f(x1) - f(x2) + f(x3) <= H; p >= a + b >= 2 sqrt(A). Correct.

**Lemma 1.**
- a > 1 holds since A > c. Case a >= k: k >= sqrt(A) is equivalent to sqrt(A) >= c. This follows from A <= 1 (sqrt(A) >= A > c), the only use of A <= 1.
- Case a < k: the complement of [j,j+r] consists of unit intervals of total number j + (n-j) = n. The integrals are m = A - nc > rc and at most c - m; m <= c gives r < 1; h > c > t; c = rh + (1-r)t. The variation is at least 2(n+1)h - 2nt.
- Algebra: k = n + rh/c; h - c = (1-r)(h-t); p - k - c >= (h-c)(1-r/c) + n(h-t) = (h-t)[n - (1-r)(r-c)/c]. Each line recomputed, correct.
- (1-c)² <= 4c is c² - 6c + 1 <= 0, that is c >= 3 - 2 sqrt 2 = 0.17157. Used only here.
- Dumbbell example: c = 0.1, r = 0.55, t = 0.05, h = 0.0775/0.55 = 0.140909. Every window of length 1 inside the set holds exactly (r-x)h + (1-r)t + xh = c. V = 1.55, H = 2h - t = 0.231818, p = 1.781818. k = 1 + rh/c = 1.775, k + c = 1.875. So p is smaller by 0.093182, and the formula gives (h-t)(1 - 0.81/0.4) = -0.093182.

**Lemma 2.**
- Δ <= c < 1 from k <= 2, so u, v < 1 and the points x1, x2, x3 are in order. F/u - (A-F)/(1-u) <= H gives F <= u(1-u)H + uA.
- Each outer column interval and each outer row interval is missed by two of the four corner windows, so the mean loss is at most (F+F')/2.
- u(1-u)(1+v) + v(1-v)(1+u) = σ - σ² + uv(4-σ) <= σ - σ³/4.
- (1/2)[(1+A)σ + (α+β)/4] <= σ + (α+β)/8. Then A - c - Δ = 2 - 2c - k + kc = (2-k)(1-c). Correct; the contradiction is strict because p < c + k is strict.

**Proposition 3.** For c >= 1/2 all k_i <= 2; 1/4 > 0.1716. Small components: 2 sqrt(k c) - k = sqrt(k)(2 sqrt(c) - sqrt(k)) >= 0, strict for c > 1/4. The minimisation ends after finitely many steps, each strictly lowering the sum, with floor(1/c) areas equal to c and the rest. Correct.

**Formula (2) and comparison.** (2) recomputed.
- n = 1: (1 - 0.7071)² = 0.0858 < 0.09, 2s - 1 > 0.4142, and the second case, correct.
- n = 2: 2 - sqrt 2 = 0.5858. For s in (0.577, 0.586): κ > 0.912, sqrt(κ) - s < 0.423, square < 0.185, and 2(2s-1) > 0.308. Correct. At c = 1/2: S_2 = 1.414 > R = 1.25.
- n = 3: Ω(1/2) = -1/4 = 2(2 - 17/8). s0² = (sqrt 13 - 3)/2 = 0.302776, s0 = 0.550250, Ω(s0) = 0.3015. At 0.551: sqrt(κ) = 0.54203, difference 0.0090; s² - 6s + 3 = -0.0024 and decreasing. Ω increases strictly up to s0 and is positive from s0 to 1/sqrt 3, so there is exactly one crossing.
- Polynomial: (1 - s⁴ - 6s³)² = 4s⁶(6s-3) gives the stated one.
- Numbers, by hand with one Newton step from c = 0.2686547063: c* = 0.26865470623, distance 1.4626905875, excess 0.9954523898, small square 0.19404. They agree with the page and with the output of the program.

**Section 4.** Both functions are strictly decreasing; R^(-1) is correct. For c < 1/4, S_4(1/4) = 2 and R(1/4) = 17/8 contradict ε < 1. The cases ε <= ε* and ε >= ε* follow, also when c lies on the other side of c*. Largest overlaps of the two competitors: correct. "Equality": the logic is right (strictness for a < k; for a >= k: a = k, H = c, f = c, so E fills its box), but see item 1.

**Theorem 1.** (3) uses only n = 1 and c = 1/2 with n = 2. The maximal overlap exists (continuous in the position, tends to 0 at infinity). The scaling factors tend to 1, and overlaps change by at most |E_j Δ E|. The limit c' -> max(c, 1/2) is allowed as c < 1. R(c) - 1 = (1-c)²/(2c) = d²/(8-4d). Section 5 of the lattice page gives exactly the two properties used, for the same l^1 perimeter. Correct.

**Claim page.** The numbers 1, 3/2, 9/8, 0.194, 0.2687, 0.1716 are right. The fourth square grows with ε and equals the others at ε = 1. The first-order form sqrt(8ε) agrees with Theorem 1. In the picture the gaps between the squares are 0.78, which is enough for the largest overlap c*.

**Attempts to find a counterexample.** None succeeded.
- Strip and square, c = 0.3: p = 2.6333 + 1.0954 = 3.729 > 3.633 = 2R.
- Two or three squares with a rest, for c >= 1/3: covered by n = 1, 2 above.
- Pieces longer than 1 but of area at most c: p >= k + c, see item 5.
- Sets longer than 1 in both directions ("Not proved"):
  - An L with arms of width w costs as much per area as a strip, but its corner window holds w(2-w) > w.
  - Diagonal staircases that avoid two opposite corner cells of the box are covered by two windows, so k <= 2 and Lemma 2 applies.
  - Four blocks r x r' at the corners of a box, joined in a ring by bars of thickness t <= r' and t' <= r: p = 4 + 2(r-t') + 2(r'-t) >= 4, never below the four squares.
  - L-shaped triples of blocks: worse in the cases tried.
  
  This is no proof, but it supports what the page expects.

## Second reading

I read both repaired pages again in full, and the output file of the two searches. By hand only; nothing was run.

**The old items.**
- 1 (class of sets, two shapes at ε*): done.
- 2 (incomplete "Not proved"): done.
- 3 (search sentence): done.
- 4 (dumbbell sentence): done on the claim page; a reason is still missing on the proof page, see remark A.
- 5 ("long piece"): done, now proved in Proposition 3.
- 6 ("requires"): done, the argument is written out.
- 7 (reason for n = 2): done.
- The optional strengthening is in.

**Change of the class.** Sections 0 to 4 use only: sections consist of finitely many intervals, projections of components are intervals, the boundary length adds up over components. All three hold for finite unions of rectangles. Both competitors are in the class for every ε in question, so "attained" is literal. Nothing else is affected; (3) uses the special case of grid sets.

**Proposition 3, new condition.** A component that does not fit into a unit strip has both projections longer than 1, and k <= 2 by assumption, so Lemma 2 applies. For c >= 1/2 the condition holds since 2c >= 1. The new line on small components with a > 1: sqrt(A) < 1 < a, so a + A/a >= 1 + A, and 1 + kc - k - c = (1-k)(1-c) >= 0. The other components have p >= k_i, strictly for c > 1/4, so the sum is right.

**Theorem 2.** Case c < 1/4: area at most 1/2 is area at most 2 * 1/4, so Proposition 3 applies with 1/4 and gives 1 + ε >= 2. Case c >= 1/4: 1/2 <= 2c. Correct.

**Equality.** If there is a large component, strictness leaves only one component. Its area is 1 > 1/2, so it must fit into a unit strip, and Lemma 1 applies. If all are small, equality in p >= a + b >= 2 sqrt(ab) >= 2 sqrt(A) forces full squares, also for pieces that are not in a strip. Correct, and no longer empty.

**Theorem 1, approximation, checked as new.**
- The mean number of cells is |E|/η², so almost surely it is finite.
- The vector from a point to the centre of its cell is uniform in a cell around 0. So m(η) is a mean of |E Δ (E+u)| over small u and tends to 0.
- For almost every shift each centre is a density point of the section of E or of its complement, on both lines through it. So between two neighbouring centres of different kind there is an essential boundary point of the section, and different changes give different points. Each change is an edge of length η, and the mean over the shift of the sum over lines is the integral over lines. So the mean of P(E_η) is at most P(E).
- Markov: the probabilities are at most sqrt(m(η)) and at least 1 - 1/(1+λ) = λ/(1+λ). For small η both events occur together.
- Scaling to area 1 and the limit of the largest overlaps: correct. The definition of P on the claim page is the one used here.

**Claim page.** Theorems 1 and 2, the paragraph on the change and "Not proved" agree with the proof. The bounds printed for 36 cells are recomputed and right. That these lines are a true copy of the lost output I cannot check. The statements about the cited papers were again not checked.

**Remarks, none of them needed for the theorems.**

A. "Only as one piece of a larger set" (dumbbells, claim page) is true, but the proof page gives no reason for c < 3 - 2 sqrt 2. One sentence for the remark after Lemma 1: "If A = 1 and a < k, then m <= c gives nc >= 1 - c > (1-c)²/4 >= (1-r)(r-c), so p > k + c for every c."

B. The search is weaker than the page says. For 36 cells and c = 1/3 it reports 21, but the 2 by 18 rectangle has half boundary 20 and at most 12 cells in each window. That is exactly the bound. So the search can miss the best set even where the grid reaches the bound. (The program starts one run from this rectangle, but records a set only after a move.) Suggested addition to the last sentence of "Not proved": "and because the search missed the best set in at least one case (the 2 by 18 rectangle at c = 1/3)."
