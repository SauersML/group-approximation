VERDICT: correct
REVIEWER: op-convex-referee-12
PROVER: op-convex

## Result

I found no error and no gap in the proof. Title and text claim what is proved. There are a few small remarks at the end; none of them affects a statement.

## What was checked by hand

**Lemma 4, every sub-step.**

* *Reduction to six elements.* For `X' ⊆ X` with `X\X'` below: an element of `E\X'` has all of `X'` above it, and `X'` spans; an element of `E ∩ X'` uses the property for `E ∩ X'`, and closure is monotone. Rank 0 is treated separately and correctly. For rank 1 or 2 the closure in a direct sum is the union of the closures in the parts, so the restriction of the map with fixed values at the added pairs is again a strong order map.
* *Exchange pair.* Symmetric exchange gives `f`. All four sets `T_0`, `T_1`, `T_0 - e + f`, `T_1 - f + e` are bases, so `T_0 - e` and `T_1 - f` are bases of both `R_e` and `R_f`. So there are no loops in `R_t`, and three of the four elements always contain one of these two bases.
* *Pairs and (a).* `{t,c,d}` is not a basis exactly if `{c,d}` is in `N_t`; the pairs in `N_t` are disjoint, so `P_t` exists.
* *(b).* For `P_e = P_f` it follows from (a) for the other index. For `P_e != P_f` the two divisions form a cycle of length four. A change of one value changes exactly one chosen element, so membership of `D_e(s)` in `P_f`, and of `D_f(s)` in `P_e`, is a function of the parity of the four values, and it is not constant. Exchanging the rule for one pair shifts one of the two functions. Correct.
* *Orders.* `T(s)` is a basis by (a). The three rules for the lowest element cover all cases exactly once.
* *Case 1.* `t` can be kept out of `E`, as at most one of `e`, `f` is in `E`. As `|E| <= 3`, at most one pair of `P_t` is inside `E`. If it is `{a,a'}`, both `s_a` and `s_{a'}` are free, so both parities can be prescribed independently; the same for `{b,b'}`. The three elements `t, d, j'` are a basis by (a).
* *Case 2.* `D_t(s)` depends only on the prescribed values. `s_e` decides whether `t` is the lowest, `s_f` then decides `t`. No circularity.
* *Case 3.* `s_c`, `s_e`, `s_f` are fixed in this order, and each condition uses only values that are already fixed. `c, c', d` are three different elements of `Z`, so they have rank 2 in `R_f`.
* The three cases cover all independent `E`. The remark on `K_4` is right: a division into three pairs can spoil at most three of the four triangles.

**(1), Lemmas 1 to 3, (2), (3).** The translation to the dual is right. In Lemma 1 all three positions of `e`, `f` were checked, in particular that the values chosen for `s''` agree with the values prescribed for `s`. In Lemma 2 I checked that `D\X` spans `Q/X`, that an element `j` of `D\X` with `X ⊆ cl(D - j)` must be in `D''`, and that the two flats of rank `r-1` agree. In Lemma 3, `|E|+1 <= a+1` consecutive numbers are different modulo `a+1`. The induction in (2) goes through matroids without loops of smaller size and not larger corank. The use of the theorem on disjoint bases in (3) is right.

**(4) and kappa.** With `2` in place of `r+1` the same argument gives two disjoint bases of `Q|X` with `rk(X) <= 3`, so Lemma 4 applies to a nonempty `X`. So `|Y| < 2a` for `a <= 3`, that is `kappa(a) = 2a-1`; for `a = 0` it says that a set of rank 0 is empty, that is `kappa(0) = 0`. For `a >= 4`, `|Y| < a(a+1)`. The jump from `kappa(3) = 5` to `kappa(4) = 19` is honest.

**Lemma 5.** (i) uses that `cl(J)` has rank `|J|` and is the intersection of the `cl(D - j)`, `j` in `D\J`. (ii) uses Lemma 3 for one loop and for one parallel pair of `Q`. Both correct.

**Part 1.** Conditional independence, Harris' inequality, the count `2N` of neighbours with the event itself included, the form `e p (D+1) <= 1` of the local lemma with `p` the largest probability, (L), (L'), the bound `N <= Del(r,n)`, the bound (D) and both simpler conditions are right. Opposite pairs are claimed only where (L) is used.

**Part 2.** For rank at most 3 the hypotheses of parts 3 and 4 of the scheme lemma hold for every basis `F != N_0`, since `|N_0\F| = |F\N_0|`. The scheme there has one order for each sign vector, so it is a full scheme. For corank at most 3, (4) with `Y = V` gives `d <= 2r-1`, so rank at most `r-1 <= 2`. This is a complete proof; no list of cases is needed any more.

**Part 3.** I also read the cited proof (function `alpha`, pair lemma, both properties (P1), (P2), part 1). It gives one order for each sign vector, and all bases have exactly `n` elements, so (P1) is enough.

**Part 4.** The two facts are in Section 1.1 of the cited paper in the form used (3-connected; rank within `beta sqrt(d)` of `d/2` for each `beta > sqrt(ln(2)/2) = 0.588...`), so `beta = 1` is allowed.

**(H'), (G), (5), (6).** `7/15 = (21/20)(4/9)` and `1/2` for equal pairs are right. The pairing of edges works for multigraphs, and the number of edges left over has the parity of `m`. In (G) the change of measure, Jensen's inequality, the inequality between harmonic and arithmetic mean and the final cancellation `S_v/k_v + 1/k_v = 1` are right. In (6), `n <= 2r + kappa(a) - 3a` is Lemma 5 (i) for this `J`; the column `a = 3` with `kappa(3) = 5` gives at most `25.55` against at least `33.71`. The tightest column is `a = 1` (26.63 against 26.51). The induction on `r` covers all `a <= r`.

**(7).** The conditions in the program are exactly those of the text, with the new `kappa`. The enumeration for `n <= r` is complete. The dynamic programming for `n > r` is complete: the values are added in increasing order, so the partial sums are the sums of the smallest `r-k` values, the cap `2n+r` is not smaller than any threshold, and the factor for pairs depends only on the number of values 2. `n` runs from 4 to `r^2 - 1`, which is all of `r+4 <= d < r(r+1)`.

**Title and statement.** They claim what is proved. In the reduction (5) every irreducible matroid that is left satisfies all properties of the finite list.

## Programs

All programs named here were written from the text by the referee, and all have been run. The program under review was run too, unchanged.

* **Lemma 4, six elements.** All families of triples of six elements that satisfy basis exchange: 2053 labelled matroids of rank 3, 38 classes (the known number). 17 classes have two disjoint bases, among them the graph `K_4` and the uniform matroid. For each class the map of the text was built 12 times, with random choices of everything the text leaves free (the two bases, `e`, `f`, the divisions, the rules allowed by (b), the names `a, a', b, b'`, the lower order), and the definition of a strong order map was tested for every independent `E` and all prescribed values. 40 more maps each for `K_4` and the uniform matroid. No failure. The assertions in between (exchange, disjoint pairs, (a), existence of rules for (b)) held too.
* **Controls.** Rules that violate (b): 6 of 6 maps fail. `t` always the lowest: 47 of 51 fail. One division for both `t` where the text forbids it: 5 of 5 fail.
* **Lemma 4 with both reductions.** 211 random vector matroids over the fields with 2, 3, 5 elements, with 1 to 7 elements, rank 0 to 3 and two disjoint bases: no failure. An independent set `X` fails, as it must.
* **Lemmas 1 to 4 and part 2 together.** 123 random matroids over the same fields, up to 8 elements, corank at most 3 or rank at most 3: a full scheme was built by the recursion of the text and tested with the fundamental circuits of `M`, that is by (ii) and not by the dual form. No failure. The control with one order for all sign vectors fails in all 123 cases.
* **Table of (7).** A second program (recursion from the largest value downwards, Delannoy numbers from the lattice path recursion) gives for each `r = 4,...,10` exactly the same sizes as the program under review: 8-14, 9-15, 10-17, 12-18, 15-20, and nothing for `r = 9, 10`. This is the table of the statement. The smallest difference of the two sides is 0.0426 (`r = 4`, `d = 14`; also checked by hand: `(16/9)^4 = 9.989` against `1 + ln 8361 = 10.031`), as claimed more than 0.04.
* **(H'), (G), number of pairs, (6).** Exact values of `p_B` for 250 random systems satisfy (H') and (G). The bound for the number of pairs holds against brute force on random multigraphs. The table of (6) was checked with exact fractions, and the inequality for `11 <= r < 200` and all `a`.

## Not checked

The statements about earlier results and history, the number of matroids of rank 4 with 10 elements, and the linked statements that were not supplied. The scheme lemma was taken as given.

## Small remarks

1. Table in (6), second row: the exact values for `a = 6, 7, 8` are `48`, `54` and `60.75`, not `47.99`, `53.99`, `60.74`. The printed numbers are still lower bounds, so nothing changes.
2. Part 3: the cited proof puts aside the case that `V` itself is independent. A free matroid of rank at least 4 is paving, so one could add "or the corank is 0, where every map is a full scheme" (or refer to part 2 for corank at most 3).
3. The sentence of the statement that binary matroids can be left out of the finite list needs a full scheme for them, not only the bound `2^d`, because Lemma 2 passes on full schemes. It is true by parts 3 and 4 of the scheme lemma: take for `phi_i` the rows of a representation `(I | A)`. The proof text does not mention it; one clause would help.
4. The proof names three check programs that are not in the list of artifacts of the statement. As they are not part of the proof, this is only a question of order.
