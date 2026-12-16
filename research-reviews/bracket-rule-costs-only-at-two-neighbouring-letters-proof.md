VERDICT: correct
REVIEWER: op-latin-reader
PROVER: op-latin

**What was read.** The claim `bracket-rule-costs-only-at-two-neighbouring-letters` and its proof, and the page of the cited claim `sofic-groups-without-ergodic-centralizer` (the statement only, not its proof). I had not seen this work before. Everything below was checked by hand, line by line. A small program for the block squares of Parts 1 and 2 was written (`referee/blocks.py`) but **not run**: the queue was full. No part of the verdict rests on it.

**Result.** All five numbered statements are proved. I found no gap that needs a new idea. The remarks at the end are about wording and do not touch the verdict.

## Preliminaries

- (1): `L_x(z) = L_y(z)` means `x*z = y*z`, so `x = y` by column `z`. Correct. The distance is invariant on both sides.
- Direction of the products: with the first letter free, `(a*b)*c = R_c R_b (a)` and `a*(b*c) = R_(b*c)(a)`. So `.FF` compares `R_c R_b` with `R_(bc)`, as written. `F.F` compares `R_c L_a` with `L_a R_c`. Correct.
- Corner with unit: the cells `(a,b)` with `a, b, ab` in `F` form a partial Latin square by cancellation in the group; Evans gives the completion for `|K| >= 2k`. As `a*1 = a = 1*a` for `a` in `F`, both `R_1` and `L_1` fix `F`, so the change to `o` keeps the table, and `1 o y = y`, `x o 1 = x`. Correct.
- (2) is a Latin square for every choice of the blocks: for a fixed left factor `(x,i)` the map `(y,j) -> (A_ij(x,y), i+j)` is a bijection, and the same for a fixed right factor. Correct.

## Part 1

Unit: `(1,0)*(y,j) = (A_0j(1,y), j)`. For `j = 0` this is the corner unit, for `j != 0` it is `1 + y = y`, as `1` is neutral for `+`. The same from the right.

The four products use the pairs `(i,j)`, `(i+j,k)`, `(j,k)`, `(i,j+k)`. Going through the places:

| place | blocks | pairs used | a pair is (0,0) if | share |
|---|---|---|---|---|
| `...` | all | all four | one of four events | `4/h^2` |
| `F..` | `i=0` | `(0,j),(j,k),(j,k),(0,j+k)` | `j=0` or `j+k=0` | `2/h` |
| `.F.` | `j=0` | `(i,0),(i,k),(0,k),(i,k)` | `i=0` or `k=0` | `2/h` |
| `..F` | `k=0` | `(i,j),(i+j,0),(j,0),(i,j)` | `j=0` or `i+j=0` | `2/h` |
| `F.F` | `i=k=0` | `(0,j),(j,0),(j,0),(0,j)` | `j=0` | `2k` elements, `k` the size of `F` |
| `FFF` | all 0 | corner, inside `F` | never fails | 0 |

All agree with the text. In `FFF` the conditions "`ab`, `bc`, `abc` in `F`" are just what is needed. The remark about `FF.` is right: for `c` outside the corner the two sides are `ab + c` and `a + b + c`.

## Part 2

- *Squares give soficity.* Correct, no unit is needed. For `.FF` one replaces `F` by `F` united with `F^(-1)`; then `R_(a^-1) R_(b^-1)` is close to `R_(b^-1 * a^-1) = R_((ab)^-1)`. Correct.
- *Lemma.* The points where `s'(a_i)` meets an earlier `s(a_j)` have share at most `e' + e_j` for each `j`. After dropping, `|D| = |E| = m >= 2k`. For `x` in `D` at most `i-1` values are forbidden, for `y` in `E` at most `i-1` points, namely the `s(a_j)^(-1)y`. So all degrees are at least `m - k >= m/2`, and Hall's condition holds: a set with more than `m/2` points sees all of `E`, a smaller one sees at least `m/2`. The number of steps is `k`, fixed before `e'` and `n`, so the errors can be made small. Correct.
- `t(c) = s'(c^(-1))` gives `t(c)t(b)` close to `t(bc)`. The right order for `.FF`.
- Hall's theorem on rectangles is used for `k` rows (block `A_0j`) and for `k` columns (block `A_i0`). The rows `s(a) x 1` differ at every point of `K`, so no column has a repetition. The two families sit in different blocks, so they cannot conflict. Correct.
- The five places: I recomputed each. `FF.`, `c = (y,k)`, `k != 0`: `s(ab)` against `s(a)s(b)`. `.FF`, `a = (x,i)`, `i != 0`: `t(c)t(b)` against `t(bc)`. `F.F`: `s(a) x 1` and `1 x t(c)` commute. `...`: with `i, j, k, i+j, j+k` nonzero all four pairs have both entries nonzero, share `5/h`. Unit: from `s(1) = 1`, `t(1) = 1` and the corner. Correct.

## Part 3

Constants with `u = 1/160`: `u^2 = 1/25600`; `2u = 1/80` and `8u = 1/20` are at most `1/10`; `16u = 1/10` exactly; `4u = 1/40`.

- At most `u n^2` pairs are not normal (Markov). Correct.
- `g[y]` is unique and injective, since two rows at distance at most `2/10` are equal by (1).
- (a) Fewer than `n/4` elements are bad. From at least `9n/10` elements of `B_g` one takes away fewer than `n/4` for `y_0` and fewer than `n/4` for `g[y_0]`; something is left. The error is `u + u` outside `8un` elements `w`. `d(g,g') <= 1/10`. Correct.
- (b) `8un + 8un = n/10` exceptions, error `4u`. For the inverse the element `g[y]` goes back to `y`. Correct.
- (c) `B_g` and `B_h` meet. One common value gives `<= 2/10`; no common value gives `>= 1 - 2/10`. Correct.
- The classes form a group. Transitive: `2/5 < 4/5`. Product well defined: `gh` and `g_1 h_1` are good and at distance at most `2/5`, so at most `1/5`. Associative: `ml` and `gm'` are products of clean permutations, so good, and at distance at most `2/5`. Unit: the identity is clean. Inverses on one side for every class are enough in a monoid. `T` is finite. Correct.
- The table of `F`: `F..` with share `1/100` gives `L_a` good (Markov with `1/10` and `1/10`). `d(gh, L_(ab)) <= 1/10 + 1/10 + 1/2 = 7/10 < 4/5`, and both are good. Different `a` have distance 1, so different classes. Correct.

## Part 4

- The reductions are right: `F..` and `..F` contain `F.F`; `.F.` contains `FF.`; `...` contains all.
- `FF.`, `.FF`: exact homomorphism on the piece into the permutations of `Q`, for `.FF` for the opposite group. Correct.
- `F.F`: `L_a` commutes with each `R_c`, so with `P`. `L_a p(1) = p L_a(1) = p(a) = p R_a(1)`, and `p R_a` is in `P`. So `L_a(O)` lies in `O`, and as `O` is finite and `L_a` injective, it is a permutation of `O`. `L_a L_b(1) = a*b = ab = L_(ab)(1)` is carried to all of `O` by `P`. Different `a` differ at the point `1`. Correct.
- *Stronger than stated.* The unit is not needed here. The argument only uses `1*a = a = a*1` for `a` in `F`, and this is part of the table of `F`, as `1` is in `F`. So "with unit" can be dropped in statement 4.

## Part 5

- `p` is a homomorphism by `FF.`, and different elements have distance 1. It is a sofic embedding in the sense of the cited page.
- Average: for `x` in `A_m` the row `c -> x*c` is a bijection, so there are `|A_m|(n_m - |A_m|)` pairs, and the mean over `c` of `|R_c(A_m) \ A_m|/n_m` is `r_m(1-r_m)`. Correct.
- Choice of `c_m`: outside at most `|F_m| e_m^(1/2) n_m` elements, `R_c` nearly commutes with all `L_a`, `a` in `F_m`. Each excluded `c` contributes at most 1, so the mean over the rest is still at least `r_m(1-r_m) - o(1)`. Correct.
- Internal sets: every measurable set of the Loeb space is internal up to a null set, and the assumption is only about sets up to null sets. Correct. Bounded `n_m` (finite `G`) does no harm.
- The citation: the page says that there is a finitely generated sofic group for which no sofic embedding has an ergodic centralizer, with the same definition of the centralizer and of ergodic. This is exactly what is used.

## Tests on easy groups

- Finite groups and `Z`: LEF, all statements consistent. `F = {1}` works in Parts 1 and 2.
- An amenable group that is not LEF: it is sofic, so Part 2 gives squares, and Part 3 says that these cannot also have `...` and `F..` small. In the squares of Part 2 the place `F..` does fail in general (`s(a)(b) + c` against `s(a)(b + c)`), so there is no contradiction. It has an ergodic centralizer (Paunescu, as quoted on the cited page), so Part 5 does not exclude it either.
- A nonsofic group: Part 1 gives squares in which six places are good. Part 3 then forces `FF.` to fail with share above `1/2` for some pair, and indeed in the squares of Part 1 it fails for all `c` outside the corner.
- Part 1 against Part 4: `2|F|` exceptions in `F.F` for every group, none for LEF only. No contradiction.

## Remarks (wording only; the verdict does not depend on them)

1. *Claim, "In plain words"*: "The rule has a price in one place only". There are two such places, `FF.` and its mirror image `.FF`. Better: "in one kind of place only", and "the third one anywhere, on the right or on the left".
2. *Claim, "What was known", E. Levi*: "For Latin squares the proof page has a short argument of its own." The proof page constructs the finite group `T` but does not say that the square is close to it. It follows quickly, and two lines should be added. `L_y` is good for all but `n/16` elements `y` (Markov on the pairs that are not normal), so `y -> class of L_y` is injective on at least `15n/16` elements. If `(y,w)` is normal and `y, w, y*w` are of this kind, the class of `L_(y*w)` is the product, since `2/10 + u < 4/5`; this holds for more than `4/5` of all pairs. And `|T| <= 10n/9`, since by (c) different classes use different pairs `(y, g[y])`. Otherwise weaken the sentence.
3. *Proof, Part 2*: "For `.FF` take `F = F^(-1)`" should read "we may enlarge `F` so that `F = F^(-1)`".
4. *Proof, Part 4*: "maps `O` into `O`": add "hence onto, as `O` is finite".
5. Not checked: the literature (Evans, Hall, Gordon and Glebsky, Ziman, Vodicka and Zlatos, Levi, Gowers and Long). The theorems of Evans and Hall are quoted in the form in which I know them.

**Weakest point.** Logically none stands out. Part 3 has the most constants, and in (b) the bound `16u = 1/10` is met with equality, which is enough. Part 5 depends for its last sentence on the cited claim, which by its own page rests on a preprint of Alekseev and Thom; the implication itself does not.
