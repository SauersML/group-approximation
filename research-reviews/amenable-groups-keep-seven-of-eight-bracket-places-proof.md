VERDICT: correct
REVIEWER: op-latin-reader-2
PROVER: op-latin

**What was read.** The claim `amenable-groups-keep-seven-of-eight-bracket-places` and its proof, completely; the claim and proof of `bracket-rule-costs-only-at-two-neighbouring-letters` (called [B] below), to check that they are used in the form in which they stand; the statements, not the proofs, of `sofic-groups-without-ergodic-centralizer` and `abels-prufer-quotient-is-fp-sofic-with-fd-invisible-center`. I had not seen this work before.

**Result.** All three numbered statements are proved. **Errors: none. Gaps: none** that I found. Some sentences of the claim page say more than the pages prove, or can be read so; they are listed below and should be changed. They do not touch the numbered statements.

## The quoted theorems

| theorem | how checked | result |
|---|---|---|
| Exact tilings (arXiv:1502.02413) | read in the paper: Definitions 2.1, 3.1, 3.2 and Theorem 4.3 | `G` infinite, countable, amenable; `T` is `(K,e)`-invariant if `KT` and `T` differ in fewer than `e|T|` elements (left side); tiles are `Sc`; finitely many shapes, each containing 1. This is the quoted form, since `s -> gs` is injective |
| Matchings (Pippenger; Alon and Spencer 4.7.1) | not in the book; read as Theorem 4.5 of arXiv:2412.05522, which cites the book's 4.7.1 and states it for matchings | the quoted form. There the bounds on degrees and codegrees are strict (take `C` a little larger). A search result for another source has the extra condition `v >= D`; it holds here |
| Ryser 1951 | known from memory; confirmed by search results and by the statement in the Russian paper below, not in the original | `r + s - N` occurrences, so `2r - N` for a square. Correct |
| Balanced edge colourings | known from memory; confirmed by search results. The proof is short: if two classes differ by 2 or more, exchange colours on a path with one more edge of the larger class | correct |
| A finitely presented LEF group is residually finite | from memory and search results | correct |
| Theorem 5 of Glebsky and Gordon | read in the Russian original | the claim page reports it correctly: condition (5) there |

The passage from covers to matchings is right: the excess of a cover is at most `a'v`; a vertex in `k >= 2` edges uses `k <= 2(k-1)` of them; so at most `2a'v` edges are deleted, and at most `6a'v` vertices and the few of degree 0 stay uncovered.

## Lemma 1

- Fewer than `gn^2/b <= g^(1/2) n <= b` rows have `n - p(v) > b`; the same for columns and symbols. After deletion a row loses at most `b` triples through columns and `b` through symbols, so `n' - 2b <= p'(v) <= n'`. Correct.
- `3b <= m` holds if `9b <= 4n'`, and `m <= n'` if `4b < n'` and `n` is large. So `0 <= t < 1`. Correct.
- The mean of `n' - p''(v)` lies between `tn'` and `tn' + 2b(1-t) <= m - b`. A deviation of `b` has probability at most `2exp(-2b^2/n') <= 2exp(-2gn)`, and there are `3n'` numbers. So both parts of (1) hold together; the second is the sum of the lower bounds `tn' - b` over the rows. `tn' - b = m - 4b`, and `(m - 4b)n' >= m(n' - m)` is `m^2 >= 4bn'`. Correct.
- The empty cells have degrees at most `m` on both sides. With `m` balanced colours each new symbol occurs at least as often as the integer `n' - m`. An old symbol occurs `p''(w) >= n' - m` times. Ryser needs `2n' - N = n' - m`. Correct.
- Names: `N - n' = b + (N - n)` names are left for the new rows, columns and symbols, so `B` is a Latin square on `K'` and contains `P''`, a part of `P`. Correct.
- Sizes: `b/n` is about `g^(1/2)`, `m/n` about `2g^(1/4)`. Order of choice: `h`, then `g`, then `n_0`. Correct.

## Lemma 2

- *Free action.* (row, column) shows `g_1, g_2, g_2, g_3`; (row, symbol) `g_1, g_2, g_1, g_3`; (column, symbol) `g_2, g_3, g_1, g_3`. In each case all three occur, each by left multiplication on `G`. Correct.
- *Random tiling.* Each tile gets one name `(l,g)`; two tiles have different `g`, as `g` lies in `S_l g`. The condition at one element of `Gamma` looks at finitely many `g`, so the set is closed. It is kept by right translation, not empty, compact. Correct. (2) counts the pairs `(l, s^(-1))`. Correct.
- *Pairs.* `S_l g o` partition the orbit, by freeness. Another base point `ho` changes `q(g)` to `q(gh)`, which has the same law. Correct.
- *Codegrees* at most 1. Correct.
- *Degrees.* For fixed `(u,z)` the two events belong to different sets of pairs, so the mean is `q_l^2 n°`. All six cases of "same orbit" were recomputed:

| fixed | moving | first pair in one orbit | second pair in one orbit |
|---|---|---|---|
| `(u,z)` | `w` | `g_1=g_2=1`: first coordinate of `w` equal | `g_2=g_3=1`: second equal |
| `(u,w)` | `z` | `g_1=g_2=1`: first coordinate of `z` equal | `g_1=g_3=1`: second equal |
| `(z,w)` | `u` | `g_2=g_3=1`: second coordinate of `u` equal | `g_1=g_3=1`: first equal |

  At most `2|T°|n°` pairs are dependent, each adds at most 1 to the variance, so the variance is at most `2n°^2/|T°|`, and Chebyshev gives a probability at most `2/(b^2 q_l^4 |T°|)`. The degree is independent of the event that the pair is a vertex. Correct.
- *Number of vertices.* An orbit has at most `|T|^3` points in `K x K`, the variance is at most `n°^2 |T|^3`, against the square of the mean, `q_l^2 |T°|^8`. Correct. There are finitely many `l`, so one choice of the tilings serves all.
- *Hypotheses of the matching theorem.* `C = 1/q_l^2`, `D = q_l^2 n° -> infinity`, codegree `1 <= bD`, `v` about `3 q_l n°^2 >= D`. The shapes, the `q_l`, and so `C`, are fixed before `T`. Correct.
- *`P` is a partial Latin square.* A pair lies in one tile, the tile has one centre and one `l`, `s` is unique by freeness, and the centre is in at most one edge of `M_l`. The same for all three kinds. `sp` is in `K^3` by the definition of `T°`. Correct.
- *Size and near invariance.* `|P| = sum |S_l||M_l| >= (1-o(1)) n°^2 sum q_l|S_l|`. `g(sp) = (gs)p`, and at most `h|S_l|` elements `s` are lost for each `p`. Correct.

## Step 3

- *Order of constants.* First `F` and `e`, then `r`, then the error for Lemma 1, its `g` and `n_0`, then Lemma 2 with an error at most this `g`, then `T`. The text says only "let `h` be small", but no circle is hidden.
- *(3).* `(a,1,1)`: `u -> s(a)u`, `z -> z`, `w -> s(a)w`. `(1,1,a^(-1))`: `z -> t(a)z`, `w -> t(a)w`. `(1,a,1)`: `u' -> t(a)^(-1)u'`, `z -> s(a)z`, `w -> w`. All three identities follow as written. In the third the change from `u'` to `u` is injective, so "nearly all" is kept. `t(c)t(b)(x,y) = (x, c^(-1)b^(-1)y) = t(bc)(x,y)`. Correct.
- *Permutations.* The lemma of [B] keeps a value of `s'(a_i)` unless it meets an earlier `s(a_j)`. If values are missing from the start, the points without value and the values not taken are equally many, because `s(a)` is injective; Hall's condition is the same. `s(1)` is the identity on `K` and `L_1 = 1` on `K'`. Correct.
- *Blocks.* (2) of [B] gives a Latin square for any blocks. The rectangles exist by M. Hall's theorem, since the `L_a` (and the `R_c`) differ at every point. The corner needs `|K'| >= 2|F|`. The unit works because `L_1 = R_1 = 1`. Correct.
- *The seven places*, recomputed with `(x,i)*(y,j) = (A_ij(x,y), i+j)`:

| place | left side | right side | why equal | blocks left out |
|---|---|---|---|---|
| `FF.` | `L_(ab)(z)` | `L_a L_b(z)` | `s(a)s(b) = s(ab)` | `k=0` |
| `.FF` | `R_c R_b(u)` | `R_(bc)(u)` | `t(c)t(b) = t(bc)` | `i=0` |
| `F.F` | `R_c L_a(z)` | `L_a R_c(z)` | `s` and `t` commute | `j=0` |
| `FFF` | corner | corner | products in `F` | none |
| `F..` | `B(L_a u, z)` | `L_a B(u,z)` | (3), first | `j=0`, `k=0`, `j+k=0` |
| `..F` | `R_c B(u,z)` | `B(u, R_c z)` | (3), second | `i=0`, `j=0`, `i+j=0` |
| `.F.` | `B(R_b u, z)` | `B(u, L_b z)` | (3), third | `i=0`, `k=0` |

  In `FF.` and `.FF` the products `ab` and `bc` are in `F` by the convention of [B]; the corner gives `a*b = ab`. Products with the unit do no harm: `L_1 = R_1 = 1`. Correct.
- *A small test, run* (`referee/seven.py`). For `G = S_3` and `T = G` an exactly invariant Latin square `B` on `G x G` (36 elements) can be written down. With the `s` and `t` of the page and free letters in blocks 1 and 2 of 5, the three identities (3) and all seven places have no failure, while the bracket rule inside `B` fails for 19476 of 20000 random triples. This tests the sides, the order of the products and the inverses in Step 3, not Lemmas 1 and 2.
- *Initially subamenable groups.* An injective map of the piece into an amenable group that keeps the products in `F` sends 1 to 1, and all products asked for at the eight places are products in `F`. So the square for the image serves the piece. Correct.

## Parts 2 and 3

- Part 3 of [B] asks for `1/25600`, `1/100`, `1/2` at `...`, `F..`, `FF.`. If `G` is not LEF, there is an `F` for which no square meets all three. With `e <= 1/100` the other two are met, so `...` fails with a share above `1/25600`. `F` does not depend on `e`. Correct.
- *An amenable group that is not LEF is really supplied.* Abels' group of 4 by 4 matrices over `Z[1/p]` is finitely presented and solvable. Its centre contains a copy of `Z[1/p]`; one new relation kills a subgroup `Z`. The quotient is finitely presented, solvable, hence amenable, and contains `Z[1/p]/Z`. This group is divisible, so every map to a finite group kills it. So the quotient is not residually finite, and not LEF. Correct.
- *Not all sofic groups.* Part 5 of [B] is for countable groups; the group of the cited page is finitely generated. Correct, given that page.

## Wording that says too much

1. *Claim, "In plain words", last sentence:* "Then the square as a whole would be nearly a finite group". Not proved. The page [B] says itself that its proof "does not show that this group is close to the square". What is proved: the rows of the square would give a finite group that contains the piece. Use this, or cite the theorem of Levi for the closeness.
2. *Same paragraph, the sentence before:* "What it cannot do, if the group has no finite pictures". This is proved for some piece `F`, hence for all larger ones, not for every piece; `F = {1}` is a counterexample. Say "if the piece is large enough". The same limit belongs to "must fail" in the title. Also "far away from the piece" is a picture only: `...` runs over all triples.
3. *Table, row "all but `...`":* the rows for `FF.`, for "all but `FF.` and `.FF`" and for "all eight" describe the groups exactly. This row reads the same way, but gives only examples. As an exact list it would be false: the product of Abels' quotient and a free group of rank 2 is initially subamenable, so it has the seven places by the page's own remark, and it is neither amenable nor LEF. Write "among others all amenable and all LEF groups; not all sofic groups; exact class not known".
4. *"What was known", second item:* "The proof uses three known theorems". The proof page lists four (balanced edge colourings are missing), and through [B] it uses the theorems of Evans, M. Hall and P. Hall. Write "the main known theorems are".
5. *"Not decided":* "They have a sofic embedding whose centralizer is ergodic" is proved for countable groups only.
6. *"distinct_from", first item:* "one row of its table". The page [B] has no table; the table is on this page.

## Optional remarks

1. *Claim, "Setting":* the convention that products of neighbouring letters of `F` must lie in `F` is only referred to. It is worth a sentence, since "In plain words" speaks of every bracket with a letter from the piece. That sentence is still true: apply part 1 to the larger piece `F` united with `FF` and `FFF`.
2. *Claim, "In plain words":* "a few exceptions" means a small share, not a small number.
3. *Claim, part 3:* "strictly stronger than sofic" rests on `sofic-groups-without-ergodic-centralizer`, which by its own page uses a theorem from a preprint of Alekseev and Thom. One might say so.
4. *Proof, Step 3:* say that `h` in Lemma 2 is taken at most the `g` that Lemma 1 gives.
5. *Proof, Step 2:* say that a subgroup of an amenable group is amenable, for the group generated by `F`.
6. *Proof, head:* `d` is announced and never used; `L_a`, `R_a` are here permutations of `K'`, not of the whole square as in [B].
7. *Proof, `requires`:* the page on Abels' quotient is cited in the text but not listed.

## Not checked

- The proofs of the quoted theorems, and the wording in the book of Alon and Spencer and in the papers of Ryser, König, de Werra, McDiarmid, Vershik and Gordon, and Abels.
- The proof of `sofic-groups-without-ergodic-centralizer`, and the preprint behind it.
- The proofs in [B] were read again only where they are used here (block construction, corner with unit, lemma in Part 2, Parts 3 and 5); I found nothing wrong there.
- The sentence that searches found no statement of this kind; I made no search for earlier work.
- Lemma 1, the nibble and the choice of tilings were checked by hand only, not by a program.

**Weakest point.** None in the logic. The proof leans most on the matching theorem, and there on the fact that the constant `C = 1/q_l^2` is fixed before `T` grows; this is so.
