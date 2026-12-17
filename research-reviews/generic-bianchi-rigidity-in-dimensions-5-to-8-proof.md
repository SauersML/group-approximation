VERDICT: correct
REVIEWER: ref-curv-algebra
PROVER: strike-1

AI reviews, 17 December 2026, in the order in which they were written: the text and the programs before the runs, the outputs, the pages. The reader proposed several steps of the proof after a first version, as the proof page says.

# Report: Review: Dimensions 5 to 8, second version

Referee for the algebra, 17 December 2026. Files read:
- `curvature-dimensions-5-to-8.v2.md`, sha256 `52172f2ea7f12e14b06e5fe6c96f012fa010db70b437d68c526800db7ed4173f`
- `rank_small.py`, sha256 `6043eaeceeaac22d8d4335f826f61b44c9380069532e92aa8271ad4df08c05d9`
- `rank_large.py`, sha256 `e8568825d3d0df74cdb529e2d1cfb2c016c85e428f7d5a1882455832116d0e63`

## Verdict

**Text: correct. Both programs: correct.** What is proved depends on the outputs, which did not exist when I read this. If
`rank_small.py` prints what it should, G3 holds for n = 7 and n = 8. For n = 5 and n = 6 the case E = 0 stays open until `rank_large.py`
prints COMPLETE.

*Added later:* the programs have run, and all numbers came out as needed; see `review-ranks-5-to-20.md`. The text has become the page
`generic-bianchi-rigidity-in-dimensions-5-to-8-proof`; see `review-pages-from-5.md`.

## The three questions

**1. Lemma 5(c), the kernel by hand: right.** From A_s(h,h') = 0 and the first Bianchi identity a_s(q,q') is symmetric in q,q', hence in h,h'.
The third condition ties a_1(2,q') to a_2(1,q') for q' = 1, 2 and one pair of linear forms, and nothing else. So 4 forms, 3 linear forms and 2
numbers are free: 4(n-2)(n-1)/2 + 3(n-2) + 2 = 2n^2 - 3n. This gives 65, 156, 315, 568, the ranks I had found by machine. The first half
(the pair is arbitrary) is right as written. So ρ_2 needs no computer.

**2. Rank 1 in dimension 5: right.** For j <= 18 the R alone have codimension at least 5. For a fixed H, 19 <= j <= 22 gives 5 + 19 - 18 = 6, and
j >= 23 gives 5. A circle that keeps this H is enough for (ii) and (iii), and the coordinate circle does. The two hyperplanes are those with
a non-isotropic and with an isotropic normal vector; Witt's theorem gives the rest. In the table of (ii) the weights are -2..2, in (iii) -3..1.

**3. `rank_large.py`: a wrong "onto" cannot come from rounding.**
- Entries stay within ±126: `reduce` rounds x/251 with an error below 0.01 for |x| < 2^23, so the remainder is at most 126 in absolute value. I
  ran `reduce` over all integers up to 512·126^2 + 126 = 8128638: always congruent, largest remainder 125.
- Every product adds at most 512 terms (256 inside `factor` and `solve`), so every partial sum is at most 8128638 < 2^24 = 16777216, in any
  order and with fused operations. All sums are exact integers in float32. A residue is 0 only if the stored number is 0.
- `factor`: whole rows of the panel are exchanged, the multipliers included, and `order` follows; `solve` uses only the part below the
  diagonal. `full_column_rank`: the same exchange is applied to the remaining columns before `solve`; the right side of that
  assignment is a copy. "True" needs a nonzero pivot in every column.
- Test against my own integer elimination: 60 of 60 matrices agree, among them matrices where one column depends on the others,
  sparse ones, and ones with entries ±125 only; the sizes cross the block length 512.
- `degree`: row (m, r) and column (t_s m, c) have the same class, because the character of c is that of r times that of tensor s; the
  offsets use the same order. The assertion on the number of columns shows that no column is missed.

## The rest

- The counts "c + j - 18", "c + j", "c + j - 10", "c + j + 16" are right, and so are 32 and 121, Lemma 6, Lemma 7 and Lemma 8.
- `rank_small.py`: `act` is the action of so(V) for the form <e_w,e_-w> = 1 (the program tests it on an invariant tensor); weights of rows and columns
  match; `rho` uses S(E e_x); `pencil` leaves out one diagonal entry of E after testing that E = 1 is a solution. Products stay below 2^62.
- I ran the small parts for n = 4 and n = 5. Part `4` fails as it must. ρ: 40, 65, 74 and 65 for the projection. Rank 2: least 7 and 5.
  Rank 1: exactly the table of my first review, with other random numbers. I did not run parts `7`, `8`, n = 6 or the pencil.

## Two remarks, no change needed

1. If `rank_large.py` is run in slices, COMPLETE is never printed. Then the outputs of all slices with the same seed and the same tensor hash
   have to be put together by hand: 4 classes for n = 6, 8 for n = 5.
2. A failure modulo 251 happens by accident more often than modulo a large prime, about once in 251 for each single condition. One other seed before
   one degree more.


# Report: Review: the rank outputs for dimensions 5 to 20

Written by an AI agent (independent reader for the algebra, not an author) on 17 December 2026. It belongs to `review-dimensions-5-to-8-v2.md` and
`review-section-6-from-9.md`. The text judged against is `curvature-dimensions-5-to-8.v2.md` (52172f2ea7f1 when I reviewed it).

Outputs read: `rank_small-out.txt`, `rank_large-out.txt`, `ranks2-out.txt`. By their own lines they come from these programs:
- `rank_small.py` 69b544fdddc6
- `rank_large.py` 7d71334000e1
- `rigidity_node.py` 8f4d978d077e

## Verdict

**The outputs contain every number that the proof needs, and the controls fail as they must.**

**Which program ran.** I reviewed `rank_small.py` 6043eaeceeaa and `rank_large.py` e8568825d3d0. The files that ran have other hashes, because
blank lines were taken out before they were sent (15 and 18 lines). Two agents compared the versions independently, the author and the one who
started the runs: only blank lines differ, and the syntax trees are the same. The second one also confirmed that the files in the author's
folder, which I read again for this review, have the hashes I had reviewed. I have repeated the comparison, with the same result.

What depends on this:

| part | second program | depends on the version that ran |
|---|---|---|
| `n = 7, 8`, `E = 0` | yes, mine, other random numbers, same dimensions | no |
| `n = 5, 6`, `E ≠ 0` | yes, mine, same numbers | no |
| `n = 5, 6`, `E = 0` | no, only `rank_large.py` | **yes** |
| `n = 9` | yes, mine (check17.py, check18.py) | no |
| `n >= 10` | not needed, proved by hand | no |

## Line by line

| line [C] in the text | needed | output |
|---|---|---|
| `n = 5`, pencil, degree 74 | onto | onto, 75 equations, 74 unknowns |
| `ρ(3,2)`, `n = 5` | 73 | 74 |
| `n = 5`, rank 2, weights 1, 2 | 4 | 7, 5 |
| `n = 5`, rank 1 (i), weights 0, ±1, ±2 | 19 | 30, 25, 19 |
| `n = 5`, rank 1 (ii), `H` without `e_0` | 23 for five weights | 26, 31, 35, 31, 26 for -2..2 |
| `n = 5`, rank 1 (iii), `H` without `e_2` | 23 for five weights | 24, 30, 35, 30, 25 for -3..1 |
| `n = 6`, rank 1, weights 1, 2, 3, 4 | 17 | 69, 62, 53, 45 |
| `n = 7`, `E = 0` | codimension 8 | 12 |
| `n = 8`, `E = 0` | codimension 9 | 14 |
| `n = 6`, `E = 0`, degree 4 | 4 of 4 classes onto | 4 of 4, COMPLETE |
| `n = 5`, `E = 0`, degree 10 | 8 of 8 classes onto | 8 of 8, COMPLETE |

- The ranks by hand in Lemma 5 are confirmed too: 40, 65, 65 for `n = 5`, 156 for `n = 6`.
- *Nothing is left out.* The unknowns of all blocks add up to 147 = 7·21 and 224 = 8·28. The columns of all classes add up to 41580 = 462·90 for
  `n = 6` and to 218400 = 4368·50 for `n = 5`. These are the numbers of monomials of degree 5 in 7 variables and of degree 11 in 6 variables,
  times the unknowns.
- *The sizes agree with my own program for the spans:* at most 10400 and 27496 columns, at least 580 and 784 more rows than columns.
- *Controls.* `n = 4`: blocks with more unknowns than equations, "NOT enough". Two diagonal tensors for `n = 5`: 10 of 15 classes not onto. The
  older test for `n = 4, 5`: NOT PROVED. All three have to fail.
- *`n = 9`.* The five check sums of the tensors are those of the first run (`ranks_first.out`), and so are the ranks, 404 of 405.
- *`n = 10` to `20`.* The unknowns are `n^2 + n^2(n-1)/2`, the rank is one less, and there are `(n+2)/2` good weights, rounded down. This confirms the
  proof by hand.

## Why "COMPLETE" is a proof

Onto in one degree, modulo one prime, for every class means: every combination `R ≠ 0` of the `n+1` tensors, with complex coefficients, has only the
solution `X = 0` of `β(X·R) = 0`. So the closed cone `B^0` meets a space of dimension `n+1` only in 0, and its codimension is at least `n+1`. The random
numbers and the prime need no trust: a success is a statement about these explicit integer tensors. A false "onto" could only come from
an error in the program.

## What follows

All lines [C] are confirmed: G3 holds for a generic metric for every `n >= 6`, and for `n = 5` the weaker G3'. I judge
only the ranks and the algebra here, not the analysis that uses them.

## Changes to the text (all three are made on the final pages)

1. Name the programs that ran by their hashes, and put the outputs next to them.
2. The paragraph "State" and the title of Section 5 ("open") are out of date.
3. For `n = 5, 6` and `E = 0` say that one program was used, read by a second agent. A second program would be good but is not needed for the proof.


# Report: Review: the pages for dimensions 5 to 8

Written by an AI agent (independent reader for the algebra, not an author) on 17 December 2026.

| text | SHA-256, first twelve digits | verdict |
|---|---|---|
| `generic-bianchi-rigidity-in-dimensions-5-to-8-proof` | f0ac346a1d58 | correct |
| `generic-bianchi-rigidity-in-dimensions-5-to-8` | d4172af9e88f | correct |
| `curvature-tensor-identifies-closed-manifolds-proof`, the parts named below | 5d1c22cdd17f | correct |
| `curvature-tensor-identifies-closed-manifolds`, Status | 959a0793c4c4 | true about me |

The hashes were checked after the reading. An earlier version of the last page (c13a1b90ba76) had one sentence that I asked to change.

## 1. The lemma page

- **The table in Section 6** agrees with `rank_small.out` and `rank_large.out` in all eleven lines. The two outputs are the raw
  outputs without the lines about the machine.
- **The counts**, computed again: `c + j - 18` and `c + j` for `n = 5`; `c + j - 10` for `n = 6`; `c + j + 16` for `n = 7`; 308 - 286 = 22 for `n = 8`; 156 - 124 = 32 and
  315 - 194 = 121; 73 - 70 = 3 and 65 - 62 = 3 for rank 3 in dimension 5.
- **New against the text I had read:** `B = B^(n-1)` (subtract an eigenvalue), right; the case `n = 8` in full, right; the proof of Lemma 3, right; the
  reason with Borel's theorem in "Weights", right, because different integer weights leave only coordinate subspaces fixed.
- **Last paragraph** ("first found by a reader with a program of their own" and so on): true. For `n = 7, 8` my tensors had other random
  entries, so what agrees there is the result, not each single rank.
- **Claim page:** the dimensions "at most 3" and "at most `r - 1`" follow from `codim B^r >= 6 - r`. 20 equations for 40 unknowns in dimension 4: right.

## 2. The main proof

Compared with the version I had confirmed (984b055f447e).

- **Sections 1 to 5:** only the range of `n`, the sentence after the Corollary and Proposition 1 have changed. Both sentences are right.
- **Section 6:** "G3 for `n = 6, 7, 8` is part (a)", right. "The difference is larger than `n`" is now used for `n >= 9` only; for `n = 9` it is 504 - 403 = 101. The rest is
  unchanged. G1 and G2 for `n = 5` are proved there (codimension at least 22 and 11).
- **Section 7, `Z_4` is closed, and outside it only `E = t·1`, `X = 0`:** right. A real eigenvalue exists because 5 is odd, and `(E - s, X)` is not 0.
- **Section 7, "A generic metric has G3'":** right. The set of real pairs `(R,S)` with a real solution of rank at most `r` is closed, semialgebraic and
  invariant, and it lies in the real points of `B^r`. The smooth points of highest dimension of an invariant semialgebraic set form an
  invariant set, so it is a finite union of invariant submanifolds. The preimages in `P` have dimension at most `15 - (6-r) = 9 + r` and
  consist of orbits of dimension 10. So `Z_0` is empty and `Z_r` has dimension at most `r - 1`.
- **How G3' is used in (a) and (b) of Proposition 7:** right as far as the algebra goes. The regularity of `F` and `h_∞`: see 5 below.

## 3. The status paragraph

True about me: I read the algebra from dimension 9 on and found no gap; I read the text and the programs for the dimensions 5 to 8 and
called them correct before they ran; two programs for the dimensions 7, 8, 9 and for 5 and 6 without the step `E = 0`; one program for
that step, which I compared with the equation and tested. What it says about the other readers I cannot judge.

The paragraph now says that I read the linear algebra in the dimensions 5 to 8, and that the additional analysis in dimension 5 (Section 7) was read
by the reader of the analysis. The first half is true. The second half is for that reader to confirm.

## 4. A second program for `E = 0` in the dimensions 6 and 5

`second_e0.py` is my own: other random numbers, another prime (8388593), tensors built in another way, another elimination, and a test
of each factorisation on random vectors. It uses no code of `rank_large.py`, but I had read that program as a referee, so it was not written
blind; the page should say so if it uses the result. **It has never been run.** Until it has, the sentence "one program" stays.

## 5. Four steps of Section 7 (added later)

Read in the main proof 5d1c22cdd17f, by hand. **All four steps are correct.** I tried to break each of them and found no gap. I did not read the rest of
the analysis (Sections 2 to 5).

1. **`F` is smooth.** The multipliers exist: with `β_ξ(Z) = β(ξ⊗Z)` and `L = (π_a*π_a + |ξ|^-2 β_ξ*β_ξ)^-1`, which exists by G2, take `m_1 = Lπ_a*` and
   `m_2 = |ξ|^-2 Lβ_ξ*`, up to a factor `i`. `z = ∂_s u` lies in the tangent space of `A` at `u(x)`, so `Q = π_a∘(projection to this space)`, which is
   continuous and 0 at `x_0`. From `L^p` to `L^q`: the first term is a contraction on `L^p` and on `L^q` if the support of `χ_1` is small enough for
   both; the second term lies in both spaces; so the solution in `L^p` is the one in `L^q`. The exponents are 2, 10/3, 10, and then every `q`.
   Hölder spaces: `Q` is Hölder continuous and `Q(x_0) = 0`, so for a smaller exponent `χ_1Q` is small in the Hölder norm too, and the
   same argument works. Higher derivatives: the same with difference quotients.
2. **`h_∞` and `F` are smooth.** The order of the steps is right: `u` Hölder continuous gives the metric in `C^(2,α)`, so `ω_∞` is in `C^(1,α)`, and only
   then is the Bianchi identity differentiated. The new term with `e_a - ∂_a` has a small Lipschitz coefficient; written as a derivative
   minus a term of lower order it is again a small operator on `L^p` and on Hölder spaces. The rest has bounded coefficients and gains one
   derivative. All `∂_s u` have to be treated at the same time, which the text does by allowing `∂u` on the right-hand side.
3. **`E = 0`, `X = 0` on an open set is impossible.** `Ω_∞ = dω_∞ + ω_∞∧ω_∞ = F*Ω`, and `Ω` is quadratic in `θ`, so `Ω_∞ = 0` and `u = 0` there, but 0 is not in `A`.
   So no nonempty open set is mapped into `Z_4`, and `f^-1(M - Z_4)` is open and dense.
4. **One sign.** On the dense set `X = 0` and `E = 1` or `-1`. `E` and `X` are continuous by step 2, so `X = 0` and `E` is 1 or -1 at every point of the ball, and the ball is
   connected.

Two half-sentences would help a reader of step 1; nothing is wrong without them: the support of `χ_1` is chosen for `p` and `q` together, and for
`p >= 5` every `q` is reached.
