VERDICT: correct
REVIEWER: deep-dynamics-reader-two
PROVER: deep-dynamics

Read on 17 December 2026 by an agent that had not taken part in the work, with OpenAI's paper open and the task to break the proof.

**What was checked.** Sections 3 to 5 of OpenAI's paper line by line for every use of time, entropy and the finite alphabet. Mixing is used there once, for the independence of fewer than k last-axis planes, and "to infinity in G" is what is needed. The class of continuous extensions is closed under inverse limits, and saturation is applied only to the extensions of Lemma 3.4, which are continuous. The reduction to a countable dense subgroup, the function F_b, the direction of the permutation of the blocks, the open subgroup H, the change of variables and the limit for almost every fixed u are right.

**Tries at a counterexample.** Suspensions of Ledrappier's example and products with them are not mixing. Co-induction from Z^2 to R^2 is mixing and not mixing of order 3, but not continuous. Actions of R x Z^2 on marked Poisson points are not mixing. A skew product over a mixing action of R^2 with Ledrappier's system as fibre seems to fail because its cocycle spreads out; this last point is a sketch.

**Repairs asked for, all small.** The sign of the tuples in Step 0; some missing places in the table; a missing conjugate; the citation of Tikhonov's theorem; "second countable" in the title. They were made after the reading.

**Not checked.** The correctness of Sections 3 to 5 of OpenAI's paper for one transformation; the papers of Ryzhikov (1996) and Tikhonov (2015); whether the result is new.

---

# Second review: every mixing action of R^n is mixing of all orders

**Reviewed:** repository `SauersML/group-approximation`, commit `3ce87d678b5`, the pages
`research/mixing-actions-of-rn-are-mixing-of-all-orders.md` (claim) and
`research/mixing-actions-of-rn-are-mixing-of-all-orders-proof.md` (proof).

**Source used by the proof, called [O]:** OpenAI, *Rokhlin's multiple-mixing problem for one transformation*, 23 September 2026, 40 pages, git blob `8d646c142fc3`, the same file as at the commit cited on the page. Sections 3, 4 and 5 were read completely, line by line, partly in the PDF itself because the extracted text loses bars and accents. Sections 1, 2, 6, 7 and 8 were read for what the page says about them.

The reviewer is an AI agent who had not seen the claim before. The earlier review in the same commit was not read before this verdict was written.

## Overall verdict: correct

No gap and no wrong step was found, neither in the proof page nor in Sections 3 to 5 of [O]. No repair is needed for the truth of the theorem. Some additions are recommended at the end.

| Part | Verdict |
|---|---|
| Step 0, the witness | correct |
| Step 1, transfer of [O], Sections 3 to 5, to a countable dense group `Γ` | correct |
| Step 2, a small time moves no block | correct |
| Step 3, a block that stands still is not correlated | correct |
| Remark 1 (no entropy; discrete groups) | correct |
| Remark 2 (`Q_p²`) | correct, given the companion page on the square of a Prüfer group, which I read once but did not referee |
| Consequence for `Z^n ⊂ R^n` | correct, and it can be made stronger (see below) |
| "Continuity is needed" (co-induction) | correct |
| Priority statement | nothing found against it; one earlier paper should be added |

**The step that carries everything** is the row "Proposition 3.2, saturation" together with the row "Lemma 3.4" in the table: the saturated extension `Y` must still be a *continuous* system. If this failed, Step 2 would have nothing to stand on. It holds, for the reason given under question 3.

## Step 0

- *Existence of `Γ`, moving the tuples.* `G` is separable, so `Γ` exists. `μ(gA Δ g'A) = 2(μ(A) - μ(A ∩ (g'-g)A))`, which tends to 0 when `g' - g → 0`. Moving each `d_i(b)` inside a fixed compact neighbourhood keeps "differences → ∞".
- *Sequences are enough.* A second countable locally compact group is a countable increasing union of compact sets whose interiors cover it, so a failure gives a sequence of tuples.
- *Continuity on `X`.* Clear for functions of finitely many coordinates; they are dense and the operators are unitary.
- *The least order.* `k` is the least failing order for `G` on the original space. Lower orders hold there for all sets, so on the factor `X`, and for tuples in `Γ` in particular. Expanding `∏(1_(A_i) - μ(A_i))`, all proper subproducts converge to the products of the means. So the centred integral is the discrepancy plus `o(1)`. Correct.
- *Signs.* `1_(dA)(ω) = 1_A((-d)ω)`, as the page says.
- The original space may be non-standard. Only its factor in `𝒜^Γ` is used.

## The six questions

### 1. Where [O] uses that time is Z

I went through Sections 3 to 5 for every use of time. This is the complete list.

| Place | Use | For `Γ` |
|---|---|---|
| Section 2 | past tail, ordered layouts, entropy | not used; replaced by Step 0 |
| 3.1 | layouts `d_1 < ... < d_k`, sums `Σ d_(j_l)(b_l)` | only the differences matter, never the order. Fixing *any* axis adds a common translation because `Γ` is abelian. Mixing of order `s < k` is applied to fixed functions translated by `d_j(b_n)` along a free ultrafilter in `b_n`; the differences leave each compact set of `G`. |
| Definition 3.1, Prop. 3.2, Lemma 3.4 | factor maps commute with time; componentwise time | literally the same for a countable group |
| 3.3, 3.5, Prop. 3.5, Section 4, 5.1 | none | time does not occur |
| (11), end of 3.4 | conull sets intersected over all integer translates | over `Γ`, countable |
| Prop. 5.2 (3) | `[χ] ↦ [χ ∘ T_Y^(-1)]`; conull sets again | for each `g ∈ Γ`; countable |
| Lemma 5.3 | the unitary `V` commutes with `M_st` | each `V_g`, with `V_gV_h = V_(g+h)` |
| (52), (53) | coordinates `(n, r) ∈ Z²` | `(n, g) ∈ Z × Γ`, still countable; `ψ(gz) = S_gψ(z)` with `(S_gc)_(n,h) = c_(n,h+g)`, so `S_gS_h = S_(g+h)` holds exactly |
| **(49)** | one automorphism `G` of the group `L`, and its *powers* | **this is the only place where one generator is really used.** For `Γ` one gets an automorphism `A_g` of `L` for each `g`, but `g ↦ A_g` need not be a homomorphism. The page does not use (49); it uses only the permutations `S_g` of the index set, and these do form an action. |
| Prop. 5.5, (58), (59) | `s_r(u) = c_b(T_U^r u)`; zero entropy and finite alphabet in the statement | only the choice of `b` with `∫c_b dν > 0` is used. Its proof uses neither entropy nor a finite alphabet. |

There are no past and future, no Pinsker algebra, no Rokhlin towers in Sections 3 to 5. *Uncountably many null sets never occur*: the whole proof after Step 0 uses only the countable group `Γ`, and the topology of `G` enters only through the word "near".

### 2. Averages over intervals of time

There are none in Sections 3 to 5. They occur in [O] in Section 2 (entropy rate) and in Section 6 (the averages `1/N Σ`), and both are not used. So no Følner sets are needed. Step 3 uses a limit along one sequence `g_j` instead of an average. Lemma 5.4 has powers of the operator `M`, but no averages.

### 3. Continuity, orthogonality, phases, multiplicity, almost every `u`

- **`Y` is continuous.** The page restricts the class of array objects to continuous ones and then saturates *inside this class*. That is legitimate:
  - the first object (`Y = X`, constant parameter) is in the class;
  - inverse limits stay in it: functions from finite stages are dense in `L²` of the limit and the operators are unitary;
  - the proof of Prop. 3.2 takes suprema only over extensions in the class, so it works for the smaller class word for word;
  - every later use of saturation, that is (8), (12), (14) and (19), is for an extension supplied by Lemma 3.4, and these are in the class, because `Y^I` with the law `m_1` and the componentwise action is continuous (products of bounded functions of one component), and its parameter space is a factor of it.

  I looked for a use of (4) for any other extension and found none.
- **No measurability of `g ↦ S_g` is needed.** The proof never lets a connected group act on the index set. It shows directly that `S_g = id` at `b` for `g ∈ Γ` near 0.
- **Orthogonality.** `F_b(y) = Σ_(l ∈ B_b(u(y))) χ_(u(y),l)(y)` is measurable, since `χ` is jointly measurable and `E_b` is a measurable set of labels. On the fibre over `u` the function `F_b(g·)` is a sum of unit vectors, one on each line of `B_(S_g^(-1)b)(u)`. Phases are free, but they play no part: if the two blocks are different they are disjoint sets of pairwise orthogonal lines. So the inner product is 0 on almost every fibre, hence globally. `||F_b(g·)|| = ||F_b||` because `m_0` is invariant. So the distance squared is `2m_b ≥ 2`. Correct.
- **Multiplicity.** Distinct labels are distinct lines (Lemma 4.2 of [O]), so there is no multiplicity. If `S_gb = b`, the labels inside the block may still be permuted, with phases depending on `u`. The proof allows for this.
- **Almost every `u`.** The estimate is integrated over `u`, so no choice for single `u` is made. The neighbourhood `W` depends on `b`, not on `u`.

### 4. The last step

- `Γ_b ⊇ Γ ∩ W` and `Γ` is dense, so the closure `H` of `Γ_b` contains the open set `W`. So `H` is an open subgroup. It is not compact by assumption. `Γ_b` is dense in `H`, so it meets `H \ K` for every compact `K`. This gives `g_j ∈ Γ_b` with `g_j → ∞` in `G`.
- *Which subgroup is used for mixing?* Only the sequence `g_j` in `Γ_b`, for pairs of sets, on `X`. The closed copy of `R` is not used directly. What is needed is that no open subgroup of `G` is compact. For `R^n` one may choose the `g_j` in any direction.
- *What stays fixed?* Not the correlation for one `u`, but its integral: `∫c_b(gu) dν(u) = c` for all `g`, because `ν` is invariant. For fixed `u` one has `c_b(g_ju) = Σ_(l ∈ B_b(u)) |∫ f(g_jx) χ_(u,l) dη_u|`: the finitely many lines on the right don't depend on `j`, exactly because `S_(g_j)b = b`. Since `x_*η_u = μ_X`, each summand is `|∫_X f(g_jx) φ dμ_X|` with a bounded `φ` not depending on `j`, and tends to `|∫f ∫φ| = 0`. Bounded convergence gives `c = 0`. Correct.

### 5. Induction on the order

There is no induction, only the least failing order. It is used in one place, the independence of at most `k - 1` last-axis planes in 3.1. There the tuples are subfamilies of `d_1(b), ..., d_k(b)` whose differences leave every compact subset of `G`, which is exactly the hypothesis of mixing of the lower order for `G`. Correct.

### 6. Why it does not prove too much

**(a) Ledrappier's action of Z².** Let `X` be the dual of `R = F_2[s^±1, t^±1]/(1 + s + t)`, with `f` the character of the element 1. With times `0, 2^n e_1, 2^n e_2` the law `ρ_1` is Haar measure on `{x_1 + x_2 + x_3 = 0}`. Its exact lines at each place are all characters. The transition operator `M` of Lemma 5.4 is the identity, so every block is one character. Time permutes the characters by multiplication with `s^a t^b`. `R` is an integral domain and `s^a(1+s)^b = 1` only for `a = b = 0`, so each nonzero character has trivial stabiliser. (This is for the first object. I did not compute a saturated one.) In the proof:
- Step 0, Step 1 and the displayed distance in Step 2 are true;
- `G` is discrete, `W = {0}`, `Γ_b = {0}`, `H = {0}`;
- **the proof stops at the sentence "By assumption `H` is not compact" in Step 2.**

**(b) Co-induction from Z² to R².** Let `Γ` be a countable dense group containing `Z²`. The action is mixing for `R²` and fails order 3 on `Z²`. The blocks are again single characters, each of one coset. A small `g ≠ 0` moves the coset, so `||F_b(g·) - F_b||² = 2` for arbitrarily small `g`. **The proof stops at "But the action on `Y` is continuous" in Step 2**; the hypothesis itself fails already in the second point of Step 0. The page is right that continuity can't be left out.

**(c) The ordinary suspension of (a) to R²** is continuous but not mixing (it has the factor `R²/Z²`), so the theorem doesn't speak about it.

**(d) A harder test, not on the page.** The most natural try at a counterexample for `G = R × Z²` is a noise. Take a stationary process with independent increments over the line, with values in Ledrappier's group `X`, and let `Z²` act on the values. This action *is* continuous. Let `Λ` be the invariant Lévy measure, possibly infinite. For a character `γ` put `A_γ = {γ = -1}`; then `E γ(N(I)) = exp(-2|I|Λ(A_γ))`. Mixing in the directions of `Z²` forces `Λ(A_γ ∩ hA_γ) → 0`. Ledrappier's relation gives `A_γ = h_nA_γ Δ h'_nA_γ` for all `n`, so `Λ(A_γ) = 2Λ(A_γ) - 2Λ(h_nA_γ ∩ h'_nA_γ) → 2Λ(A_γ)`, hence `Λ(A_γ) = 0`. So the construction gives only the trivial system, as the theorem predicts.

**The consequence for `Z^n`.** It is right: `Z^n` is closed in `R^n`, so differences that leave the compact sets of `Z^n` leave those of `R^n`. *It can be made stronger: the word "mixing" for the action of `R^n` is superfluous.* If a continuous action of `R^n` is mixing on `Z^n`, it is mixing. Write `g_j = n_j + r_j` with `r_j ∈ [0,1]^n` and pass to a subsequence with `r_j → r`. Then `μ(r_jB Δ rB) → 0`, so `μ(A ∩ g_jB) = μ(A ∩ n_j(rB)) + o(1) → μ(A)μ(B)`. **So a mixing action of `Z^n` that is not mixing of all orders does not extend to any continuous action of `R^n`.** For `R × Z^n` the word can't be left out, since `R` could act trivially.

## Sections 3 to 5 of [O], read on their own

The page says that the operator arguments of [O] were not checked on their own. I did check them. Every step could be followed. The points where I expected trouble:

- *Lemma 3.4* uses saturation in its own induction, but only for extensions with fewer parents, which are already known to be valid. Not circular.
- *Prop. 3.5, (13)*: the count `|P| + |A| - 1 ≤ k - 2` is what is needed for (12) at each step; (16) uses `k - 1` columns, which is a proper family.
- *Lemma 3.6* uses only the data `O_(1,j_0)`, so it is unconditional, as it must be.
- *Lemma 4.3* needs "given row `P`, two columns are independent", never three. Correct.
- *Lemmas 4.5 and 4.6*: the triples of parameters have product law. The comparison of `c` with an independent copy `c'` is right, and so is the passage from supports to a group. No bounded inverse is used.
- *Lemma 4.7*, the reverse inclusion, doesn't assume that `D` is closed under multiplication.
- *Lemma 5.1* handles all vectors `v` at once, so no measurable choice is missing.
- *Prop. 5.2*: `k ≥ 3` is used for the diagonal form of (41) and for the 0-1 argument `r = r²`.
- *Lemma 5.4*: a countable essential image follows from one common target fibre. This needs that `p_s` and `p_t` are independent, which holds since two slots are a proper family. Finiteness of blocks follows from (54).

Only misprint-level remarks: none that affects the argument.

## Earlier work

**In [O] itself:** no word on `R^n`, `n ≥ 2`, or on other groups of times. The introduction calls the distinction between one time generator and several "essential" and cites Ledrappier. Section 8 has endomorphisms and flows with one real time only. There are no closing remarks. A later paper of the same authors, *Pointwise Multiple Ergodic Averages for Mixing Transformations* (4 October 2026), uses saturated extensions of flows, but for another purpose. I read its introduction and most of Section 6 and searched the rest by words; it contains neither the statement nor the argument of Step 2.

**Elsewhere** (searches on 17 December 2026; abstracts and excerpts unless said otherwise). Nobody was found who proves the case `n ≥ 2` without extra conditions, or who remarks that the proof in [O] gives it.

- V. Ryzhikov, [*Multiple mixing, 75 years of Rokhlin's problem*](https://arxiv.org/abs/2411.07234), 2024, Section 3 (passage read in full): conjectures it for `R^n`, "more than 30 years ago". It gives the reason that flows allow small perturbations of joinings. *This is the germ of the idea of Step 2, and deserves a word of credit.*
- V. Ryzhikov, [*Stochastic intertwinings and multiple mixing of dynamical systems*](https://doi.org/10.1007/BF02259620), 1996: `R^n` under the condition that the stochastic centralizer is simple. The page cites it.
- V. Ryzhikov, [Sb. Math. 188 (1997)](https://mathnet.ru/eng/sm202): weaker condition ("ω-simple"), with `R^n` examples. Not on the page.
- **S. Tikhonov, [*Multiple mixing with respect to noncoinciding sets*](https://www.mathnet.ru/eng/tm4077), Proc. Steklov Inst. Math. 308 (2020), 229–237. Not on the page, and it should be.** From the abstract: a class of systems without multiple mixing that contains Ledrappier's example; "We prove that there are no multidimensional flows among such systems." This is the nearest earlier result. It concerns an extreme form of failure, not every failure. I could not open the full text.

Not seen in full, so not excluded by reading: the 1996 and 1997 papers of Ryzhikov and the 2015 and 2020 papers of Tikhonov.

## Recommended additions (none is needed for correctness)

1. Claim page, consequence: leave out "mixing" before "action of `R^n`" and give the three-line reason above.
2. Claim page: cite Tikhonov 2020, and credit Ryzhikov's remark on small perturbations.
3. Table: add the row "3.3, Prop. 3.5: time does not occur", and say in the row for Lemma 5.4 *why* (49) is avoided: for several generators the automorphisms need not form an action.
4. Step 2: say that `||F_b(g·)|| = ||F_b||` because `m_0` is invariant.
5. Status: Sections 3 to 5 of [O] have now been read for `Γ` by this reviewer. A reading by a human expert is still missing.

## What was not checked

- Sections 6 and 7 of [O] and the entropy part of Section 2 were read but not refereed; the theorem doesn't use them.
- The companion page on the square of a Prüfer group was read once without finding an error, not refereed.
- No computation was made and nothing was formalized.
- No safety or filter notice stopped any step.

*Note by the prover, not part of the review.* The recommended additions are made on both pages, except that the first and fourth point of the list are worded differently. After the review Tikhonov's paper of 2020 was found in full and read, and so were the parts of Ryzhikov's paper of 1997 about multiple mixing; the claim page now says what is in them.
