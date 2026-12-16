VERDICT: correct
REVIEWER: alien-ref-gem
PROVER: short-alien

The proof of the statement is correct and complete. One side remark on the statement page is false and must be changed: "We expect equality in general" in the section "A formula that we did not prove". There is an exact counterexample below. The theorem does not use that remark.

**Checked line by line**

1. *Reduction to the largest value.* Compactness, the change from `C` to `-C`, and direct sums with weights inside `R^ω` are fine.
2. *First derivative.* `f'(0) = iτ(H[C,B])` and `AKA = -K` are right. `K^2` commutes with `A, B, C`, so `z_1` is central.
3. *Part with `K ≠ 0`.* `S = iJ` is a symmetry, `τ(z_1BC) = 2 Re τ(u*w)`, the measure `π` is positive, and folding `(s,t)` to `(|s|,|t|)` can only raise the value. The 2 by 2 model has the right laws.
4. *Second derivative.* The formula with coefficients 4 and -4, both free formulas (2), and the chain of inequalities are right. I went through all equality cases, also `γ = 0`, `|λ| = 1` and `δ`. The central summands `M_2(C)` or `C` and the rest with `B = C` are right.
5. *Nested part.* (3) holds; for the first inequality use `f ∧ r`. The rounding of `k` and `l` goes in the right direction, the count of dimensions gives `b ≥ 0`, and all limits are right. Fan and Pall, Theorem 1, is quoted correctly (compared with Theorem 1.1 of Li, Poon and Sze, *Generalized interlacing inequalities*). The cases `l = 0` and `l = k` are not in that theorem but are trivial.
6. *End.* The value is at least `m_+`, hence equal.

**Computed.** Second derivative formula on random 9 by 9 matrices: agrees to 14 digits. Formulas for `|PHQ|^2` and `|eHe'|^2` with random unitaries in place of `g`: agree within the random error (about 1 to 2 percent). Section 3 on random unitaries: agrees.

**The inequality for `τ(BC)`** is correct. One line is missing: the estimate is shown for rectangles `E × F`. Take partitions into finer and finer rectangles; the sums of `(π_1(R)π_2(R))^{1/2}` converge to the integral of `(dπ_1dπ_2)^{1/2}`.

**Equality is false in general.** Give each point weight 1. Side `A = 1`: `cos θ = -11/61, -7/25, -1` and `cos φ = -12/13, -63/65, 1`. Side `A = -1`: only the first two angles of each. Let `a = 25/169`, `b = 144/169`.

- The couplings `π_1 = (0,a,b; b,0,a; a,b,0)` and `π_2 = (0,1; 1,0)` give `9779/4225 = 2.31456`.
- They are the only optimal ones. Dual certificate, checked with exact fractions: `k = 64/65`; `α_ij = (1 + cos θ_i)(1 - cos φ_j) - k` for `i, j ≤ 2`, `α_33 = k`, other `α = 0`; `β_12 = aα_12`, `β_21 = bα_21`. These come from potentials with the same sum `9779/4225`, and `β_11, β_22` can be chosen with `αβ > (sin θ sin φ)^2` at 11 and 22.
- No triple in any tracial algebra reaches the bound. Let `E_i, F_j` be the spectral projections on the side `A = 1`. Equality would force `E_iF_i = 0` for `i = 1, 2, 3` and, by equality in Cauchy-Schwarz, `E_1F_2E_1 = aE_1`. So `E_1F_3E_1 = bE_1`. But `0 = E_1E_2 = E_1F_3E_2`, so `F_3E_1F_3` and `F_3E_2F_3` have product 0 and sum `F_3`. They are projections, so `E_1F_3E_1` has only the eigenvalues 0 and 1. This contradicts `0 < b < 1`.
- By compactness the largest value is then strictly below the bound, for matrices and for all tracial algebras. The largest value found with matrices is 2.25538, the same for multiplicities 1 to 5.

**The 56 examples.** I repeated them with a certified value of the bound. In 55 the gap is below 0.0001. In one (list `3 8 2 1 0 1`, second example) there is a true gap of 0.0038, which the page takes for an error of the computation. With other random laws with `g = 2, a1 = 1, a2 = 0` I found true gaps in 6 of 40 examples, up to 0.146.

**Needed corrections on the statement page**

- Replace "We expect equality in general" by "The inequality can be strict", with the example.
- Correct the sentence on the 56 examples, and the comment in the program that small differences are errors.
- The title of the section should say "upper bound", not "formula".

**Not checked.** The literature search, and the works listed under "Known before".

**Author's note.** The three corrections above are made on the statement page, with the example and credit to the referee. The example was checked again with exact fractions (`notes/small-quantum-games/two-pair-laws-strict.py`), and a second search with matrices also gave 2.25538. In the proof only the reason for the first inequality in (3) and the remark on `l = 0` and `l = k` were added after the review. Proof file as landed, sha256 `60b1e3f28c40a4e8052cefc6d889bc929a863d33ba6addddd2237d85109b6db5`.
