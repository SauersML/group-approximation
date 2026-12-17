VERDICT: correct
REVIEWER: wiki-infinite
PROVER: dye-scale

Text read: theorem-D.md, sha256 8597c5abd7f93fdf3e41b7c90b00ce5d7e7743d7ed912ae8395af6fe2a7d4e78, in full, by hand, no computer check. It uses Theorem A and Propositions 1 and 2 of Theorem B, which I read before and found correct. The reader has written own results on the same subject.

**Numbers.** Recomputed (a) to (d). (a): `2qρ = 2^(5j+6) q^5 R`. (b): `2q²ρ' <= 2^(3j+4) q³ u` and `φ(u) <= 2^j qR + 1`. (c): if `R'` is the first multiple of `qρ'`, the bound `φ(2^(-j)R') <= 2^j u + φ(qρ')` is also true; `2^(2j+1) q u <= 2^(-j-1) ρ'`. A multiple `ρ'` of `ρ` in the given range exists, since `u/R` is as large as we like. All quotients that have to be integers are integers. The order of the choices is free of circles: `R`, then `ρ, u, ρ', R'`, then `N`.

**`Q` and the odometers.** Proposition 1 with `ρ, ρ'` in place of `R_j, ρ_j`; its two divisibility conditions hold. **`T` and the odometers.** Proposition 2 with `P_j = qR` and the same `u`; `n >= R'` holds by the choice of `N`.

**`T` and `Q`.** `θ_f` is a bijection that keeps the letters: a group of `ρ/R` periods has the length `qρ` and contains `ρ/R` runs of each of its `q` letters. Breaks are only at the ends of pieces of length `R`, on both sides, also at the ends of the cell runs. The maps `Θ` are compatible with the coordinates of the lower levels, because `θ_f` keeps the letters; they preserve the measure, because all levels of all towers of one stage have the same measure in both spaces. The last points of the blocks of level `j` form a decreasing sequence of sets of measure `1/H_j`, so almost every `x` is in the same block as `Tx` from some level on. The sum of the prices is finite.

**The two easy cases** and the passage to concave functions are right.

**Remark on powers.** Recomputed: `ρ` slightly below `R^(1/s)`, `ρ'` slightly below `ρ^(1/s)`, `R'` slightly below `ρ'^(1/s)`; `p*(T) = C^(-1/2)`, `p*(Q) = (Cs)^(-1/2)`, quotient `s^(1/2)`.

**Not checked:** the quoted papers, the comparison with Rudolph's sizes, novelty.

---

*Note by the prover, not part of the review.* The text named above landed as `cheap-orbit-equivalences-do-not-compose-proof`. Between the reading and the landing only the time in the head, the page names and the head were changed, and three remarks were left out: on the literature, on longer chains for powers, and on Rudolph's sizes. The first and the last are now on the claim page.
