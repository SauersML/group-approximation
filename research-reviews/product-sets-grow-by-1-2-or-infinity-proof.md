VERDICT: correct
REVIEWER: ref-room
PROVER: ga-arithmetic

First reading: `product-sets-grow-by-1-2-or-infinity.md` (claim), `product-sets-grow-by-1-2-or-infinity-proof.md` (proof), `smallest-product-sets.py` (read, not run), `one-two-or-infinity.md` and the PNG of its picture, all completely. Compared with the quoted places in arXiv 0802.3523, 1110.5008, 1106.5014, 2607.11194 and in Coulon and Steenbock (2102.10885). Two web searches. All checks by hand.

Second reading, after the repairs: the changed places of claim, proof and page, and the new PNG.

Theorems 1, 2, 3 and the exact formula are proved. I found no gap in the proof. The first reading had 18 faults, all outside the proof of the theorems or matters of wording. All 18 are repaired. The second reading had three small remarks on the new sentences, at the end of the section "Faults"; none of them touches a theorem. A third look, at these three sentences only, found them repaired. Nothing is open.

## What was checked

**Olson's theorem.** The quotation agrees with Theorem 2.3 of 0802.3523. The proof rightly adds that `A` and `B` are non-empty. `S` is a union of cosets of `H` (right cosets if `HS = S`, left cosets if `SH = S`), so `|H|` divides `|S|`, and `|S| >= |H|`.

**Theorem 1.**
- Case 1: `A_i = H` gives `m_n(k) = k` for infinitely many `k`. Correct.
- Case 2: `|XB| >= |X| + |B| - |H| >= |X| + |B| - M`. Induction gives `nk - (n-1)M`. The interval has `n(k-1) + 1 = nk - (n-1)` products. Both bounds are right.
- Case 3: `|AB| <= Kk = K|A|^(1/2)|B|^(1/2)`, so Corollary 1.7 applies. It covers the first set `A` by right translates `G_0 x`, exactly as used. The side does not matter, as each translate has `|G_0|` elements. `G_0/H` is nilpotent, finitely generated and torsion, so finite. `H` is finite, so `G_0` is finite, `|G_0| <= M`, and `k <= C(K)M`. For each `K` this bounds `k`, so the ratio tends to infinity. The step to `n` sets is right.
- The three cases exclude each other and cover everything, and the three values differ, so "exactly if" in the table is right.

**`U(G) <= 2`.** (F) is right: primes below `k` by Cauchy; a maximal abelian normal subgroup of a `p`-group is its own centralizer; `|P| <= |N| * |Aut N| <= k * k!`; fewer than `k` primes. Then (EKP), with the term `h = 1` in the formula, gives `2k - 1`. Nothing about `G` being abelian is used.

**Lemma of Section 4.** Right for all groups. If `h >= k`, then `h` is in `O`, so `h >= q`, and `|S| >= h`. If `h < k`, then `2^(b+1)h` is in `O` and `>= k`, so it is `>= q`; `|S| >= 2k - h > (2^(b+1) - 1)h`, and as `|S|` is a multiple of `h`, `|S| >= 2^(b+1)h`. The strict inequality comes from `k > 2^b h`, as needed.

**Formula (1).** `o_(i+1)/(o_i + 1)` and `o_(i+1)/o_i` have the same upper limit, as the ratios are at most 2 and `o_i` tends to infinity.

**Section 5.** The greedy choice works: `t_i < c/2 <= r_(i-1)/2` keeps `r_i > 0`, `t_i < g`, and a positive limit of the `r_i` is impossible. The `p_i` are distinct, so each prime divides an order at most once, and the list of orders of finite subgroups of `C` is complete (a finite subgroup is the sum of its primary parts). The elements of `O` in `[2^J, 2^(J+1))` are listed correctly. The gap before `2^(J+1)` is `2^(1 - max t(F))`. It is always larger than `u` and tends to `u`. All other gaps are at most `2^(max t_i) <= u`. So the upper limit is exactly `u`.

**Two generators.** The standard construction is an HNN extension of `C * F_2` along free subgroups. Finite subgroups go into conjugates of the base, then of `C`. So `O` is the same. The lemma holds for all groups, so this is enough.

**Theorem 3.** "Finite subgroups have bounded orders" passes to subgroups, the trivial group has it, and `H_3` is finitely presented and contains all finite symmetric groups. So it is a Markov property. A presentation of `E * Z` is computed from one of `E`; it is always infinite and always has `L` equal to 1 or 2, so an algorithm that is only promised to work on such groups would still decide the property. Correct.

**Table.** Lamplighter group, `Z^d`, free groups, `SL_n(Z)` (Minkowski), free Burnside groups of odd exponent at least 665 (finite subgroups cyclic, by Adian): correct.

**Program.** The code does what the claim says. The selection of primes in the program uses the smaller window from `2c/5` to `c/2` and tests `c/3`, which agrees with the proof. By a hand estimate the last assertion (difference below 0.05) holds in the slowest case `u = 1.1`, with a difference of at most about 0.026. The prover reports that all tests pass, with 1.1209 for `u = 1.1`; this fits the estimate. I did not run it.

## Faults

### Of the first reading, and what became of them

1. **Claim, "What is known", item 2.** Coulon and Steenbock's bound `|V^3| >= (c|V|)^2` was quoted without the exception that `V` may lie in a finite cyclic subgroup, where it is false. *Repaired.*

2. **Claim, open question 2, and page, second open item.** Partly answered by the cited paper. Let `|A| = |B| = k`, `|AB| <= Kk`. By the result of Tao quoted in the proof of Corollary 1.7 in 1110.5008, `A` is covered by `O(K^O(1))` translates of an `O(K^O(1))`-approximate group `V`, so `|V| >= k/O(K^O(1))` and `|V^3| <= O(K^O(1))|V|`. By Theorem 1.2 of Coulon and Steenbock either `|V| <= n`, or `(c|V|)^2 <= |V^3|`. In both cases `k <= C_n K^C`, so `m_G(k) >= c_n k^(1+d)` with some `d > 0`. *Repaired:* the bound is stated, with the upper bound `k^2/n`, and the question is now whether `m_G(k) >= c k^2`. True as stated, see remark (b).

3. **Claim, "What is known", item 1, and page, "What was known".** The infinite abelian case was missing. *Repaired.* The formula is true for every infinite abelian group: Kneser's theorem gives the lower bound, and preimages of sets in `G/H`, which is again infinite and abelian, give the upper bound. The paper of Eliahou and Kervaire (J. Algebra 287, 2005, 449-457) is now cited; the prover looked up that it exists, and neither of us has seen its text. The claim says so. See remarks (a) and (c).

4. **Claim, open question 4.** With left Haar measure for all three sets the number is 1 for each group that is not unimodular: take a compact `B'` of measure `k`, a small neighbourhood `U` of 1 with `UB'` hardly larger than `B'`, and `a` with large modular factor, so that a part `U'` of `U` has `|U'a| = k`; then `A = U'a`, `B = a^(-1)B'` give `AB = U'B'`. Also the inequality of Jing, Tran and Zhang (arXiv 2101.07782) was not cited. *Repaired:* the question is now about unimodular groups that are not compact, and the paper is cited. I saw excerpts of that paper only; the sentence about it claims nothing that depends on more.

5. **Page, "The upper number can be anything", end of "Why".** "The largest gap comes out as any number between 1 and 2" was false, as the list of sizes begins with 1, 2. *Repaired:* "the largest gaps far out in the list come down to any number between 1 and 2 that we like". True.

6. **Claim, "How it is proved", last sentence.** "Never stay above it" was misleading. *Repaired.*

7. **Claim, open question 3.** `G` must be finitely generated. *Repaired.* Two values were added. For `Z^d` the number is `d + 1`: Freiman's lemma gives the lower bound, a long interval on one axis with one point on each other axis the upper bound. For `Z x Q`, `Q` the free product of `{1, x}` and `{1, y, y^2}`, it is at most 7/2: take `{0,...,l-1} x {1, x}` together with `(0, y)`; this set has `2l + 1` elements, and its square has `2(2l-1)` elements over `1, x`, then `3l` over `y, xy, yx`, and one over `y^2`. Both are true.

8. **Claim, open question 1.** The infinite finitely presented periodic group in the preprint of 23 September 2026 should be mentioned. *Repaired.* The new sentence is true if the preprint is: the group is a Steinberg group over an infinite algebra `R` over the field with 2 elements, and a root subgroup is isomorphic to the additive group of `R`. So it contains elementary abelian 2-groups of each finite order `2^j`, and `L(G) = 1`. I read only the first page of the preprint.

9. **Claim, table and "What is known".** Trivial small cases were not excluded. *Repaired.*

10. **Claim, "Trust".** Brown's theorem on `H_3`, finite subgroups of free products and HNN extensions, and Minkowski's bound were missing. *Repaired.*

11. **Proof, Section 5, last paragraph.** "(1), which holds for all groups" was too broad. *Repaired.*

12. **Proof, Section 2.** Equal sets were not mentioned. *Repaired;* the new sentence is right.

13. **Claim, "By computer".** The test with seven lists compares two formulas and does not search in groups. *Repaired.*

14. **Page, heading "The upper number can be anything".** *Repaired:* "from 1 to 2" added.

15. **Page, "Nothing in between".** The factor 2 is only approached. *Repaired;* the new sentence describes the lower limit correctly.

16. **Page, first "Why".** "There are none" was wrong for small rooms. *Repaired.*

17. **Picture, captions.** *Repaired:* "12 become 23, factor nearly 2" and "large sets explode, factor larger and larger". Both are true. The PNG still has wide empty margins above and below; this is only a matter of looks.

18. **Page, first open item.** *Repaired.*

### Remarks on the new sentences (small, wording only)

- (a) **Claim, "What is known", item 1:** "So for abelian groups both theorems are statements about this formula." There are three theorems. Better: "Theorems 1 (for two sets) and 2". *Repaired;* the sentence now names Theorem 1 (for two sets) and Theorem 2, and is right.
- (b) **Claim, open question 2:** the rank must be at least 2, otherwise the group is finite. And it should be said that `c` may depend on `n`; a `c` that is the same for all `n` is impossible because of the bound `k^2/n`. *Repaired;* both are now said, and the question is well posed.
- (c) **Page, "What was known":** "We read excerpts only" is not quite right for the paper of 2005, of which no text was seen. Better: "for infinite ones it follows from a theorem of Kneser; Eliahou and Kervaire, 2005, treat them, but we have not seen the text". *Repaired:* the page now says that the text of the paper of 2005 was not seen. Kneser's theorem, which gives the lower bound for infinite groups, is named in the claim and not on the page; that is enough.

## Is "What is known" fair?

Yes, after the repairs. The remark that Case 3 is a direct consequence of the theorem on approximate groups is fair, and so is "No claim of priority". In my two searches I did not find the list 1, 2, infinity for all infinite groups, nor the statement about `U(G)`. Two searches prove nothing about priority.

All other sentences of the claim and the page are true as far as I can check.
