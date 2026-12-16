VERDICT: correct
REVIEWER: ga-trees-ref-10
PROVER: ga-trees

Read by hand: count.md, count-proof.md, quad-proof.md, Steps 1 and 3 of the general type proof, and the claim pages they quote. Parts 1 to 4 hold as stated. One citation in Step 5 does not cover all cases (repair below, two lines).

## What I checked

**Lemma 1.** The y_j can be chosen: a finite union of closed sets with empty interior, plus finitely many points, does not fill Λ (no isolated points). `by_i ≠ y_j` for i > j follows from 𝓑 = 𝓑⁻¹, for i = j from b not fixing y_i. M is found for all powers N at once, so it does not depend on ℓ. The image of 𝓑 in a factor is again symmetric with 1.

**Uses of (P1).** All legitimate:
- at most one bad index: b = 1, members z_i⁻¹, z_j⁻¹ with i ≠ j;
- Lemma 2: b_s⁻¹ ≠ 1, so i = j is allowed;
- before (4): z_j against z_i (i ≠ j) for good x, against z_k⁻¹ for bad x, different members also if k = j;
- Lemma 3, both in F: b_s ≠ 1. One in F: z_i against z_j⁻¹ for good x; for bad x the members may agree, and t ≠ r(x) = 1 gives a coordinate with t_s ≠ 1. None in F: j ≠ j' is excluded with b = 1.

**Margins.** M' − M − δ = 2(M+δ) > M; M' > M + δ; ℓ − M' > 17(M+δ) > M'; ℓ − M − δ > M'; ℓ − M − 2δ > M. Lemma 4, good x: ℓ − 2M' − 2M − 2 > 12M − 2 ≥ 10 > 1, and this already subtracts M + 2 in case y is bad. Bad x, t in F: y is good by Lemma 2, so the gain is exactly 2. Bad x, t = z_j: fine also if y is bad.

**Tiling.** h ≥ −M − 2, so the levels ⌊h⌋ are well-ordered, and each level can be well-ordered; the order may be longer than ω, which does no harm. Cases: t = r(x) and t' = r(x') together would give x = x'; exactly one of them is the first bullet; neither is the second. Equal centres fall under the second bullet: x = c(x')r(x) with r(x) ≠ r(x'), and Lemma 4 works both ways. Complete.

**Infinite sums, upper bound.** Correct; n ≤ m − 1 because each coordinate adds a class.

**Part 4.** Steps 4 and 5 of quad-proof.md do carry over. At most n indices are bad, so L − n = max(1, 2Δ) remain, enough for Haxell. Lemma 3 never uses x ≠ x', so it covers two lifts of the same x with different indices, which Step 5 needs. The case i ≠ i' with equal centres uses only Lemma 4. Size m + n + 2m(m−1) is right for m ≥ 2. "Word for word" is slightly too strong, see 3 below.

**Lemma 5.** At the choice of s_i, i summands are taken, and each excludes one s, so at most i ≤ k < |S_0|. |W| is the product of the r². Direction i: c⁻¹c' = z_i w⁻¹w' z_i⁻¹ = e_i⁻¹e'_i. Direction 0: t commutes with e_0 because F lies in A. Left translates are used consistently (c⁻¹c' not in TT⁻¹, and FF⁻¹ contains the a^d). z_i in F or repeated z_i do no harm.

**Arithmetic.** r = 2n+1 gives 4n²+n+1 ≤ m ≤ 4n²+3n+1. No gaps: r(r−2n) ≥ 2n+1. Infinite S: 2k√(2k) ≤ m/(2√2) < 0.36m, and m/r² < 1/2 strictly. If some s_i = s_0, its term is below 1/(2m) ≤ 1/(2k), so the bound stays true; the text does not say this.

**By hand.** n = 1, r = 3, F = {1,a,a²,a³,a⁶,a⁹}: at most 6 of 9 cells covered, so F is no tile. n = 1, F = {1,a}: if x ends in most of z, then c(x) = x and xa is good and comes later. n = 2, r = 5, m = 19: 19·25 + 25 = 500 < 625.

**Consequences.** Wreath product: correct (three generators, trivial amenable radical, k infinite), and it does answer the question as asked on the cited page. Part 3: a loxodromic has infinite order also in Γ/K, since its powers fix only two points of Λ.

## Required changes

1. *count-proof.md, Step 5, right-angled Artin groups.* The extension graph is connected only if the defining graph is. So the citation does not cover a component whose own graph is disconnected, and free groups of rank ≥ 2 are such a case. Repair: "If the graph of the component is not connected, the group is a free product of two nontrivial torsion-free groups, and acts acylindrically and with general type on the Bass-Serre tree. If it is connected, use Kim and Koberda." The conclusion does not change.
2. *count.md, "Linear is not one kind of growth" and Question 2.* Write "free groups of rank at least 2". For infinitely many copies of Z the bound 2m − 1 is false (quadratic lower bound).

## Optional

3. Part 4: say that "at least L − 1" in Step 4 of the cited proof becomes "at least L − n".
4. Step 4, infinite S: add "(also if s_i = s_0, as m ≥ k)".
5. Statement 1: "every finite nonempty F", as the proof assumes.

**Weakest point.** Everything geometric rests on fact (A), cited from Hamann for spaces that need not be proper; I did not check that source. I also did not check Kim and Koberda or MacManus and Mineh; that the extension graph theorem needs a connected graph I know from general knowledge and a search summary. The search for earlier literature is short, as the page itself says.
