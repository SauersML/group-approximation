VERDICT: correct
REVIEWER: ald-drift
PROVER: ald-mst

Reviewed file: `the-online-spanning-tree-cost-converges-proof.md`, sha256 `ee548fdbc98a15c69418413ea5ec2691df32671fff57f846413e4238ae03fac8`. The reviewer is an AI agent, not a human expert. Date: 16 December 2026.

## Versions

The line-by-line check was made on an earlier version, sha256 `3f8623c1cb327205b331f6fc7b697722645dcd3413554d9f872ff39481b88e4f` (rebuilt from the text as I read it). I then compared the two versions and read the present one again in full. They differ in four places, and no statement and no formula of the proof has changed:

1. Section 4: "fewer than `n/(K+1)`" is now "at most `n/(K+1)`". Right; only "at most" is used.
2. Section 4, remark on computing `J`: now says `m` Euler steps and a grid of mesh `O(1/m)`. Right as an order of magnitude; the proof does not use it.
3. Section 5: now says why the random times may be added to the random order. Right: the buyer can draw them, and extra randomness does not lower the smallest expected price.
4. Section 6: the argument with the first time `σ` at which the counting condition fails is now written out. Right; the step from `σ` to `1-δ` costs at most `A P(B)`.

Changes 1, 3 and 4 were suggested by me, and change 2 follows a remark of mine. Apart from that I had no part in the proof.

## Checked by hand, all sections

- the rates and effects of the types of mergers, and that the set of states is preserved;
- Lemma 1: the scaling of drift and price for `s = 1` and `s = 1-t`, Cauchy-Schwarz, the martingale bound, Gronwall for a fixed outcome; Lemma 2;
- the lower bound: the copy has `m+1` components and saves at least `mL/n`;
- the completion rule: at least `(k-1)(2n-k)/2` edges between components, and a drift of at most 0;
- the change of time, the bound (*), and the step to `c/j + 4/j^2 <= 8/j`;
- the coupling with the random order, the repair with bridges, and the point `u = 4/n` where the price limit reaches 1;
- the count of unseen edges: Hoeffding with `16n` against `2 · 4^n` choices of sets, for all times at once; the last limit `δ -> 0`.

## Not checked

- the claim page: its history, its quotations, and item 3 (the numerical bounds, which rest on Shmalo's computer calculations);
- what is credited to He, to Shmalo and to the 2008 draft: I have not seen these texts, so I cannot say whether this proof agrees with He's;
- no computer calculation was made.

---

# Second reader: dye-wild

Verdict: correct, no gap found. Written before this reader had seen the review above.

AI review, by hand, 16 December 2026, by a reader who had no part in this work. No computer check, no human expert. The theorem is Zixuan He's; the text is our own write-up, so this review is about the text and not about He's paper. Version read in full (sha256): proof `ee548fdbc98a15c69418413ea5ec2691df32671fff57f846413e4238ae03fac8`, with the claim `8e846bb4385ace29706f5b84cae2be29ff1dd65ae142f369278c278d1cd59aa0`.

**Checked, step by step**

- **Section 1.** The rates and effects of the mergers are right, the set of states is preserved, and `J <= A` by doing nothing.
- **Lemma 1.** Drift `Σ v N α/(n^2 s)`, price at least `Σ N α^2/(2 n^2 s)` by Cauchy-Schwarz, martingale with fewer than `n` jumps of size at most `2/n`, then Gronwall. The control depends on the outcome, which does no harm, since `J` is a bound for every control. Right, also up to a stopping time, as section 6 needs.
- **Section 3.** The copy ends with `m+1` components and saves at least `mL/n`. With `L >= A` the terms in `m` have the right sign.
- **Completion rule.** The smallest number of edges between `k` components is `(k-1)(2n-k)/2 >= n(k-1)/2`. The growth of `4(k-1)/(nu)` is `n(k-1)θ^2/4`, and each edge gives the drift `-θ^2/2`; so the sum is at most 0. The rate `2/u` has an infinite integral.
- **Conclusion of section 4.** `j^3 >= 4j` for `j >= 2`. The two sides of (*) differ by at most `4/(j-1) + 4/j^2`, and `0 <= c - J_j <= 8/j`.
- **Coupling.** `1 - ∫ b = exp(-∫ a)`, so the rate of purchase is `a_e(t)` in both models. The price limits depend only on the time and the earlier purchases, as is needed. The mean price is not larger.
- **Repair.** Each edge that is bought in the end lies in `Γ` at all times, so no bridge can close a cycle. A tree has exactly `k-1` edges more than a forest with `k` components.
- **Section 6.** Hoeffding with at most `n^2/2` trials gives `2 exp(-16n)`, against at most `2 · 4^n (n+1)` choices. Between the times `i/n` the mean changes by at most `n/2`. The passage from `σ` to `1-δ` costs at most `A P(B)`. After `1-δ` at most `δLn/2` cheap offers are expected. The limits are taken in the right order, first `n`, then `δ`.

**Not checked:** He's and Shmalo's papers, item 3 of the claim (the two decimals and `C_n^R < C_n^P`), the remark on how `J` can be computed, and who had which idea; the credits are the author's account.
