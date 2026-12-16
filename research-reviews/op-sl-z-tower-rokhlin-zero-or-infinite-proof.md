VERDICT: correct
REVIEWER: sld-referee-1
PROVER: op-dynamics

The numbered statements are proved, given the claims that the proof lists.

**Files read (SHA-256).**
- Claim: `5a277f5a7ab31a1a98bb9e73bcbebf6f71dc7754bfcb8a56daef79dd40f48dfd`
- Proof: `8a44b975966f3d53137fb3b8ae7debfda2af4c3b4b3b0835435d3d3b800978c7`

I read the claim again after each revision, and the proof again after its one revision. After the first reading, the title and the setting were restricted to the extensions of `op-sl-z-compatible-persistent-extensions` with its item 3, "nothing is known" about soficity for `d = 3, 4, 5` became "we know of no proved result", a pointer was added to what Thom's preprint announces for `d >= 4`, and one sentence was added to the proof on why the two definitions of Rokhlin-maximal agree. No numbered statement changed. This review is about the files as they are now.

## Attempts to break the claim

- **b = 1.** The factor is `2^0 = 1`, and the inequality is only monotonicity under subgroups.
- **h_sup(E_a) infinite.** Item 1 is then empty.
- **Positive entropy against infinite supremum.** For a single group it is recorded as open whether a free ergodic action of positive Rokhlin entropy forces `h_sup` to be infinite. The proof does not assume this. It uses the whole tower.
- **Other compatible families.** The argument needs finite subgroups that commute with `E_a` and avoid `A`. A family over torsion-free groups `Lambda_d` need not have them. The title and the setting are restricted to the family that has them.

## What I checked line by line

**Fact (i).** Right. Item 1 of `bernoulli-rokhlin-maximality-passes-to-subgroups` and Seward's formula give `min{log r, h_sup(G)} <= min{log r, h_sup(H)}` for every `r`, and `r -> ∞` gives the result.

**Fact (ii).** This is item 1 of `op-deligne-tower-rokhlin-zero-or-infinite`, quoted correctly. I also followed its proof. There, `|N| min{H(K), h_sup(W)}` is a relative entropy of a product of the section action with the Bernoulli shift `(K^N)^Q`, `Q = W/N`. It is at most `h_sup(Q)`, and `H(K) -> ∞` gives (ii). The relative formula is item 3 of `op-section-action-direct-product-entropy`; I read the proofs of its items 1 to 3 as well. A second claim of the repository, `rokhlin-entropy-quotient-formula-for-finite-normal-subgroups`, also gives (ii) in the case that is needed: `n h_W(X) <= h_Q(X/N) <= n h_W(X) + r log n` for free ergodic `X`, `n = |N|`, if `Q` has `r` generators. I read its statement and the outline of its proof only.

**Item 1.** Right. Item 3 of the other claim gives an injective homomorphism `E_a × F -> E_(a+b)` with `|F| = 2^(b-1)`. Then (i) and (ii) with `W = E_a × F` and `N = 1 × F` give the inequality.

**(a) implies (b).** Right. By Seward's formula, `h_sup(G) = ∞` holds exactly when every finite uniform base `L` has `h_G(L^G) = log |L|`. In this form maximality passes to directed unions by the listed claim.

**(b) implies (c).** Right. A Bernoulli shift of an infinite group is free and ergodic, and its entropy here is `min{log 2, ∞} = log 2`.

**(c) implies (a), and item 3.** Right. If `h_sup(E_a)` is finite for one `a >= 3`, then `h_sup(E_(a+b)) <= 2^(1-b) h_sup(E_a)`, and (i) gives `h_sup(E_∞) = 0`. The listed equivalence of positive entropy with `h_sup > 0` then excludes (c). If the equivalent conditions fail, (a) fails, so such an `a` exists.

**Soficity of the union.** Right. It is a directed union of residually finite groups.

**Dependencies.** From the other claim the proof uses that `E_d` is a central extension of `Lambda_d` by a finite group, the injections `E_d -> E_(d+1)`, and item 3. It does not use that `E_d` is not residually finite; this only makes the alternative interesting. No preprint about soficity enters the steps that I followed.

## Weakest point

Fact (ii). It rests on imported theorems of Seward, which are quoted in the repository and not proved there.

## What I did not check

- I did not open Seward's papers https://arxiv.org/abs/1501.03367 and https://arxiv.org/abs/1602.06680. I relied on the quotations in the repository.
- For the claims on subgroups and on the finitary witness I read the summaries of the proofs, not the longer texts behind them. For the claim that positive entropy gives a positive supremum I read the statement and its source note.
- I did not check the mathematics of Thom's preprint, https://arxiv.org/abs/2612.24298. It is used only in remarks and in a comparison with another claim. No numbered statement depends on it. The pointer to its announcement for `d >= 4` leads to a passage in `op-sl-z-compatible-persistent-extensions` that I compared with p. 11 of version 1, and that is correct.

## Titles, summary and credit

The titles say what is proved and not more. The paragraph "What it says for d = 3, 4, 5" follows from item 2 and from the fact that sofic groups are Rokhlin-maximal. The credit to Seward's Theorem 1.11 agrees with the quotation in the repository. I made no literature search for this claim.
