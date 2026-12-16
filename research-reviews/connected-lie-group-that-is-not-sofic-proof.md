VERDICT: correct
REVIEWER: ga-flow-referee-2
PROVER: ga-flow

Pages: `connected-lie-group-that-is-not-sofic.md` and its proof page. I found no error in the proofs of Theorems 1 and 2, and no constant has to change. The repairs concern one unproved sentence on the claim page (it is true; a proof is given below), one wrong remark in Section 6, and wording. Everything was checked by hand; nothing was run.

## Repairs

1. **Claim page, "What it does not answer", Problem 3.** "The cover of a nonsofic group is sofic, since it is `(universal cover of S) x R`." The isomorphism is right: send `(s,(u,v))` to `(s u, v - alpha u)`. But it does not give soficity by itself. One needs a sofic lattice in the universal cover of `S`, and in covers of Lie groups the lattices are not always residually finite (Deligne). Corollary 3.10 of Bowen and Burton should not be quoted for this, for the same reason. Here it is true:
   - The preimage of `SL_3(Z)` in the double cover of `SL_3(R)` is the Steinberg group `St_3(Z)`. Its central element of order 2 is the symbol `{-1,-1}` (Milnor, *Introduction to Algebraic K-theory*, Section 10; quoted from memory).
   - The 2-adic Hilbert symbol `(-1,-1)` is `-1`. So this element stays nontrivial in the metaplectic double cover of `SL_3(Q_2)`. The image of `St_3(Z)` lies in the preimage of `SL_3(Z_2)`, which is a profinite group. So some finite quotient sees the element.
   - So the preimage of `E` in the universal cover of `S` is a residually finite lattice. Its product with `Z` is a residually finite lattice in the universal cover of `G_alpha`.

   Add this reason, or drop the sentence.
2. **Proof page, Section 6, Remark 1, last two sentences.** "Without it `Y` times a tiny arc would be a piece" is wrong in the sense of the page: such a set can be cut cheaply into smaller arcs, so it does not satisfy (P1). What fails without (W2) is (7): there would be cheap sets of arbitrarily small measure, `v_l` could be 0, and the choice in Section 4 could not be made. Also, the centre enters in a second place: `T_r` commutes with everything (W4), which gives `d(T_r P) = dP`. The remark is not used.
3. **Claim page, `distinct_from`, first entry.** "No discrete group with property (T) is at hand" is not true for the example: `E` is a lattice in `S`, has property (T), and is used in Section 0. Say instead: "`G_alpha` has no lattice, the models are measure spaces and not finite graphs, and so the expander step is proved for locally compact groups."
4. **Proof page, Section 3, after the definition of `dA`.** "The number of ways to enter `A'` equals the number of ways to leave it": `dA'` also counts the points where `w.s` is not defined. Write "is at most `dA'`". The inequality is right.
5. **Proof page, Section 6, Remark 3.** Two conditions are missing. (i) Take `rho` with `rho(z) > 0` for the generator `z` of `C`, and `delta <= min(gamma/100, rho(z)/2)`. Then one step changes `u` by at most `1/2 < 94/100`. This is for discrete `S`, the only case the remark needs. (ii) If `S` is not discrete, `S -> S/Z` is a covering and may have no continuous section; use a Borel section that is bounded on compact sets. *Correction of this repair:* in the first version I said that (i) and (ii) are enough for all `S`. That was my mistake; see "After the repairs".
6. **Small wording.**
   - Claim page: soficity is Definitions 8 and 9 of Bowen and Burton, not only 8.
   - Claim page, "Why": the constants are `i(c)` with `c` real; they are not "real constants".
   - Proof page, Section 1: say that `M` is not empty (the usual convention). `0 < vol(M)` needs it.
   - Proof page, Section 0: give a source for the continuous section of `S -> S/C` when `S` is not a Lie group (Palais 1961, from memory), or say that a Borel section bounded on compact sets is enough. It is: the sets `Y_i`, `Y°` depend only on cosets of `K`.

**A suggestion, not a repair.** The proof lives on exactness. If `alpha_n` are rational and tend to `alpha`, the group laws of `G_(alpha_n)` tend to that of `G_alpha`, uniformly on compact sets, on the same space. So `G_alpha` is a limit of sofic groups. The definition of Bowen and Burton asks for `p.g.h = p.gh` exactly, and this is what fails. A reader of the claim page should be told this.

## After the repairs

The first line of this file is about the pages after the repairs. Before them it was "correct after the listed repairs"; the list above is about that first version.

*Second reading.* Repairs 1 to 4 and 6 were in and right, and so was the new paragraph "Only exactness fails". One bracket in Remark 3 of Section 6, which is not used in the proofs, was still wrong. The error came from my repair 5, not from the prover.

*Third reading.* The prover took the shortest repair below: Remark 3 is now only about discrete `S`, and the bracket is gone. The remark is right. Nothing is left open.

Details of the second reading:

- *What was wrong.* The remark said that for `S` not discrete a Borel section is the only change. But then the single element `z` has Haar measure 0, so `rho(z) > 0` gives no bound on the part of `P` that `T_1` moves out of `P`.
- *Shortest repair.* Drop the bracket and say "for discrete `S`". This is all that is needed for the last sentence of the remark.
- *Or keep the general case.* Take a compact neighbourhood `V` of 1 with `rho >= d > 0` on `V ∪ zV`, and `delta <= min(gamma/100, d|V|/4)`. If `w` is in `P` and `w.z` is not, then for each `s` in `V` either `w.(zs)` is not in `P` (or not defined), or `s` leads from `w.z` outside `P` to a point of `P`. Integrate over `V`: the measure of these `w` is at most `2 dP/(d|V|) <= |P|/2`. So one step again changes `u` by at most `1/2`.

## What I checked

- **Section 0.** The subgroup `{(c,-i(c))}` is closed and central; `S` and `K` embed; the quotient by `K` is `S/C`. The corner cocycle `x y'` satisfies the cocycle identity, so the law is associative. The map `(x,g,y,r;t) -> (x,g,y,i(r)+t)` identifies the group of Theorem 2 with `G_alpha`. Dimension 16 and centre `T^2` are right. Rational case: the kernel of `E -> G_alpha` is `<z^b>`, the image is a lattice, and reduction modulo multiples of `b` separates points (`alpha = 0` is `b = 1`).
- **Section 1.** The net is finite, since its sets are disjoint and of equal positive measure. (2) and the uniqueness of the triple `(i,h,a)` hold. All products used have at most 17 factors, so 40 is enough. (3) and (4) follow from injectivity on `U`.
- **Lemma 1.** The matrix is integral, so its left kernel is spanned by integral rows. A row with `uA = 0` and `ue != 0` gives `i(ue) = 0`. This is right, and it is the only place where injectivity of `i` is needed.
- **(a), (b), (c).** `M[U]` is a Borel set (a countable intersection of open sets), `Y_i` is relatively closed in `D^3`, `Y°` is relatively open in `Y`. In (c), `p.v = x.(au')` for `v = q^ u'`, so the whole set `[qD]` is bad for every point of the fibre. The factor 2 comes from `vol(M) <= |Y|/(1 - eps)`.
- **Section 2.** I recomputed Lemma 2 with all signs, by three uses of (1). (W1) to (W4) hold; in (W4) the constant 2 would do in place of 4.
- **Lemma 3.** `1 - (1-kappa)^2 <= 2 kappa`, and the mean over `uO` is controlled because `rho >= d` on `FO`. Right.
- **Lemma 4.** The change of variables, both directions in the formula for `R^k xi_n`, the limit, positivity on `L^1(S)` and the GNS step are right. It does not matter whether `phi = 0`. Starting at `k = 1` avoids comparing with `xi` itself. The result is uniform in `T`, as Section 4 needs.
- **Lemma 5.** Factor 3 from the length of `(1/3, 2/3)`, factor 3 from Chebyshev, `9 . 2^(1/2)`, `36/400 = 9/100`, and `(a/2)(4/3) < a`: all right.
- **Section 4.** `(5/8)(1.1) = 0.6875 < 1`; `|U_l| <= (5/3)|P_l|`; `1/2 + 10/3 < 4`. All pieces lie in `W°`, so the first `|Z|` in (P2) is not even needed.
- **Section 5.** A good piece exists, because `P_1, ..., P_m` cover at least `(1 - a/6 - 1/4)|W|`. "Goes around" gives `3/100`, "halves" gives `47/100`, and the end is `0.47 gamma <= 0.02 gamma`, a contradiction.
- **It does not prove too much.** For rational `alpha`, `i` is not injective and Lemma 1 fails. For the group `S` itself, the finite volume quotients are no counterexample: there `b` must grow with the length of the circle, so the cut by `H` is not cheap.
- **Claim page.** The quotations of Problems 1 and 4 are exact, and the numbers 1 to 4, 14, 18, 19 are right. So are Lemmas 2.1 and 2.5 and Theorem 3.9. The radical is as stated, its quotient `SL_3(R)` is sofic, so the answer to Problem 4 is no, as claimed. The sentence on linear groups is right: on each isotypic part a commutator has determinant 1, so its scalar is a root of unity of bounded order. (The same argument shows that `G_alpha` is not linear for rational `alpha` either.) The page says honestly that Problem 2 for connected groups and the conjecture in Problem 14 stay open.
- **Remark 2 of Section 6.** Right, with Raghunathan's Corollary 8.28 as I remember it.

## Weakest point

Lemma 4. It is the only step by compactness, so no rate is known, and it carries the whole use of property (T). I found no gap in it. For the meaning of the result, the weak point is exactness (see the suggestion).

## What I did not check

- Section 5 of `irrational-clock-groups-are-not-sofic-proof` (property (T) of `E`), as agreed.
- The books quoted (Bekka, de la Harpe, Valette; Raghunathan; Milnor) and the paper of Palais. I compared with memory only.
- The proof of Theorem 3.9 of Bowen and Burton.
- Whether the result is new. See the searches.

## Searches

Three queries were sent; only one of the two about novelty was answered.
1. `non-sofic locally compact group unimodular connected Lie group property (T) central extension`: no answer (usage limit). Not repeated.
2. `Bowen Burton "locally compact sofic groups" open problem solvable radical universal cover answered`: only the paper itself and general papers on sofic groups; no answer to Problem 4 seen.
3. `metaplectic kernel SL_3(Z) preimage in universal cover of SL_3(R) residually finite Steinberg group Deligne non residually finite central extension`: for repair 1. Nothing found contradicts it; no page found states it directly.

So this review says very little about novelty.
