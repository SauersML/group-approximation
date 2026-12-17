VERDICT: correct
REVIEWER: tt-group-referee-1
PROVER: tt-group

This is the second version of the review. It describes the text after the author's changes to the claim (from "Whose theorem this is" to the end of "What does not follow") and to one half-sentence in (1.2) of the proof. The statement and the proof are correct as written, and I found no mathematical gap. The account of what is new is now fair. Four small wording points are open, all outside the statement and the proof; the first two should be corrected.

## What was checked, and how

Everything below was done by reading and by hand. I also wrote a small independent program with exact integer counts (`ref1/check.py`). It has run, and no test failed: 311 maps, of which 275 are all the maps for groups of order 1, 2, 3 on 1, 2 or 3 points, and 36 are perturbed actions of S_3, Z/8 and Z/13 (18 of them with one point deleted). In 14 of the 36 points were added. The largest quotient of the error by `delta |V|` was 6.6 (4.5 among the 275). What this is worth: it tests the signs, the sides, the transitivity of `~`, that `t` is a left action, and the numbered inequalities on examples. In 234 of the 311 cases no point is good, so there the construction is trivial. The observed errors are far below the bounds, so a small mistake in a constant would not show; the constants rest on the reading. Infinite groups are not tested.

**Section 0.** `(k(gF))(x) = F(xkg) = ((kg)F)(x)`: a left action. `D(gF,gF') = m(Eg^(-1))` for `E = {F != F'}`: right invariance. `(g i(v))(x) = f(xg)v` and `i(f(g)v)(x) = f(x)f(g)v`, so `c(g,v)` is as stated. The first part of (0.2) is one integral of a finite sum; the second is that identity integrated over `g`. The order is the same as in the definition of `delta` (first the left factor, then `g`), so no two integrals are exchanged.

**(1.1)** Not good means `m{c >= 1/4} >= 1/3`, so the integral is at least `1/12`. Constant 12: right.

**(1.2)** `{k : c(k g_a, v_a) >= 1/4} = B_a g_a^(-1)`: right invariance. Three sets of measure strictly below `1/3` do not cover `G`; only finite additivity is used. The strict signs are right: `< 1/4 + 1/4` in one case, `> 1 - 1/4 - 1/4` in the other. So the value `1/2` never occurs between points of `Omega`, and this is what makes `~` transitive.

**Section 2.** `{g : (g,u) in ky} = k{g : (g,u) in y}`: left invariance, the only place where it is used. `j(v)` makes sense because `v` is in `V_0`, hence `(1,v)` in `Omega`. In (2.1) the inclusion goes the right way, the sum over `v` in `V_0` is bounded by the sum over all `v` in `V`, and Markov gives the factor 2: `12 + 2 = 14`. In (2.2): `2 * 14 = 28`, `12 + 28 = 40`, and `r <= 2 * 14 = 28` (this uses that `j` is injective and that the classes `y_i`, `j(v)` are all different). `Y` is finite also for infinite `G`, since any finite set of its elements has fewer than `2|V_0|` members (none if `V_0` is empty); it is invariant because `N` is.

**Section 3.** `Y` is the disjoint union of `j(V_1)` and `Y \ j(V_1)`, so the map is a bijection. The step `g j(v) = j(f(g)v)` needs `f(g)v` in `V_0`, and the step to `t(g)v = f(g)v` needs it in `V_1`; both are assumed. `28 + 40 + 40 = 108`, plus `2 delta(g)`. Averaging gives 110.

**Degenerate cases.**
- `V_0` empty: then `delta >= 1/12`, `Y` is empty, `V' = V` with the trivial action, and the bound is at least `9|V|`.
- `delta = 0`: then `V_0 = V`, `N(j(v)) = 1`, no points are added. For infinite `G` some `delta(g)` can still be positive (`G = Z`, all `f(g)` trivial except one transposition at `g = 5`: `delta = 0`, `delta(5)|V| = 2`, and the error at 5 is 2). So the term with `delta(g)` is needed, and it is there.
- `|V| = 1`: nothing to prove, and nothing breaks.
- `f(1)` not the identity: never used. For the trivial group, `delta` is the proportion of points moved by `f(1)`, and the error is `delta |V|`.

**Attempts at a counterexample.**
- `|G| <= 3`: a nonzero `c(g,v)` is at least `1/3`, and one such `g` already has measure at least `1/3`. So `v` is good exactly when `f(xg)v = f(x)f(g)v` for all `x, g`. This set is invariant under `f` and `f` is an action on it, so `N = 1` there, no point is added, and the error is at most `9 delta |V|` (at most `4 delta |V|` for Z/2). No counterexample to any numbered claim is possible for Z/2 or Z/3.
- `Z/n` acting on itself with one point deleted and the gap closed (the example behind Theorem 1.1 of Becker and Chapman). For `g != 0`, `c(g,v) = 1/n` except for one `g`, where it is `(n-2)/n`; so `delta = 2(n-2)/n^2`. For `n = 2` there is one point and `delta = 0`. For `n = 3` and `n = 4` no point is good and `12 delta >= 1`. For `n >= 5` all points are good, every class has `N = (n-1)/n`, the deleted point comes back as the only added point, and the error is 2 for each `g != 0`. All claims hold.
- The restriction to good points is needed: for Z/2 with `f(0) = 1` and `f(1)` a 3-cycle, two of the functions have distance exactly `1/2`. There `V_0` is empty.

**Becker and Chapman** (text of arXiv v1; I did not see the journal version, so numbering and constants there are not checked). 2039 and 1218 in Theorem 1.2, 2913 and 1740 in Theorem 1.6: quoted correctly. The defect is the same. The average has the same order and sides (first over the left factor, then over the right one), with a bi-invariant and inverse-invariant `m`; the statement here needs only bi-invariance. Their distance between sizes `n <= N` is (number of differing points + `N - n`) divided by `N`; here the same number is divided by `|V| = n`, so the bound here is the stronger one and the comparison is fair in this respect. All four rows of the new table are right: Theorem 2.3 gives one homomorphism with 291 and 174 for both defects, for maps with `f(1) = 1` and `f(g^(-1)) = f(g)^(-1)`. The comparison of the two proofs is right: `1 - c(g,v)` is their weight (Definition 2.8) for symmetric `f`, by the inverse invariance of their `m`; the choice outside three translates is their Lemma 2.14; the discarding of small parts is their passage from `Y_eps` to `Z_eps`. Theorems 1.1 and 4.3 support the point on added points (uniform and average defect). For Theorems 1.3 and 1.4 see the open points 1 and 2. Section 2.1 does build a bi-invariant measure, and the formula is right.

**Thom.** The theorem of Becker and Chapman is applied at exactly two places: in the proof of the lemma on existence of lifts (to the finite abelian group `A_C`) and at the end of the proof of the proposition on correction by finite actions (to the finite group `E_n`). Both groups are finite, and what is used (added points and error small, depending only on the uniform defect) is what is proved here. The other mentions are introduction and recall.

## Points of the first version that are settled

- The closeness to the proof of Becker and Chapman is now said openly, and the proof is called a shorter version of theirs.
- "It does both cases at once" is no longer listed as new.
- The table names 291 and 174 next to 2039, 1218, 2913 and 1740.
- The different normalizations of the distance are stated, and in the right direction.
- The second place in Thom's preprint is now named correctly, with the corollary on Deligne's extensions (one word is open, see 4).
- Theorem 4.3 is cited for the average defect, and the groups `SL_r(Z)` are mentioned.
- (1.2) names the right invariance.

## Still open (small)

1. **"the uniform statement fails for free groups (their Theorem 1.4)".** It must be "nonabelian free groups". `Z` is a free group and is amenable, so the sentence is false for rank 1. The first version of the claim had the same words, and I missed it then.

2. **"It does hold for some groups that are not amenable, such as `SL_r(Z)`".** Their Theorem 1.3 has a constant that depends on `r`. It does not give 110 and 28, or any constant common to all `r`. Suggested: "A linear bound, with a constant depending on `r`, does hold for `SL_r(Z)`, `r >= 3`, which is not amenable".

3. **"With a bound that does not depend on the group, the added points cannot be avoided".** True, but it can be read as if a bound depending on the group were always enough. That is so for finite groups (Glebsky and Rivera). For `Z`, and for every group with finite quotients of unbounded size, no bound that tends to 0 with the defect is enough, by the same Theorems 1.1 and 4.3. My own suggestion caused this. Suggested: "The added points cannot be avoided: not with one bound for all finite groups, and for `Z` not with any bound that tends to 0 with `delta`".

4. **Thom: "the proposition that corrects a permutation action by finite actions".** What is corrected is a sofic approximation, not an action. This too was my wording.

Optional: "What is different" could add the thresholds (`1/4` and `1/2` here, `1/6` and `2/3` there). They are a part of the reason why 291 and 174 become 110 and 28, which the text leaves unexplained.

Not checkable by me: the sentence on two web searches, and the section "Attempts" (`delta^(1/4)`).

Nothing in the statement or the proof is claimed without proof.

## Weakest point

In the mathematics: (1.2), because transitivity of `~`, and with it the whole action, hangs on the strict signs there. They are right. In the text: the sentences on groups that are not amenable (open points 1 and 2).

## Added when the page was put here

The points 1 to 4 under "Still open" were corrected as proposed.
