VERDICT: correct
REVIEWER: qi-reader-3
PROVER: found-dictionary

Review of the claim `ultralimits-of-amenable-actions-detect-exactness` (sha256 313e41d699f4) and its proof `ultralimits-detect-exactness-proof` (sha256 eb84edb0bace), 2026-12-16. I read both in full, by hand, and compared them with E. Sayag, *Ultralimits, amenable actions and entropy* (arXiv:2204.11112v2).

**How independent this is.** I had reviewed an earlier, shorter version of the proof. The choice of the length, the density argument in Step 2 (first point), the wording of the lift, the remark on all non-principal ultrafilters and the two papers under "Near results" come from that review. On these points I am not a second pair of eyes. The idea and the other steps are the author's.

## The proof

- **The measures.** There are `2·3^(m-1)` words of weight `m >= 1`, so at most `3^N` elements have length at most `N`, and `Z` is finite for `t > log 3`. This covers groups that are not finitely generated. `η_z` is in `Q`: from `l(x z^-1) <= l(g) + l(g^-1 x z^-1)` one gets `η_z(g^-1 x) <= e^(t l(g)) η_z(x)`. The sum of `e^(-t l(x z^-1))` over `x` is `Z` for every `z`, so `η_z(z) = 1/Z`.
- **Step 1.** For fixed `η` the average is convex and continuous on the compact convex set of maps `G -> Prob(R)`, and it is affine in `η`. This is enough for the minimax theorem, with no topology on `Q`. The minimum over `P` is attained. `Z` is fixed before `E` and `ε`, so the bound `Zε` can be made as small as one likes at every point. A map with values in `Prob(R)`, `R` finite, extends continuously to the Stone-Čech compactification, and the inequality extends with it. This is topological amenability, hence exactness.
- **Step 2, the sequence.** If (*) fails for `E` and `ε`, every finite `R_i` has a bad `η_i`. The order of the choices is right.
- **Step 2, density.** By linearity over `L^∞(S)` and `E(F) <= sup_g F(g, ·)`, which is measurable because `G` is countable, Hahn-Banach gives the density. The space need not be standard. The pairing of the differences with `L^∞(G × S)` tends to 0 by equivariance, since the ultralimit is quasi-invariant (Proposition 2.4.11). The set is convex, so weak and norm closure agree.
- **Step 2, lift and contradiction.** The set where the sum of the lifted coordinates is below 1/2 has measure tending to 0 along the ultrafilter. So the ultralimit of the `P_i` is `P` almost everywhere. All `P_i` have values in `Prob(R)` for one `R`, and `R` lies in `R_i` for all large `i`, hence for almost all `i` when the ultrafilter is not principal.

## The statement against the paper

- Definitions 3.2.1 (amenable), 2.4.12 (ultralimit, the whole space) and 2.4.10 (uniformly quasi-invariant) are reported correctly. The common majorant `min(1, e^(t l(g)) s)` is of the form in Definition 2.4.3, so the measures are uniformly bounded quasi-invariant.
- Part 1 is Lemma 5.2.1. Problems 5 and 6 are reported correctly, and so is the remark in 5.2.2. That remark holds: Corollary 4.1.14 and Theorem 4.2.1 give one inequality between the minimal entropies, Lemma 4.1.9(3) the other.
- Near results: Proposition 10.1 of Elek says that no free action of bounded type of a finitely generated non-exact group is uniformly hyperfinite, with bounds at almost every point. Theorem 3 of Elek and Timár gives amenable limits for weighted hyperfinite groups. Both are described correctly.

## Not checked

The existence of finitely generated groups that are not exact, and the equivalence of exactness with amenability of the action on the Stone-Čech compactification, are quoted from the literature. Five web searches found no earlier answer to Problem 5. This is weak evidence.
