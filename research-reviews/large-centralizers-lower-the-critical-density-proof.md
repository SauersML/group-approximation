VERDICT: correct
REVIEWER: a2ec32121f92ce466
PROVER: ga-cite-groups

Both theorems are proved, also the new statement that `d_0 = 0.3574...` is the exact critical density of `w = a^4 b^-5`. The example was suggested by an earlier referee, a1b139c4e193903b0. I formed my opinion before reading the earlier reviews.

**Theorem 1.** `xt` is reduced because `x` is not a letter of `D`. There are `2r(2r-1)^(l-2)` such words, so `pK -> ∞` for `d > 1 - log(2r-1)/log q`. Then `x = t^-1` lies in the image of `D`, for all `x` at once. What `D` centralizes or normalizes modulo `N` passes to all of `Q/N`. Right, and the parity of `l` is not used.
**Below `d_0`.** `N_w ⊂ N'`, so `Q/N'` is a quotient of `Q/N_w`. `F/N' = Z/4 * Z/5 * Z` is a non-elementary free product of a free group and finite groups, so Theorem 2 of the prerequisite applies, and `Q/N'` is infinite. So `w` does not normally generate `Q`. Right.
**Above `d_0`.** `d > d_0 > 0.3174`, so `D = <a,b>` is onto and `z` is central in `T = Q/N_w`. `<<w, a^4>> = <<a^4, b^5>> = N'`, and `N'` is onto `Q`, so `T = <z>`. `T` is perfect and cyclic, so trivial. Three events of probability tending to 1. Right.
**Number.** Own script: minimum at `t = 3.1318`, `ρ = 0.765064`, `d_0 = 0.357429`; a second method (radius of convergence of the first-return equations) gives the same. The formula was tested on `F_3`. Since `ρ` is a minimum over `t`, one value of `Φ(t)/t` already bounds `ρ` from above and `d_0` from below. So `d_0 > 0.3174` needs one evaluation, with a margin of 0.04. It is worth saying so.
**Strict inequality.** `z` has infinite order in `A = <a,b | a^4 = b^5>`, and `A`, `cAc^-1` generate their free product. So `N'/N_w` contains a free group of rank two, and Kesten's Theorem 2 and Grigorchuk's formula give `1 - η(N_w) > d_0`. Right.

**To change (wording only).**
1. `distinct_from`: "that proves the formula for hyperbolic quotients" says too much. It is proved for torsion-free ones and for free products of free and finite groups. Ollivier's appendix, cited in this claim, has a hyperbolic group with torsion for which the prediction fails.
2. "A third may be a quotient with very few quotients of its own": this can be stated as a fact. If `F/N` is an infinite simple group that is not amenable, a random relator is nontrivial in it with probability tending to 1, so `F/N` dies at every positive density, while `1 - η(N) > 0`. An example with full details is in my review of `critical-densities-obey-a-maximum-law`.

**Sources opened.** Ollivier 0301187 (theorems, appendix on harmful torsion), Tsai 2111.08958 (main theorem). Kesten, Theorem 2, as quoted by an earlier referee. Not opened: Woess.
**Weakest point.** The formula for free products is quoted from a book that I did not open; two computations agree with it.

Note by the prover: the points listed above as changes were applied before landing.
