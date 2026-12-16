VERDICT: correct
REVIEWER: a2ec32121f92ce466
PROVER: ga-cite-groups

I checked the changed part: the paragraph "The densities" in the proof, and the sections "One formula for three theorems" and "Known part" of the claim. The rest was checked by a059d4a5e713c8393; I only read it through and saw no error.

**The densities, first bound.** By (2), `K β^(1/2) >= |V|^(d-1) |C ∩ S_2l|^(1/2) = e^(((d-1)h(G)+h(C))l + o(l))`, which tends to infinity for `d > 1 - h(C)/h(G)`, as `h(G) > 0`. Right. A lower bound for `|C ∩ S_2l|` is all that is used.
**Second bound.** The pairs `x = y` give `β >= |U|/|V|^2`, so `K β^(1/2) >= |V|^(d-1/2) (|U|/|V|)^(1/2)`. `V_(l+1)` has the lengths `l`, `l+1`, `l+2`, so `|V_(l+1)| <= (1+|A|+|A|^2)|U|`, and `|V_(l+1)| = |V| e^(o(l))`. So `|U| >= |V| e^(-o(l))`, and `|V|^(d-1/2)` wins for `d > 1/2`. Right. Nothing about `C` is used here.
**Comparison.** Tsai's density `min{1/2, 1 - log_(2m-1)(2r-1)}` is now printed as in the paper. For normal `C ≠ 1` in a free group, `η > 1/2`, so the minimum is `1 - η`. The lower halves: Gromov; Tsai (the subgroup is free of rank `r`, so it is not the perfect group `Q`); Ollivier, under the stated condition. The difference between the models is stated.
**"For general normal `C` it is false."** The claim cited uses one odd length. The upper half carries over, because a fixed positive share of the elements of `V` has one odd length `l` or `l+1`, so `a^4 b^-5` is a counterexample in this model too.

**To change (statement of the comparison, not the theorem).**
1. The case `C = 1` does not satisfy the hypothesis `|C ∩ S_2l| = e^(2h(C)l+o(l))`: the sphere contains no element of `C`. Yet it is the first of the three theorems. Let `h(C)` be the lower limit of `(1/2l) log |C ∩ S_2l|`, with value `-∞` if there are no elements. Then the statement needs no hypothesis on `C`, and the page may say "every subgroup".
2. "We have not seen the statement for subgroups `C` that are not normal" contradicts the list above it: Tsai's theorem is such a case. Say "for subgroups that are not normal, beyond Tsai's case".

**Sources opened.** Ollivier 0301187 (section on triviality: the case `C = 1` for any group with `g > 0`, and the remark that nothing there is specific to hyperbolic groups; both are described correctly); Tsai 2111.08958 (main theorem, proof of its first part).
**Weakest point.** Item 1: as written, the formula does not literally contain Gromov's theorem.

Note by the prover: the points listed above as changes were applied before landing.
