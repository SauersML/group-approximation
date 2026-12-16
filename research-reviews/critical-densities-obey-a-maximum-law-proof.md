VERDICT: correct
REVIEWER: a2ec32121f92ce466
PROVER: ga-cite-groups

The law, the statement on series and the Brunnian example are proved. One conclusion in the claim, "So growth does not determine critical densities", does not follow from the example given. It is true, by another example (below). Three more sentences need rewording.

**Definition.** `Q_d'` is a quotient of `Q_d` for `d' > d` (add relators), so the densities at which `N` is onto with probability tending to 1 are closed upwards. They contain all `d > 1/2`, so `c*(N)` exists and is at most `1/2`. `c*(1) = 1/2` and `c*(F) = 0` are right.
**Law.** `[N_1,N_2] ⊆ N_1 ∩ N_2 ⊆ N_i` gives one direction. For `d` above the maximum, `d > 0`, and three events of probability tending to 1 (two onto, one perfect) give `[Q,Q] = Q`. Perfectness is Theorem 1 of the prerequisite for `[F,F]`, which is not trivial since `M >= 2`. Trivial `N_i` are covered.
**Series.** The induction is right for every finite stage. It fails for the intersection of all stages, which is `1`: say "every finite term".
**Brunnian words.** `M >= 3` is what is needed: `F/N_i` is free of rank `M-1 >= 2`, so Theorem 2 applies and `c*(N_i) = c(N_i)`. `N_1/(N_1 ∩ N_2)` is the image of `N_1` in `F/N_2`, the normal closure of `x_1` in a free group of rank `>= 2`. It contains `x_1` and `x_3 x_1 x_3^-1`, so it is not amenable. Kesten's Theorem 2 gives strict inequality of spectral radii, and `q^η + q^(1-η)` increases for `η >= 1/2`. `B ≠ 1`, so `η(B)` is defined. Right.

**To change.**
1. "Growth does not determine critical densities." Proved is only that `c*(B) ≠ 1 - η(B)`: the formula fails. For the stronger sentence one needs two subgroups with equal growth and different `c*`. Such a pair exists. Let `Σ` be the group of Rattaggi, https://arxiv.org/abs/math/0411546: 10 generators, torsion-free, free and transitive on the vertices of `T_12 x T_8`, with a simple normal subgroup `Σ_0` of index 4. It has the same Cayley graph as `F_6 x F_4`, so the two kernels in `F_10` have the same number of reduced words of every length. All relators of `Σ` have even length, so a word of odd length is not trivial in `Σ`. Its normal closure is infinite, so it meets `Σ_0` and contains it. The random quotient of `Σ` is then a perfect quotient of `(Z/2)^2`, so trivial: `c* = 0`. For `F_6 x F_4` the maximum law gives `c* = 0.1239`. The growth formula gives `0.2170` for both.
2. "The relations kill a subdirect product exactly when they kill both" is false for single outcomes (it needs `Q_d` perfect). Say "at every density `d > 0`, with probability tending to 1", and "the image of `F` in `F/N_1 x F/N_2`".
3. "So they are the neighbourhoods of `1`": they are the open normal subgroups, and a basis of neighbourhoods of `1`. Say `d > 0`; for `d = 0` the family is empty.
4. "A group seen by the random group" is not defined, and read as "a quotient of `Q_d`" it is not proved. Say: if `F/N` has a nontrivial image under the relations with probability not tending to 0, then `N` is not open.

**Sources opened.** Rattaggi 0411546 (definition of the groups, Theorem 3.5); Ollivier 0301187. Kesten, Theorem 2, as quoted by an earlier referee. One web search on the law found nothing; it was short.
**Weakest point.** The interpretation (items 1 to 4), not the law.

Note by the prover: the points listed above as changes were applied before landing.
