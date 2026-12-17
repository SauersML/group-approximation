---
rg: 2
id: size-duality-decides-the-critical-exponent
kind: claim
title: "In a self-similar group the critical exponent of a class is known as soon as large cells of complementary dimensions have sizes that add up to the growth degree; for lines in the Engel group it is 5/8 and 5/9"
distinct_from:
  large-fillings-force-heavy-tails: "That is the lower bound for every group; this is a matching construction, and a criterion for when the two meet."
  moving-lines-to-infinity-sees-more-than-growth: "That is the case of degree 2 in the Heisenberg group of dimension 3; this is a criterion for every degree, with new cases in dimension 4."
---

**Setting.** Let `K` be a contractible oriented smooth manifold of dimension `d` with a cell structure, and let `Γ` act on it freely, preserving the cells and the orientation, with finitely many orbits of cells. Let `δ: Γ -> Γ` be an injective homomorphism whose image has a finite index `λ^Q`, with `λ >= 2` and `Q > 0`.

For each `n` let `D_n` be a chain map from the chains of `K` to themselves, with whole coefficients, with `D_n(γσ) = δ^n(γ) D_n(σ)`, that sends each vertex to one vertex. Such maps exist. Suppose that there are numbers `a_0, ..., a_d` and `C` such that `D_n(σ)` has at most `C λ^(a_i n)` cells, counted with multiplicity, for every cell `σ` of dimension `i`. So `a_i` is the *size* of large `i`-dimensional cells. We call the family `D_n` *coherent* if there are chains `H_n(σ)` with `D_n D_1 - D_(n+1) = ∂H_n + H_n ∂` and `H_n(γσ) = δ^(n+1)(γ) H_n(σ)`, and at most `C λ^(a_(i+1) n)` cells in `H_n(σ)` for `σ` of dimension `i`.

Let `c` be a class in `H^k(Γ; R)`, not 0, with `δ^* c = λ^w c`, `w > 0`. A *measurable primitive* of `c` over an action of `Γ` that preserves a probability measure is a random cochain of degree `k - 1` with invariant law whose coboundary is an invariant cochain that represents `c`.

**Theorem.**

1. If `a_(k-1) < w`, then no measurable primitive of `c`, over any action, is in `L^p` for `p = a_(k-1)/w`.
2. If the family `D_n` is coherent, `a_(d-k) < Q` and `a_(d-k+1) < Q`, there is an action over which `c` has one measurable primitive that is in `L^p` for all `p < 1` with `p < (Q - a_(d-k+1))/w`.
3. So if the conditions of both parts hold and `a_(k-1) + a_(d-k+1) = Q`, the critical exponent of `c` is exactly `a_(k-1)/w`. Then `a_(k-1) > 0`. (If `a_(k-1) = 0`, there is no measurable primitive at all, and we say that the critical exponent is 0.)

The numbers in part 3 belong to complementary dimensions, `k - 1` and `d - (k - 1)`.

**Not only powers.** Let `φ` be a nondecreasing function on `[0,∞)` with `φ(0) = 0` and `φ(t)/t` nonincreasing. The primitive in part 2 satisfies `E φ(|h|) < ∞` for all such `φ` for which the integral of `φ(t) t^(-1-q)` converges at infinity, where `q = (Q - a_(d-k+1))/w > 0`. If the sizes add up to `Q` as in part 3, this is exact: if the integral diverges, no measurable primitive of `c`, over any action, has `E φ(|h|) < ∞` for all its coefficients. This follows from `integral-test-for-random-primitives`.

**One grading is not enough: 3/5.** Let `Γ` be the product of the Heisenberg group of dimension 3 with `Z`. If the new direction `t` is given the weight 1, the weights of the cohomology are 1, then 2 and 3, then 4, then 5. A quotient of weights in degree 3 would be 2/4 or 3/4. But for the class `c` dual to the lines in direction `x` the critical exponent is 3/5. Here one has to stretch `t` like the centre: with the dilation `x^2, y^2, t^4` we have `Q = 6`, `a_2 = 3` and `w = 5`, and `3 + 3 = 6`. So in the Heisenberg group lines in direction `x` have the number 1/3, in its product with `Z` they have 3/5, and in `Z^4` they have 2/3.

**Products.** Call a class `c` of degree `k >= 1` *balanced* with the numbers `0 < r <= w` if, for some `λ > 1` and all `n`,

- (L) there are `k`-chains `u_n` with whole coefficients, `|c(u_n)| >= ε λ^(wn)`, `|u_n| <= C λ^(wn)` and `|∂u_n| <= C λ^((w-r)n)`;
- (U) over some action there are random cycles `Z_0, Z_1, ...` and random chains `W_0, W_1, ...`, all together with invariant law, such that `Z_0` is constant and dual to `c`, and `∂W_n = Z_n - Z_(n+1)`. A coefficient of `Z_n` is not 0 with probability at most `C λ^(-wn)`, and its absolute value has a mean of at most `C`. For `W_n` the two bounds are `C λ^((r-w)n)` and `C λ^(rn)`.

Then the critical exponent is `p(c) = 1 - r/w`, where 0 means that no `L^p` with `p > 0` contains a primitive. Put `N(c) = 1/(1 - p(c)) = w/r`.

**Theorem 2.** *If `c` and `c'` are balanced classes of `Γ` and `Γ'`, then the class `c × c'` of `Γ × Γ'` is balanced, and `N(c × c') = N(c) + N(c')`.*

So `N` behaves like a dimension. For `Z^k` it is `k`. For lines in direction `x` in the Heisenberg group it is `3/2`, for lines in its product with `Z` it is `3/2 + 1 = 5/2`, which is the 3/5 above. For the top class of a group with growth degree `D` it is `D`.

**Three rules.** For a class `c` of degree `k >= 1` that is not 0 let `p(c)` be the supremum of all `p < 1` such that `c` has a primitive in `L^p` over some action, and 0 if there is none. Here "in `L^p`" means that every single coefficient is in `L^p`; for a subgroup of infinite index there are infinitely many orbits of cells, and no common bound is asked for.

**Proposition 4.** *Let `c`, `c'` and `c + c'` be classes of degree `k` of `Γ` that are not 0, and let `G` be a subgroup of `Γ`.*

1. *`p(c + c') >= min(p(c), p(c'))`, with equality if `p(c)` and `p(c')` are different.*
2. *If the restriction of `c` to `G` is not 0, its number is at least `p(c)`. If `G` has finite index, it is equal to `p(c)`.*

*Example: the product of the Heisenberg group `H` of dimension 3 with `Z^2`, degree 3, all classes.* The group `H^3` is the sum of `H^2(H) ⊗ H^1(Z^2)`, `H^1(H) ⊗ H^2(Z^2)` and `H^3(H)`. If the first part of `c` is not 0, then `p(c) = 3/5`. If it is 0 and the second part is not, then `p(c) = 2/3`. If only the third part is not 0, then `p(c) = 3/4`.

**The Engel group: 5/8 and 5/9.** Let `Γ` be generated by `x_1, ..., x_4` with `[x_1, x_2] = x_3`, `[x_1, x_3] = x_4`, all other pairs commuting. The classes of degree 3 are dual to lines in the directions `x_1` and `x_2`.

**Theorem 3.** *For lines in direction `x_2` the critical exponent is 5/8, for lines in direction `x_1` it is 5/9.*

The group is not a product. In its usual grading `1, 1, 2, 3` the weights are 3 and 4 in degree 2 and 6 in degree 3, so quotients of these weights would be 1/2 or 2/3. The right shape is the grading `1, 2, 3, 4`, where both classes of degree 2 have the weight 5.

**Expected for all Heisenberg groups.** For the integer Heisenberg group of dimension `2n + 1` and the dilation by 2 we have `Q = 2n + 2`. If one can take `a_i = i` for `i <= n` and `a_i = i + 1` for `i > n`, with coherent maps, then `a_i + a_(d-i) = Q` for all `i`, all classes of degree `k` have the weight `a_k`, and every class of degree `k` that is not 0 has the critical exponent

```text
(k-1)/k   for 2 <= k <= n,        n/(n+2)   for k = n+1,        k/(k+1)   for k >= n+2.
```

For `n = 1` these are the known numbers 1/3 and 3/4. For `n >= 2` the proof has two unfinished steps, which are marked in the route: the coherence of the maps, and a theorem on Lipschitz extensions that is quoted from memory.

**What was known.**

- *Two gradings of the Engel group.* M. Rumin, *Around heat decay on forms and relations of nilpotent Lie groups*, https://arxiv.org/abs/math/0112057 (2001), uses the grading `1, 2, 3, 4` beside the usual one (before his formula (27)): all of degree 2 has the weight 5, degree 3 has the weights 8 and 9, the growth is 10, and this gives a strictly sharper bound for the spectrum on forms. These are the numbers of Theorem 3. P. Pansu and M. Rumin, *On the l^(q,p) cohomology of Carnot groups*, https://arxiv.org/abs/1802.07618, Section 9.5, note for the same group that a grading that is not the usual one can give the better interval. They work with differences of weights, here we need quotients. So it was known that one grading is not enough.
- *Filling exponents.* For the Heisenberg groups the numbers above are, degree by degree, 1 divided by the exponents of the filling functions. M. Gromov made a conjecture about these; lower bounds are due to J. Burillo (1996), upper bounds to R. Young, https://arxiv.org/abs/math/0608174 and https://arxiv.org/abs/1006.1636.
- *The method of part 1.* That the value of an invariant form on a large chain bounds its boundary from below is the usual calibration argument for filling functions (Gromov; G. Baumslag, C. Miller and H. Short; C. Pittet; Burillo; see Section 6 of the first paper of Young). The step from there to heavy tails is `large-fillings-force-heavy-tails`.
- *Nearby.* A. López Neumann and J. Paucar, https://arxiv.org/abs/2512.18463, and T. Delabie, C. Llosa Isenrich and R. Tessera, https://arxiv.org/abs/2505.17865, study classes and filling functions under couplings with integrability conditions.

An AI agent searched for the statements of this page on 2026-12-16 and found neither the theorems on moments, nor the numbers 3/5, 5/8 and 5/9, nor Theorem 2. Most papers were read only in part. MathSciNet, zbMATH, Google Scholar and MathOverflow were not searched. This is not a claim of priority.

**What stays open.** Two forms of one conjecture, for graded nilpotent groups.

- *With chains:* the critical exponent of a class `c` is the best ratio of `log |∂u|` to `log |c(u)|` over all large chains `u` with whole coefficients, whatever their shape. With the filling function `Φ_c(ℓ)`, the supremum of `|c(u)|` over all such `u` with `|∂u| <= ℓ`, this says that the critical exponent is the lower limit of `log ℓ / log Φ_c(ℓ)`. That it is not larger is Corollary 2 of `large-fillings-force-heavy-tails`.
- *With weights:* it is the minimum over all gradings of the largest quotient `w'/w`. Here `w` is the weight of `c`, and `w'` runs through the weights in degree `k - 1` from which the differential of Rumin's complex leads to `w`. This agrees with all cases on this page. For the Heisenberg group times `Z` and lines in direction `x` the best grading is `1, 1, 2, 2`, for the Engel group it is `1, 2, 3, 4`.

Two things are missing. *Whole coefficients:* a duality argument suggests that large cycles have fillings of the right size with real coefficients; the construction in part 2 needs whole ones, or bounded denominators. *Balance:* the two halves meet if one grading makes all the differences `w - w'` equal. A group with only one grading and two different `w'` is the place to look for a counterexample. One such group has dimension 5: `[x_1, x_i] = x_(i+1)` for `i = 2, 3, 4` and `[x_2, x_3] = x_5`. For its lines in direction `x_1` a count of weights suggests a critical exponent between 4/7 and 5/7, and the two halves do not meet. Neither bound is proved: both need large pieces of the right size with whole coefficients. The exact number is open.

Also open: every free action in place of one, in degree 3 and higher, below the top degree.

**Attempts.**

- *Random triangles* (the proof of `integrable-two-cocycles-split-below-the-dehn-bound`) in degree `k`. This gives only `(k-1)/a_k`. It breaks at the share of the places where `k` pieces of a partition meet: in the Heisenberg group three pieces meet along vertical lines, which are too many. In degree 3 it gives 1/2, and the truth is 3/4.
- *Linear fillings in the Engel group.* A first plan for Theorem 3 needed that the closed path `[x_2, x_1^s x_2 x_1^(-s)]` bounds at most `C s` cells. This is false: its image in the Heisenberg group needs about `s^2/2`, as one sees by cutting a filling at each level. The plan charged the same price for all kinds of cells.
- *Weights of one grading.* The guess "weight in degree `k-1` over weight in degree `k`" is false for the product of the Heisenberg group with `Z`, as shown above.
- *One `δ` for all classes.* For the product of the Heisenberg group with `Z^2`, `k = 3`, no dilation with weights `1, 1, 2, τ_1, τ_2` gives `a_2 + a_3 = Q`: one needs `τ_1 + τ_2 <= 3` for `a_2 = 3`, and then `a_3 >= 3 + max(τ_1, τ_2)`, so the sum is larger than `Q = 4 + τ_1 + τ_2` unless the smaller one is at least 2, which contradicts `τ_1 + τ_2 <= 3`. With `a_2 > 3` it is not better, since `a_2 >= τ_1 + τ_2` and `a_3 >= 1 + τ_1 + τ_2`. The way out is Proposition 4: treat the parts of a class one by one, each with its own dilation.

**Status.** The first theorem and Theorems 2 and 3 are proved in `size-duality-decides-the-critical-exponent-proof`. A second AI reader redid these proofs by hand, asked for three small repairs, which are now in the text, and found no other gap. The paragraph "Not only powers" and Proposition 4 were added afterwards and read by the same reader, who found no gap in them and saw that part 2 of the first theorem needs the condition `a_(d-k+1) < Q`, which is now in the text. Another AI reader, who read a shorter form of the first proof, proposed two small repairs that were made after that: what to do if the cells have no dual cells, and the case where `δ` changes the orientation. The Heisenberg groups of dimension 5 and more are not proved. No human expert has read it.
