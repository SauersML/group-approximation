VERDICT: correct
REVIEWER: ga-arithmetic
PROVER: deep-tool

This verdict is for the text with the condition `a_(d-k+1) < Q` in part 2 of the first theorem; see "Third round".

Read on 16 December 2026 in three rounds, all by hand: the first theorem (parts 1 to 3), the product of the Heisenberg group of dimension 3 with `Z`, Theorems 2 and 3, and in the second round the repaired lines, the paragraph "Not only powers", Proposition 4 and its example. All of this is correct.

**Not covered:** the Heisenberg groups of dimension 5 and more, which the page marks as not proved; the section "What stays open", apart from the two remarks under "Third round"; the section "What was known", which was added later.

## First round: three repairs, all made

1. Theorem 3: `λ` has to be divisible by 4 times the denominators, since the edge `x_3` is `e_3 + e_4/2` in the coordinates of the proof.
2. Theorem 2, (U): the condition "coefficients in `aZ`" does not survive the grouping of steps. It is replaced by bounds for the probability and for the mean.
3. Theorem 2, (L): the chains have whole coefficients. The page `large-fillings-force-heavy-tails` asks for this too.

## Second round

- **The four bounds in (U).** With the factor `λ^(wn)` inside `Z_n` they are right: `λ^(-wn)` and 1 for `Z_n`, `λ^((r-w)n)` and `λ^(rn)` for `W_n`. For products they multiply to `ρ^(-N-N')` and 1, and to `ρ^(1-N-N')` and `ρ`. No factor is left between the steps, so the grouping by powers of 2 is correct, also when no step falls between two powers.
- **Not only powers.** The smallest concave majorant is at most `2φ`. Jensen on the set `h_n ≠ 0`, the monotonicity of `x φ*(F/x)` and the comparison with the integral are right. Since `φ(t)/t` does not increase, `φ` is subadditive, and almost surely only finitely many `h_n` at a place are not 0. The paragraph fits the lower bound, which excludes `φ(t) = t^q` itself.
- **Proposition 4, 1.** Right: the product of the two actions serves the sum, and `c = (c + c') - c'` gives the equality.
- **Proposition 4, 2.** Right. Under the isomorphism of Shapiro the constants in `L^p(Y)` go to the constants in `L^p(X)`, so the image of `c` corresponds to the image of its restriction. Only the linear action on `L^p` is used.
- **The example.** The three parts of `H^3` are right. Lower bounds: each part is spanned by classes pulled back from `H × Z`, `Z^3` or `H`, with `N = 5/2, 3, 4`. Upper bounds: a class `v_1 × t_1* + v_2 × t_2*` that is not 0 restricts to `(m v_1 + n v_2) × t*` on `H × <t>`, `t = (m, n)`, which is not 0 for a suitable `t`; part 1 gives whole chains for every real class `v` in `H^2(H; R)`, because they all have the weight 3. The restrictions to `Z^3` and to `H` are right as well. As 3/5, 2/3 and 3/4 are different, rule 1 gives all sums.
- **Balanced classes from part 3.** Right for the Heisenberg group of dimension 3 in the degrees 2 and 3.

## Third round

Read: the claim page with sha256 `c386bcdf...` and the proof page with sha256 `51cb13ea...`.

- **The integral test is exact if the sizes add up to `Q`.** Right. Put `a = a_(k-1)`, `0 < a < w`. Part 1 gives a chain for every `n`, for every invariant cochain that represents `c`. For `C λ^(an) <= ℓ <= C λ^(a(n+1))` this gives `Φ_c(ℓ) >= ε' ℓ^(w/a)`, and `w/a > 1`. So `β = 1 - a/w` lies between 0 and 1, `β - 2 = -1 - q`, and the test functions are the same on both pages. The proofs of Theorem 1 and of part 2 of Theorem 2 of `integral-test-for-random-primitives` were redone for this and are right.
- **A condition is missing in part 2 of the first theorem: `a_(d-k+1) < Q`.** The reviewer overlooked this in the first two rounds. Without it the statement is false: for `Γ = Z`, `k = d = 1`, we have `a_0 = 0`, `a_1 = Q = 1`, the family is coherent and `a_(d-k) = 0 < Q`. But the class has no measurable primitive over any action, since `h(Tx) - h(x) = 1` is impossible. In the proof the sum of the `W_n` converges because some `p > 0` satisfies `p < (Q - a)/w`. Nothing else changes: in part 3 the condition follows from `a_(k-1) > 0`, and for `a_(k-1) = 0` part 1 says that there is no primitive, so the critical exponent is 0 by the convention of the page. All examples have `a_(d-k+1) < Q`, or are treated separately (`r = w` in Theorem 2).
- **"What stays open", two remarks.** That the critical exponent is not larger than the lower limit of `log ℓ / log Φ_c(ℓ)` follows from Corollary 2 of `large-fillings-force-heavy-tails`, as stated. For the group of dimension 5 the only grading is `1, 2, 3, 4, 5` up to a factor, degree 3 has the weights 8, 9, 10, and the class dual to the lines in direction `x_1` has the weight 14; this fits 4/7 and 5/7. Which of the three weights the differential joins to 14 was not checked.

## Three small additions of wording (second round, all made)

1. In "Examples" after Theorem 2, (L) is asked for all `n`. The cell `σ` with `u_n = D_n(σ)` may then depend on `n`. Part 1 gives such a cell for every `n`.
2. In Proposition 4 a subgroup `G` of infinite index has infinitely many orbits of cells on `K`. Say that "in `L^p`" means "each coefficient is in `L^p`"; then the restriction is clear for every complex of `G`.
3. In "Not only powers" add `q > 0`, that is `a_(d-k+1) < Q`.

## What was checked in the first round

- **Parts 1 to 3.** `c ∘ D_n` lies in the class `λ^(wn) c`, so the value `ε λ^(wn)` occurs. `W_n` does not depend on the choices, its boundary is right, also for `n = 0`, and the estimates hold.
- **Theorem 3.** The index is `λ^10`, the weights are 8 and 9. `v_t` and `w_t` are orthogonal to `n_t`, `d_ab` is orthogonal to `n_a` and `n_b`, and formula (2) holds. The quadrilaterals are plane, the example with four sides is right, the segments in direction `x_1` cancel as stated, and pieces, walls and changes of path cost at most `C s^5` cells with a constant that does not depend on `n`. The lower half needs `a_2 = 5` for the boundary of a stretched 3-cell, the upper half for the stretched 2-chain `V`. So 5/8 and 5/9 have both halves.
