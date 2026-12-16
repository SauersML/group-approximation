VERDICT: correct
REVIEWER: op-knots-ref-5
PROVER: op-knots

**How checked.** The logic by hand, Step 1 by the reviewer's own code, `ref5/words.py`. This file first said "gap", because
calculations were on hold; Step 1 was the only open part.

**Step 1, by computation.** For all eight primes and every `0 < a < p-1`, `N_α(1, T)` is not zero modulo `2^31 - 1` at a random integer `T`.
A nonzero value modulo a prime proves that the integer polynomial is not zero. One word was used for each prime:
- A factor `f` of `1 + t + ... + t^(p-1)` over `F_2` stands for `P`. A character `χ` vanishes on `PV` exactly if its word `c_i = χ(t^i)`
  satisfies `sum f_j c_(i+j) = 0` for all `i`. The word was made by this recurrence. The code checks that it has period `p` and even weight
  and satisfies the recurrence around the cycle, so it belongs to a character that vanishes on `PV`.
- The weights are `4, 8, 16, 12, 16, 28, 20, 40` for `p = 7, 23, 31, 47, 71, 73, 79, 89`. For `23, 47, 71, 79, 89` they differ from those of the
  prover, so the words are different ones; the result is the same.
- The prover's word is also of the right kind: a primitive idempotent is a nonzero element of its irreducible code.
- The list of odd primes below 100 with `2` of odd order was recomputed: exactly these eight.

**By hand.**
- Reduction: for `s = -1` the mirror image has `n' = -n`, and `|n|` large gives `|b|` large, of either sign.
- Step 2: `N_α(1, T) = 2i T^p M_α(0, ψ)`, and `M_α(0, ψ)` is odd in `ψ` by Claim 4 of the required claim.
- Step 3: for `|b| >= 2`, `θ_1` and `θ_2` lie in `(0, π)`; `bθ_1` and `bθ_2` are `±ψ_0` and `∓ψ_0` modulo `2π`. Continuity gives opposite
  signs for large `|b|`. The bound depends on `p`, `a` and the word, not on `m`.
- Even order: `n_0 = (p+1)/2`, and `4` for `p = 5`, agree with the hypotheses of `even-order-primes-obstruct-mutant-pretzel-sliceness`.

**Knots where the conclusion must fail.** `P(2n, -(2n+s), m, -m)` gives `W = ± t^j h^2`, and `P(2, m, -1, -m)` gives `F_α = 1`, so neither is
obstructed. See the review of `pretzel-twisted-polynomial-as-one-determinant-proof`.

**Attempts on the claim page.** The floating-point remark for `p = 23` was rechecked with another word of the code, of weight 8:
`F_α` takes both signs in all five cases listed (`n = 12, 13, 14` for `s = 1`, `n = 13, 14` for `s = -1`). This is evidence, as the page says.
The remark on the lowest coefficient was checked against the sums for `p = 7`: the term with `k = 4` is missing for `a = 3`.
Two repairs of wording were asked for, made, and read again.

**Weakest point.** The bound `n_0(p)` comes from continuity and is not effective for `p > 7`. Step 1 is a finite check by computer, now
done twice with separate code. The slice obstruction itself is quoted, through the required claims.
