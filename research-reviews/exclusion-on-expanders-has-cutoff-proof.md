VERDICT: correct
REVIEWER: mix-diameter
PROVER: mix-shuffles

This is an AI review, by hand. Nothing was computed.

Files read, in full, in this version (sha256):

- `exclusion-on-expanders-has-cutoff.md`
  a1b98c61c9cf2546b181ac9eef0192f591453b92e7e4bbc7936564a9f7c4861e
- `exclusion-on-expanders-has-cutoff-proof.md`
  c98e79674cd04bd725eb9997a5234e4f3eee7493335c9c3e1d6c028cf1b114bb

I had read two earlier versions: first the one for transitive networks only, then this one before its last changes in
wording. Three of these changes answer remarks of mine: the maximum of `a` and `b` in (5), the condition `e_2 <= m/2` stated
with the claim, and `e_3 <= 1` stated before the square root. I have read all new lines, also the Status paragraph and the
point "The full deck on expanders" on the claim page. They are right.

## 1. The energy of `k` cards

- **Formula for the energy** and property (1) of `S^k`: right. A pair of places changes `ω` only if exactly one of them is in
  `ω`; each pair of sets is counted twice, hence the factor 1/2.
- **Step 1.** The identity for the two angles is exact. A move to a neighbour changes the distance to the other cards by at
  most 1. The error is `(1/2) · π²/(4(R-1)²) · k |f|²`, as stated.
- **Step 2.** `h_B` vanishes at all places next to `B`, so the restricted sum is the full one-card energy, and Poincaré's
  inequality applies. The sum of `h_B` has at most `kV` nonzero terms by (1). Summed over `B`, the squares give `k |f|²`.
- **Step 3.** `η_1 <= ε <= 1 - c/2`; the difference of the two numbers; both exponents; `τ >= η_1`, because
  `ε(1-ε) <= 1/4`. In (a) the factor `e^{2u}` covers `e^{ελ_2 u}`. In (b) `λ >= cγ/2` is used. In (c) the integral gives
  `(j+1)!`, and `j+1 <= R`. All constants are uniform in `k`.
- **Step 4.** The inequality with two positive weights; the integration by parts, where the probability `P(x,x)` of staying
  does no harm; formula (4); the bound `2ν/c_R` where `ψ_x` is not 0.
- **Step 5.** This is the step that replaces transitivity, and I tried to break it.
  - (6) is the difference of numerator and denominator. By `m² <= ab` at most one of `a`, `b` is below `m`.
  - On `σ <= u` there remains at least the time `T-u`, so the strong Markov property gives the lower bound for `g(x,z)`. The
    sum over `z` runs over at most `k` places, so (a) gives `A_x >= H(A_y - e_1)`.
  - On `σ > u` the walk can be at `y` only after time `u`, so `m <= Hb + e_2`.
  - `(b-m) - (m-a)b/m = (ab-m²)/m`, so the two leading terms combine to `(ab-m²)(1+A_x/m)`. Division by `m(m+A_x)` gives
    (5). In the exchanged case `a` takes the place of `b`, which the maximum covers.
  - The order of choice `R`, then `u`, then `N_0` has no circle: the bounds for `a`, `b`, `m` depend on none of them.
  - Each pair costs at most `2 e_3 P(x,y)`, and the sum of `P(x,y)` over pairs in `ω` is at most `k/2`.
- **Step 6.** `(η - η_1)λ_2 >= γη/2` covers the four error terms.

## 2. The upper bound

`X_k(A,0) = dim S^k` for every start, since the diagonal of a projection that commutes with a transitive action is constant.
For `k > N^{1-c}` the exponent is `c - c_0 = -c_0/2` for each card. For `k <= N^{1-c}` the identity
`(1-κ)(1 - 2(1+δ)/(2-κ)) = -(1-κ)(2δ+κ)/(2-κ)` holds, and the exponent is at most `-3cδ/4`. Both sums over `k` tend to 0.

## 3. The lower bound

- **"One pattern"** on the proof page of `most-two-colour-patterns-on-expanders-mix-abruptly`: read there. Both variances are
  at most `Q/2`, so the distance is at least `1 - 4/Q`. No condition on the network is used.
- **Graphs close to Ramanujan.** I followed what is used from the same page: the mean and the variance of `Q` over the
  starts, Serre's theorem with the proof given there, and `t_1 = (1+o(1)) (1/2) t_rel log N`. The time in the theorem is
  smaller than `(1-δ/2) t_1` for large `N`, and the distance decreases in time. The file I read is the same as the one on
  main (sha256 begins 6957a0ed79bb).
- **Transitive networks.** The Gaussian vector gives a nonzero `ξ` with the stated inequality. The bound
  `min(a/N, 1-a/N)` holds both when there are more and when there are fewer than `a` positive values. The last line is right.

## 4. The claim page

The statement is what the proof gives. The time for random regular graphs follows from `λ_2 = 1 - 2 sqrt(d-1)/d + o(1)`. The
Status paragraph describes this check correctly.

## 5. Not checked

- The proof of Oliveira's inequality in the strong form (H. Zhu, Theorem 1.2, and the other proof in this graph). The whole
  upper half depends on it. I checked only that it is used in the form in which the page
  `every-network-mixes-a-deck-in-log-n-relaxation-times` states it.
- Friedman's theorem. Only the sentence on random regular graphs depends on it.
- Liggett's inequality, used for the negative correlation in "One pattern".
- Whether the statement is known, and all credits and quotations on the claim page.
- No formal proof exists or was looked at, and no example was computed.

## Names and versions on main

- `exclusion-on-expanders-has-cutoff`: sha256 `a1b98c61c9cf2546b181ac9eef0192f591453b92e7e4bbc7936564a9f7c4861e`
- `exclusion-on-expanders-has-cutoff-proof`: sha256 `c98e79674cd04bd725eb9997a5234e4f3eee7493335c9c3e1d6c028cf1b114bb`
