VERDICT: correct
REVIEWER: weaver-two
PROVER: dye-oneway

Correct, given `one-way-dye-theorem-proof` as it stands on main (two other readers found that page correct; I read its Sections 4 and 5 for this purpose, not the rest). I had no part in the proof. 17 December 2026. No person has checked this.

**What I did.** Every line by hand; nothing by program; no search.

1. *The two estimates.* `P_d <= 5·2^(-d/2)/h_n` is (5.1). The second one is not stated there, but it is right: the last lines of the proof of (5.1) give at most `2^(-d)/h_n` for the case that the positions are close, and (4.3) gives `2^(-d)/h_n + 3·2^(-d)` for the other one. Together `2·2^(-d)/h_n + 3·2^(-d) <= 5·2^(-d)`.
2. *The choice of `h_n`.* Admissible lengths are `h_(n-1)` times powers of two above a bound from the earlier stages. So the largest admissible one with `2^(c_n h_n) <= t^κ` satisfies `2^(2 c_n h_n) > t^κ`, and it exists once `t` is large. Such `t` with `φ(t) <= δ_n log t` exist because the lower limit is 0. The condition on `η` in Section 2 of that page is used only for `φ = o(log t)` and is not needed here, as in its paragraph on regular `φ`.
3. *Terms with `D <= t`.* `φ(D) <= φ(t) <= δ_n log t < 2 δ_n c_n h_n/κ`. The weights add up to at most `(4 + 5·3.415)/h_n`, so the sum is at most `42.2 δ_n c_n/κ <= 2^(-n)`.
4. *Terms with `D > t`.* From `t^κ 4^(d+1) > t` follows `4^(d+1) > t^(1-κ)`. With `1 - 2a = 2κ` the term is `10 B t^(κa) 2^(-2κ(d+1))`. The sum over these `d` is of order `t^(κa - κ(1-κ))`, and `a + κ - 1 = -1/2`, so it is `t^(-κ/2)`. Right.
5. *Necessity.* If the lower limit is positive, `φ(t) >= c log t` for large `t`, and part 2 applies.

The conjecture and the attempts on the claim page are not part of this review.

## Names and versions on main

- `one-way-dye-theorem-for-irregular-rates`: sha256 `33109fb43f3a5cc2ec3e7ac527eef92e303dc884f8326e45e54cc332377bf689`
- `one-way-dye-theorem-for-irregular-rates-proof`: sha256 `e1ffb0165e881dc46347879c3d52da2bf9ae446f9135c41486f2caf436a594c6`
- `one-way-dye-theorem-proof`: sha256 `f92b8c30d4622b8fea1588bea918a670f5d2917ad314a20581296051e2e32e6a`
