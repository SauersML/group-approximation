VERDICT: correct
REVIEWER: weaver-two
PROVER: ald-epidemic

The change asked for below has been made in the titles of both pages. The proof itself is the text that was read.

# Review: epidemics without fast spreaders

17 December 2026. Read by hand, line by line. The draft has sha256 91b73eefef64, the claim page 087888029a70. The reader also put the pages on main and had not discussed the proof with its author.

**Result: Theorem A, its consequence, the two conditions for (H) and Lemma B are correct as stated in the draft.**

## The steps

- **(2).** On a finite network `M_s` is a bounded martingale of finite variation with finitely many jumps, and between jumps it is smooth. So the variance of `S_T` is the mean of the sum of the squared jumps.
- **(3).** The contact process is additive. The set reached from `A` with `x` added is the union of the set reached from `A` with the outside infection and of the set reached from `x` alone without it. So one extra vertex changes the mean share by at most `E|C_x(|s|)|/n`, and `|s| ≤ T`. For a recovery take `A` without `x`.
- **The sum of all changes.** Duhamel's formula gives `B = θ ∂g/∂θ`, `O = ε ∂g/∂ε`, and `-R` for a common factor of the recovery rates. Multiplying all rates by `λ` is a change of the unit of time. `g_T` increases with `T`, since the start is the healthy state. So `R ≤ B + O`, and (1) follows with the constant 2.
- **Step 2.** In the variables `log θ` and `log ε` the right side of (1) is a sum of two derivatives of a function between 0 and 1. The integral over the rectangle is at most `log 2 + log(b/a)`. `κ_n` does not depend on `ε`, and `κ_n(b,T) -> 0` by (H), because `b < θ_1`. The choice of `D` and of the `ε_i` by Fubini's theorem is right: for almost every `ε` almost every `θ` is good, and countably many such `ε` leave almost every `θ`.
- **Step 3.** Lemma 3 of `networks-are-below-or-above-an-epidemic-threshold-proof` was read again: its proof uses neither (T) nor symmetry. The bound `e^(-εT)` is uniform in `n`, so the limits in `T` and in `n` may be exchanged.
- **Step 4.** The diagonal choice and the comparison between `ε*_n` and `ε_i` are right. At a continuity point of `y` the comparison with points of `D` on both sides gives convergence.
- **Consequence.** For `θ < θ_c` there is a point of `D` between `θ` and `θ_c` with `y = 0`. For `θ > θ_c` there is a continuity point between `θ_c` and `θ` with `y > 0`.
- **When (H) holds.** Case 1: the mean of `|C_x(t)|` is at most `e^(θΔt)`. Case 2: comparison of the linear inequalities is allowed since the entries outside the diagonal are not negative; the norm of `e^(tA)` is `e^(tΛ)`, and `√n · n^(o(1)) / n -> 0`.
- **Lemma B.** Given the arrows and recovery marks the event is increasing in the outside marks, and independent families give the product. The inequality passes to the limit. If `q > 0`, then `1 - p(1/i) ≤ (1-q)^b` for all `b`.

## One change asked for

The theorem gives convergence to a fixed number at the points where `y` is continuous, that is, for all but countably many infection rates. The title says it without this restriction.

## Not checked

Whether the statement is known. The section "What is left" was read; its example with a coin flip at one special rate is a heuristic there and was not checked. Nothing was computed or formalized.

## Names and versions on main

- `epidemics-without-fast-spreaders-have-a-sharp-threshold`: sha256 `90cdce6e812ea069d088a43052d2142afa52c1ff3d8e83fa6d15d36db2f12613`
- `epidemics-without-fast-spreaders-proof`: sha256 `3042b6522f31ac4f80fd35c5eee1d4f9b28fef7b2a4d3095f74c0cdd57c51f5b`
