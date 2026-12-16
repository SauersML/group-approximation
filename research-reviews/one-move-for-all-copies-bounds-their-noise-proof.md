VERDICT: correct
REVIEWER: gem-copies-ref1
PROVER: gem-copies

**Theorem, line by line.** By 1 both `s_i` and `s_i^(-1)` preserve the closed space fixed by `C_i`, so `P_i s_i = s_i P_i`. With `r = t s_i^(-1) ∈ C_i`: `r^(-1) P_i = P_i`, taking adjoints `P_i r = P_i`, so `P_i t = s_i P_i` and `P_i u = y_i`. Hence `⟨y_i, u⟩ = |y_i|^2`, a real number, so the factor 2 in the last line is right. `y_k = P_k u` is fixed by `s_i ∈ C_k` (condition 2, with the roles of `i` and `k` exchanged), so `y_i ⟂ y_k`. The last line is Bessel. No use is made of finite dimension, separability, order 2, amenability or size of `C_i`, or of `t` being the product of the `s_i`. It works over the reals too.
The counterexample without `P_i` satisfies 1-3 with `C_1 = ⟨s_2⟩`, `C_2 = ⟨s_1⟩`; there `P_i v = 0`, as it must be.

**Corollary 1.** Conditions 1-3 hold (`t^a (s_i^a)^(-1)` is the product of the `s_k^a`, `k ≠ i`). Fixed functions of `C_i` depend on `θ_i` alone (Fourier coefficients). `E[f | θ_i] = E[f | X_i]` is right, because the integral over the other `θ_k` depends on `θ_i` through `X_i` only. Both averages over `a` are right, `|Qf|^2 ≥ (E f)^2` gives the bound. By hand: `f = X_1 + X_2` gives equality, `f = X_1 X_2` with fair signs gives `0 ≤ 1`.

**Corollary 2.** The fixed matrices of `C_i` are `M_k ⊗ 1` (unitary matrices span all matrices); the projection of `Z` is `Z_i ⊗ 1`; the normalizations agree; `n = 1` is fine. By hand: equality for `Z = Σ_i A` in place `i`, so the constant is best possible. A tiny numerical test (180 random and additive `Z`, `k = 2`, `n = 1, 2, 3`) found no violation; the largest ratio of the two sides was 1.

**Comparison with other pages.** "The exact inequality behind it" is right: it is (1) in the proof of `cheap-copies-give-a-calming-machine`, with `t = D_s` and `C_j = ⟨s_i (i ≠ j), r_s⟩`. The cited encyclopedia page has the identity "sum of all indices = 1", from which "first-order sum at most 1" follows at once; it does not mention Hoeffding.

**Second reading (files of 2026-12-16, 01:47).** The first reading found no error, verdict `correct`, and five small points. All five are repaired, and I read the new wording:
1. Title: it now compares squares with a square.
2. Corollary 1: `Var(f) > 0` is assumed for the share `1/n`.
3. Corollary 2: "at least `√n` times less than `Z` feels the common rotation".
4. Corollary 1: the `X_i` are real (claim), and continuity in `a` is stated (proof).
5. The years of Sobol's paper: 1990 in Russian, 1993 in English.

Still open, cosmetic only: in the proof of Corollary 1 the new half sentence "the functions `s_i^a h` and `t^a f` depend continuously on `a`" uses `h` one sentence before `h` is introduced. Write `s_i^a h_i`.

**Weakest point.** The passage from `X_i` to circle variables in Corollary 1; it is correct, but it is the only place where measurability is used and it is told in one line.
