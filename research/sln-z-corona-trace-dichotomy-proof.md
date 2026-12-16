---
rg: 2
id: sln-z-corona-trace-dichotomy-proof
kind: route
title: Take a limit trace on the corona image and decompose it by Bekka's classification of characters
target: sln-z-corona-traces-are-finite-dimensional-or-regular
requires: [sl4z-representations-have-sl2-invariant-vectors]
---
**Input.** Bekka, Invent. Math. 169 (2007), arXiv:math/0609102, Theorem 3: for `d ≥ 3` every character (extremal normalized trace)
of `G = SL_d(Z)` is either the normalized character of an irreducible representation of some `SL_d(Z/NZ)`, or the extension `χ~` by zero
of a character `χ` of the centre `C`. This is a countable set.

**Step 1. The limit trace.** Put `r_n = rank(P_n)`. Let `ω` be a free ultrafilter on the integers. For a bounded sequence
`a = (a_n)` put `τ_ω(a) = lim_ω Tr(P_n a_n) / r_n`.
- `|Tr(P_n a_n)| ≤ r_n ‖a_n‖`, so `τ_ω` is a state on `Q_k`.
- `Tr(P φ(g)φ(h)) − Tr(P φ(h)φ(g)) = Tr([φ(h), P] φ(g))`, writing `P, φ` for `P_n, φ_n`. The commutator has rank at most `2 r_n`,
  so its trace norm is at most `(2 r_n)^(1/2) ‖[φ_n(h), P_n]‖_F = o(r_n)`, because `‖P_n‖_F = r_n^(1/2)`.
- So `τ_ω ∘ π` is a tracial state on `C*(G)`. It vanishes on `ker π`.

**Step 2. Decomposition.** The tracial states of the separable algebra `C*(G)` form a metrizable Choquet simplex whose extreme points
are the characters. The representing measure lives on the extreme points, which are countably many. So
`τ_ω ∘ π = sum_i a_i χ_i + sum_χ b_χ χ~`, with nonnegative coefficients of sum 1, where `χ_i` are the finite-dimensional
characters and `χ` runs over the characters of `C`.

**Step 3. A positive coefficient gives weak containment.** Let `ψ` be a character with coefficient `c > 0`. Then `ψ ≤ c^-1 τ_ω ∘ π` on
positive elements. If `x ∈ ker π`, then `x*x ∈ ker π`, so `ψ(x*x) = 0`. As `ψ` is a trace, `ψ(x*x) = 0` means that `x` acts as zero in the
GNS representation of `ψ`. So that representation factors through `π`.
- For `ψ = χ_i` it is a multiple of an irreducible finite-dimensional `ρ_i`. This is (A).
- For `ψ = χ~` it is the representation induced from `χ` on `C` to `G`.

**Step 4. The dichotomy.** If (A) fails, then all `a_i = 0`, for every `ω`. So every limit point of `Tr(P_n φ_n(g)) / r_n` is
`sum_χ b_χ χ~(g) = 0` for `g ∉ C`. This is (B).

**Step 5. The case `d = 4`, `‖π(z)‖ < 4`.**
1. If (A) held, `sl4z-representations-have-sl2-invariant-vectors` would give `‖π(z)‖ ≥ ‖ρ(z)‖ = 4`. So (B) holds. The centre is `{1, −1}`.
2. Suppose `rank(P_n) = r` for infinitely many `n`. Identify `P_n C^(k_n)` with `C^r`. The commutators tend to 0 in Frobenius norm,
   so `P_n φ_n(g)(1 − P_n)φ_n(h) P_n -> 0`. Hence, on a subsequence, the compressions `P_n φ_n(g) P_n` converge for all `g` to a
   unitary representation `σ` of `G` on `C^r`.
   By (B), applied along this subsequence, the trace of `σ(g)` is 0 for `g ∉ C`. But every irreducible part of `σ` factors through some `SL_4(Z/N_i Z)` (Bekka, just before Theorem 3), so `σ` factors through
   `SL_4(Z/NZ)` with `N` a common multiple of the `N_i`. So it is
   trivial on a noncentral element, where its trace is `r ≠ 0`. Contradiction.
3. Take `P_n = 1`. All `a_i` are 0, so some `b_χ > 0`, and Step 3 gives the weak containment. The block `SL_2(Z)` meets `C`
   trivially, so `SL_2(Z) × C` acts freely on `G`, and the induced representation restricts to `SL_2(Z)` as a multiple of the regular
   representation. So `‖π(z)‖ ≥ κ`.
