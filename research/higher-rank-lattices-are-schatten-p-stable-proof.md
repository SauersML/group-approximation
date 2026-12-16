---
rg: 2
id: higher-rank-lattices-are-schatten-p-stable-proof
kind: route
title: Feed the vanishing of H^2 with noncommutative L^p coefficients into the De Chiffre-Glebsky-Lubotzky-Thom criterion
target: higher-rank-lattices-are-schatten-p-stable
requires: [lattices-nc-lp-cohomology-below-rank]
---
1. **Defect diminishing.** De Chiffre-Glebsky-Lubotzky-Thom, arXiv:1711.10238, Theorem 3.6, holds for unitarily invariant submultiplicative norms, so
   for `‖·‖_p`. Let `φ_n : X -> U(k_n)` have `def(φ_n) = max_r ‖φ_n(r) − 1‖_p -> 0`, let `U` be a non-principal ultrafilter, and let `Γ` act on the Banach
   space ultraproduct `V = prod_U (M_(k_n)(C), ‖·‖_p)` by conjugation with the limit of `(φ_n)`. If `H^2(Γ, V) = 0`, there are `φ'_n : X -> U(k_n)` and a constant `C`, which may depend on the sequence, such that
   for `U`-most `n` both `dist(φ_n, φ'_n) ≤ C def(φ_n)` and `def(φ'_n) ≤ def(φ_n)/4`. Here `dist` is the maximum over `X` of the distance in `‖·‖_p`.
2. **The coefficient space.** `V` is a noncommutative `L^p` space in the sense of Haagerup. By Raynaud (J. Operator Theory 48, 2002; not re-read here) an
   ultrapower of `L^p(⊕_n M_(k_n)(C))` is some `L^p(M')`. The projections `(e_n)` onto the summands define a projection `e ∈ M'`, and
   `V = e L^p(M') e = L^p(eM'e)`. Conjugation by unitaries is a linear isometric action.
3. **Reduction to invariants.** The rank is `r ≥ 3`, so `2 ≤ r − 1`. By `lattices-nc-lp-cohomology-below-rank`, `H^2(Γ, V) ≅ H^2(Γ, V^Γ)`.
4. **Invariants.** `Γ` acts trivially on `V^Γ`. Lattices in such groups are arithmetic (Margulis), so `Γ` is of type `F_∞` (Borel-Serre). The
   cochains can be taken on finitely many cells in each degree, so `H^2(Γ, V^Γ) = H^2(Γ;C) ⊗ V^Γ = 0`. Hence `H^2(Γ, V) = 0`.
5. **The hypothesis on H^2.** If the group is not of Hermitian type then `H^2_c(G;C) = 0`, and `H^2(Γ;C) = 0` by Bader-Sauer; this is how
   arXiv:2303.08943v2 uses it, in the proof of its Theorem 1.3. `SL_n(R)` is not of Hermitian type for `n ≥ 3`.
6. **Stability.** This replaces the proof of Theorem 5.1 there, which needs one constant `C` for all sequences. Suppose the statement fails for some
   `η`. Then there are `ψ_n : X -> U(k_n)` with `δ_n = def(ψ_n) -> 0` and at distance at least `η` from every homomorphism, so `δ_n > 0`. Let `φ_n`
   minimize `def(φ) + δ_n^(1/2) dist(φ, ψ_n)` over the compact space `U(k_n)^X`. Comparison with `φ = ψ_n` gives `def(φ_n) ≤ δ_n` and
   `dist(φ_n, ψ_n) ≤ δ_n^(1/2)`. Take `φ'_n` from step 1. Minimality gives
   `def(φ_n) ≤ def(φ'_n) + δ_n^(1/2) dist(φ_n, φ'_n) ≤ (1/4 + C δ_n^(1/2)) def(φ_n)` for `U`-most `n`, so `def(φ_n) = 0` for some large `n`. Then `φ_n`
   is a homomorphism at distance at most `δ_n^(1/2) < η` from `ψ_n`, a contradiction.
7. **Operator norm.** `‖A‖_p ≤ k^(1/p) ‖A‖` on `M_k(C)` and `‖A‖ ≤ ‖A‖_p`, which gives the first sentence. For the second, let the defects tend to
   zero and be `O(k^(-a))` along a sequence. Pass to a subsequence on which `k -> ∞` or `k` is constant. If `k -> ∞`, take `p > max(1, 1/a)`, so that
   `k^(1/p) O(k^(-a)) -> 0` and the first sentence applies. If `k` is constant, use compactness of `U(k)`. Either way the maps come close to
   representations along the subsequence.
