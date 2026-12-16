---
rg: 2
id: pretzel-twisted-polynomial-as-one-determinant
kind: claim
title: The 2-power twisted polynomials of P(2n, m, -2n-1, -m) are one Hermitian determinant times a square
artifacts:
  - research/artifacts/op-knots/verify7.py
---

**Setting.** `p` is an odd prime, `m > 0` is an odd multiple of `p`, `n` is a nonzero integer, possibly
negative, `p` does not divide `2n(2n+1)`, and `2n = bp + a` with `0 < a < p-1`. Let
`K = P(2n, m, -2n-1, -m)`, `R = Z[ζ_p]`, `V = R/2R = F_2[t]/(1 + t + ... + t^(p-1))`, and let `M` be the
first homology of the `p`-fold cyclic branched cover of `K`.

- `x` is the `p x p` matrix over `Q[t^±1]` with `x_(i,i+1) = 1` and `x_(p,1) = t`, so `x^p = t`.
- A nonzero linear map `χ: V -> F_2` gives a **word** `(χ(t), χ(t^2), ..., χ(t^p))`, of even weight `w`, and
  the diagonal matrix `α` of the signs `(-1)^(χ(t^i))`.
- `X(z) = (z + z^(2n)) / ((1 - z^(2n))(z-1))` and `Y(z) = (z - z^(2n+1)) / ((1 + z^(2n+1))(z-1))`.
- `F_α(t) = det(X(x) - α Y(x) α) / det(X(x) - Y(x))`, and `τ = t^(m/p)`.

**Claim.**
1. `M/2M` is isomorphic to `V`, by the map that colours the four top arcs of the diagram `0, 0, 1, 1`.
2. The reduced twisted Alexander polynomial of the `p`-fold cover for the character `χ` of `M` is
   `F_α h^2 / (t-1)^2` with `h = (1+τ)^(p-w) (1-τ)^w / (1+t)`, up to a factor `± t^j` and up to exchanging
   `t` and `1/t`.
3. With `T = t^b`, `F_α = N_α(t, T) / ((t-1)(1+t)^2 T^p t^a)`, where `N_α` in `Z[t, T]` is
   `det[(x + T x^a) α (1 + T x^(a+1)) (x-1) - (1 - T x^a)(x-1) α (x - T x^(a+1))]`.
4. For `t = e^(iθ)`, `T = e^(iψ)` we have `N_α = 2i T^p t^(a+3/2) M_α(θ, ψ)` with `M_α` real and
   `M_α(-θ, -ψ) = -M_α(θ, ψ)`. So `F_α = M_α(θ, bθ) / (4 sin(θ/2) cos^2(θ/2))` is real on the circle.
5. **Criterion.** Let `P` be a prime of `R` above 2, and let `χ` be nonzero and vanish on `PV`. If
   `M_α(θ, bθ)` takes both signs for `0 < θ < π`, then `K` is not topologically slice.

The words of the characters that vanish on `PV` form an irreducible binary cyclic code of length `p`.
For `p = 7` it is the even part of the Hamming code. A slice disk would have to follow this code or its
reversal, for each `P`. This is the picture behind the criterion.

For `α` with two adjacent signs `-1` this contains `mutant-pretzel-twisted-polynomial-formula` (Miller).
