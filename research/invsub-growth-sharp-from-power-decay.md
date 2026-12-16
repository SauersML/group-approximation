---
rg: 2
id: invsub-growth-sharp-from-power-decay
kind: route
title: A transitive operator with fast enough power decay, added to the identity, has powers and resolvent as close to polynomial growth as desired
target: invsub-wermer-growth-condition-is-sharp
requires:
  - invsub-transitive-with-any-power-decay
---

**Part 1.** For `k >= 1` put `c_k = inf_{n>=1} ω(n)/n^k`. This is positive, because the terms are positive and tend to `∞`. Put
`a_k = (2e)^(-k) c_k`, take `T` from the premise for this sequence, and let `V = 1 + T`.

- *Spectrum.* For each fixed `n`, `a_k^(1/k) <= c_k^(1/k) <= ω(n)^(1/k)/n`, so `limsup ||T^k||^(1/k) <= 1/n`. Hence `T` is quasinilpotent,
  and `V` is invertible with spectrum `{1}`.
- *Invariant subspaces.* `T` and `V = 1 + T` have the same invariant subspaces.
- *Powers.* Let `n >= 1`. Then `V^n = Σ_k C(n,k) T^k` and `V^(-n) = Σ_k (-1)^k C(n+k-1,k) T^k`, where the second series converges in
  norm because `T` is quasinilpotent. For `k >= 1` and `n >= 1` we have `n+k-1 <= nk`, so
  `C(n,k) <= C(n+k-1,k) <= (n+k-1)^k/k! <= n^k k^k/k! <= (en)^k`. Therefore

  (1) `1 + Σ_{k>=1} C(n+k-1,k) ||T^k|| <= 1 + Σ_{k>=1} (en)^k (2e)^(-k) c_k <= 1 + Σ_{k>=1} 2^(-k) ω(n) = 1 + ω(n)`.

  The left side bounds `||V^n||` and `||V^(-n)||`.

**Part 2.** For `k >= 1` put `c_k = inf_{0<r<=1} r^(k+1) η(r)`. It is positive: near 0 the function tends to `∞`, and on `[δ,1]` it is at
least `δ^(k+1)`. Take `T` from the premise for `a_k = 2^(-k-1) c_k`. For fixed `r`, `a_k^(1/k) <= (r^(k+1) η(r))^(1/k) → r`, so `T` is
quasinilpotent. For `|λ| = r <= 1`, `λ ≠ 0`,
`||(λ-T)^(-1)|| <= Σ_{k>=0} r^(-k-1)||T^k|| <= 1/r + Σ_{k>=1} 2^(-k-1) η(r) = 1/r + η(r)/2`. Since `r η(r) → ∞`, `1/r <= η(r)/2` for small `r`. ∎
