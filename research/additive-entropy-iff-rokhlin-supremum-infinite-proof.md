---
rg: 2
id: additive-entropy-iff-rokhlin-supremum-infinite-proof
kind: route
title: Seward's theorem on factors of Bernoulli shifts rules out every bad bargain, and Hahn-Banach turns this into an additive entropy
target: additive-entropy-iff-rokhlin-supremum-infinite
requires:
  - seward-per-group-rokhlin-entropy-of-bernoulli-shifts
  - seward-rokhlin-entropy-subadditivity
  - seward-weak-containment-relative-entropy-equality
---
`R(X | Y)` is the infimum of `H(a | Y)` over the countable partitions `a` that generate `X` together with its factor `Y`. All actions below are factors of Bernoulli shifts, so they are mixing or a point, and all products are ergodic. We use:

- (S1) `R(X) <= R(Y) + R(X | Y)` for a factor `Y` of `X`, and `R(X | Y) <= R(X)`.
- (S2) `R(B_h) = min(h, s(G))` for finite `h`.
- (S3) `R(B_h x Y | Y) = R(B_h)` for `h > 0` and every factor `Y` of a Bernoulli shift. This is Seward's Theorem 1.2 for the free action `B_h`: a factor of a Bernoulli shift is weakly contained in every free action, because Bernoulli shifts are (Abert and Weiss).
- (S4) If `Y` is a factor of `X`, then `R(X x M | Y x M) <= R(X | Y)`: the same partitions generate, and `M` is independent of `X`. In the same way `R(X x X' | Y x Y') <= R(X | Y) + R(X' | Y')`.

By (S1) and (S4) `C(G)` is closed under products.

**No bad bargain.** Let `s(G)` be infinite. Let `X, Y, Z, W` be in `C(G)`, `Y` a factor of `X`, `a, b >= 0`, and

    (1)   X x B_a x W = Y x B_b x Z x W.

Then `R(X | Y) >= b - a`.

*Proof.* Let `r = R(X | Y)`, `S = Y x W`, `n >= 1`, and `T_i = S x B_(ib) x Z^i x B_((n-i)a)` for `0 <= i <= n`. For `i < n` write `T_i = Y x W x B_a x M` with `M = B_(ib) x Z^i x B_((n-i-1)a)`. By (1), `X x W x B_a x M = Y x W x B_b x Z x M = T_(i+1)`. So `T_(i+1)` has a factor isomorphic to `T_i` with relative
Rokhlin entropy at most `r`, by (S4). By (S1), `R(T_n) <= R(T_0) + nr <= R(S) + na + nr`. On the other hand `T_n = B_(nb) x (S x Z^n)`, so for `b > 0`, by (S3) and (S2), `R(T_n) >= R(T_n | S x Z^n) = R(B_(nb)) = nb`. So `nb <= R(S) + na + nr` for all `n`. Divide by `n`. For `b = 0` there is nothing to prove. []

**The entropy.** Let `s(G)` be infinite. Let `A` be the Grothendieck group of `C(G)` under `x`, written additively. For `x` in `A` let

    q(x) = inf (R(X | Y) + a - b)/n

over all `n >= 1`, `a, b >= 0`, `Z` in `C(G)`, and `X` in `C(G)` with a factor `Y`, such that `nx + [Y] + [B_b] + [Z] = [X] + [B_a]` in `A`.

- `q(x) < infinity`: if `x = [P] - [P']`, take `n = 1`, `X = P`, `Y` a point, `Z = P'`, `a = b = 0`. So `q(x) <= R(P)`.
- `q(x + x') <= q(x) + q(x')`: take products of `n'` copies of the data for `x` and `n` copies of the data for `x'`, and use (S4).
- `q(mx) = m q(x)` for `m >= 1`: data for `mx` with `n` are data for `x` with `nm`; and `m` copies of data for `x` with `n` are data for `mx` with `n`.
- `q(0) = 0`: an equation for `x = 0` is (1) for some `W`, so `q(0) >= 0`; trivial data give `0`.
- So `0 <= q(x) + q(-x)`, and `q` has real values.

By the Hahn-Banach theorem for abelian groups there is an additive `v: A -> R` with `v <= q`. Put `v(X) = v([X])`.

- `v(B_h) = h`: `q([B_h]) <= h` with `a = h`, and `q(-[B_h]) <= -h` with `b = h`.
- `v(Z) >= 0`: `q(-[Z]) <= 0`.
- Rule 2: `v(X) - v(Y) <= q([X] - [Y]) <= R(X | Y) <= H(a | Y)`.

**The other direction.** Let `s(G)` be finite and `v` an entropy. By rule 1 a point has `v = 0`, so rule 2 gives `v(X) <= R(X)`. Let `X` be in `C(G)` and `n >= 1`. The action `X^n x B_1` is free and ergodic with finite Rokhlin entropy, so `n v(X) <= n v(X) + v(B_1) = v(X^n x B_1) <= s(G)`. So `v(X) = 0`. []

**Remark.** `q` also computes the largest value: for `s(G)` infinite, `q([X])` is the maximum of `v(X)` over all entropies with `v(B_h) = h`.
