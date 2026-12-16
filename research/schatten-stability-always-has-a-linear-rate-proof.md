---
rg: 2
id: schatten-stability-always-has-a-linear-rate-proof
kind: route
title: Amplify an almost representation until its defect is of order one, round it there, and average back; the quadratic errors are divided by the amplification
target: schatten-stability-always-has-a-linear-rate
requires: []
---
Notation is as in the claim. (b) implies (a), and (a) implies (c). (c) implies (d) with `H = C^k` and
`W = 1`. We prove that (d) implies (b). Let `eta` and `K` be as in (d). We may assume `eta <= 1`
and `K >= 1`. Put `q = max(1, p/2)` and `m = p/q = min(p, 2)`, so `m > 1`.

**Step 1. Averaging.** For `N >= 1` let `E : M_k (x) M_N -> M_k` be `id (x) (1/N) Tr`. It is a map of
`M_k`-bimodules, `E(1) = 1`, `E(y^*) = E(y)^*`, and it does not increase the operator norm.

(1) `||E(y) (x) 1||_t <= ||y||_t` and `||E(y)||_t <= N^(-1/t) ||y||_t` for `1 <= t < infinity`.
Indeed `E(y) (x) 1` is the average of `(1 (x) u) y (1 (x) u)^*` over `u in U(N)`, and
`||z (x) 1||_t = N^(1/t) ||z||_t`.

(2) If `x, y` are operators between Hilbert spaces with `xy in M_k (x) M_N`, then
`||E(xy)||_p <= N^(-1/q) ||x||_p ||y||_p`. For `p >= 2` Hölder's inequality gives
`||xy||_q <= ||x||_p ||y||_p`. For `p < 2` we have `q = 1` and
`||xy||_1 <= ||x||_2 ||y||_2 <= ||x||_p ||y||_p`. Now use (1) with `t = q`, and
`|| . ||_p <= || . ||_q`, which holds because `q <= p`.

**Step 2. One improvement step.** Let `phi : S -> U(k)` with `0 < delta = def(phi) <= eta`. Let `N`
be the integer part of `(eta/delta)^p`. Then `N >= 1` and `N >= (1/2) (eta/delta)^p`. The map
`phi_N(s) = phi(s) (x) 1_N` has defect `N^(1/p) delta <= eta`. Let `Psi`, `H` and
`W : C^k (x) C^N -> H` be as in (d) for `phi_N`, and `P = W W^*`. For `g in Gamma` put

    a_g = W^* Psi(g) W in M_k (x) M_N,        theta(g) = E(a_g) in M_k.

Then `theta(1) = 1`, `theta(g^(-1)) = theta(g)^*` and `||theta(g)|| <= 1` in operator norm.

*Words.* Let `w` be a word of length `l` in `S` and `S^(-1)` that represents `g`. Put
`D_w = Psi(g) W - W phi_N(w)`. Then `||D_w||_p <= l K`. For a letter `s` this is (d). For `s^(-1)`
note `D_(s^-1) = - Psi(s)^(-1) D_s phi_N(s)^(-1)`. For products use
`D_(vw) = Psi(v) D_w + D_v phi_N(w)`. Since `W^* W = 1` and `(1 - P) W = 0`, we get

(3) `||a_g - phi(w) (x) 1||_p = ||W^* D_w||_p <= l K`,
(4) `||(1 - P) Psi(g) W||_p = ||(1 - P) D_w||_p <= l K`,
(5) `||a_g - theta(g) (x) 1||_p <= 2 l K`.

For (5): `theta(g) (x) 1 - phi(w) (x) 1 = E(a_g - phi(w) (x) 1) (x) 1` has norm at most `l K` by (1)
and (3).

*`theta` is almost multiplicative, with a small error.* Since `E` is a bimodule map,

    theta(gh) - theta(g) theta(h)
        = E(a_(gh) - a_g a_h) + E( (a_g - theta(g) (x) 1)(a_h - theta(h) (x) 1) ),
    a_(gh) - a_g a_h = W^* Psi(g) (1 - P) Psi(h) W = ((1-P) Psi(g^(-1)) W)^* ((1-P) Psi(h) W).

Let `|g|` be the word length. By (2), (4) and (5),

(6) `||theta(gh) - theta(g) theta(h)||_p <= 5 |g| |h| K^2 N^(-1/q) <= 10 |g| |h| K^2 (delta/eta)^m`,

because `N^(-1/q) <= 2^(1/q) (delta/eta)^(p/q)`. By (1) and (3),

(7) `||theta(s) - phi(s)||_p <= N^(-1/p) K <= 2 K delta/eta` for `s in S`.

**Step 3. Back to unitaries.** Put `kappa = 10 K^2 (delta/eta)^m`. By (6),
`||1 - theta(s)^* theta(s)||_p <= kappa`. Suppose `kappa <= 1/2`. Then `theta(s)` is invertible. Let
`phi'(s) = theta(s) |theta(s)|^(-1)`, a unitary. As `0 <= |theta(s)| <= 1`,

(8) `||phi'(s) - theta(s)||_p = ||1 - |theta(s)| ||_p <= ||1 - |theta(s)|^2||_p <= kappa`.

Let `r = s_1^(e_1) ... s_l^(e_l)` be a relator. By (8) and its adjoint,
`phi'(r)` differs from the product of the `theta(s_i^(e_i))` by at most `l kappa`. By (6), used
`l - 1` times, this product differs from `theta(1) = 1` by at most `l^2 kappa`. All factors have
operator norm at most 1, so the errors add up. So with `C_1` and `C_2` depending only on the
presentation, `eta` and `K`, and using `delta <= 1` and `m > 1`,

(9) `def(phi') <= C_1 delta^m`,    `||phi'(s) - phi(s)||_p <= C_2 delta`.

**Step 4. Iteration.** Choose `delta_0 <= eta` so small that `10 K^2 (delta_0/eta)^m <= 1/2` and
`C_1 delta_0^(m-1) <= 1/2`. Let `def(phi) <= delta_0`. If `def(phi) = 0` there is nothing to prove.
Otherwise repeat Step 2 and Step 3. We get maps `phi = phi_0, phi_1, ...` in `U(k)^S` with
`def(phi_(i+1)) <= (1/2) def(phi_i)` and `||phi_(i+1)(s) - phi_i(s)||_p <= C_2 2^(-i) def(phi)`; stop
if the defect is 0. The dimension `k` does not change. The limit is a map with defect 0, that is, a
homomorphism `psi : Gamma -> U(k)`, and `||psi(s) - phi(s)||_p <= 2 C_2 def(phi)`. This is (b). QED
