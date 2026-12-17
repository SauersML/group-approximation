---
rg: 2
id: clashing-bounds-on-matrix-models-need-only-one-half-proof
kind: route
title: "Padding turns a lower bound into one number for all sizes, and repetition turns an upper bound into a density"
target: clashing-bounds-on-matrix-models-need-only-one-half
requires: []
---

Notation as on the claim page. For tuples, `u ⊕ 1_k` is the direct sum with the tuple whose matrices are all `1_k`, and `u ⊗ 1_N` is the direct sum of `N` copies of `u`. For every word `w`,

    w(u ⊕ 1_k) = w(u) ⊕ 1_k,      w(u ⊗ 1_N) = w(u) ⊗ 1_N.

So `||w(·) - 1||` is the same for `u`, `u ⊕ 1_k` and `u ⊗ 1_N`, and `M` is closed under both moves.

**0. One error and one distance are enough.** Suppose that `M` is empty for some `e > 0` and some `d ≤ √2`. Let `u_1, u_2, ...` be tuples with `||r(u_i) - 1|| → 0` for every relator, and suppose that `||c(u_i) - 1|| ≥ δ > 0` for infinitely many `i`. For such an `i` let `t` in `(0, π]` be the largest angle between an eigenvalue of `c(u_i)` and 1. Then `t ≥ δ`. If `t ≥ π/2`, put `k = 1`; otherwise let `k` be the smallest integer with `kt ≥ π/2`. In both cases `π/2 ≤ kt ≤ π` and `k ≤ π/(2δ) + 1`. The tensor power `v = u_i^{⊗k}` satisfies `w(v) = w(u_i)^{⊗k}` for every word `w`. So `c(v)` has an eigenvalue at the angle `kt` or `-kt`, and `||c(v) - 1|| ≥ √2 ≥ d`. For the relators, `||r(v) - 1|| ≤ k ||r(u_i) - 1||`, which is at most `e` for large `i`, because `k` is bounded. So `v` lies in `M`, a contradiction. Hence `c(u_i) → 1`.

**1. The examples.** On `M` we have `||c(u) - 1|| ≥ d > 0`, so `c(u) - 1` is not 0, and `c(u)` has an eigenvalue at distance at least `d` from 1. So all four quantities are positive, and they are finite. Padding adds only zeros to `c(u) - 1`, and repetition repeats each of its singular values, and each eigenvalue of `c(u)`, `N` times. This gives the exponents in the table.

**2. Theorem 1, lower bound.** Let `u` in `M` have size `n`. For `m ≥ n` the tuple `u ⊕ 1_(m-n)` lies in `M`, has size `m` and the same value of `Q`. So `L(m) ≤ Q(u)` for all `m ≥ n`. There are only finitely many `m < n`, so `sup L < ∞`.

**3. Theorem 1, upper bound.** Let `u` be as before and `m ≥ n`. Let `N` be the integer part of `m/n` and `k = m - nN`. Then `N ≥ m/(2n)`. The tuple `(u ⊗ 1_N) ⊕ 1_k` lies in `M` and has size `m`. So

    B(m) ≥ N^a Q(u) ≥ (m/(2n))^a Q(u),

and `B(m)/m^a ≥ Q(u)/(2n)^a > 0` for all `m ≥ n`. QED

**4. Corollary.** Suppose that `sup L < ∞` and `liminf B(m)/m^a > 0`. Then there are `b > 0` and `m_0` with `B(m) ≥ b m^a` for `m ≥ m_0`. As `a > 0`, `B(m) > sup L` for all large `m`, so `L(m) > B(m)` holds only for finitely many `m`. This is the first statement of the corollary, by contraposition. In either of its two cases Theorem 1, applied to the one bound in question, says that `M` is empty: the proof of step 2 uses only `L`, and the proof of step 3 uses only `B`. QED

**5. Theorem 2.** Let `u` be in `M`. The inequality for `u ⊗ 1_N` reads `N^(a_1) Q_1(u) ≤ C N^(s a_2) Q_2(u)^s`, that is,

    N^(a_1 - s a_2) Q_1(u) ≤ C Q_2(u)^s      for all N ≥ 1.

The left side is unbounded, as `Q_1(u) > 0` and `a_1 > s a_2`. This is a contradiction, so `M` is empty. QED
