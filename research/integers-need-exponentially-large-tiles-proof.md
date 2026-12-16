---
rg: 2
id: integers-need-exponentially-large-tiles-proof
kind: route
title: Each step M^i to M^(i+1) forces its own prime power into the tile, and each prime power costs a factor of at least 2
target: integers-need-exponentially-large-tiles
requires:
  - tile-sizes-in-abelian-groups
---

The upper bound is statement 2 of `tile-sizes-in-abelian-groups` for `G = Z`, where `P = 2`.

We use the paper of Coven and Meyerowitz, [arXiv math/9802122](https://arxiv.org/abs/math/9802122). For a finite set `A` of nonnegative integers put `A(x) = Σ_{a ∈ A} x^a`, and let `S_A` be the set of prime powers `s > 1` with `Φ_s(x) | A(x)`.

- **(T1), Theorem B1.** If `A` is a tile, `|A| = ∏_{s ∈ S_A} Φ_s(1)`, and `Φ_{p^α}(1) = p`.
- **Theorem B2.** If `A` is a tile and `|A|` has at most two prime factors, `A` satisfies (T2).
- **Theorem A and the remarks after it.** If `A` satisfies (T1) and (T2), let `N = lcm(S_A)`. For a prime power `s` that divides `N` let `t(s)` be the largest divisor of `N` prime to `s`. Let `B` be the set with `B(x) = ∏ Φ_s(x^{t(s)})`, the product over all prime powers `s > 1` that divide `N` and are not in `S_A`. Then `A ⊕ B ⊕ NZ = Z`.
- **Lemma 2.2 (Tijdeman).** If `A ⊕ C = Z` with `A` finite and `r` is prime to `|A|`, then `rA ⊕ C = Z`.

## Step 1. A standard complement

Let `T` be a tile that satisfies (T2), shifted so that its elements are nonnegative (shifting back at the end changes nothing in the claim below); `n = |T|`, `N = lcm(S_T)`, and `N = ∏ p^{a_p}`. By (T1) the primes that divide `N` are those that divide `n`. For each such `p` let `B'_p` be the set of all residues modulo `p^{a_p}` of the form

    Σ k_α p^{α−1},   0 ≤ k_α < p,   the sum over all 1 ≤ α ≤ a_p with p^α ∉ S_T.

Let `B' ⊆ Z/N` be the set of residues whose reduction modulo `p^{a_p}` lies in `B'_p` for every `p`.

*Claim.* For every `r` prime to `N`, every residue modulo `N` is `t + b` for exactly one pair `t ∈ T`, `b ∈ rB'`.

*Proof.* Since `Φ_{p^α}(x) = Σ_{0 ≤ k < p} x^{kp^{α−1}}`, the set `B` of Theorem A consists of the sums `Σ k_s p^{α−1} t(s)` over the prime powers `s = p^α | N` outside `S_T`. The number `t(s) = N/p^{a_p}` depends only on `p`. It is a unit modulo `p^{a_p}` and 0 modulo the other prime powers in `N`. So modulo `N` we have `B = wB'`, where `w` is a unit with `w ≡ N/p^{a_p}` modulo `p^{a_p}` for all `p`. Let `r'` be a positive integer with `r'w ≡ r` modulo `N`. It is prime to `N`, and so to `|B|`, which divides `N`. Lemma 2.2 for `B ⊕ (T ⊕ NZ) = Z` gives `r'B ⊕ T ⊕ NZ = Z`, and `r'B = rB'` modulo `N`. ∎

## Step 2. Each step costs a prime power

Let `T` contain `F_m` and suppose `n < 2^{m−1}`. Then every prime `p` that divides `n` divides `M` exactly once.

*Claim.* For each `i = 0, …, m − 2` there is a prime `p` with `p^{i+1} ∈ S_T`.

*Proof.* Suppose not, and let `x = M^{i+1} − M^i = M^i(M − 1)`. For every `p | N` we have `x = p^i u_p` with `u_p` prime to `p`. Choose `r` prime to `N` with `r ≡ u_p` modulo `p^{a_p}` for all `p | N`. Then `x ∈ rB'` modulo `N`:

- if `i ≥ a_p`, then `x ≡ 0` modulo `p^{a_p}`, and `0 ∈ B'_p`;
- if `i < a_p`, then `α = i + 1` is allowed in the sum, so `p^i ∈ B'_p`, and `x ≡ rp^i`.

Also `0 ∈ rB'`. So modulo `N`

    M^{i+1} + 0 = M^i + x

gives two representations of one residue as `t + b`, with different `t ∈ T`. This contradicts Step 1. ∎

## Step 3. Conclusion

For different `i` the prime powers `p^{i+1}` in Step 2 are different, since they have different exponents. So `|S_T| ≥ m − 1`, and by (T1) `n = ∏_{s ∈ S_T} Φ_s(1) ≥ 2^{m−1}`. This contradicts `n < 2^{m−1}`, and proves the first sentence of statement 1. The second one follows with Theorem B2.

For `m ≤ 5` a tile around `F_m` with fewer than `2^{m−1} ≤ 16` elements would have a size with at most two prime factors, since `2·3·5 = 30`. This is statement 2. Statements 3 and 4 follow from 1. ∎
