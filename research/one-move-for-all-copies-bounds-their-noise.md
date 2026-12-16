---
rg: 2
id: one-move-for-all-copies-bounds-their-noise
kind: claim
title: If one move makes n commuting copies of a move, then the squares of the noises of the copies, each seen with the other places averaged out, add up to at most the square of the noise of that one move
distinct_from:
  cheap-copies-give-a-calming-machine: that uses finite averages and a price condition to correct a vector inside a group; this is the exact inequality behind it, for any unitary operators, with no finiteness, no order-2 condition and no loss, and with two uses that are not about groups.
---

**Theorem.** Let `H` be a Hilbert space, `s_1, ..., s_n` and `t` unitary operators on `H`, and `C_1, ..., C_n` groups of unitary operators on `H`. Suppose that for every `i`

1. every element of `C_i` commutes with `s_i`;
2. `s_k ∈ C_i` for all `k ≠ i`;
3. `t s_i^(-1) ∈ C_i`.

Let `P_i` be the orthogonal projection onto the vectors fixed by all of `C_i`. Then for every `v ∈ H`

    Σ_i |(1 - s_i) P_i v|^2  ≤  |(1 - t) v|^2 .

*In words.* `s_i` is a move in place `i`, `t` is one move that makes all the copies at once, `C_i` is what happens in the other places, and `P_i v` is what is left of `v` when the other places are averaged out. So in the average place the noise of `P_i v` is at most `1/√n` times the noise that the single move `t` makes on `v`. Without `P_i` this is false: if `n = 2`, `s_1 v = s_2 v = -v` and `t = s_1 s_2`, then `t` leaves `v` alone.

**Corollary 1 (many independent causes; known).** Let `X_1, ..., X_n` be independent real random variables and let `f` be a real function of them with finite variance. Then `Σ_i Var(E[f | X_i]) ≤ Var(f)`. So, if `Var(f) > 0`, the average variable explains, by itself, at most the share `1/n` of the variance.

**Corollary 2 (many particles).** Let `Z` be a complex matrix acting on `(C^k)^(⊗n)`, and let `Z_i` be the `k × k` matrix that one gets by averaging over the other places, that is, `Z_i = (id_i ⊗ τ)(Z)` with the normalized trace `τ` on all places other than `i`. Let `|·|` be the normalized Hilbert--Schmidt norm. Then for every unitary `k × k` matrix `U`

    Σ_i |U Z_i U^* - Z_i|^2  ≤  |U^(⊗n) Z (U^(⊗n))^* - Z|^2 .

So if a measurement `Z` on `n` particles hardly feels a common rotation of all of them, then its one-particle parts hardly feel the rotation of their particle, and in the average place at least `√n` times less than `Z` feels the common rotation.

**What is known.** Corollary 1 is a standard fact on the decomposition of the variance: the first-order sensitivity indices of independent inputs have sum at most 1 (Sobol, in Russian 1990, in English 1993; the orthogonal decomposition behind it is often named after Hoeffding). See for example <https://en.wikipedia.org/wiki/Variance-based_sensitivity_analysis>. The theorem is the same use of orthogonal parts, stated for moves. We found no printed form of the theorem or of Corollary 2 in a short search on 2026-12-16 and claim no priority; both proofs are a few lines.
