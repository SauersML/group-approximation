---
rg: 2
id: affine-steinberg-groups-over-cyclic-modules-are-fp
kind: claim
title: If St_n(R) is finitely presented, n >= 4, and J is a finitely generated left ideal of a finitely generated ring R, then (R/J)^n ⋊ St_n(R) is finitely presented
distinct_from:
  steinberg-groups-of-fp-rings-are-fp-in-rank-five: that is finite presentation of St_n(R) itself; this adds the translation module (R/J)^n, whose finite presentation is a separate argument.
---

**Statement.** Let `R` be a finitely generated unital associative ring, `J = Σ_(d∈D) R d` a left ideal with `D`
finite, and `n >= 4`. Suppose `St_n(R)` is finitely presented. Let `St_n(R)` act on columns in `(R/J)^n` through
`x_ij(a) ↦ I + a e_ij`. Then `(R/J)^n ⋊ St_n(R)` is finitely presented.

Explicitly, let `F ∋ 1` be a finite ring generating set of `R`. Add to a finite presentation of `St_n(R)`
generators `p_1, …, p_n` and the relations, for all `a ≠ b` and all `c ≠ b`,

    [p_a, p_b] = 1,   [x_ab(s), p_c] = 1 (s ∈ F),   [x_ab(1), p_b] = p_a,   [x_ab(d), p_b] = 1 (d ∈ D).

**Corollary.** Let `B` be a finitely presented unital algebra over a prime field `k = F_p`, let
`R = B ⊗_k B^op`, and let `R` act on `B` by `(a ⊗ b^op)·m = amb`. Then `B^n ⋊ St_n(R)` is finitely presented for
every `n >= 5`.

**Source.** OpenAI, *Finite algebraic envelopes and the Boone–Higman conjecture*, 23 September 2026, Lemmas 3.1, 3.2
and Proposition 3.3
([paper](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Finite-algebraic-envelopes-and-the-Boone-Higman-conjecture-September-23-2026)),
read 2026-12-15. The full proof is in `affine-steinberg-groups-over-cyclic-modules-are-fp-proof`.

**State of checking (2026-12-15).** The source is an unrefereed preprint, and the mathematics is its authors', not ours. This
write-up was checked by AI referees only. We have not built the authors' Lean proof of their main theorem.
