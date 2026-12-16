---
rg: 2
id: higman-groups-on-five-or-more-generators-are-mf
kind: claim
title: Higman's groups on five or more generators are operator MF, so operator-norm collapse fails for every cycle longer than four
distinct_from:
  higman-four-cycle-intrinsic-mf-seed: that asks whether the four-cycle collapses in operator norm; this shows that every longer cycle does not.
  higman-groups-on-five-or-more-generators-are-sofic: that is approximation by permutations in the normalized Hamming distance; this is approximation by unitaries in operator norm.
---
**Theorem.** Let `k >= 5` and let `m_i`, `n_i` be nonzero integers. The group
`Hig = < a_1, ..., a_k | a_i a_(i+1)^(m_i) a_i^(-1) = a_(i+1)^(n_i), i in Z/k >` is operator MF: it has an injective
homomorphism to `Prod_n U(d_n) / { (u_n) : ||u_n - 1|| -> 0 }` for some `d_n`.

The proof uses Theorem 19 of Shulman, arXiv:2603.13564, a 2026 preprint.

**Consequence.** For every `k >= 5` there are finite-dimensional unitary tuples `(U_(1,n), ..., U_(k,n))` with

`max_i || U_(i,n) U_(i+1,n) U_(i,n)^* - U_(i+1,n)^2 || -> 0` and `|| U_(i,n) - 1 || >= 1` for all `i` and `n`.

So the analogue of the collapse statement `(HMF5)` of `higman-four-cycle-intrinsic-mf-seed` is false for every cycle
of length at least five, and it is true for length three, where the group is trivial. A proof of it for length four must use
the length. Arguments that use only the absence of finite quotients, the infinite order of the generators, or the
embedded copies of `BS(1,2)` cannot work, since the longer cycles have the same properties.
