---
rg: 2
id: op-hadwiger-fractional-bound
kind: claim
title: The fractional illumination number is at most 2^d with equality only for parallelotopes, and I(K) is at most 2^d(d log d + O(d log log d))
---
**Statement.** For a convex body `K ⊂ R^d` let `I*(K)` be the infimum of `Σ_j w_j` over finite families of directions `u_j` and weights `w_j >= 0` such that for every `x in ∂K` the weights of the `u_j` illuminating `x` have sum at least 1.

1. `I*(K) <= 2^d`, with equality iff `K` is a parallelotope.
2. As `d -> ∞`, `sup_K I(K) <= 2^d (d log d + d log log d + O(d))`, with an absolute implied constant.

**Status of the source (checked 2026-12-15).** A preprint of 20 September 2026, not refereed. The author says that the main argument was found in conversation with an AI model. Before it, the best general bound was `(4-ε)^d` for large `d`, and part 1 was known for centrally symmetric bodies (Naszódi; equality by Artstein-Avidan and Slomka).
