---
rg: 2
id: fg-linear-groups-embed-in-fp-self-similar-groups-proof
kind: route
title: Change to polynomial coordinates, double the matrix to get into the elementary group, and add translations
target: fg-linear-groups-embed-in-fp-self-similar-groups
requires:
  - char-zero-linear-groups-embed-in-polynomial-s-integer-groups
  - char-p-linear-groups-embed-in-polynomial-f-p-groups
  - elementary-groups-over-polynomial-s-integers-are-fp
  - elementary-groups-over-polynomial-f-p-rings-are-fp
  - affine-extension-of-fp-elementary-group-is-fp
  - polynomial-parameter-affine-groups-are-self-similar
  - positive-char-polynomial-affine-groups-are-self-similar
---

This route only puts together steps 1 to 4 of `char-zero-linear-pbh-via-polynomial-self-similar-hosts` and of
`char-p-linear-pbh-via-polynomial-self-similar-hosts`.

Let `K` be a field and `H ≤ GL_n(K)` finitely generated.

**1. Polynomial coordinates.** There are `k ≥ 0`, `M ≥ 1` and an injective homomorphism `H → GL_M(R)` with
`R = A[s_1, …, s_k]`. Here `A = Z[1/m]` for some `m ≥ 1` if `char K = 0`
(`char-zero-linear-groups-embed-in-polynomial-s-integer-groups`), and `A = F_p` if `char K = p`
(`char-p-linear-groups-embed-in-polynomial-f-p-groups`). In characteristic `p` we may assume `k ≥ 1`, since
`GL_M(F_p) ≤ GL_M(F_p[s_1])`. Put `N = max(k + 5, 2M)`.

**2. Into the elementary group.** The map `g ↦ diag(g, (g^T)^(-1), I_(N-2M))` is an injective homomorphism from `GL_M(R)` to
`SL_N(R)`. Moreover `SL_N(R) = E_N(R)`, for the following reasons.

- `R` is noetherian of Krull dimension `d ≤ k + 1`, so its stable range is at most `d + 1`. As `N ≥ d + 2`, Vaserstein's
  theorem gives `GL_N(R)/E_N(R) = K_1(R)` (Weibel, *The K-book*, III, Remarks 5.5.2 and 1.2.5).
- `A` is regular, so `K_1(A) → K_1(R)` is an isomorphism (Weibel, III, Theorem 3.8, or V, Theorem 6.3, applied `k` times).
- `A` is a field or a Euclidean domain, so the determinant `K_1(A) → A^×` is an isomorphism (Weibel, III, Examples 1.1.2 and
  1.3.5). Also `R^× = A^×`, since `A` is a domain. So the determinant `K_1(R) → R^×` is an isomorphism, and a matrix in
  `SL_N(R)` is trivial in `K_1(R)`.

So `H` embeds in `E_N(R)`.

**3. Finite presentation.** `E_N(R)` is finitely presented, by `elementary-groups-over-polynomial-s-integers-are-fp` (it
needs `N ≥ k + 4`) or `elementary-groups-over-polynomial-f-p-rings-are-fp` (it needs `N ≥ max(4, k + 3)`). The ring `R` is
finitely generated and `N ≥ 4`. So `G = R^N ⋊ E_N(R)` is finitely presented, by
`affine-extension-of-fp-elementary-group-is-fp`.

**4. Self-similarity.** `G` acts faithfully on a rooted regular tree, and every state of every element is again in `G`. In
characteristic `0` this is `polynomial-parameter-affine-groups-are-self-similar`, for a prime not dividing `m`. In
characteristic `p` it is `positive-char-polynomial-affine-groups-are-self-similar`, which needs `k ≥ 1`. Both are applied
with `Γ = E_N(R)`.

So `H ≤ E_N(R) ≤ G`, and `G` is a finitely presented self-similar group. ∎
