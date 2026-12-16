---
rg: 2
id: dd-toeplitz-algebra-is-properly-infinite
kind: claim
title: The Pimsner-Toeplitz algebra of the Dixmier-Douady module is properly infinite (Blanchard's Question 5.4)
artifacts:
  - research/artifacts/lxi-dd-toeplitz-proper-infiniteness-2026-09-12.md
---

Let `E_DD` be the Dixmier--Douady Hilbert `C(B_∞)`-module over the complex Hilbert cube, with
infinite-dimensional fibres and every section vanishing somewhere, as in Blanchard,
arXiv:1507.02535v1, proof of Proposition 4.3. Its Pimsner--Toeplitz algebra `T(E_DD)` contains two
isometries with orthogonal ranges, so it is properly infinite. This answers Blanchard's Question 5.4
(1507.02535v1 and 1312.7722v7) positively. The same holds for the module `H~` of his (4.6), answering
Remark 5.3 a').

More generally: if `E = PF`, where `F` has `6n+2` orthonormal sections and `1-P` is the projection
onto `n` orthonormal sections, then `E ⊗ E` has two orthonormal sections, so `T(E)` is properly
infinite. The isometries are the creation operators `l(θ_1), l(θ_2)` of normalized Gram--Schmidt
combinations of `Σ_k P e_k ⊗ P e_k`. The Dixmier--Douady obstruction has codimension one in `E` and
disappears in `E ⊗ E`.

Relevance: by Blanchard--Rohde--Rordam Theorem 5.5, a unital `C(X)`-algebra with properly infinite
fibres that is not properly infinite would refute STW Problem LXI. Blanchard proposed these
Pimsner--Toeplitz fields of `O_∞` over infinite-dimensional spaces as the test case. This claim
closes both explicit candidates. It does not decide LXI, and modules whose deficiency is infinite at
every tensor power are untreated.

## Credit: the answer also follows from a published theorem

A few lines derive the answer to Question 5.4 from A. S. Toms, *Comparison theory and smooth minimal
C\*-dynamics*, Comm. Math. Phys. 289 (2009), 401-433, arXiv:0805.1688, Theorem 4.6: for positive `a, b`
in `M_n(C(Y))`, with `Y` compact metrizable of finite dimension `d`, `rank a(y) + (d-1)/2 <= rank b(y)`
for all `y` implies that `a` is Cuntz subequivalent to `b`. So no priority is claimed for the answer.

- In Blanchard's setup `E_DD = (1 - θ_{η,η}) F`, with `η(x) = x ⊕ sqrt(1 - |x|^2)`. The sections
  `ζ_i = (1 - θ_{η,η}) e_i`, `i <= N`, have Gram matrix `G(x) = (δ_ij - x_i conj(x_j))`. It depends only
  on `(x_1, ..., x_N)`, a point of the closed unit ball `Y` of `C^N`, which has dimension `2N`, and it
  has rank at least `N - 1`.
- The Gram matrix of the sections `ζ_i ⊗ ζ_j` of `E_DD ⊗ E_DD` is `G ⊗ G`, of rank at least `(N-1)^2`.
  For `N = 4`, `2 + (8-1)/2 <= 9`. So a constant projection of rank 2 is Cuntz subequivalent to
  `G ⊗ G` over `C(Y)`, and since it is a projection it equals `v (G ⊗ G) v*` for some matrix `v` over
  `C(Y)`.
- The rows of `v` give two orthonormal sections of `E_DD ⊗ E_DD`. The corresponding sums of products of
  two creation operators are two isometries in `T(E_DD)` with orthogonal ranges.

For a single `E_DD` the same count fails, as it must: `1 + (2N-1)/2 <= N - 1` never holds. The proof of
this page uses explicit sections and not Toms's theorem. The derivation was found on 16 December 2026 by
agents looking for one; we know no text that contains it.
