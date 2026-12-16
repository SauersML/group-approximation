---
rg: 2
id: contracting-branching-pairs-from-no-rooms
kind: route
title: "A nonabelian model of a contracting branching pair would contain systems of rooms"
target: contracting-branching-pairs-are-not-hyperlinear
requires:
  - no-rooms-in-matrix-algebras
---

Notation: that of the target and of the required claim. `X` and `Y` are subsets of `G` in section 2 and lists elsewhere; `D` is the subgroup, and also a list in condition 3; the meaning is clear from the place. A list is **bounded** if `Σ X_i^*X_i ≤ 1` and `Σ X_iX_i^* ≤ 1`. Then `|X| ≤ 1`. Full lists are bounded, products and mixtures of bounded lists are bounded, and so are averages `Σ_a ν(a) (a X)` with the same index set. `M` is the
ultraproduct over `ω` of `M_(d_k)`. For `g in G` fix unitary lifts `U_k(g)` of `π(g)`. For a list `X` in `M_(d_k)`, `gX` means `U_k(g) X`, and this is extended linearly to the group ring. "Late" means: for `ω`-almost all `k`.

## 1. Transfer

**Lemma 1.** Let `r_a, t_b` be finitely many elements of the group ring `C[G]` such that `Σ_a ‖r_a v‖^2 ≤ Σ_b ‖t_b v‖^2` for every vector of every unitary representation of `G`. Let `δ > 0`. Then, late, `Σ_a |r_a X|^2 ≤ Σ_b |t_b X|^2 + δ` for all bounded lists `X` in `M_(d_k)`.

*Proof.* If not, there are for `ω`-almost all `k` bounded lists `X_k` that violate this (put `X_k = 0` for the other `k`). Let `𝓗` be the Hilbert space ultraproduct of the spaces of lists with the index sets of the `X_k`, and `𝓚` its closed subspace spanned by the classes of sequences of bounded lists. For bounded `Z`
and unitaries `v, w`: `|(v−w)Z|^2 = τ((v−w)^*(v−w) Σ Z_iZ_i^*) ≤ ‖v−w‖_2^2`, and similarly on the right. So `|vZv^* − wZw^*| ≤ 2‖v−w‖_2`. Conjugation by a unitary preserves bounded lists, so `𝓚` is invariant, and `g ↦ [U_k(g) · U_k(g)^*]` is multiplicative on `𝓚`, and it is a unitary representation of `G` there. The class of `(X_k)`
violates the assumed inequality by `δ`. ∎

Taking square roots, inequalities such as `E_D(gX) ≤ C E_A(X)` transfer with an additive error `o(1)`, uniformly over all bounded lists. We also use, for bounded lists and any family of unitaries, `E(XY) ≤ E(X) + E(Y)` and `|XY − X'Y'| ≤ |X − X'| + |Y − Y'|`. These hold exactly.

## 2. Many rooms

Say `g ⊥ h` if `g^(-1)h in X`, and `g ⊥' h` if `g^(-1)h in Y`. Both are symmetric. `g ⊥ h` gives `D^g ≤ A^h`; `g ⊥' h` gives `A^g ≤ D^h`.

**Lemma 2.** For every `m` there are `q_0, …, q_m` pairwise `⊥`, and `q'_0, …, q'_m` pairwise `⊥'`.

*Proof.* `1, x_1` are `⊥`. If `g ⊥ h`, then `g y x_i ⊥ h`: `D^(g y x_i) ≤ A^(g y) ≤ D^g ≤ A^h` and `D^h ≤ A^g ≤ D^(g y) ≤ A^(g y x_i)`. Also `g y x_1 ⊥ g y x_2`. So one member of a pairwise `⊥` family can be replaced by two. In the same way `1, y` are `⊥'`. If `g ⊥' h`, then `g x_i y ⊥' h`:
`A^(g x_i y) ≤ D^(g x_i) ≤ A^g ≤ D^h` and `A^h ≤ D^g ≤ A^(g x_i) ≤ D^(g x_i y)`. And `g x_1 y ⊥' g x_2 y`: `A^(x_1 y) ≤ D^(x_1) ≤ A^(x_2) ≤ D^(x_2 y)`, and the same with 1 and 2 exchanged. ∎

## 3. Parameters

Suppose `π(A)` or `π(D)` is not abelian. Since `A^y ≤ D` and `D^(x_1) ≤ A`, both are not abelian. Choose `h_+, b_+ in D` and `h_−, b_− in A` whose images do not commute, and let `2κ > 0` be the smaller of the two numbers `‖[π(h_±), π(b_±)]‖_2`. Let `m, ε` be given for `κ` by the required claim; we may take `ε ≤ 1`. Put `η = ε^2/7`.

The situation is symmetric under exchanging `A ↔ D`, `u ↔ u^(-1)`, `⊥ ↔ ⊥'`, `ν ↔ ν'`. We describe the sign `+`, with good lists for `S_A` and output lists for `S_D`. The sign `−` is the mirror image. Choose in this order, each time for both signs:

1. `q_0, …, q_m` pairwise `⊥`, by Lemma 2. For `i ≠ j`, `g = q_i^(-1)q_j` satisfies `g^(-1) D g ≤ A`. So there is `C ≥ 1` with `E_D(gv) ≤ C E_A(v)` for all these `g`, in every unitary representation: `‖s g v − g v‖ = ‖(g^(-1)sg)v − v‖`, and `g^(-1)sg` is a word in `S_A`.
2. `ρ in (0,1]` with `3Cρ ≤ √η/2`, and `u, ν, ν'` for `ρ` by (K). Put `p_j = q_j u`, `0 ≤ j ≤ m`.
3. `L ≥ 1` with: `‖av − v‖ ≤ L E_A(v)` for `a` in the support of `ν` and for the finitely many `a` used in (R2) below; `‖av − v‖ ≤ L E_D(v)` for `a` in the support of `ν'`. For the sign `−` the elements of (R2) are in `D` and the bound is with `E_D`. `C` and `L` are maxima over both signs.
4. `α > 0`, common to both signs, with `Lα ≤ ε/2` and `(3L + 3LCρ)α ≤ η/2`.
5. `k` late, depending on all of this.

The families of unitaries are the lifts of `S_A` for `+` and of `S_D` for `−`. As matrices, `p_j := U_k(q_j)U_k(u)`, `H := p_0 U_k(h_+) p_0^*`, `B := p_0 U_k(b_+) p_0^*`, and for the sign `−`, `p_j := U_k(q'_j)U_k(u)^*` and `h_−, b_−` in place of `h_+, b_+`. We check the three conditions.

## 4. Conditions 1 and 2

**(R1)** `‖HB − BH‖_2 = ‖[U_k(h_+), U_k(b_+)]‖_2 → ‖[π(h_+), π(b_+)]‖_2 ≥ 2κ`.

**(R2)** Let `X` be good for `(S_A, α)`, `1 ≤ j ≤ m`. `|H(p_jX) − (p_jX)H| = |p_j^(-1) H p_j X − X|` (conjugation action). The element `a = p_j^(-1) p_0 h_+ p_0^(-1) p_j` is in `A`: `h_+ in D`, `D^u ≤ D`, then `D^(q_j^(-1)q_0) ≤ A`, then `A^(u^(-1)) ≤ A`. So the norm is at most
`L E_A(X) + o(1) ≤ Lα + o(1) ≤ ε`. The same for `B`.

## 5. Condition 3

Let `X` be good for `(S_A, α)` and `1 ≤ i ≤ m`. The list `T(Y_i, B)` is a mixture of products `Π_t p_(j_t) X^t` of one, two or three factors, with constant weights, where either `j_t ≥ 1`, `j_t ≠ i` and `X^t = X`, or `j_t = 0` and `X^t = X_0 = (U_k(b_+), U_k(b_+)^*)/√2`, since `Q = p_0 X_0`. As
`b_+ in D` commutes with `A`, `E_A(X_0) = o(1)`. So every `X^t` is a full list with `E_A(X^t) ≤ α` late.

Let `g_t = q_i^(-1) q_(j_t)`. Then `p_i^(-1) Π_t p_(j_t) X^t` is within `o(1)` of `E' = u^(-1) Π_t g_t u X^t`, uniformly, by the estimate in the proof of Lemma 1. Put

```text
W = Π_t g_t u ν X^t ,        D' = u^(-1) ν' W .
```

*Energy.* By (K) and transfer `E_A(u ν X^t) ≤ ρα + o(1)`; so `E_D(g_t u ν X^t) ≤ Cρα + o(1)`, `E_D(W) ≤ 3Cρα + o(1)`, and by (K) again `E_D(D') ≤ 3Cρ^2 α + o(1) ≤ 3Cρα + o(1)`.

*Distance.* `|Π_t g_t u X^t − W| ≤ Σ_t |X^t − νX^t| ≤ 3Lα + o(1)` and `|W − ν'W| ≤ L E_D(W) + o(1) ≤ 3LCρα + o(1)`. So `|E' − D'| ≤ (3L + 3LCρ)α + o(1)`.

Assemble these with the weights of the mixture. Squares of distances and of energies average in a mixture. So there are lists `E_0 = p_i^(-1) T(Y_i, B)` and `D_0`, with the same index set, `D_0` bounded, with `|E_0 − D_0| ≤ δ' := (3L + 3LCρ)α + o(1)` and `E_D(D_0) ≤ 3Cρα + o(1)`.

*Completion.* `E_0` is full and symmetric, since `T(Y_i,B)` is: `X` and `Q` are, and the adjoint reverses the order of the factors in words that are palindromes in the lists `Y_i, Q`. Let `E_1`, `D_1` be the mixtures of `E_0`, `D_0` with their entrywise adjoints. Then `cov E_1 = cov E_0`, `D_1` is symmetric, `|E_1 − D_1| ≤ δ'`, `E_D(D_1) = E_D(D_0)`, and both marginals of `D_1`
are the same matrix `N ≤ 1`. Let `r = √(1−η)`, `c = (1 − r^2N)^(1/2)`, and

```text
D_2 = (r D_1, c),     E_2 = (E_1, 0).
```

`D_2` is symmetric, and it is full since `r^2N + c^2 = 1`. `cov E_2 = cov E_0`.

*Distance after completion.* By the choice of `α`, `δ' ≤ η` late. `|E_1 − rD_1| ≤ δ' + (1−r) ≤ 2η`, and `|D_1| ≥ 1 − δ'` since `|E_1| = 1`. So `τ(c^2) = 1 − r^2|D_1|^2 ≤ 1 − (1−η)(1−δ')^2 ≤ η + 2δ' ≤ 3η`. So `|E_2 − D_2|^2 ≤ 4η^2 + 3η ≤ 7η = ε^2`.

*Energy after completion.* `c^2 ≥ 1 − r^2 = η`. For positive `a, b ≥ η`, `‖a^(1/2) − b^(1/2)‖_2 ≤ ‖a−b‖_2/(2√η)` (compare matrix entries in eigenbases of `a` and `b`). For `s in S_D`, `‖sNs^* − N‖_2 ≤ 2|sD_1 − D_1|`, by writing `N = Z^*Z` for the bounded column `Z` of `D_1`. So `‖s c s^* − c‖_2 ≤ r^2 |sD_1 − D_1|/√η`, and

```text
E_D(D_2)^2 ≤ (r^2 + r^4/η) E_D(D_1)^2 ≤ E_D(D_1)^2/η ,      E_D(D_2) ≤ η^(-1/2)(3Cρα + o(1)) ≤ α/2 + o(1) ≤ α .
```

(`r^2 + r^4/η = (1−η)/η`.) So `D_2` is good for `(S_D, α)`, and condition 3 holds with `E = E_2`, `D = D_2`.

All `o(1)` are uniform over the lists. So for late `k` there is a system of rooms with the parameters `d_k, m, ε, κ`. This contradicts the required claim. ∎

## 6. Property (T) gives (K)

Let `A` be Kazhdan and `λ` the uniform probability measure on `S_A ∪ S_A^(-1) ∪ {1}`. There is `c > 0` such that in every unitary representation `‖λ v‖ ≤ (1−c)‖v‖` and `‖v‖ ≤ c^(-1) E_A(v)` for `v` orthogonal to the `A`-invariant vectors. Write `v = v_0 + v_1` with `v_0` invariant. Then
`E_A(λ^n v) = E_A(λ^n v_1) ≤ 2|S_A|^(1/2)(1−c)^n c^(-1) E_A(v)`. So `ν = λ^n` with large `n` works with `u = 1`, and the same for `D`.
