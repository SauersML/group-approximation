---
rg: 2
id: branching-kazhdan-pairs-have-equal-commutants-proof
kind: route
title: "If the commutants differ, one side of a fair game has a list that can neither be beaten nor remain unbeaten"
target: branching-kazhdan-pairs-have-equal-commutants
requires:
  - hiding-a-moved-unitary-costs-a-fixed-amount
---

Lists, full, bounded and symmetric lists, rotations, mixtures, the score `m_X(D)`, the operators `C_X` and the list `H_K(Y,b)` are as in the required claim and in section 0 of its proof. A mixture of products of lists `Z^1 ... Z^r` is called *of length at most r*. `M` is the ultraproduct over `ω` of the `M_(d_k)`; *late* means: for `ω`-almost all `k`; `o(1)` is a quantity with limit 0 along `ω`, which may depend on finitely many elements of `P` and on constants chosen before, but not on the lists. For `g` in `P` fix unitary matrices `U_k(g)` that represent `π(g)`, and for a list `Z` in `M_(d_k)` write `gZ` for `U_k(g) Z U_k(g)^*`.

## 1. Four facts about scores

Let `X` be full and symmetric, with pieces `v_h` of size `a_h`.

* **(a)** `m_(uXu^*)(uDu^*) = m_X(D)` for unitary `u`. The score depends on `D` only through `C_D`, and on `X` only through `C_X`.
* **(b)** `m_X(D) + m_D(X) = 1` if `D` is full and symmetric too.
* **(c)** For fixed `F` the cost is an affine function of `C_D`. So `m_X(D)` is concave in `C_D`; and by (b) it is convex in `C_X` if `D` is full and symmetric. Mixtures correspond to convex combinations of the operators `C`.
* **(d)** `|m_X(D) - m_X(D')| <= 2|D - D'|` if `|D|, |D'| <= 1` and `D, D'` have the same length.

*Proof of (d).* Move from `D` to `D'` along a segment. At a point `U` of it, `|U| <= 1`. Let `F` be the best rule, `V_h(u) = u v_h`, `Γ_h = V_h - F_h`, `Θ = Σ_h Γ_h^*Γ_h`. Then `F_h = V_h C_U (C_U + a_h)^(-1)`, a smooth function of `U`, and `Γ_h C_U = a_h F_h`. As `F` is best, its change does not matter to first order. So the slope is `2 Re <ΘU, D' - D>`, where `ΘU` is the list of all `Θu`. It is enough to see `|ΘU| <= 1`. Now
`Σ_h <F_h ΘU, Γ_h U> = Σ_h Tr(Θ F_h^* Γ_h C_U) = Σ_h a_h Tr(ΘF_h^*F_h) >= 0`, so

    |ΘU|^2 = Σ_h <Γ_h ΘU, Γ_h U> <= Re Σ_h <(ΘU)v_h, Γ_h U> <= |ΘU| (Σ_h |Γ_h U|^2)^(1/2) <= |ΘU| |U|,

the last step by comparing the cost of the best rule with that of the rule 0, which is `|U|^2`. ∎

## 2. Moves act on lists

**(2.1)** For unitary `u, v` and bounded `Z`, `|uZu^* - vZv^*| <= 2|u - v|`, however long `Z` is, because `|(u-v)Z|^2 = τ((u-v)^*(u-v) Σ z_i z_i^*)`, and in the same way on the right. So if two words in `P` are the same element, they move all bounded lists to the same place up to `o(1)`.

Fix finite symmetric generating sets `S_A`, `S_D` of `A` and `D` that contain 1, and put `E_A(Z)^2 = Σ_(s in S_A) |sZ - Z|^2`, and `E_D` in the same way. Rotations do not change these numbers, and `E(ZZ') <= E(Z) + E(Z')` for bounded lists. For a probability measure `ν` with finite support in `P`, `νZ = Σ ν(g) gZ`, member by member; it is bounded if `Z` is.

**(2.2)** If `a` in `A` is a product of `r` elements of `S_A`, then `|aZ - Z| <= r E_A(Z) + o(1)` for bounded `Z`. If `g` is in `X`, then `g^(-1)Dg <= A`, and `sgZ = g(g^(-1)sg)Z + o(1)`. So there is a constant `C_g` with `E_D(gZ) <= C_g E_A(Z) + o(1)` for all bounded `Z`.

**(2.3)** *Smoothing.* For every `ρ > 0` there are a finitely supported probability measure `ν` on `A` and a constant `L_ν` such that `E_A(νZ) <= ρ E_A(Z) + o(1)` and `|νZ - Z| <= L_ν E_A(Z) + o(1)` for all bounded `Z`.

*Proof.* Let `λ` be the uniform measure on `S_A`. By property (T) there is `c > 0` such that in every unitary representation of `A` and for every vector `v` orthogonal to the fixed vectors `||λv|| <= (1-c)||v||` and `||v|| <= c^(-1) E_A(v)`, where `E_A(v)^2 = Σ_s ||sv - v||^2`. Writing a general `v` as `v_0 + v_1` with `v_0` fixed and `v_1` orthogonal to the fixed vectors, `E_A(λ^n v) = E_A(λ^n v_1) <= 2|S_A|^(1/2) (1-c)^n c^(-1) E_A(v)`. So for `ν = λ^n` with large `n`, `E_A(νv) <= ρE_A(v)` in every unitary representation of `A`. The second inequality holds because `ν` is an average of finitely many products of elements of `S_A`.

*Transfer.* Suppose that for some `δ_0 > 0` there are, for `ω`-almost all `k`, bounded lists `Z_k` with `E_A(νZ_k) > ρE_A(Z_k) + δ_0`. In the Hilbert space ultraproduct of the spaces of lists of the lengths of the `Z_k`, let `𝓚` be the closed span of the classes of sequences of bounded lists. Conjugation by unitary matrices keeps lists bounded, so by (2.1) `g ↦ [Z_k] ↦ [gZ_k]` is a unitary representation of `A` on `𝓚`. There the class of `(Z_k)` violates `E_A(νv) <= ρE_A(v)`. ∎

All of this holds with `A, X` and `D, Y` exchanged.

## 3. Many rooms

**Lemma 1.** For every `n` there are `q_0, ..., q_n` in `P` with `q_i^(-1) q_j` in `X` for all `i ≠ j`, and `q'_0, ..., q'_n` with `q'_i^(-1) q'_j` in `Y` for all `i ≠ j`.

*Proof.* `X` and `Y` are closed under inverses. Let `y` be in `Y`. Write `g ⊥ h` if `g^(-1)h` is in `X`, that is, `D^g <= A^h` and `D^h <= A^g`. If `g ⊥ h`, then `g y x_i ⊥ h` for `i = 1, 2`: `D^(g y x_i) <= A^(g y) <= D^g <= A^h` and `D^h <= A^g <= D^(gy) <= A^(g y x_i)`. Here `A <= D^y` and `D <= A^(x_i)` hold because `y^(-1)` is in `Y` and `x_i^(-1)` is in `X`. Also `(g y x_1)^(-1) g y x_2 = x_1^(-1) x_2` is in `X`. So starting from the family `1, x_1`, one member `g` can be replaced by the two members `g y x_1`, `g y x_2`, again and again.
In the same way write `g ⊥' h` if `g^(-1)h` is in `Y`. The family `1, y` is of this kind. If `g ⊥' h`, then `g x_i y ⊥' h`: `A^(g x_i y) <= D^(g x_i) <= A^g <= D^h` and `A^h <= D^g <= A^(g x_i) <= D^(g x_i y)`. And `g x_1 y ⊥' g x_2 y`: `A^(x_1 y) <= D^(x_1) <= A^(x_2) <= D^(x_2 y)`, where the middle inclusion is `x_1^(-1)x_2` in `X`, and the same with 1 and 2 exchanged. ∎

## 4. The situation to be excluded

Suppose that the two commutants are different.

**Lemma 2.** There are a unitary `b_+` in `π(A)' ∩ M` and `h_+` in `D` that do not commute, and a unitary `b_-` in `π(D)' ∩ M` and `h_-` in `A` that do not commute.

*Proof.* The commutants are von Neumann algebras, so they are spanned by their unitaries, and one of the two pairs exists. Let `b_+, h_+` be given. Since `D^(x_1) <= A`, `b_+` commutes with `π(x_1 D x_1^(-1))`, so `b_- = π(x_1)^* b_+ π(x_1)` commutes with `π(D)`. And `h_- = x_1^(-1) h_+ x_1` is in `D^(x_1^-1) <= A`, and does not commute with `b_-`. Conversely, let `b_-, h_-` be given. Since `A^(y^-1) <= D`, `b_+ = π(y) b_- π(y)^*` commutes with `π(A)`, and `h_+ = y h_- y^(-1)` is in `A^y <= D`. ∎

Let `2κ` be the smaller of the numbers `|π(h_±) b_± π(h_±)^* - b_±|`. So `0 < κ <= 1`. Write `b_±` also for unitary matrices in `M_(d_k)` that represent these elements.

**Constants.** Take `K, ε, δ` for `κ` from the required claim. Choose in this order, each time so that it serves for both signs (the sign minus is explained in section 7):

1. `n` with `2(K+2)√(2/n) <= δ/4`, and `q_0, ..., q_n` as in Lemma 1;
2. `ε_1 > 0` with `2ε_1 <= δ/4`, and `η` in `(0,1)` with `2η + √(2η) <= ε_1`;
3. `C >= 1`, not smaller than the constants `C_g` of (2.2) for `g = q_i^(-1) q_j`, `i ≠ j`; and `L_0` such that `|aZ - Z| <= L_0 E_A(Z) + o(1)` for bounded `Z` and `a = q_i^(-1) q_0 h_+ q_0^(-1) q_i`, `1 <= i <= n`. These `a` are in `A`, because `h_+` is in `D` and `q_i^(-1) q_0` is in `X`;
4. `ρ > 0` with `(1 + 1/√η)(K+2) C ρ <= 1/2`, and `ν, L_ν` from (2.3) for `ρ`;
5. `α > 0` with `L_0 α <= ε/2` and `(K+2) L_ν α <= η/4`;
6. `k` late, depending on all of this.

Let `𝒢_A` be the set of full symmetric lists `Z` in `M_(d_k)` with `E_A(Z) <= α`, and `𝒢_D` the same with `E_D`. Both contain the list with the single member 1.

## 5. One side has a winner

**Lemma 3.** There is `X` in `𝒢_A` with `m_X(D) <= 1/2` for all `D` in `𝒢_D`, or there is `X` in `𝒢_D` with `m_X(D) <= 1/2` for all `D` in `𝒢_A`.

*Proof.* Let `𝒦_A` be the set of operators `C_Z`, `Z` in `𝒢_A`. "Full", "symmetric" (`C_Z(u^*) = C_Z(u)^*`) and `E_A(Z)^2 <= α^2` are affine conditions on `C_Z`, the last because `|sZ - Z|^2 = Tr((s-1)C_Z(s-1)^*)`. The trace of `C_Z` is `|Z|^2 = 1`. So `𝒦_A` is a compact convex set in a space of finite dimension, and so is `𝒦_D`. *Here, and only here, the finite size of the matrices is used.* The function `f(C_Z, C_D) = m_Z(D)` on `𝒦_A × 𝒦_D` is convex in the first and concave in the second variable by (c).
It is continuous in each variable by (d), used for the lists `(C_D^(1/2) u_i)` with an orthonormal basis `(u_i)` of `M_(d_k)`, and by (b). By the minimax theorem (Sion) there is a number `v = min_Z max_D f = max_D min_Z f`. If `v <= 1/2`, the first statement holds. If `v >= 1/2`, there is `D` in `𝒢_D` with `m_Z(D) >= 1/2`, so `m_D(Z) <= 1/2`, for all `Z` in `𝒢_A`. ∎

## 6. The end of the proof if the winner is in `𝒢_A`

Let `X` be in `𝒢_A` with `m_X(D) <= 1/2` for all `D` in `𝒢_D`. Put

    X_i = q_i X  (1 <= i <= n),    b = U_k(q_0) b_+ U_k(q_0)^*,    w = U_k(q_0) U_k(h_+) U_k(q_0)^*,

let `Y` be the mixture of `X_1, ..., X_n` with equal probabilities, and `H = H_K(Y, b)`.

**The move is noticed.** `|wbw^* - b| = |U_k(h_+) b_+ U_k(h_+)^* - b_+| >= κ` late. And `|wX_iw^* - X_i| = |aX - X| + o(1)` with `a = q_i^(-1) q_0 h_+ q_0^(-1) q_i`, so it is at most `L_0 α + o(1) <= ε` late. So `|wYw^* - Y| <= ε`, and the required claim gives `m_Y(H) >= 1/2 + δ`.

**The move is not noticed.** Fix `i`. Let `Y^i` be the mixture of the `X_j` with `j ≠ i`, `1 <= j <= n`, with a list of zeros in the place of `X_i`. The change is `|Y - Y^i|^2 = 1/n + (n-1)(1/√(n-1) - 1/√n)^2 = 2 - 2√(1 - 1/n) <= 2/n`. In `H_K(Y,b)` every product has at most `K+2` factors `Y`. So `|H - H^i| <= (K+2)√(2/n)` with `H^i = H_K(Y^i, b)`, and `H^i` is full and symmetric.

**Lemma 4.** There is `D` in `𝒢_D` that differs by at most `ε_1`, up to rotation and added zeros, from `q_i^(-1) H^i`. (Here and below `q_i^(-1)Z` means `U_k(q_i)^* Z U_k(q_i)`.)

Given this, by (a), (d) and the choice of `X`: `m_(X_i)(H^i) = m_X(q_i^(-1)H^i) <= m_X(D) + 2ε_1 <= 1/2 + δ/4`, so `m_(X_i)(H) <= 1/2 + δ/4 + 2(K+2)√(2/n) <= 1/2 + δ/2`. This holds for every `i`. `Y` is the mixture of the `X_i`, and `H` is full and symmetric. So by (c) `m_Y(H) <= 1/2 + δ/2`, a contradiction.

*Proof of Lemma 4.* `Δ = q_i^(-1) H^i` is, up to an error `o(1)`, a mixture of products of at most `K+2` lists of the form `g X^t` with `g = q_i^(-1) q_j`, `0 <= j <= n`, `j ≠ i`: for `j >= 1` with `X^t = X`, and for `j = 0` with `X^t = (b_+, b_+^*)/√2`. The last list is full and symmetric, and `E_A` of it is `o(1)`, because `b_+` commutes with `π(A)`. So all `X^t` are full with `E_A(X^t) <= α` late. (The error `o(1)` is uniform by (2.1), since there are at most `K+2` factors.)

Replace every `X^t` by `νX^t`. This gives a bounded list `Δ'` of the same length as `Δ` with

    |Δ - Δ'| <= (K+2) L_ν α + o(1) <= η/2,      E_D(Δ') <= (K+2) C ρ α + o(1)      late,

by (2.3) and (2.2) and because errors and energies of products of bounded lists add up; in a mixture, their squares are averaged. Now mix `Δ` and `Δ'` equally with the lists of the adjoints of their members, in the same order. As `Δ` is symmetric, this only rotates `Δ` (and doubles every member, with weight `1/√2`). So we may assume that `Δ'` is symmetric; then `N = Σ yy^* = Σ y^*y <= 1` over the members `y` of `Δ'`. Put

    y_0 = (1 - (1-η)N)^(1/2),       D = (√(1-η) Δ', y_0).

`D` is full and symmetric.

*Distance.* `|√(1-η)Δ' - Δ| <= η/2 + η`. As `|Δ| = 1`, `|Δ'| >= 1 - η/2` and `|y_0|^2 = 1 - (1-η)|Δ'|^2 <= 1 - (1-η)^2 <= 2η`. So `D` differs from `(Δ, 0)` by at most `((3η/2)^2 + 2η)^(1/2) <= 2η + √(2η) <= ε_1`.

*Energy.* Let a unitary `u` move `Δ'` by `μ = |uΔ'u^* - Δ'|`. If `(a_i)` and `(b_i)` have the same length and `(b_i)` is bounded, then `|Σ a_i b_i^*| <= |(a_i)|`, since `<f, Σ a_i b_i^*> = Σ <f b_i, a_i>` and `Σ |f b_i|^2 <= |f|^2`. So `|uNu^* - N| <= 2μ`. For positive matrices `p, p' >= η`, `|p^(1/2) - p'^(1/2)| <= |p - p'|/(2√η)`: compare matrix entries between eigenvectors of `p` and of `p'`. As `1 - (1-η)N >= η`, `|uy_0u^* - y_0| <= μ/√η`. So `|uDu^* - D| <= (1 + 1/√η)μ`, and

    E_D(D) <= (1 + 1/√η) E_D(Δ') <= (1 + 1/√η)((K+2)Cρα + o(1)) <= α/2 + o(1) <= α     late.

So `D` is in `𝒢_D`. ∎

## 7. The other sign

The hypotheses are symmetric under exchanging `A` with `D`, `X` with `Y`, and `⊥` with `⊥'`: section 6 used only property (T) of `A`, `q_i^(-1)q_j in X` for `i ≠ j`, the unitary `b_+` in `π(A)'`, and `h_+` in `D`. If the winner is in `𝒢_D`, the same argument applies to `q'_0, ..., q'_n`, with `q'_i^(-1) q'_j` in `Y`, to `b_-` in `π(D)'` and to `h_-` in `A`. So both cases of Lemma 3 are impossible, and the two commutants are equal. ∎

## 8. The first two consequences

Let `𝒩 = π(A)' ∩ M = π(D)' ∩ M`. If `x` is in `X`, then `D^x <= A` gives `𝒩 = π(A)' ∩ M ⊆ π(x)(π(D)' ∩ M)π(x)^* = π(x)𝒩π(x)^*`. The same holds for `x^(-1)`, so `π(x)` normalizes `𝒩`. For `y` in `Y` the argument is the same. So `𝒩` commutes with every conjugate of `π(A)` under the group generated by `X` and `Y`. If `A` and `D` commute, `π(A) ⊆ π(D)' ∩ M = π(A)' ∩ M`, so `π(A)` is abelian; and `π(D) ⊆ π(A)' ∩ M = π(D)' ∩ M`. ∎
