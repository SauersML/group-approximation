---
rg: 2
id: properly-infinite-rings-units-proof
kind: route
title: "Three-by-three corners of the six-by-six elementary group form a branching pair"
target: properly-infinite-rings-have-nonhyperlinear-units
requires:
  - branching-kazhdan-pairs-are-not-hyperlinear
  - branching-kazhdan-pairs-are-not-mf
  - ershov-jaikin-kassabov-steinberg-groups-have-property-t
---

**The pair in `G = EL_6(R_0)`.** Write `6 × 6` matrices as `2 × 2` matrices over `M_3(R_0)`, for the decomposition
`U ⊕ W`, `U = W = R_0^3`. Let `A = EL_3(R_0) ⊕ 1` and `D = 1 ⊕ EL_3(R_0)`. They commute. `R_0` is a finitely generated ring, so they
are Kazhdan by the third required claim. They are not abelian, since `[e_12(1), e_23(1)] = e_13(1) ≠ 1`.

For `S, T in M_3(R_0)` with `TS = 1` put `E(S) = [[1,S],[0,1]]`, `F(T) = [[1,0],[T,1]]`, `w(S,T) = E(S) F(−T) E(S)`. This
lies in `G`. Multiplying out,

```text
w(S,T) = [[1 − ST, S], [−T, 0]],     w(S,T)^(-1) = [[1 − ST, −S], [T, 0]].
```

For `g in GL_3(R_0)`: `w(S,T) (1 ⊕ g) w(S,T)^(-1) = (1 + S(g−1)T) ⊕ 1`, and the same holds with `w(S,T)^(-1)` in place of
`w(S,T)`. Let `S_i = s_i 1_3`, `T_i = t_i 1_3`. If `g = e_ab(r)`, then `1 + S_i(g−1)T_i = e_ab(s_i r t_i)`. So for
`x_i = w(S_i,T_i)` we have `D^(x_i) ≤ A` and `D^(x_i^-1) ≤ A`: `x_1, x_2 in X`.

*The triangle.* `T_1 S_2 = 0 = T_2 S_1`. An element `(1 + S_2(g−1)T_2) ⊕ 1` commutes with `x_1`: with
`h = S_2(g−1)T_2` we have `h S_1 = 0` and `T_1 h = 0`, so `(h ⊕ 0) x_1 = h ⊕ 0 = x_1 (h ⊕ 0)`. So
`D^(x_1^-1 x_2) = D^(x_2) ≤ A`, and in the same way `D^(x_2^-1 x_1) = D^(x_1) ≤ A`. So `x_1^(-1) x_2 in X`.

*The flip.* Let `y = w(1_3,1_3) = [[0,1],[−1,0]]`. Then `A^y = D = A^(y^-1)`, so `y in Y`.

So `(A,D)` is a branching pair. By the first two required claims every homomorphism as in the statement kills `[A,A]`, which contains
`e_13(1)`. `EL_6(R_0)` is the normal closure of `e_13(1) ⊕ 1`: from `e_13(1)` one gets `e_ij(r)` for all `i ≠ j` and `r` by commutators with
elementary matrices. So the homomorphism is trivial.

**The copies.** Let `n ≥ 1`. Choose six different words `u_1, …, u_6` of length 3 in `s_1, s_2`, and let `v_i` be the reversed
word in `t_1, t_2`, so that `v_i u_j = δ_ij`. Let `S in M_(n×6)(R_0)` have first row `(u_1, …, u_6)` and other rows 0, and let
`T in M_(6×n)(R_0)` have first column `(v_1, …, v_6)` and other columns 0. Then `TS = 1_6`. Then `g ↦ 1 + S(g−1)T` is an injective homomorphism
`GL_6(R_0) → GL_n(R)` for every `n ≥ 1`. (It is multiplicative since `TS = 1`, and `T(1 + S(g−1)T)S = g`.) This gives the copies in
`R^×` and `GL_n(R)`.

For `n ≥ 2` the image of `EL_6(R_0)` is in `EL_n(R)`: the image of `e_ij(r)` is `diag(1 + ab, 1, …, 1)` with `a = u_i r`,
`b = v_j`, and `ba = v_j u_i r = 0`. With `e_12(a) e_21(b) e_12(−a) e_21(−b)` computed for `ba = 0`,

```text
[[1+ab, a],[b, 1]] · [[1+ab, −a],[−b, 1]] = [[(1+ab)^2 − ab, −aba],[bab, 1 − ba]] = [[1+ab, 0],[0, 1]] .
```

Subgroups of hyperlinear groups are hyperlinear, and the same holds for sofic and MF.

**The remarks in the statement.** The right module map `R ⊕ R → R`, `(a,b) ↦ s_1 a + s_2 b`, has the left inverse `r ↦ (t_1 r, t_2 r)`. Conversely, right module maps `R ⊕ R → R → R ⊕ R` with
composition 1 are given by such `s_i`, `t_i`. The left module map `(a,b) ↦ a t_1 + b t_2` has the left inverse `r ↦ (r s_1, r s_2)`, and the converse is the same. The Leavitt and Cohn algebras `L_k(1,n)`, `C_k(1,n)`,
`n ≥ 2`, over a nonzero ring `k` whose elements commute with the generators, contain such elements. They are not zero, since they act on `M = k^(ℕ)` through an isomorphism `M ≅ M^n`. The ring of endomorphisms of an infinite-dimensional
vector space `V` has them since `V ≅ V ⊕ V`. ∎
