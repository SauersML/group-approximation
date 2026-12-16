---
rg: 2
id: opposite-translations-exclude-proper-actions
kind: claim
title: Two elements with opposite neutral translations exclude proper actions by triangular polynomial maps
---
**Triangular actions.** Let `X = M_1 × ... × M_r` be a product of finite-dimensional real vector spaces. A group `Γ` acts on `X` by *triangular maps* if every `γ in Γ` has the form

`γ(w_1, ..., w_r) = (..., λ_j(γ)w_j + f_{j,γ}(w_1, ..., w_{j-1}), ...)`

with representations `λ_j: Γ → GL(M_j)` and polynomial maps `f_{j,γ}`. Affine actions are the case of degree at most `1`. For `γ in Γ` let `A_j^+(γ)` and `A_j^-(γ)` be the sums of the generalized eigenspaces of `λ_j(γ)` for eigenvalues of absolute value `> 1` and `< 1`.

**Good elements.** Fix one index `o`, the *neutral* index. Call `g in Γ` *good* if `λ_j(g)` has no eigenvalue of absolute value `1` for `j != o`, and `λ_o(g)` has exactly one, which is simple and equal to `1`, with eigenvector `n_g`. Then `g` has exactly one fixed point in `M_1 × ... × M_{o-1}`. Over this point it acts on `M_o` by an affine map `w ↦ λ_o(g)w + f`. Write `f = f^+ + τn_g + f^-` along `M_o = A_o^+(g) ⊕ Rn_g ⊕ A_o^-(g)`, and `τ(g) = τ`, the *neutral translation* of `g`. (It depends on the choice of `n_g`.)

**Statement 1.** Let `g, h in Γ` be good. The action of `Γ` on `X` is not properly discontinuous if

* (a) `A_j^+(g) + A_j^-(h) = M_j` for all `j != o`;
* (b) there is a vector `n in M_o` with `n - n_g in A_o^+(g)` and `n - n_h in A_o^-(h)`, and `A_o^+(g) + Rn + A_o^-(h) = M_o`;
* (c) `τ(g)τ(h) < 0`;
* (d) `g^i != h^{-j}` for all `i, j >= 1`.

**Statement 2** (one trivial summand). Suppose `M_o = R` and `λ_o = 1`. The action of `Γ` is not properly discontinuous if there are `g, t in Γ` such that for all `j != o` the map `λ_j(g)` has no eigenvalue of absolute value `1` and `A_j^+(g) + λ_j(t)A_j^+(g) = M_j`, and `λ_j(t)A_j^+(g) != A_j^+(g)` for at least one `j`.

**Relation to the literature.** For affine actions Statement 1 is the principle of opposite signs, which goes back to Margulis; see Abels, Margulis and Soifer, https://arxiv.org/abs/2011.12788, Propositions 2.9, 2.10, 5.2 and Lemma 6.5. The page extends it to triangular polynomial maps of any degree. [[neutral-line-bundles-exclude-proper-actions]] is Statement 2 for `r = 2`, `o = 2`.
