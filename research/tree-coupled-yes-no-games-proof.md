---
rg: 2
id: tree-coupled-yes-no-games-proof
kind: route
title: The value depends only on the laws of partial sums, and in Horn's problem no II_1 factor allows more than R^ω does
target: tree-coupled-yes-no-games-do-not-need-infinity
requires: []
---

The *law* of a selfadjoint operator `A` in an algebra with trace `τ` is the probability measure `μ` on the line with `τ(f(A)) = ∫ f dμ` for all continuous `f`. Let `R^ω` be a tracial ultrapower of the hyperfinite II_1 factor `R`.

**Two facts.**

(H) If `A, B` are selfadjoint elements of a II_1 factor, there are selfadjoint `A', B'` in `R^ω` such that `A', B', A'+B'` have the same laws as `A, B, A+B`. This is Theorem 0.2 together with Theorem 0.1 of H. Bercovici, B. Collins, K. Dykema, W. S. Li and D. Timotin, *Intersections of Schubert varieties and eigenvalue inequalities in an arbitrary finite factor*, arXiv:0805.4817, for the triple `A, B, -(A+B)`.

(U) Two selfadjoint elements of `R^ω` with the same law are conjugate by a unitary of `R^ω`. Reason: lift them to bounded sequences `x_k, y_k` of selfadjoint elements of `R`. Along `ω` their laws approach each other, and in a II_1 factor two bounded selfadjoint elements with close laws are close in `|.|_2` after conjugating one of them by a unitary. The sequence of these unitaries conjugates one element of `R^ω` to the other.

**The value depends only on laws.** We may assume that every inner vertex of `T` has exactly two children: replace a vertex `z` with more children by a chain of vertices with two children and the same number `σ(z)`. For a vertex `z` let `S(z)` be the set of leaves below it (`S(i) = {i}` for a leaf) and

    Y_z = Σ_{i∈S(z)} a_i X_i.

If `z` has children `z'` and `z''`, then `Y_z = Y_{z'} + Y_{z''}`. The pairs `i, j` with `i∧j = z` are those with one leaf below `z'` and one below `z''`. So

    Σ_{i<j} r_ij τ(X_iX_j) = Σ_z σ(z) τ(Y_{z'}Y_{z''}) = Σ_z (σ(z)/2) [ τ(Y_z^2) - τ(Y_{z'}^2) - τ(Y_{z''}^2) ].

A further question `q` contributes `τ(X_q(b_q + ρ_qY_{z(q)})) ≤ τ(|b_q + ρ_qY_{z(q)}|)`, with equality for `X_q = sgn(b_q + ρ_qY_{z(q)})`. So the best value of `F` for given `X_1, ..., X_n` is a function of the laws of `X_1, ..., X_n` and of the operators `Y_z`.

**Copying the laws.** Let `X_1, ..., X_n` be symmetries in some `(M,τ)`. We may assume that `M` is a II_1 factor, because every algebra with a faithful tracial state embeds in one with its trace (a free product with a diffuse algebra; Proposition 8.1 of the paper quoted in (H); the algebra of complex numbers, which is excluded there, embeds in every II_1 factor). We construct selfadjoint `Y'_z` in `R^ω` for all vertices `z`, from the root down, such that `Y'_z` has the law of `Y_z`, and `Y'_z = Y'_{z'} + Y'_{z''}` if `z` has children `z', z''`. At the root take any element of `R^ω` with the right law. If `Y'_z` is given, use (H) for `Y_{z'}` and `Y_{z''}`: there are `A', B'` in `R^ω` with the laws of `Y_{z'}, Y_{z''}` such that `A'+B'` has the law of `Y_z`. By (U) there is a unitary `u` with `u(A'+B')u* = Y'_z`. Put `Y'_{z'} = uA'u*` and `Y'_{z''} = uB'u*`.

At a leaf `i` the element `X'_i = Y'_i/a_i` has the law of `X_i`. So it is a symmetry with `τ(X'_i) = τ(X_i)`. Adding up from the leaves, `Y'_z = Σ_{i∈S(z)} a_iX'_i` for all `z`. For the further questions put `X'_q = sgn(b_q + ρ_qY'_{z(q)})`. By the formulas above, `F(X') ≥ F(X)`.

Finally `X'` consists of symmetries in `R^ω`, so there are symmetries in matrix algebras for which the traces of all `X_i` and `X_iX_j` are as close as we like to those of `X'`. Hence `v_fin ≥ F(X') ≥ F(X)`. As `X` was arbitrary, `v_fin = v_inf`. ∎

**The special cases.** (1) Take `T` with one inner vertex, `σ` the common value of the couplings, and all `a_i = 1`. (2) Say `r_13r_24 = r_14r_23`, all six couplings nonzero. Let the root have two children, with leaves `1, 2` and leaves `3, 4`. Put `σ(root) = 1`, `a_1 = 1`, `a_3 = r_13`, `a_4 = r_14`, `a_2 = r_23/r_13`. Then `a_1a_3 = r_13`, `a_1a_4 = r_14`, `a_2a_3 = r_23` and `a_2a_4 = r_23r_14/r_13 = r_24`. The other two inner vertices get `σ = r_12/(a_1a_2)` and `σ = r_34/(a_3a_4)`. ∎
