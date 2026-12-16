---
rg: 2
id: branching-kazhdan-pairs-via-internal-commutants
kind: route
title: "Compare the block sizes of the two internal commutants around a triangle and around one flip"
target: branching-kazhdan-pairs-are-not-hyperlinear
requires:
  - kazhdan-commutants-are-internal
---

This proof rests on the required claim, and on nothing else that is not proved here. The claim is Theorem 1.2 / 6.7 of Liu's manuscript of 20 September 2026 and Theorem B of the preprint arXiv:2609.37761v2, which is based on it. The proof of Theorem B was read in this lane on 2026-12-15 by three fresh AI referees, each on a different part (sections 2 and 3; section 4; section 5 and the deduction of Theorem B in section 6), and none found a gap. So each part was read once here. It is not machine-checked.

Notation is that of the target. All limits are along `ω`, `o(1)` is a quantity with limit 0, and `‖·‖_2` is the normalized
Hilbert--Schmidt norm, `τ` the normalized trace. For subsets `S_k ⊆ M_(d_k)`, `[S_k]` is the set of classes in `M` of
operator-norm bounded sequences with `s_k in S_k`. Kazhdan groups are finitely generated, so the required claim applies to `A` and
`D`.

## 1. Block sizes

Let `B ≤ M_d` be a unital *-subalgebra with minimal central projections `z_i^B`, `z_i^B B ≅ M_(n_i)`. Put
`a_B(i) = τ(z_i^B)/n_i^2` and `λ_B(i) = log a_B(i)`. Let `E_B` be the trace-preserving conditional expectation and `e_i^B` the
orthogonal projection of `L^2(M_d)` onto `L^2(z_i^B B)`. `Tr` is the unnormalized trace of operators on `L^2(M_d)`. For a Haar unitary `u` of `B`,

```text
(1)   ∫ |z_i u><z_i' u| du = δ_(i,i') a_B(i) e_i^B .
```

(Different blocks are independent and have mean 0. In one block, left and right multiplication act irreducibly on
`L^2(M_n)`, and the trace of the left side is `‖z_i u‖_2^2 = τ(z_i)`.)

For two such algebras `B, C ≤ M_d` let `P = P_(B,C)` be the probability measure `P(i,j) = τ(z_i^B z_j^C)` on pairs of blocks.
Put `ε(B,C) = sup { ‖b − E_C(b)‖_2 : b in B, ‖b‖ ≤ 1 }`. If `[B_k] ⊆ [C_k]`, then `ε(B_k,C_k) → 0`: otherwise choose
`b_k` nearly attaining the supremum; its class is that of some bounded `c_k in C_k`, and `‖b_k − E_C b_k‖_2 ≤ ‖b_k − c_k‖_2`.

**Lemma S.** Let `ε = ε(B,C)` and `δ > 0`. Then `P{ λ_C(j) ≥ λ_B(i) + δ } ≤ ε^2/(1 − e^(−δ))`.

*Proof.* Put `Q(i,j) = ∫_(U(B)) ‖z_j^C E_C(z_i^B u)‖_2^2 du`. By (1), `Q(i,j) = a_B(i) Tr(e_i^B e_j^C)`. Since
`‖z_j^C z_i^B u‖_2^2 = P(i,j)` and `z_j^C` is in `C`,

```text
P(i,j) − Q(i,j) = ∫ ‖z_j^C (1 − E_C)(z_i^B u)‖_2^2 du ≥ 0 .
```

The sum over `j` is `∫ ‖(1−E_C)(z_i^B u)‖_2^2 du`. The sum over `i` of these is the mean over independent signs `s_i` of
`∫ ‖(1−E_C)(Σ_i s_i z_i^B u)‖_2^2 du ≤ ε^2`. So `Q ≤ P` and `Σ (P − Q) ≤ ε^2`. On the other hand, by (1) for `C`,

```text
a_C(j) Tr(e_i^B e_j^C) = ∫_(U(C)) ‖z_i^B E_B(z_j^C w)‖_2^2 dw = ∫ ‖E_B(z_i^B z_j^C w)‖_2^2 dw ≤ τ(z_i^B z_j^C) = P(i,j).
```

So `(a_C(j)/a_B(i)) Q(i,j) ≤ P(i,j)`. Where `λ_C(j) ≥ λ_B(i) + δ` this gives `Q ≤ e^(−δ) P`, so
`P − Q ≥ (1 − e^(−δ)) P` there. Sum. ∎

**Lemma E.** Let `[B_k] ⊆ [C_k]`, and suppose that `P{ λ_C(j) ≤ λ_B(i) − δ } → 0` for every `δ > 0`. Then `[B_k] = [C_k]`.

*Proof.* The terms `E_B(z_j^C w)` for different `j` are orthogonal on average over `w`, by (1). So the last display, summed over `i, j`, gives
`∫_(U(C)) ‖E_B(w)‖_2^2 dw = Σ_(i,j) (a_C(j)/a_B(i)) Q(i,j) ≥ e^(−δ) Q{ λ_C > λ_B − δ }`. By Lemma S, `Q(T) ≥ P(T) − ε^2` for every set
`T` of pairs. So the integral is at least `e^(−δ)(1 − o(1))` for every `δ`. It is at most 1, so it tends to 1, and
`κ = ∫_(U(C)) ‖w − E_B(w)‖_2^2 dw → 0`. Let `v in U(C)`. If `w` is Haar distributed, so is `w^*v`. So for some `w`,
`‖w − E_B(w)‖_2^2 + ‖w^*v − E_B(w^*v)‖_2^2 ≤ 2κ`, and `‖v − E_B(w)E_B(w^*v)‖_2 ≤ 2√κ`. This bound does not depend on `v`. Every contraction
of `C` is a combination of four unitaries of `C` with coefficients of modulus at most `1/2`. So `[C_k] ⊆ [B_k]`. ∎

## 2. Several algebras at once

Let `B^1, …, B^n ≤ M_d`. For blocks `i_1, …, i_n` put `P(i_1,…,i_n) = ‖z_(i_1)^1 z_(i_2)^2 ⋯ z_(i_n)^n‖_2^2`. This is a
probability measure, and for `n = 2` it is the measure of section 1.

- **(M1)** Summing over the first index, or over the last, gives exactly the measure of the remaining factors. (The `z_i` of one
  algebra are orthogonal projections with sum 1.)
- **(M2)** Suppose `[Z(B_k^p)]` and `[Z(B_k^q)]` commute, where `p, q` are adjacent in the order. Then exchanging them changes
  the measure by `o(1)` in `ℓ^1`. *Proof.* Let `η_k` be the supremum of `‖[s,t]‖_2` over self-adjoint unitaries
  `s in Z(B_k^p)`, `t in Z(B_k^q)`. Then `η_k → 0`. Averaging over independent signs, `Σ_(i,j) ‖[z_i^p, z_j^q]‖_2^2 ≤ η_k^2`.
  Multiplying a commutator on the left by the preceding factors and on the right by the following ones, and summing over the
  indices of those factors, does not increase the sum of the squares (by M1). By
  `|‖a‖^2 − ‖b‖^2| ≤ ‖a−b‖(‖a‖+‖b‖)` and Cauchy--Schwarz the `ℓ^1` change is at most `2η_k`. ∎

So a factor can be moved to an end past factors whose centres commute with its centre in the limit, and then summed out.

Let `g(s) = tanh(s/2)`: odd, increasing, bounded by 1, Lipschitz. For `B, C ≤ M_d` put

```text
I(B,C) = Σ_(i,j) P_(B,C)(i,j) g(λ_B(i) − λ_C(j)).
```

Then `I(C,B) = −I(B,C)` and `I(uBu^*, uCu^*) = I(B,C)` for unitary `u`.

## 3. The algebras

Put `x_0 = 1`. By the required claim, `π(A)' ∩ M = [N_k]` and `π(D)' ∩ M = [L_k]` with unital *-subalgebras
`N_k, L_k ≤ M_(d_k)`. For the finitely many `h` below choose unitaries `U_k(h)` representing `π(h)`, with `U_k(1) = 1`, and
put `N^h_k = U_k(h) N_k U_k(h)^*`, `L^h_k = U_k(h) L_k U_k(h)^*`. Then `[N^h_k] = π(A^h)' ∩ M` and `[L^h_k] = π(D^h)' ∩ M`.
Write `N^i, L^i` for `h = x_i`, `i = 0,1,2`. Drop `k`. Fix `y in Y`.

*Inclusions.*
- `X = X^(-1)`, so `x_i^(-1) x_j in X` for all `i ≠ j` in `{0,1,2}`. So `D^(x_j) ≤ A^(x_i)`, and `[N^i] ⊆ [L^j]` for `i ≠ j`.
- `A^y ≤ D` gives `[L^0] ⊆ [N^y]`, and `A^(y^-1) ≤ D` gives `A ≤ D^y` and `[L^y] ⊆ [N^0]`.

*Commuting centres.* If `[B] ⊆ [C]`, then `[Z(C)]` commutes with `[C]`, so with `[Z(B)]`. This covers the pairs
`(N^i, L^j)` for `i ≠ j`, `(N^y, L^0)` and `(N^0, L^y)`. For `(N^i, L^i)`: `A^(x_i)` and `D^(x_i)` commute, so
`π(D^(x_i)) ⊆ [N^i]`. Hence `[Z(N^i)]` commutes with `π(D^(x_i))`, that is, `[Z(N^i)] ⊆ [L^i]`, and it commutes with
`[Z(L^i)]`. So `Z(N^i)` commutes in the limit with all of `Z(L^0), Z(L^1), Z(L^2)`.

Put `γ = I(N, L)`. By invariance `γ = I(N^i, L^i)` for `i = 0,1,2` and `γ = I(N^y, L^y)`.

## 4. The triangle: `3γ ≥ E g(max − min) − o(1)`

For `i = 0,1,2` take the measure of `(N^i, L^0, L^1, L^2)`. Its marginal on `(L^0, L^1, L^2)` is exact by (M1) and is the same
measure `P_0` for the three values of `i`. Its marginal on `(N^i, L^j)` is `P_(N^i,L^j)` up to `o(1)`: sum out the factors after
`L^j`, move `N^i` to the right past the factors before `L^j` by (M2), and sum these out from the left.

By Lemma S for `[N^i] ⊆ [L^j]`, `j ≠ i`: for every `δ > 0`, outside probability `o(1)`,
`λ_(N^i) ≥ max_(j≠i) λ_(L^j) − δ`. Since `g` is increasing, `|g| ≤ 1` and `g` has Lipschitz constant `1/2`, replacing `λ_(N^i)` by this maximum costs at most
`δ/2` plus twice an exceptional probability, wherever the numbers `λ` are (they may be unbounded in `k`). Take the limit along `ω` first, and then `δ → 0`:

```text
γ = I(N^i, L^i) ≥ E_(P_0) g( max_(j≠i) λ_(L^j) − λ_(L^i) ) − o(1) .
```

Add the three. If the three values are `a ≥ b ≥ c`, the sum of the three terms is `g(b−a) + g(a−b) + g(a−c) = g(a−c)`. So

```text
(2)   3γ ≥ E_(P_0) g( max_j λ_(L^j) − min_j λ_(L^j) ) − o(1) ≥ −o(1) .
```

## 5. The flip: `γ ≤ o(1)`

Take the measure of `(N^y, L^0, N^0)`. The marginals on `(N^y, L^0)` and `(L^0, N^0)` are exact, and that on `(N^y, N^0)` is
`P_(N^y,N^0)` up to `o(1)`, by (M2) for `(N^y, L^0)`. By Lemma S for `[L^0] ⊆ [N^y]`, `λ_(L^0) ≥ λ_(N^y) − δ` outside
probability `o(1)`. So `−γ = I(L^0, N^0) ≥ I(N^y, N^0) − o(1)`.

In the same way `(N^0, L^y, N^y)`, with `[L^y] ⊆ [N^0]`, gives `−γ = I(L^y, N^y) ≥ I(N^0, N^y) − o(1)`. Adding,
`−2γ ≥ I(N^y,N^0) + I(N^0,N^y) − o(1) = −o(1)`.

## 6. Conclusion

By (2) and section 5, `γ → 0` and `E_(P_0) g(max_j λ_(L^j) − min_j λ_(L^j)) → 0`. So the three numbers `λ_(L^j)` agree up to
`o(1)` in probability. In the measure of `(N^0, L^0, L^1, L^2)` we have `λ_(N^0) ≥ λ_(L^1) − δ ≥ λ_(L^0) − 2δ` outside
probability `o(1)`, and `E g(λ_(N^0) − λ_(L^0)) = γ + o(1) → 0`. So `λ_(N^0) − λ_(L^0) → 0` in probability. Hence
`λ_(N^0) − λ_(L^j) → 0` in probability for `j = 1, 2`. Lemma E for `[N^0] ⊆ [L^1]` and `[N^0] ⊆ [L^2]` gives

```text
π(D^(x_1))' ∩ M = [L^1] = [N^0] = [L^2] = π(D^(x_2))' ∩ M .
```

Now `D^(x_1^-1 x_2) ≤ A` commutes with `D`, so `D^(x_2)` commutes with `D^(x_1)`. So
`π(D^(x_2)) ⊆ π(D^(x_1))' ∩ M = π(D^(x_2))' ∩ M`, and `π(D^(x_2))` is abelian. So `π(D)` is abelian. Since `A^y ≤ D`, `π(A)` is
abelian.

**Remark.** One element of `X` in place of the triangle gives only `γ ≥ −o(1)`, which with section 5 gives `γ → 0`. That does not force the sizes to agree: the differences can be large with both signs, where `g` is close to `±1`, and cancel. In (2) they cannot
cancel.

**Consequences.** If `G` is hyperlinear, every countable subgroup has an injective
homomorphism into some `U(M)`. The subgroup generated by `A`, `D`, `x_1`, `x_2`, `y` is finitely generated and contains the
branching pair. So `A` is abelian. If `G` is the normal closure of `[A,A] ≤ ker π`, then `π` is trivial. Sofic groups are
hyperlinear. ∎
