/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Real.Basic

/-!
# The numbers of a random walk on a free product of two groups

`p n` is the chance that a walk on a free product `M false * M true` is at home at time `n`, `B i k` is
the chance that the walk on the factor `M i` is at home at time `k`, and `α i` is the chance to choose
the factor `i` in one step. `u i n` is the chance to be at home at time `n` without having used door `i`
at home, and `H i k n` is the chance to be at home after `n` steps of the walk on the free product
followed by `k` steps of the walk on the factor `i`. So `α i * H i 1 n` is the chance to be at home at
time `n + 1` with a last step through door `i`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace EverySpectralRadius

/-- The numbers that belong to a random walk on a free product of two groups, and the recursions which
they satisfy. -/
structure TwoDoors (p : ℕ → ℝ) (α : Bool → ℝ) (B u : Bool → ℕ → ℝ) (H : Bool → ℕ → ℕ → ℝ) : Prop where
  p_zero : p 0 = 1
  p_le_one : ∀ n, p n ≤ 1
  α_pos : ∀ i, 0 < α i
  B_nonneg : ∀ i k, 0 ≤ B i k
  u_zero : ∀ i, u i 0 = 1
  u_nonneg : ∀ i n, 0 ≤ u i n
  H_nonneg : ∀ i k n, 0 ≤ H i k n
  H_zero : ∀ i n, H i 0 n = p n
  H_start : ∀ i k, H i k 0 = B i k
  H_succ : ∀ i k n, H i k (n + 1) =
    B i k * u i (n + 1) + α i * ∑ x ∈ antidiagonal n, u i x.1 * H i (k + 1) x.2
  p_succ : ∀ n, p (n + 1) = α false * H false 1 n + α true * H true 1 n

theorem TwoDoors.B_zero {p : ℕ → ℝ} {α : Bool → ℝ} {B u : Bool → ℕ → ℝ} {H : Bool → ℕ → ℕ → ℝ}
    (D : TwoDoors p α B u H) (i : Bool) : B i 0 = 1 := by
  rw [← D.H_start, D.H_zero, D.p_zero]

end EverySpectralRadius
