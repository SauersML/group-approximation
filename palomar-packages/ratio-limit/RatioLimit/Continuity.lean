/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.TwoDoors
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring

/-!
# The numbers of `TwoDoors` depend continuously on the two factors

For each time `n` the numbers `p n`, `u i n`, `H i k n` are polynomials in the weights `α` and in
finitely many return probabilities `B i k` of the factors.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

variable {p : ℕ → ℝ} {α : Bool → ℝ} {B u : Bool → ℕ → ℝ} {H : Bool → ℕ → ℕ → ℝ}

theorem TwoDoors.u_succ (D : TwoDoors p α B u H) (i : Bool) (n : ℕ) :
    u i (n + 1) = p (n + 1) - α i * ∑ x ∈ antidiagonal n, u i x.1 * H i 1 x.2 := by
  have h := D.H_succ i 0 n
  rw [D.H_zero, D.B_zero] at h
  rw [h]; ring

theorem TwoDoors.continuous {X : Type*} [TopologicalSpace X] {p : X → ℕ → ℝ} {α : X → Bool → ℝ}
    {B u : X → Bool → ℕ → ℝ} {H : X → Bool → ℕ → ℕ → ℝ}
    (D : ∀ x, TwoDoors (p x) (α x) (B x) (u x) (H x))
    (hα : ∀ i, Continuous fun x => α x i) (hB : ∀ i k, Continuous fun x => B x i k) (n : ℕ) :
    (Continuous fun x => p x n) ∧ (∀ i, Continuous fun x => u x i n) ∧
      ∀ i k, Continuous fun x => H x i k n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      refine ⟨?_, fun i => ?_, fun i k => ?_⟩
      · simp only [(D _).p_zero]; exact continuous_const
      · simp only [(D _).u_zero]; exact continuous_const
      · simp only [(D _).H_start]; exact hB i k
    | succ n =>
      have hsum : ∀ i k, Continuous fun x =>
          α x i * ∑ y ∈ antidiagonal n, u x i y.1 * H x i (k + 1) y.2 := by
        intro i k
        refine (hα i).mul (continuous_finsetSum _ fun y hy => ?_)
        have h1 : y.1 < n + 1 := by
          have := mem_antidiagonal.1 hy; omega
        have h2 : y.2 < n + 1 := by
          have := mem_antidiagonal.1 hy; omega
        exact ((ih _ h1).2.1 i).mul ((ih _ h2).2.2 i (k + 1))
      have hp : Continuous fun x => p x (n + 1) := by
        simp only [(D _).p_succ]
        have h := (ih n (Nat.lt_succ_self n)).2.2
        exact ((hα false).mul (h false 1)).add ((hα true).mul (h true 1))
      have hu : ∀ i, Continuous fun x => u x i (n + 1) := by
        intro i
        simp only [(D _).u_succ]
        exact hp.sub (hsum i 0)
      refine ⟨hp, hu, fun i k => ?_⟩
      simp only [(D _).H_succ]
      exact ((hB i k).mul (hu i)).add (hsum i k)

end RatioLimit
