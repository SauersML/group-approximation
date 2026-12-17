/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Lifting
public import LochNessFiniteQuotients.Twist.TwistCount

/-!
# Every twist about a circle has the lift that `Twist/TwistCount.lean` uses

`p : P → X` is the covering of a surface by a plane, and `l` is a line in `P` with a strip of height
`ε`. `T` is a homeomorphism of `X` that moves the image of the point `(t, r)` of the strip to the
image of `(t + θ r, r)`, where `θ` is the integer `j₀` for `r ≤ -c` and the integer `j₁` for
`c ≤ r`, and `T` is the identity outside the image of the strip.

* `exists_isTwistLift`: `T` has a lift `k` with `IsTwistLift`. In the strip it is
  `(t, r) ↦ (t + θ r, r)`.
* `IsTwistLift.pow`: the same for the powers of `T`, with the integers `n j₀` and `n j₁`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients

open Set Topology

variable {F P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [Group F] [MulAction F P]

/-- **The lift of a twist.** -/
theorem exists_isTwistLift [SimplyConnectedSpace P] [LocallyPathConnectedSpace P] {p : P → X}
    (hp : IsQuotientCoveringMap p F) (l : Line F P) {ε c : ℝ} (hc : 0 < c) (hcε : c < ε)
    (hd : ∀ (g : F) (x : P), |l.height x| < ε → |l.height (g • x)| < ε →
      g ∈ Subgroup.zpowers l.gen) {θ : ℝ → ℝ} (hθ : Continuous θ) {j₀ j₁ : ℤ}
    (low : ∀ r, r ≤ -c → θ r = j₀) (high : ∀ r, c ≤ r → θ r = j₁) {T : X ≃ₜ X}
    (form : ∀ x, |l.height x| < ε →
      T (p x) = p (l.chart.symm ((l.chart x).1 + θ (l.height x), l.height x)))
    (hT : ∀ y, y ∉ p '' {x | |l.height x| < ε} → T y = y) :
    ∃ k : P ≃ₜ P, IsTwistLift p l ε c θ T k j₀ j₁ := by
  have shift : ∀ (x : P) (m : ℤ),
      l.chart.symm ((l.chart x).1 + m, l.height x) = l.gen ^ m • x := fun x m =>
    symm_add_int l.chart_gen x m
  -- where the angle is an integer, `T` is the identity
  have fixed : ∀ x, |l.height x| < ε → ∀ m : ℤ, θ (l.height x) = m → T (p x) = p x := by
    intro x hx m hm
    rw [form x hx, hm, shift, hp.map_smul]
  have out : ∀ x, (∀ g : F, c ≤ |l.height (g⁻¹ • x)|) → T (p x) = p x := by
    intro x h
    by_cases hs : p x ∈ p '' {x | |l.height x| < ε}
    · obtain ⟨y, hy, hyx⟩ := hs
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 hyx
      have hg' : g • x = y := hg
      have h4 := h g⁻¹
      rw [inv_inv, hg'] at h4
      rw [← hyx]
      rcases le_abs.1 h4 with h5 | h5
      · exact fixed y hy j₁ (high _ h5)
      · exact fixed y hy j₀ (low _ (le_neg_of_le_neg h5))
    · exact hT _ hs
  obtain ⟨x₀, hx₀⟩ := l.exists_height (-c)
  have hx₀' : |l.height x₀| < ε := by
    rw [hx₀, abs_neg, abs_of_pos hc]
    exact hcε
  have h0 : θ (l.height x₀) = j₀ := low _ hx₀.le
  have h1 : p (l.gen ^ j₀ • x₀) = T (p x₀) := by
    rw [hp.map_smul, fixed x₀ hx₀' j₀ h0]
  obtain ⟨k, hk, hk0⟩ := HalfPlane.exists_lift hp T x₀ (l.gen ^ j₀ • x₀) h1
  have hk1 : k x₀ = l.chart.symm ((l.chart x₀).1 + θ (l.height x₀), l.height x₀) := by
    rw [hk0, h0, shift]
  exact ⟨k,
    { pos := hc
      lt := hcε
      strip := hd
      cont := hθ
      low := low _ le_rfl
      high := high _ le_rfl
      form := form
      out := out
      lift := hk
      lift_form := fun x hx =>
        lift_strip (Ψ := l.chart) hp hθ form k.continuous hk hx₀' hk1 hx }⟩

/-- Two shifts along the lines are one shift. -/
theorem Line.shift_shift (l : Line F P) (x : P) (a b : ℝ) {y : P}
    (hy : y = l.chart.symm ((l.chart x).1 + a, l.height x)) :
    l.height y = l.height x ∧ l.chart.symm ((l.chart y).1 + b, l.height x) =
      l.chart.symm ((l.chart x).1 + (a + b), l.height x) := by
  have h1 : l.chart y = ((l.chart x).1 + a, l.height x) := by
    rw [hy, l.chart.apply_symm_apply]
  have h2 : (l.chart y).1 = (l.chart x).1 + a := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  exact ⟨h3, by rw [h2, add_assoc]⟩

namespace IsTwistLift

variable {p : P → X} {l : Line F P} {ε c : ℝ} {θ : ℝ → ℝ} {k : P ≃ₜ P} {j₀ j₁ : ℤ}

/-- **The powers of a twist.** -/
theorem pow {T : X ≃ₜ X} (H : IsTwistLift p l ε c θ T k j₀ j₁) (n : ℕ) :
    IsTwistLift p l ε c (fun r => n * θ r) (T ^ n : X ≃ₜ X) (k ^ n) (n * j₀) (n * j₁) where
  pos := H.pos
  lt := H.lt
  strip := H.strip
  cont := continuous_const.mul H.cont
  low := by
    have h1 : (n : ℝ) * θ (-c) = ((n * j₀ : ℤ) : ℝ) := by
      rw [H.low, Int.cast_mul, Int.cast_natCast]
    exact h1
  high := by
    have h1 : (n : ℝ) * θ c = ((n * j₁ : ℤ) : ℝ) := by
      rw [H.high, Int.cast_mul, Int.cast_natCast]
    exact h1
  form x hx := by
    have h0 : (T ^ n) (p x) =
        p (l.chart.symm ((l.chart x).1 + n * θ (l.height x), l.height x)) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact congrArg p (l.chart.symm_apply_apply x).symm
      | succ n ih =>
        obtain ⟨h1, h2⟩ := l.shift_shift x (n * θ (l.height x)) (θ (l.height x)) rfl
        have h3 := H.form (l.chart.symm ((l.chart x).1 + n * θ (l.height x), l.height x))
          (by rw [h1]; exact hx)
        rw [h1, h2] at h3
        rw [pow_succ', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (congrArg T ih).trans h3
    exact h0
  out x h := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      exact (congrArg T ih).trans (H.out x h)
  lift x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact (H.lift ((k ^ n) x)).trans (congrArg T ih)
  lift_form x hx := by
    have h0 : (k ^ n) x = l.chart.symm ((l.chart x).1 + n * θ (l.height x), l.height x) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_mul, add_zero]
        exact (l.chart.symm_apply_apply x).symm
      | succ n ih =>
        obtain ⟨h1, h2⟩ := l.shift_shift x (n * θ (l.height x)) (θ (l.height x)) rfl
        have h3 := H.lift_form (l.chart.symm ((l.chart x).1 + n * θ (l.height x), l.height x))
          (by rw [h1]; exact hx)
        rw [h1, h2] at h3
        rw [pow_succ', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact (congrArg k ih).trans h3
    exact h0

end IsTwistLift

end LochNessFiniteQuotients

end
