import GroupApproximation.Stirring.Close.Statement

/-!
# Endless loops: from a flow to the pairing

The step from (7.14) to (7.21) of OpenAI, *Spontaneous magnetization in the quantum Heisenberg
ferromagnet* (24 September 2026): summation by parts, then the Cauchy-Schwarz inequality.
-/

set_option autoImplicit false

open Set

namespace GroupApproximation.Stirring.Close

/-- The pairing of the divergence of a flow with a function is bounded by the energy of the flow and
the energy of the function. -/
theorem pairing_from_flow : PairingFromFlow := by
  intro V S₀ S edge J src g K hS hanti havail hsrc hg hK
  obtain ⟨G, hG⟩ : ∃ G : V → V → ℝ, ∀ x y,
      G x y = {y | edge x y}.indicator (fun y => g x - g y) y := ⟨_, fun _ _ => rfl⟩
  have h1 : ∑ x ∈ S₀, src x * g x = ∑ x ∈ S, ∑ y ∈ S, J x y * g x := by
    have h : ∑ x ∈ S₀, ∑ y ∈ S, J x y * g x = ∑ x ∈ S, ∑ y ∈ S, J x y * g x := by
      apply Finset.sum_subset hS
      intro x _ hx
      simp [hg x hx]
    rw [← h]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_mul, hsrc x hx]
  have h2 : ∑ x ∈ S, ∑ y ∈ S, J x y * g y = -∑ x ∈ S, ∑ y ∈ S, J x y * g x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hanti y x]
    ring
  have h3 : ∀ x y, J x y * G x y = J x y * g x - J x y * g y := by
    intro x y
    rw [hG x y]
    by_cases h : edge x y
    · simp [h, mul_sub]
    · simp [havail x y h]
  have h4 : ∀ x y, {y | edge x y}.indicator (fun y => (g x - g y) ^ 2) y = G x y ^ 2 := by
    intro x y
    rw [hG x y]
    by_cases h : edge x y <;> simp [h]
  have h5 : ∑ x ∈ S₀, src x * g x = 1 / 2 * ∑ x ∈ S, ∑ y ∈ S, J x y * G x y := by
    have h : ∑ x ∈ S, ∑ y ∈ S, J x y * G x y =
        ∑ x ∈ S, ∑ y ∈ S, J x y * g x - ∑ x ∈ S, ∑ y ∈ S, J x y * g y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => h3 x y
    rw [h, h2, h1]
    ring
  have h6 : (∑ x ∈ S, ∑ y ∈ S, J x y * G x y) ^ 2 ≤
      (∑ x ∈ S, ∑ y ∈ S, J x y ^ 2) * ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun z => J z.1 z.2) (fun z => G z.1 z.2)
    simpa only [Finset.sum_product] using h
  have h7 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have h8 : ∑ x ∈ S, ∑ y ∈ S, {y | edge x y}.indicator (fun y => (g x - g y) ^ 2) y =
      ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2 :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h4 x y
  apply Real.abs_le_sqrt
  rw [h5, h8]
  calc (1 / 2 * ∑ x ∈ S, ∑ y ∈ S, J x y * G x y) ^ 2
      = 1 / 4 * (∑ x ∈ S, ∑ y ∈ S, J x y * G x y) ^ 2 := by ring
    _ ≤ 1 / 4 * ((∑ x ∈ S, ∑ y ∈ S, J x y ^ 2) * ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2) :=
        mul_le_mul_of_nonneg_left h6 (by norm_num)
    _ = (1 / 2 * ∑ x ∈ S, ∑ y ∈ S, J x y ^ 2) * (1 / 2 * ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2) := by ring
    _ ≤ K * (1 / 2 * ∑ x ∈ S, ∑ y ∈ S, G x y ^ 2) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by norm_num) h7)

end GroupApproximation.Stirring.Close
