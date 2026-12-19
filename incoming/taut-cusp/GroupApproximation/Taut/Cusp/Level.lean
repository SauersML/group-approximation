import GroupApproximation.Taut.Cusp.Parabolic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The level of a cusp is determined up to a constant

Let `Γ` be a discrete subgroup without torsion of a group of rank one. If two gates `y` and `δ y'`,
with `δ` in `Γ` and `y`, `y'` in a compact set, belong to the same point at infinity, their levels
differ by at most a constant that depends only on the compact set (`exists_lev_gate_le`).

Only finitely many elements of `Γ` are short at points of the compact set, and each parabolic one
fixes only one point at infinity. Two elements `δ` that belong to the same pair of points differ by
an element of `Γ` that fixes a point at infinity together with a parabolic element, so it keeps the
horospheres.
-/

open Set Topology
open scoped Pointwise

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Only finitely many elements are short at a point of a compact set. -/
theorem Sparse.finite_near {Γ : Subgroup G} (hΓ : Sparse Γ) {B C : Set G} (hB : IsCompact B)
    (hC : IsCompact C) : {γ | γ ∈ Γ ∧ ∃ y ∈ B, y⁻¹ * γ * y ∈ C}.Finite := by
  refine (hΓ (B * C * B⁻¹) ((hB.mul hC).mul hB.inv)).subset fun γ h => ⟨h.1, ?_⟩
  obtain ⟨-, y, hy, hyC⟩ := h
  have e : γ = y * (y⁻¹ * γ * y) * y⁻¹ := by group
  rw [e]
  exact Set.mul_mem_mul (Set.mul_mem_mul hy hyC) (Set.inv_mem_inv.2 hy)

/-- A bound for each element of a finite set gives one for all. -/
theorem exists_forall_le {ι : Type*} {S : Set ι} (hS : S.Finite) {φ : ι → ℝ → Prop}
    (hmono : ∀ i R R', R ≤ R' → φ i R → φ i R') (h : ∀ i ∈ S, ∃ R, φ i R) :
    ∃ R, 0 ≤ R ∧ ∀ i ∈ S, φ i R := by
  choose! f hf using h
  obtain ⟨R, hR⟩ := (hS.image f).bddAbove
  exact ⟨max R 0, le_max_right _ _, fun i hi =>
    hmono i _ _ ((hR (mem_image_of_mem f hi)).trans (le_max_left _ _)) (hf i hi)⟩

namespace CuspFrame

variable (F : CuspFrame G)

/-- Two gates with the same short element belong to the same point at infinity. -/
theorem mem_P_of_flat {γ y y' : G} (hw : Wild γ) (hy : y⁻¹ * γ * y ∈ F.flat)
    (hy' : y'⁻¹ * γ * y' ∈ F.P) : y⁻¹ * y' ∈ F.P := by
  refine F.unique _ hy.1 hy.2 (hw.conj y) _ ?_
  have e : (y⁻¹ * y')⁻¹ * (y⁻¹ * γ * y) * (y⁻¹ * y') = y'⁻¹ * γ * y' := by group
  rwa [e]

/-- **The level of a cusp.** -/
theorem exists_lev_gate_le {Γ : Subgroup G} (hΓ : Sparse Γ) (hw : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ)
    {B : Set G} (hB : IsCompact B) (c : ℝ) :
    ∃ R, 0 ≤ R ∧ ∀ y ∈ B, F.IsGate Γ c y → ∀ y' ∈ B, F.IsGate Γ c y' → ∀ δ ∈ Γ,
      y⁻¹ * δ * y' ∈ F.P → |F.lev (y⁻¹ * δ * y')| ≤ R := by
  have hfin := hΓ.finite_near hB (F.isCompact_size c)
  obtain ⟨M, hM⟩ := F.exists_lev_le (hB.inv.mul hB)
  have key : ∀ i ∈ {γ | γ ∈ Γ ∧ ∃ y ∈ B, y⁻¹ * γ * y ∈ {g | F.size g ≤ c}} ×ˢ
      {γ | γ ∈ Γ ∧ ∃ y ∈ B, y⁻¹ * γ * y ∈ {g | F.size g ≤ c}}, ∃ R : ℝ,
      i.1 ≠ 1 → i.2 ≠ 1 → ∀ y ∈ B, y⁻¹ * i.1 * y ∈ F.flat → ∀ y' ∈ B, y'⁻¹ * i.2 * y' ∈ F.flat →
        ∀ δ ∈ Γ, y⁻¹ * δ * y' ∈ F.P → |F.lev (y⁻¹ * δ * y')| ≤ R := by
    rintro ⟨γ₁, γ₂⟩ ⟨hγ₁, hγ₂⟩
    by_cases hex : γ₁ ≠ 1 ∧ γ₂ ≠ 1 ∧ ∃ y ∈ B, y⁻¹ * γ₁ * y ∈ F.flat ∧ ∃ y' ∈ B,
        y'⁻¹ * γ₂ * y' ∈ F.flat ∧ ∃ δ ∈ Γ, y⁻¹ * δ * y' ∈ F.P
    · obtain ⟨h1, h2, y₀, hy₀, hf₀, y₀', hy₀', hf₀', δ₀, hδ₀, hP₀⟩ := hex
      have hw₁ := hw γ₁ hγ₁.1 h1
      refine ⟨M + |F.lev (y₀⁻¹ * δ₀ * y₀')| + M, fun _ _ y hy hf y' hy' hf' δ hδ hP => ?_⟩
      have p1 := F.mem_P_of_flat hw₁ hf hf₀.1
      have p2 := F.mem_P_of_flat (hw γ₂ hγ₂.1 h2) hf₀' hf'.1
      have e1 : y₀⁻¹ * (δ * δ₀⁻¹) * y₀ =
          (y⁻¹ * y₀)⁻¹ * (y⁻¹ * δ * y') * (y₀'⁻¹ * y')⁻¹ * (y₀⁻¹ * δ₀ * y₀')⁻¹ := by group
      have p3 : y₀⁻¹ * (δ * δ₀⁻¹) * y₀ ∈ F.P := by
        rw [e1]
        exact F.P.mul_mem (F.P.mul_mem (F.P.mul_mem (F.P.inv_mem p1) hP) (F.P.inv_mem p2))
          (F.P.inv_mem hP₀)
      have p4 := (F.flat_of_flat hΓ hγ₁.1 hw₁ hf₀ (Γ.mul_mem hδ (Γ.inv_mem hδ₀)) p3).2
      have e2 : y⁻¹ * δ * y' = (y⁻¹ * y₀) * (y₀⁻¹ * (δ * δ₀⁻¹) * y₀) * (y₀⁻¹ * δ₀ * y₀') *
          (y₀'⁻¹ * y') := by group
      have b1 := hM _ (Set.mul_mem_mul (Set.inv_mem_inv.2 hy) hy₀) p1
      have b2 := hM _ (Set.mul_mem_mul (Set.inv_mem_inv.2 hy₀') hy') p2
      rw [e2, F.lev_mul _ (F.P.mul_mem (F.P.mul_mem p1 p3) hP₀) _ p2,
        F.lev_mul _ (F.P.mul_mem p1 p3) _ hP₀, F.lev_mul _ p1 _ p3, p4, add_zero]
      exact (abs_add_three _ _ _).trans (add_le_add (add_le_add b1 le_rfl) b2)
    · exact ⟨0, fun h1 h2 y hy hf y' hy' hf' δ hδ hP =>
        absurd ⟨h1, h2, y, hy, hf, y', hy', hf', δ, hδ, hP⟩ hex⟩
  obtain ⟨R, hR0, hR⟩ := exists_forall_le (hfin.prod hfin) (fun i R R' hRR h h1 h2 y hy hf y' hy'
    hf' δ hδ hP => (h h1 h2 y hy hf y' hy' hf' δ hδ hP).trans hRR) key
  refine ⟨R, hR0, fun y hy hgy y' hy' hgy' δ hδ hP => ?_⟩
  obtain ⟨γ₁, a1, a2, a3, a4⟩ := hgy
  obtain ⟨γ₂, b1, b2, b3, b4⟩ := hgy'
  exact hR (γ₁, γ₂) ⟨⟨a1, y, hy, a4⟩, ⟨b1, y', hy', b4⟩⟩ a2 b2 y hy a3 y' hy' b3 δ hδ hP

end CuspFrame

end GroupApproximation.Taut.Cusp
