import GroupApproximation.Taut.Cusp.Axis
import GroupApproximation.Taut.Cusp.Thick
import Mathlib.Topology.Order.LeftRightNhds

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The way out of a cusp

Let `Γ` be a discrete subgroup without torsion of a group of rank one, and let `z` be a point where
some element of `Γ` that fixes the point `z P` at infinity is short. Go from `z` along the ray away
from `z P`. At the last point where such an element has a size of at most `c`, no element of `Γ`
other than `1` has a size below `c` (`exists_exit`).

For otherwise a shortest element at this point would commute with a short element that fixes `z P`,
by the file `Small`. Then it fixes `z P` as well, and a little further on the ray it would still be
short.
-/

open Filter Set Topology

namespace GroupApproximation.Taut.Cusp

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem Sparse.finite_conj [IsTopologicalGroup G] {Γ : Subgroup G} (hΓ : Sparse Γ) {C : Set G}
    (hC : IsCompact C) (g : G) : {γ | γ ∈ Γ ∧ g⁻¹ * γ * g ∈ C}.Finite := by
  refine (hΓ ((fun x => g * x * g⁻¹) '' C)
    (hC.image ((continuous_const.mul continuous_id).mul continuous_const))).subset fun γ h => ?_
  refine ⟨h.1, _, h.2, ?_⟩
  change g * (g⁻¹ * γ * g) * g⁻¹ = γ
  group

namespace CuspFrame

variable (F : CuspFrame G)

theorem conj_mul_a (z γ : G) (s : ℝ) :
    (z * F.a s)⁻¹ * γ * (z * F.a s) = F.a (-s) * (z⁻¹ * γ * z) * F.a s := by
  rw [F.a_neg]
  group

theorem conj_mul_a_mem {z γ : G} {s : ℝ} :
    (z * F.a s)⁻¹ * γ * (z * F.a s) ∈ F.P ↔ z⁻¹ * γ * z ∈ F.P := by
  rw [F.conj_mul_a, F.a_neg]
  exact F.conj_mem_P _ (F.a_mem s)

/-- **The way out of a cusp.** -/
theorem exists_exit [IsTopologicalGroup G] {Γ : Subgroup G} (hΓ : Sparse Γ)
    (hw : ∀ γ ∈ Γ, γ ≠ 1 → Wild γ) {z : G} {c : ℝ} (hcε : c ≤ F.ε) {γ₀ : G} (h₀ : γ₀ ∈ Γ)
    (h₁ : γ₀ ≠ 1) (h₂ : z⁻¹ * γ₀ * z ∈ F.P) (h₃ : F.size (z⁻¹ * γ₀ * z) ≤ c)
    (hesc : ∀ γ ∈ Γ, γ ≠ 1 → z⁻¹ * γ * z ∈ F.P →
      Tendsto (fun s => F.size (F.a (-s) * (z⁻¹ * γ * z) * F.a s)) atTop atTop) :
    ∃ s, 0 ≤ s ∧ IsThick Γ {g | F.size g < c} (z * F.a s) ∧ ∃ γ₁ ∈ Γ, γ₁ ≠ 1 ∧
      (z * F.a s)⁻¹ * γ₁ * (z * F.a s) ∈ F.P ∧
        F.size ((z * F.a s)⁻¹ * γ₁ * (z * F.a s)) ≤ c := by
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ → ℝ, ∀ γ s, f γ s = F.size (F.a (-s) * (z⁻¹ * γ * z) * F.a s) :=
    ⟨_, fun _ _ => rfl⟩
  have hfc : ∀ γ, Continuous (f γ) := fun γ => by
    rw [show f γ = fun s => F.size (F.a (-s) * (z⁻¹ * γ * z) * F.a s) from funext (hf γ)]
    exact F.continuous_size.comp (((F.continuous_a.comp continuous_neg).mul continuous_const).mul
      F.continuous_a)
  have hc : 0 ≤ c := (F.size_nonneg _).trans h₃
  obtain ⟨A, hA⟩ : ∃ A : Set G, A = {γ | (γ ∈ Γ ∧ z⁻¹ * γ * z ∈ {g | F.size g ≤ F.grow * c}) ∧
      γ ≠ 1 ∧ z⁻¹ * γ * z ∈ F.P} := ⟨_, rfl⟩
  have hAfin : A.Finite := by
    rw [hA]
    exact (hΓ.finite_conj (F.isCompact_size (F.grow * c)) z).subset fun γ h => h.1
  have hcomp : IsCompact (⋃ γ ∈ A, {s | s ∈ Ici (0 : ℝ) ∧ f γ s ≤ c}) := by
    refine hAfin.isCompact_biUnion fun γ hγ => ?_
    rw [hA] at hγ
    have h4 := (hesc γ hγ.1.1 hγ.2.1 hγ.2.2).eventually_gt_atTop c
    obtain ⟨M, hM⟩ := eventually_atTop.1 h4
    refine (isCompact_Icc (a := (0 : ℝ)) (b := M)).of_isClosed_subset
      (isClosed_Ici.inter (isClosed_le (hfc γ) continuous_const)) fun s hs => ⟨hs.1, ?_⟩
    by_contra h5
    have h6 := hM s (not_le.1 h5).le
    rw [← hf] at h6
    exact absurd hs.2 (not_le.2 h6)
  have h0 : f γ₀ 0 = F.size (z⁻¹ * γ₀ * z) := by
    rw [hf, neg_zero, F.a_zero, one_mul, mul_one]
  obtain ⟨s₀, hs₀, hmax⟩ := hcomp.exists_isGreatest ⟨0, mem_iUnion₂.2
    ⟨γ₀, by rw [hA]; exact ⟨⟨h₀, h₃.trans (le_mul_of_one_le_left hc F.one_le_grow)⟩, h₁, h₂⟩,
      le_refl (0 : ℝ), h0.trans_le h₃⟩⟩
  obtain ⟨γ₁, hγ₁, hs0, hs1⟩ := mem_iUnion₂.1 hs₀
  rw [hA] at hγ₁
  have hs0' : 0 ≤ s₀ := hs0
  have hlast : ∀ γ ∈ Γ, γ ≠ 1 → z⁻¹ * γ * z ∈ F.P → ¬ f γ s₀ < c := fun γ hγ hγ1 hγP hlt => by
    have h4 : ∀ᶠ s in 𝓝[>] s₀, f γ s < c :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hfc γ) continuous_const).mem_nhds hlt)
    obtain ⟨s, hs, hs2⟩ := (h4.and self_mem_nhdsWithin).exists
    have hs3 : s₀ < s := hs2
    have h5 := F.size_le _ hγP s (hs0'.trans hs3.le)
    rw [← hf] at h5
    refine absurd (hmax (mem_iUnion₂.2 ⟨γ, ?_, hs0'.trans hs3.le, hs.le⟩)) (not_le.2 hs3)
    rw [hA]
    exact ⟨⟨hγ, h5.trans (mul_le_mul_of_nonneg_left hs.le (zero_le_one.trans F.one_le_grow))⟩, hγ1,
      hγP⟩
  have hsize : ∀ γ, F.size ((z * F.a s₀)⁻¹ * γ * (z * F.a s₀)) = f γ s₀ := fun γ => by
    rw [F.conj_mul_a, hf]
  have hγ₁P : (z * F.a s₀)⁻¹ * γ₁ * (z * F.a s₀) ∈ F.P := F.conj_mul_a_mem.2 hγ₁.2.2
  refine ⟨s₀, hs0', fun δ hδ hlt => ?_, γ₁, hγ₁.1.1, hγ₁.2.1, hγ₁P, (hsize γ₁).trans_le hs1⟩
  by_contra hδ1
  have hlt' : F.size ((z * F.a s₀)⁻¹ * δ * (z * F.a s₀)) < c := hlt
  obtain ⟨α, hα, hα1, hαδ, hcomm⟩ := F.isSize.exists_shortest
    (hΓ.finite_conj (F.isCompact_size F.ε) (z * F.a s₀)) hδ hδ1 (hlt'.le.trans hcε)
  have h4 := hcomm γ₁ hγ₁.1.1 (((hsize γ₁).trans_le hs1).trans hcε)
  have h5 : (z * F.a s₀)⁻¹ * α * (z * F.a s₀) ∈ F.P := by
    refine F.centre _ hγ₁P ((hw γ₁ hγ₁.1.1 hγ₁.2.1).conj _) _ ?_
    have h6 : ∀ x y : G, (z * F.a s₀)⁻¹ * x * (z * F.a s₀) * ((z * F.a s₀)⁻¹ * y * (z * F.a s₀)) =
        (z * F.a s₀)⁻¹ * (x * y) * (z * F.a s₀) := fun x y => by group
    rw [h6, h6, h4]
  refine hlast α hα hα1 (F.conj_mul_a_mem.1 h5) ?_
  rw [← hsize]
  exact hαδ.trans_lt hlt'

end CuspFrame

end GroupApproximation.Taut.Cusp
