import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The linear representation of an invariant kernel

Let a group act on a set `Y`, and let `κ` be a map from `Y` to a finite-dimensional space `U` with
a bilinear form `B`, such that `B (κ y) (κ z)` is invariant under the group, and only `0` is
orthogonal to all vectors `κ z`. Then there is a linear representation `ρ` of the group on `U` with
`ρ g (κ y) = κ (g y)` (`exists_rep`). It keeps the form `B` (`rep_form`), and it is continuous if
the maps `g ↦ κ (g y)` are (`continuous_rep`). This is well known.
-/

open Set

namespace GroupApproximation.Taut.Cusp.Kernel

variable {G Y U : Type*} [Group G] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] {op : G → Y → Y} {κ : Y → U} {B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ}

/-- The vectors `κ y` span the space. -/
theorem span_eq_top (h : ∀ u, (∀ z, B u (κ z) = 0) → u = 0) :
    Submodule.span ℝ (range κ) = ⊤ := by
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span ℝ (range κ) := ⟨_, rfl⟩
  rw [← hS]
  have hφ : Function.Injective (S.dualRestrict ∘ₗ B) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine h u fun z => ?_
    have hz : κ z ∈ S := by
      rw [hS]
      exact Submodule.subset_span ⟨z, rfl⟩
    exact LinearMap.congr_fun hu ⟨κ z, hz⟩
  have h1 := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Subspace.dual_finrank_eq] at h1
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le S) h1)

theorem clm_ext (hs : Submodule.span ℝ (range κ) = ⊤) {S T : U →L[ℝ] U}
    (h : ∀ y, S (κ y) = T (κ y)) : S = T :=
  ContinuousLinearMap.coe_injective (LinearMap.ext_on_range hs h)

/-- One group element. -/
theorem exists_linear (hmul : ∀ g h y, op (g * h) y = op g (op h y)) (hone : ∀ y, op 1 y = y)
    (hinv : ∀ g y z, B (κ (op g y)) (κ (op g z)) = B (κ y) (κ z))
    (h : ∀ u, (∀ z, B u (κ z) = 0) → u = 0) (g : G) :
    ∃ T : U →ₗ[ℝ] U, ∀ y, T (κ y) = κ (op g y) := by
  have hs := (span_eq_top h).ge
  obtain ⟨b, hb⟩ : ∃ b, b = Module.Basis.ofSpan hs := ⟨_, rfl⟩
  have hf : ∀ i, ∃ y, κ y = b i := fun i => by
    have h1 := Module.Basis.ofSpan_subset hs
    rw [← hb] at h1
    exact h1 ⟨i, rfl⟩
  choose f hf using hf
  obtain ⟨T, hT⟩ : ∃ T : U →ₗ[ℝ] U, ∀ i, T (b i) = κ (op g (f i)) :=
    ⟨b.constr ℝ fun i => κ (op g (f i)), fun i => b.constr_basis ℝ _ i⟩
  have key : ∀ u z, B (T u) (κ (op g z)) = B u (κ z) := fun u z => by
    have h1 : B.flip (κ (op g z)) ∘ₗ T = B.flip (κ z) := b.ext fun i => by
      change B (T (b i)) (κ (op g z)) = B (b i) (κ z)
      rw [hT, hinv, hf]
    exact LinearMap.congr_fun h1 u
  refine ⟨T, fun y => sub_eq_zero.1 (h _ fun z => ?_)⟩
  have h2 : z = op g (op g⁻¹ z) := by rw [← hmul, mul_inv_cancel, hone]
  rw [h2, map_sub, LinearMap.sub_apply, key, hinv, sub_self]

/-- **The representation.** -/
theorem exists_rep (hmul : ∀ g h y, op (g * h) y = op g (op h y)) (hone : ∀ y, op 1 y = y)
    (hinv : ∀ g y z, B (κ (op g y)) (κ (op g z)) = B (κ y) (κ z))
    (h : ∀ u, (∀ z, B u (κ z) = 0) → u = 0) :
    ∃ ρ : G →* (U →L[ℝ] U), ∀ g y, ρ g (κ y) = κ (op g y) := by
  have hs := span_eq_top h
  choose T hT using exists_linear hmul hone hinv h
  refine ⟨{ toFun := fun g => LinearMap.toContinuousLinearMap (T g)
            map_one' := clm_ext hs fun y => ?_
            map_mul' := fun g h => clm_ext hs fun y => ?_ }, fun g y => hT g y⟩
  · change T 1 (κ y) = κ y
    rw [hT, hone]
  · change T (g * h) (κ y) = T g (T h (κ y))
    rw [hT, hT, hT, hmul]

variable {ρ : G →* (U →L[ℝ] U)}

theorem rep_form (hs : Submodule.span ℝ (range κ) = ⊤) (hρ : ∀ g y, ρ g (κ y) = κ (op g y))
    (hinv : ∀ g y z, B (κ (op g y)) (κ (op g z)) = B (κ y) (κ z)) (g : G) (u v : U) :
    B (ρ g u) (ρ g v) = B u v := by
  have h1 : ∀ y, B (ρ g (κ y)) ∘ₗ (ρ g : U →ₗ[ℝ] U) = B (κ y) := fun y =>
    LinearMap.ext_on_range hs fun z => by
      change B (ρ g (κ y)) (ρ g (κ z)) = B (κ y) (κ z)
      rw [hρ, hρ, hinv]
  have h2 : B.flip (ρ g v) ∘ₗ (ρ g : U →ₗ[ℝ] U) = B.flip v :=
    LinearMap.ext_on_range hs fun y => LinearMap.congr_fun (h1 y) v
  exact LinearMap.congr_fun h2 u

theorem continuous_rep [TopologicalSpace G] (hs : Submodule.span ℝ (range κ) = ⊤)
    (hρ : ∀ g y, ρ g (κ y) = κ (op g y)) (hc : ∀ y, Continuous fun g => κ (op g y)) :
    Continuous ρ := by
  refine continuous_clm_apply.2 fun u => ?_
  have hu : u ∈ Submodule.span ℝ (range κ) := by
    rw [hs]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    simp only [hρ]
    exact hc y
  | zero =>
    simp only [map_zero]
    exact continuous_const
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul t x _ hx =>
    simp only [map_smul]
    exact hx.const_smul t

/-! ### Blocks -/

/-- If the products of `X` with large numbers are bounded, then `X = 0`. -/
theorem eq_zero_of_bounded {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {X : A} {c C : ℝ}
    (hc : 0 < c) (h : ∀ s : ℝ, 0 ≤ s → ‖Real.exp (s * c) • X‖ ≤ C) : X = 0 := by
  by_contra h0
  have hX : 0 < ‖X‖ := norm_pos_iff.2 h0
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0 le_rfl)
  have h1 := h (C / ‖X‖ / c) (by positivity)
  rw [div_mul_cancel₀ _ hc.ne', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (C / ‖X‖)) hX.le
  rw [add_mul, div_mul_cancel₀ _ hX.ne', one_mul] at h2
  linarith

end GroupApproximation.Taut.Cusp.Kernel
