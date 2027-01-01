/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Minors.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Norms of minors in orthonormal frames

Between Euclidean spaces, `minorNorm k A` is bounded by what `A` does to one orthonormal basis of
each `k`-dimensional subspace. Three consequences:

* `minorNorm k A` is the least upper bound of the `k`-minors of `A` in orthonormal frames;
* the minor of the highest order is `|det A|`;
* if `|A x| ≤ a |x|` for all `x` and `|A x| ≤ b |x|` on a hyperplane, then
  `minorNorm (k + 1) A ≤ a * b ^ k`: only one direction is bad.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace
open Module

namespace QuaternionicCayleyMERigidity.Lib.Taut

variable {E E₁ E₂ F W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Hadamard's inequality for the determinant in an orthonormal basis. -/
theorem abs_det_le {k : ℕ} (e : OrthonormalBasis (Fin k) ℝ W) (v : Fin k → W) :
    |e.toBasis.det v| ≤ ∏ i, ‖v i‖ := by
  haveI : Fact (finrank ℝ W = k) := ⟨by simpa using finrank_eq_card_basis e.toBasis⟩
  rw [← e.toBasis.orientation.volumeForm_robust' e v]
  exact e.toBasis.orientation.abs_volumeForm_apply_le v

/-- It is enough to bound `A` on one orthonormal basis of each `k`-dimensional subspace. -/
theorem minorNorm_le_of_frames {k : ℕ} {A : E₁ →L[ℝ] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (V : Submodule ℝ E₁) [FiniteDimensional ℝ V], finrank ℝ V = k →
      ∃ e : OrthonormalBasis (Fin k) ℝ V, ∀ ω : F [⋀^Fin k]→L[ℝ] ℝ,
        |ω fun i => A (e i)| ≤ c * ‖ω‖) :
    minorNorm k A ≤ c := by
  refine minorNorm_le hc fun ω x => ?_
  have hp : 0 ≤ ∏ i, ‖x i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  by_cases hx : LinearIndependent ℝ x
  · haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range x)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    obtain ⟨e, he⟩ := h (Submodule.span ℝ (Set.range x)) (by simpa using finrank_span_eq_card hx)
    obtain ⟨η, hη⟩ : ∃ η : (Submodule.span ℝ (Set.range x)) [⋀^Fin k]→ₗ[ℝ] ℝ,
        ∀ z, η z = ω fun i => A (z i) :=
      ⟨ω.toAlternatingMap.compLinearMap
        ((A : E₁ →ₗ[ℝ] F) ∘ₗ (Submodule.span ℝ (Set.range x)).subtype), fun z => rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin k → Submodule.span ℝ (Set.range x), ∀ i, (y i : E₁) = x i :=
      ⟨fun i => ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩, fun i => rfl⟩
    have h1 : η y = η e * e.toBasis.det y := by
      conv_lhs => rw [η.eq_smul_basis_det e.toBasis]
      rw [AlternatingMap.smul_apply, OrthonormalBasis.coe_toBasis, smul_eq_mul]
    have h2 : |e.toBasis.det y| ≤ ∏ i, ‖x i‖ := by
      refine (abs_det_le e y).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
      rw [← hy i, Submodule.coe_norm]
    have h3 : (fun i => A (x i)) = fun i => A (y i) := funext fun i => by rw [hy i]
    rw [h3, ← hη y, h1, abs_mul]
    refine mul_le_mul ?_ h2 (abs_nonneg _) (mul_nonneg hc (norm_nonneg _))
    rw [hη]
    exact he ω
  · have h0 : ω (fun i => A (x i)) = 0 :=
      (ω.toAlternatingMap.compLinearMap (A : E₁ →ₗ[ℝ] F)).map_linearDependent x hx
    rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) hp

/-- An orthonormal basis with all vectors but the first in the kernel of a given functional. -/
theorem exists_orthonormalBasis_ker [FiniteDimensional ℝ W] {k : ℕ} (hW : finrank ℝ W = k + 1)
    (l : W →ₗ[ℝ] ℝ) : ∃ e : OrthonormalBasis (Fin (k + 1)) ℝ W, ∀ i, i ≠ 0 → l (e i) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p : W, ∀ x, ⟪p, x⟫ = l x :=
    ⟨(InnerProductSpace.toDual ℝ W).symm (LinearMap.toContinuousLinearMap l), fun x => by
      rw [InnerProductSpace.toDual_symm_apply]; rfl⟩
  by_cases hp0 : p = 0
  · refine ⟨(stdOrthonormalBasis ℝ W).reindex (finCongr hW), fun i _ => ?_⟩
    rw [← hp, hp0, inner_zero_left]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp0
    have hv : Orthonormal ℝ
        (({0} : Set (Fin (k + 1))).restrict fun _ : Fin (k + 1) => ‖p‖⁻¹ • p) := by
      refine ⟨fun i => ?_, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
      change ‖‖p‖⁻¹ • p‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hW])
    refine ⟨b, fun i hi => ?_⟩
    have h0 : b 0 = ‖p‖⁻¹ • p := hb 0 rfl
    have h1 : p = ‖p‖ • b 0 := by rw [h0, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [← hp, h1, real_inner_smul_left, b.orthonormal.2 hi.symm, mul_zero]

/-- Only one direction is bad: if `|A x| ≤ a |x|` for all `x`, and `|A x| ≤ b |x|` for all `x` in
the kernel of a functional, then the minors of order `k + 1` are at most `a b ^ k`. -/
theorem minorNorm_succ_le_of_ker {k : ℕ} {A : E₁ →L[ℝ] F} (l : E₁ →ₗ[ℝ] ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∀ x, ‖A x‖ ≤ a * ‖x‖)
    (h2 : ∀ x, l x = 0 → ‖A x‖ ≤ b * ‖x‖) : minorNorm (k + 1) A ≤ a * b ^ k := by
  refine minorNorm_le_of_frames (mul_nonneg ha (pow_nonneg hb k)) fun V _ hV => ?_
  obtain ⟨e, he⟩ := exists_orthonormalBasis_ker hV (l ∘ₗ V.subtype)
  refine ⟨e, fun ω => ?_⟩
  have hn : ∀ i, ‖(e i : E₁)‖ = 1 := fun i => e.orthonormal.1 i
  have h3 : ∀ i, ‖A (e i)‖ ≤ (Fin.cons a fun _ => b : Fin (k + 1) → ℝ) i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (h1 _).trans_eq (by rw [hn, mul_one, Fin.cons_zero])
    · have h4 : ‖A (e j.succ)‖ ≤ b * ‖(e j.succ : E₁)‖ := h2 _ (he _ (Fin.succ_ne_zero j))
      exact h4.trans_eq (by rw [hn, mul_one, Fin.cons_succ])
  refine (ω.le_opNorm_mul_prod_of_le (m := fun i => A (e i)) h3).trans_eq ?_
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The coordinates with respect to an orthonormal family. -/
private noncomputable def coords {k : ℕ} (y : Fin k → E₂) : E₂ →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun z := WithLp.toLp 2 fun i => ⟪y i, z⟫
  map_add' z w := by
    ext i
    simp [inner_add_right]
  map_smul' r z := by
    ext i
    simp [real_inner_smul_right]

private theorem norm_coords_le {k : ℕ} {y : Fin k → E₂} (hy : Orthonormal ℝ y) (z : E₂) :
    ‖coords y z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [EuclideanSpace.norm_sq_eq]
  exact hy.sum_inner_products_le (x := z) (s := Finset.univ)

/-- The minor of a family `v` in the orthonormal frame `y`, as an alternating form in `v`. -/
theorem exists_minorForm {k : ℕ} {y : Fin k → E₂} (hy : Orthonormal ℝ y) :
    ∃ ω : E₂ [⋀^Fin k]→ₗ[ℝ] ℝ, (∀ v, ω v = Matrix.det (Matrix.of fun i j => ⟪y i, v j⟫)) ∧
      ∀ v, |ω v| ≤ 1 * ∏ i, ‖v i‖ := by
  refine ⟨(EuclideanSpace.basisFun (Fin k) ℝ).toBasis.det.compLinearMap (coords y),
    fun v => ?_, fun v => ?_⟩
  · rw [AlternatingMap.compLinearMap_apply, Basis.det_apply]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    rfl
  · rw [one_mul]
    refine (abs_det_le (EuclideanSpace.basisFun (Fin k) ℝ) fun i => coords y (v i)).trans ?_
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    exact norm_coords_le hy (v i)

/-- A form on `k` vectors is bounded by their minor in some orthonormal frame. -/
theorem exists_frame_abs_le {k : ℕ} (v : Fin k → E₂) (hv : LinearIndependent ℝ v) :
    ∃ y : Fin k → E₂, Orthonormal ℝ y ∧ ∀ ω : E₂ [⋀^Fin k]→L[ℝ] ℝ,
      |ω v| ≤ |Matrix.det (Matrix.of fun i j => ⟪y i, v j⟫)| * ‖ω‖ := by
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hd : finrank ℝ (Submodule.span ℝ (Set.range v)) = k := by
    simpa using finrank_span_eq_card hv
  let e : OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ (Set.range v)) :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr hd)
  have hn : ∀ i, ‖(e i : E₂)‖ = 1 := fun i => e.orthonormal.1 i
  refine ⟨fun i => (e i : E₂),
    e.orthonormal.comp_linearIsometry (Submodule.span ℝ (Set.range v)).subtypeₗᵢ, fun ω => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : (Submodule.span ℝ (Set.range v)) [⋀^Fin k]→ₗ[ℝ] ℝ,
      ∀ z, η z = ω fun i => (z i : E₂) :=
    ⟨ω.toAlternatingMap.compLinearMap (Submodule.span ℝ (Set.range v)).subtype, fun z => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin k → Submodule.span ℝ (Set.range v), ∀ i, (w i : E₂) = v i :=
    ⟨fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩, fun i => rfl⟩
  have h1 : η w = η e * e.toBasis.det w := by
    conv_lhs => rw [η.eq_smul_basis_det e.toBasis]
    rw [AlternatingMap.smul_apply, OrthonormalBasis.coe_toBasis, smul_eq_mul]
  have h2 : e.toBasis.det w = Matrix.det (Matrix.of fun i j => ⟪(e i : E₂), v j⟫) := by
    rw [Basis.det_apply]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, hw, Matrix.of_apply]
  have h3 : |η e| ≤ ‖ω‖ := by
    rw [hη]
    refine (ω.le_opNorm _).trans_eq ?_
    simp only [hn, Finset.prod_const_one, mul_one]
  have h4 : ω v = η w := by
    rw [hη]
    exact congrArg ω (funext fun i => (hw i).symm)
  rw [h4, h1, abs_mul, h2, mul_comm]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- A minor of `A` in orthonormal frames is at most `minorNorm k A`. -/
theorem abs_minor_le {k : ℕ} (A : E₁ →L[ℝ] E₂) {x : Fin k → E₁} {y : Fin k → E₂}
    (hx : Orthonormal ℝ x) (hy : Orthonormal ℝ y) :
    |Matrix.det (Matrix.of fun i j => ⟪y i, A (x j)⟫)| ≤ minorNorm k A := by
  obtain ⟨ω, hω, hb⟩ := exists_minorForm hy
  have h := abs_pullback_le_of_card (Fintype.card_fin k) A ω zero_le_one hb x
  rw [hω] at h
  simpa [hx.1] using h

variable (E E₁ E₂)

theorem minorsInFrames : MinorsInFrames E₁ E₂ := by
  intro k A c hc
  refine ⟨fun h x y hx hy => (abs_minor_le A hx hy).trans h, fun h => ?_⟩
  refine minorNorm_le_of_frames hc fun V _ hV => ?_
  let e : OrthonormalBasis (Fin k) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  have he : Orthonormal ℝ fun i => (e i : E₁) := e.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine ⟨e, fun ω => ?_⟩
  by_cases hi : LinearIndependent ℝ fun i => A (e i)
  · obtain ⟨y, hy, hω⟩ := exists_frame_abs_le (fun i => A (e i)) hi
    exact (hω ω).trans (mul_le_mul_of_nonneg_right (h _ y he hy) (norm_nonneg _))
  · have h0 : ω (fun i => A (e i)) = 0 := ω.toAlternatingMap.map_linearDependent _ hi
    rw [h0, abs_zero]
    exact mul_nonneg hc (norm_nonneg _)

theorem topMinor [FiniteDimensional ℝ E] : TopMinor E := by
  intro A
  let b := stdOrthonormalBasis ℝ E
  refine le_antisymm ?_ ?_
  · refine minorNorm_le (abs_nonneg _) fun ω x => ?_
    have h1 : ∀ z, ω z = ω b * b.toBasis.det z := by
      intro z
      have h := congrArg (fun f => f z) (ω.toAlternatingMap.eq_smul_basis_det b.toBasis)
      rw [OrthonormalBasis.coe_toBasis] at h
      exact h
    have h2 : ω (fun i => A (x i)) = LinearMap.det (A : E →ₗ[ℝ] E) * ω x := by
      rw [h1, h1 x]
      have h : b.toBasis.det (fun i => A (x i)) =
          LinearMap.det (A : E →ₗ[ℝ] E) * b.toBasis.det x :=
        b.toBasis.det_comp (A : E →ₗ[ℝ] E) x
      rw [h]
      ring
    rw [h2, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ω.le_opNorm x) (abs_nonneg _)
  · have h := abs_pullback_le_of_card (Fintype.card_fin _) A b.toBasis.det zero_le_one
      (fun z => (abs_det_le b z).trans_eq (one_mul _).symm) b
    have h1 : b.toBasis.det (fun i => A (b i)) = LinearMap.det (A : E →ₗ[ℝ] E) := by
      have h : b.toBasis.det (fun i => A (b i)) =
          LinearMap.det (A : E →ₗ[ℝ] E) * b.toBasis.det b :=
        b.toBasis.det_comp (A : E →ₗ[ℝ] E) b
      have h3 : b.toBasis.det b = 1 := by
        rw [← OrthonormalBasis.coe_toBasis]
        exact b.toBasis.det_self
      rw [h, h3, mul_one]
    rw [h1] at h
    simpa [b.orthonormal.1] using h

end QuaternionicCayleyMERigidity.Lib.Taut
