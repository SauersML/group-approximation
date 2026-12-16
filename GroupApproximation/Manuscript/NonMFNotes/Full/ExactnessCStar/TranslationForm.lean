import GroupApproximation.Manuscript.NonMFNotes.Full.ExactnessCStar.CoefficientSlice
import GroupApproximation.Analysis.ReducedGroupCStarMFObstruction
import GroupApproximation.Analysis.ReducedGroupCStarSpan
import GroupApproximation.Analysis.CStarTakesakiDense
import GroupApproximation.Analysis.CompressionTraceLocallyFinite

/-!
# Translation forms in `B ⊗ C*_r(G)` and their coefficients

Source: `non_mf_group_notes.tex`, section `sec:Esofic`, paragraph
"Exactness" \cite{KWExact}.  The Kirchberg--Wassermann / Ozawa argument
works with *translation forms* `∑_g b_g ⊗ λ_g`, finitely supported in `g`.

* `translationForm` --- the linear map `(G →₀ B) → B ⊗ C*_r(G)`,
  `f ↦ ∑_g f(g) ⊗ λ_g`;
* `coeffFunctional` --- the coefficient functional `c ↦ ⟪δ_h, c δ₁⟫`, a
  vector functional of the defining representation;
* `sliceLeft_coeffFunctional_translationForm` --- the `h`-th coefficient slice
  of `∑_g f(g) ⊗ λ_g` is `f(h)`;
* `norm_mk_translationForm_apply_le` --- the coefficients of an approximant of
  a kernel element of `q ⊗ id` are almost in the ideal;
* `exists_translationForm_approx` --- translation forms are dense in
  `B ⊗_min C*_r(G)`.
-/

namespace GroupApproximation.Full.NN09c

open GroupApproximation.CStarTensor GroupApproximation.CStarState
open GroupApproximation.ReducedGroupCStarTrace
open scoped TensorProduct InnerProductSpace

universe u v

noncomputable section

set_option linter.unusedSectionVars false

section Estimates

/-- Two factors equal to one can be dropped from an upper bound. -/
theorem le_of_le_unit_mul {a b c d : ℝ} (h : a ≤ b * c * d) (hb : b = 1) (hc : c = 1) :
    a ≤ d := by
  rw [hb, hc, one_mul, one_mul] at h
  exact h

/-- The error left by the choice of the tolerance `ε / (2 (M + 1))`. -/
theorem mul_div_two_mul_lt {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    M * (ε / (2 * (M + 1))) < ε / 2 := by
  have h1 : 0 < 2 * (M + 1) := by linarith
  rw [mul_div_assoc', div_lt_div_iff₀ h1 two_pos]
  nlinarith

/-- The triangle inequality through a middle point. -/
theorem norm_sub_lt_of_le {E : Type*} [SeminormedAddCommGroup E] {z x y : E} {ε r : ℝ}
    (h1 : ‖z - x‖ < ε / 2) (h2 : ‖x - y‖ ≤ r) (h3 : r < ε / 2) : ‖z - y‖ < ε := by
  linarith [norm_sub_le_norm_sub_add_norm_sub z x y]

/-- Changing the second legs of a finite sum of elementary tensors by at most `η` changes
the sum by at most `∑ ‖v i‖ η` in the minimal tensor product. -/
theorem norm_minTensorIn_sum_sub_le {B : Type u} {C : Type v} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra C] [Nontrivial C] {n : ℕ} (v : Fin n → B) (k a : Fin n → C) {η : ℝ}
    (h : ∀ i, ‖k i - a i‖ ≤ η) :
    ‖minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] k i) - minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] a i)‖
      ≤ (∑ i, ‖v i‖) * η := by
  have e : minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] k i) - minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] a i)
      = ∑ i, minTensorIn B C (v i ⊗ₜ[ℂ] (k i - a i)) := by
    have hsub : (∑ i, v i ⊗ₜ[ℂ] k i) - ∑ i, v i ⊗ₜ[ℂ] a i
        = ∑ i, v i ⊗ₜ[ℂ] (k i - a i) := by
      refine Eq.symm ((Finset.sum_congr rfl fun i _ ↦
        TensorProduct.tmul_sub (v i) (k i) (a i)).trans ?_)
      exact Finset.sum_sub_distrib ..
    calc minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] k i) - minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] a i)
        = minTensorIn B C ((∑ i, v i ⊗ₜ[ℂ] k i) - ∑ i, v i ⊗ₜ[ℂ] a i) :=
          (map_sub (minTensorIn B C) _ _).symm
      _ = minTensorIn B C (∑ i, v i ⊗ₜ[ℂ] (k i - a i)) :=
          congrArg (fun x ↦ minTensorIn B C x) hsub
      _ = ∑ i, minTensorIn B C (v i ⊗ₜ[ℂ] (k i - a i)) := map_sum (minTensorIn B C) _ _
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_minTensorIn_tmul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

end Estimates

section Form

variable (G : Type u) [Group G]

local instance decEqTranslationForm : DecidableEq G := Classical.decEq G

variable (B : Type v) [CStarAlgebra B]

/-- The translation form `f ↦ ∑_g f(g) ⊗ λ_g`. -/
def translationForm : (G →₀ B) →ₗ[ℂ] B ⊗[ℂ] ReducedGroupCStar G :=
  Finsupp.lsum ℂ fun g ↦
    (TensorProduct.mk ℂ B (ReducedGroupCStar G)).flip (reducedLeftRegular G g)

theorem translationForm_single (g : G) (b : B) :
    translationForm G B (Finsupp.single g b) = b ⊗ₜ[ℂ] reducedLeftRegular G g := by
  rw [translationForm, Finsupp.lsum_single, LinearMap.flip_apply,
    TensorProduct.mk_apply]

/-- The coefficient functional `c ↦ ⟪δ_h, c δ₁⟫` on `C*_r(G)`. -/
def coeffFunctional (h : G) : ReducedGroupCStar G →ₗ[ℂ] ℂ :=
  vecFunctional (StarRep.ofStarAlgHom (reducedGroupCStarSubalgebra G).subtype)
    (lp.single 2 (1 : G) (1 : ℂ)) (lp.single 2 h (1 : ℂ))

theorem norm_single_one (h : G) : ‖(lp.single 2 h (1 : ℂ) : GroupHilbert G)‖ = 1 := by
  rw [lp.norm_single (by norm_num), norm_one]

theorem coeffFunctional_reducedLeftRegular (g h : G) :
    coeffFunctional G h (reducedLeftRegular G g) = if g = h then 1 else 0 := by
  rw [coeffFunctional, vecFunctional_apply, lp.inner_single_left]
  change ⟪(1 : ℂ), (lp.single 2 (1 : G) (1 : ℂ) : GroupHilbert G) (g⁻¹ * h)⟫_ℂ = _
  rw [lp.single_apply, RCLike.inner_apply', map_one, one_mul]
  by_cases hgh : g = h
  · rw [if_pos hgh, hgh, inv_mul_cancel, Pi.single_eq_same]
  · have hne : g⁻¹ * h ≠ 1 := fun h1 ↦ hgh (inv_mul_eq_one.mp h1)
    rw [if_neg hgh, Pi.single_eq_of_ne hne]

/-- **The coefficient slices of a translation form**: the `h`-th coefficient
slice of `∑_g f(g) ⊗ λ_g` is `f(h)`. -/
theorem sliceLeft_coeffFunctional_translationForm (h : G) (f : G →₀ B) :
    sliceLeft (coeffFunctional G h) (translationForm G B f) = f h := by
  have hlin : (sliceLeft (V := B) (coeffFunctional G h)).comp (translationForm G B)
      = Finsupp.lapply h := by
    refine Finsupp.lhom_ext fun g b ↦ ?_
    rw [LinearMap.comp_apply, translationForm_single, sliceLeft_tmul,
      coeffFunctional_reducedLeftRegular, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hgh : g = h
    · rw [if_pos hgh, if_pos hgh, one_smul]
    · rw [if_neg hgh, if_neg hgh, zero_smul]
  exact LinearMap.congr_fun hlin f

/-- The translation form of a finite double sum of point masses. -/
theorem translationForm_sum_single {n : ℕ} (v : Fin n → B) {m : Fin n → ℕ}
    (c : ∀ i, Fin (m i) → ℂ) (γ : ∀ i, Fin (m i) → G) :
    translationForm G B (∑ i, ∑ j, Finsupp.single (γ i j) (c i j • v i))
      = ∑ i, v i ⊗ₜ[ℂ] ∑ j, c i j • reducedLeftRegular G (γ i j) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [translationForm_single, TensorProduct.smul_tmul]

/-- The slice estimate for a coefficient functional: its two vectors have norm one. -/
theorem norm_mk_sliceLeft_coeffFunctional_le [Nontrivial B] (I : Ideal B) [I.IsTwoSided]
    [IsStarStable I] [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)] (h : G)
    (x : B ⊗[ℂ] ReducedGroupCStar G)
    {z : MinTensorProduct B (ReducedGroupCStar G)} (hz : quotientMinTensorMap I z = 0) :
    ‖Ideal.Quotient.mk I (sliceLeft (coeffFunctional G h) x)‖
      ≤ ‖minTensorIn B (ReducedGroupCStar G) x - z‖ :=
  le_of_le_unit_mul
    (norm_mk_sliceLeft_le I (StarRep.ofStarAlgHom (reducedGroupCStarSubalgebra G).subtype)
      (lp.single 2 (1 : G) (1 : ℂ)) (lp.single 2 h (1 : ℂ)) x hz)
    (norm_single_one G 1) (norm_single_one G h)

/-- **The coefficients of an approximant of a kernel element are almost in the
ideal**: if `(q ⊗ id) z = 0`, then `‖q(f(h))‖ ≤ ‖∑_g f(g) ⊗ λ_g - z‖_min`. -/
theorem norm_mk_translationForm_apply_le [Nontrivial B] (I : Ideal B) [I.IsTwoSided]
    [IsStarStable I] [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)] (f : G →₀ B) (h : G)
    {z : MinTensorProduct B (ReducedGroupCStar G)} (hz : quotientMinTensorMap I z = 0) :
    ‖Ideal.Quotient.mk I (f h)‖
      ≤ ‖minTensorIn B (ReducedGroupCStar G) (translationForm G B f) - z‖ := by
  have h2 := congrArg (fun b : B ↦ ‖Ideal.Quotient.mk I b‖)
    (sliceLeft_coeffFunctional_translationForm G B h f)
  exact h2.symm.trans_le
    (norm_mk_sliceLeft_coeffFunctional_le G B I h (translationForm G B f) hz)

end Form

section Density

variable (G : Type u) [Group G]
variable {B : Type v} [CStarAlgebra B] [Nontrivial B]

/-- **Translation forms are dense in `B ⊗_min C*_r(G)`.** -/
theorem exists_translationForm_approx (z : MinTensorProduct B (ReducedGroupCStar G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : G →₀ B,
      ‖z - minTensorIn B (ReducedGroupCStar G) (translationForm G B f)‖ < ε := by
  obtain ⟨x, hx⟩ := (denseRange_minTensorIn (A := B) (B := ReducedGroupCStar G)).exists_dist_lt
    z (half_pos hε)
  obtain ⟨n, v, k, rfl⟩ := exists_fin_sum_tmul x
  have hM0 : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  have hη : 0 < ε / (2 * ((∑ i, ‖v i‖) + 1)) := div_pos hε (by linarith)
  choose m c γ hk using fun i ↦
    GroupApproximation.Quasidiagonal.exists_reducedTranslationSum_approx (k i) hη
  refine ⟨∑ i, ∑ j, Finsupp.single (γ i j) (c i j • v i), ?_⟩
  rw [translationForm_sum_single G B v c γ]
  exact norm_sub_lt_of_le ((dist_eq_norm z _).symm.trans_lt hx)
    (norm_minTensorIn_sum_sub_le v k (fun i ↦ ∑ j, c i j • reducedLeftRegular G (γ i j))
      fun i ↦ (hk i).le)
    (mul_div_two_mul_lt hM0 hε)

end Density

end

end GroupApproximation.Full.NN09c
