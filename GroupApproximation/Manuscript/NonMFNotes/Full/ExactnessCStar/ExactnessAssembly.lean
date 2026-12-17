import GroupApproximation.Manuscript.NonMFNotes.Full.ExactnessCStar.ExactnessEstimates

/-!
# Property A implies exactness of the reduced group C⋆-algebra

Source: `non_mf_group_notes.tex`, section `sec:Esofic`, paragraph
"Exactness", last sentence: for a discrete group, exactness of the group
gives exactness of `C*_r(G)` \cite{KWExact}.  This file assembles the
Kirchberg--Wassermann / Ozawa argument from the tensor estimates.

Let `z ∈ B ⊗_min C*_r(G)` with `(q ⊗ id) z = 0`, and `ε > 0`.

1. Approximate `z` within `ε / 8` by a translation form `x₁ = ∑_g f₁(g) ⊗ λ_g`
   with finite support `R = supp f₁`.
2. Take a property-A witness at scale `R` and tolerance
   `τ = ε / (4 (∑ ‖f₁ g‖ + 1))`, with Schur multiplier `Φ` and finite
   difference set `D`.
3. Approximate `z` within `δ = ε / (8 (3 |D| + 3))` by a translation form
   `x₂ = ∑_g f₂(g) ⊗ λ_g`.  Its coefficients are `δ`-close to `I`: write
   `f₂(g) = r_g + j_g` with `‖r_g‖ < 2δ` and `j_g ∈ I`.
4. An approximate unit `e ∈ I` with `‖1 - e‖ ≤ 1` absorbs the finitely many
   `j_g`, `g ∈ D`, up to `δ`; then `x₂ (e ⊗ 1) ∈ I ⊙ C*_r(G)`.
5. `‖z - x₂ (e ⊗ 1)‖ ≤ ‖z - x₂‖ + ‖x₂ ((1 - e) ⊗ 1)‖`, and the second term
   is at most `‖(id ⊗ (J - Φ)) x₂‖ + ‖(id ⊗ Φ)(x₂ ((1 - e) ⊗ 1))‖
   ≤ (ε / 8 + 2 (ε / 8 + δ)) + 3 |D| δ`.

* `exists_idealTensorSpan_near` --- the approximation step;
* `isExactCStar_reducedGroupCStar_of_hasPropertyA` --- **property A implies
  `IsExactCStar (C*_r(G))`**.
-/

namespace GroupApproximation.Full.NN09c

open GroupApproximation.CStarTensor GroupApproximation.ExactnessPermanence
open GroupApproximation.ReducedGroupCStarTrace
open scoped TensorProduct

universe u v

noncomputable section

section Assembly

variable {G : Type u} [Group G]

/-- A tolerance for the property-A witness: some `τ > 0` with `s τ / 2 ≤ ε / 8`.  The proof takes
`τ = ε / (4 (s + 1))`. -/
theorem exists_first_tolerance {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ s * (τ / 2) ≤ ε / 8 := by
  have h : 0 < 4 * (s + 1) := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ε / (4 * (s + 1)) := ⟨_, rfl⟩
  have h0 : 0 < τ := by
    rw [hτ]
    exact div_pos hε h
  have h1 : τ * (4 * (s + 1)) = ε := by
    rw [hτ]
    exact div_mul_cancel₀ ε h.ne'
  exact ⟨τ, h0, by linarith [h0, h1]⟩

/-- The tolerance of the second approximant: `δ = ε / (8 (3 c + 3))`. -/
theorem exists_second_tolerance {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ * (8 * (3 * c + 3)) = ε := by
  have h : 0 < 8 * (3 * c + 3) := by linarith
  exact ⟨ε / (8 * (3 * c + 3)), div_pos hε h, div_mul_cancel₀ ε h.ne'⟩

/-- Step 5, the numbers. -/
theorem add_lt_of_exactness_bounds {a₁ a₂ p q s m c δ ε : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hδε : δ * (8 * (3 * c + 3)) = ε) (h1 : a₁ < ε / 8) (h2 : a₂ < δ) (hp : p ≤ q + s)
    (hq : q ≤ m + 2 * (a₁ + a₂)) (hs : s ≤ c * (3 * δ)) (hm : m ≤ ε / 8) :
    a₂ + p < ε := by
  linarith [mul_nonneg hc hδ.le]

/-- Step 5, the splitting `z - x (e ⊗ 1) = (z - x) + x ((1 - e) ⊗ 1)`. -/
theorem sub_minTensorIn_mul_tmul_one_eq {B C : Type*} [CStarAlgebra B] [Nontrivial B]
    [CStarAlgebra C] [Nontrivial C] (z : MinTensorProduct B C) (x : B ⊗[ℂ] C) (e : B) :
    z - minTensorIn B C (x * (e ⊗ₜ[ℂ] (1 : C)))
      = (z - minTensorIn B C x) + minTensorIn B C (x * ((1 - e) ⊗ₜ[ℂ] (1 : C))) := by
  have hx : x * ((1 - e) ⊗ₜ[ℂ] (1 : C)) = x - x * (e ⊗ₜ[ℂ] (1 : C)) := by
    rw [TensorProduct.sub_tmul, mul_sub, ← Algebra.TensorProduct.one_def, mul_one]
  have h : minTensorIn B C (x * ((1 - e) ⊗ₜ[ℂ] (1 : C)))
      = minTensorIn B C x - minTensorIn B C (x * (e ⊗ₜ[ℂ] (1 : C))) :=
    (congrArg (fun w ↦ minTensorIn B C w) hx).trans (map_sub (minTensorIn B C) _ _)
  rw [h]
  abel

/-- Steps 3 and 4: the coefficients of a translation form near a kernel element are close to
the ideal, and an element of the ideal absorbs finitely many of them. -/
theorem exists_absorbing_element {B : Type v} [CStarAlgebra B] [Nontrivial B] (I : Ideal B)
    [I.IsTwoSided] [IsStarStable I] [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)]
    {z : MinTensorProduct B (ReducedGroupCStar G)} (hz : quotientMinTensorMap I z = 0)
    (f : G →₀ B) {δ : ℝ} (hδ : 0 < δ)
    (hf : ‖z - minTensorIn B (ReducedGroupCStar G) (translationForm G B f)‖ < δ)
    (S : Finset G) :
    ∃ e : B, e ∈ I ∧ ‖(1 : B) - e‖ ≤ 1 ∧ ∀ g ∈ S, ‖f g * (1 - e)‖ ≤ 3 * δ := by
  have hcoef : ∀ g : G, ∃ r : B, f g - r ∈ I ∧ ‖r‖ < 2 * δ := by
    intro g
    have hmk : ‖Ideal.Quotient.mk I (f g)‖ < δ := by
      refine (norm_mk_translationForm_apply_le G B I f g hz).trans_lt ?_
      rw [norm_sub_rev]
      exact hf
    obtain ⟨r, hr, hrn⟩ := quotient_norm_mk_lt I (Ideal.Quotient.mk I (f g)) hδ
    refine ⟨r, Ideal.Quotient.eq.mp hr.symm, ?_⟩
    rw [two_mul]
    exact hrn.trans_le (add_le_add hmk.le le_rfl)
  choose r hrI hrn using hcoef
  obtain ⟨e, heI, he1, heabs⟩ :=
    exists_approxUnit_absorb I S (fun g ↦ f g - r g) (fun g _ ↦ hrI g) hδ
  refine ⟨e, heI, he1, fun g hg ↦ ?_⟩
  have hid : f g * (1 - e) = r g * (1 - e) + ((f g - r g) - (f g - r g) * e) := by
    simp only [mul_sub, sub_mul, mul_one]
    abel
  have h1 : ‖r g * (1 - e)‖ ≤ 2 * δ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he1).trans (hrn g).le)
  have h2 : ‖(f g - r g) - (f g - r g) * e‖ < δ := heabs g hg
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  linarith [h1, h2]

/-- Steps 3 to 5, for a given first approximant `f₁` and a witness at scale `supp f₁`. -/
theorem exists_idealTensorSpan_near_of_witness {B : Type v} [CStarAlgebra B] [Nontrivial B]
    (I : Ideal B) [I.IsTwoSided] [IsStarStable I] [IsClosed (I : Set B)] [Nontrivial (B ⧸ I)]
    {z : MinTensorProduct B (ReducedGroupCStar G)} (hz : quotientMinTensorMap I z = 0)
    {ε τ : ℝ} (hε : 0 < ε) (f₁ : G →₀ B) (W : PropertyAWitness G f₁.support τ)
    (hf₁ : ‖z - minTensorIn B (ReducedGroupCStar G) (translationForm G B f₁)‖ < ε / 8)
    (hS : (∑ g ∈ f₁.support, ‖f₁ g‖) * (τ / 2) ≤ ε / 8) :
    ∃ w ∈ idealTensorSpan (C := ReducedGroupCStar G) I, ‖z - w‖ < ε := by
  have hc : 0 ≤ ((diffSet W).card : ℝ) := Nat.cast_nonneg _
  obtain ⟨δ, hδ, hδε⟩ := exists_second_tolerance hc hε
  obtain ⟨f₂, hf₂⟩ := exists_translationForm_approx G z hδ
  obtain ⟨e, heI, he1, hterm⟩ := exists_absorbing_element I hz f₂ hδ hf₂ (diffSet W)
  refine ⟨minTensorIn B (ReducedGroupCStar G)
      (translationForm G B f₂ * (e ⊗ₜ[ℂ] (1 : ReducedGroupCStar G))),
    minTensorIn_mul_tmul_one_mem I _ heI, ?_⟩
  refine (congrArg norm
    (sub_minTensorIn_mul_tmul_one_eq z (translationForm G B f₂) e)).trans_lt ?_
  refine (norm_add_le _ _).trans_lt ?_
  exact add_lt_of_exactness_bounds hc hδ hδε hf₁ hf₂
    (norm_lTensor_regInclusion_mul_le W (translationForm G B f₂) he1)
    (norm_lTensor_schurDefect_le_of_near W f₁ f₂ (Finset.Subset.refl _) z)
    (norm_lTensor_schurMultiplier_mul_le W f₂ e hterm) hS

/-- **Kernel elements of `q ⊗ id` are approximated by `I ⊙ C*_r(G)`** when `G`
has property A. -/
theorem exists_idealTensorSpan_near (hA : HasPropertyA G) {B : Type v} [CStarAlgebra B]
    [Nontrivial B] (I : Ideal B) [I.IsTwoSided] [IsStarStable I] [IsClosed (I : Set B)]
    [Nontrivial (B ⧸ I)] {z : MinTensorProduct B (ReducedGroupCStar G)}
    (hz : quotientMinTensorMap I z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ idealTensorSpan (C := ReducedGroupCStar G) I, ‖z - w‖ < ε := by
  -- Step 1: a first approximant and the scale `R = supp f₁`.
  obtain ⟨f₁, hf₁⟩ := exists_translationForm_approx G z (div_pos hε (by norm_num : (0 : ℝ) < 8))
  -- Step 2: the property-A witness.
  obtain ⟨τ, hτ, hS⟩ :=
    exists_first_tolerance (Finset.sum_nonneg fun g (_ : g ∈ f₁.support) ↦ norm_nonneg (f₁ g)) hε
  obtain ⟨W⟩ := hA f₁.support τ hτ
  exact exists_idealTensorSpan_near_of_witness I hz hε f₁ W hf₁ hS

/-- **Property A implies exactness of the reduced group C⋆-algebra**
(Kirchberg--Wassermann, Ozawa).  `non_mf_group_notes.tex`, section
`sec:Esofic`, paragraph "Exactness" \cite{KWExact}. -/
theorem isExactCStar_reducedGroupCStar_of_hasPropertyA (hA : HasPropertyA G) :
    IsExactCStar.{v} (ReducedGroupCStar G) := by
  intro B _ _ I _ _ _ _ z hz
  exact Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨w, hw, hzw⟩ := exists_idealTensorSpan_near hA I hz hε
    exact ⟨w, hw, by rw [dist_eq_norm]; exact hzw⟩

end Assembly

end

end GroupApproximation.Full.NN09c
