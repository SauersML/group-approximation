import GroupApproximation.Sofic.WreathHyperlinear.StrongModel

/-!
# Direct products of hyperlinear groups

A direct product of two groups is hyperlinear if and only if both factors are.  The model of the
product is the Kronecker product of models of the factors in which the traces of `u_g u_h^*`, for
`g ≠ h`, are small in absolute value; such models exist by `WreathHyp.exists_strongModel`.
-/

namespace GroupApproximation

open Matrix WreathHyp
open scoped Kronecker

/-- The normalized trace is multiplicative on Kronecker products. -/
theorem normTrace_kronecker (Y Z : FiniteModel) (A : Matrix Y Y ℂ) (B : Matrix Z Z ℂ) :
    normTrace (asModel (Y × Z)) (A ⊗ₖ B) = normTrace Y A * normTrace Z B := by
  have h : Matrix.trace (A ⊗ₖ B) = Matrix.trace A * Matrix.trace B :=
    Matrix.trace_kronecker A B
  have hc : ((Fintype.card (Y × Z) : ℕ) : ℂ)
      = ((Fintype.card Y : ℕ) : ℂ) * ((Fintype.card Z : ℕ) : ℂ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  show Matrix.trace (A ⊗ₖ B) / ((Fintype.card (Y × Z) : ℕ) : ℂ)
    = Matrix.trace A / ((Fintype.card Y : ℕ) : ℂ) * (Matrix.trace B / ((Fintype.card Z : ℕ) : ℂ))
  rw [h, hc, mul_div_mul_comm]

/-- **Direct products.**  The product of two hyperlinear groups is hyperlinear. -/
theorem isHyperlinear_prod {A B : Type*} [Group A] [Group B] (hA : IsHyperlinear A)
    (hB : IsHyperlinear B) : IsHyperlinear (A × B) := by
  classical
  apply isHyperlinear_of_ratio
  intro F ε hε
  obtain ⟨s, hs, hs2, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ s ≤ ε / 8 :=
    ⟨min (1 / 2) (ε / 8), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Y, u, hY, hu, -, hum, hus⟩ := exists_strongModel hA (F.image Prod.fst) hs
  obtain ⟨Z, v, hZ, hv, -, hvm, hvs⟩ := exists_strongModel hB (F.image Prod.snd) hs
  haveI : Nonempty Y := Fintype.card_pos_iff.mp hY
  haveI : Nonempty Z := Fintype.card_pos_iff.mp hZ
  have hF1 : ∀ g ∈ F, g.1 ∈ F.image Prod.fst := fun g hg ↦ Finset.mem_image_of_mem _ hg
  have hF2 : ∀ g ∈ F, g.2 ∈ F.image Prod.snd := fun g hg ↦ Finset.mem_image_of_mem _ hg
  refine ⟨asModel (Y × Z), fun g ↦ u g.1 ⊗ₖ v g.2, 1 / 2, ?_, by norm_num, by norm_num,
    fun g ↦ kronecker_mem (hu g.1) (hv g.2), ?_, ?_⟩
  · show 0 < Fintype.card (Y × Z)
    rw [Fintype.card_prod]
    exact Nat.mul_pos hY hZ
  · intro g hg h hh
    have hv1 : nrm (v (g.2 * h.2)) = 1 := by
      rw [nrm, hsq_of_mem (hv _), Real.sqrt_one]
    have hu1 : nrm (u g.1 * u h.1) = 1 := by
      rw [nrm, hsq_of_mem (Submonoid.mul_mem _ (hu _) (hu _)), Real.sqrt_one]
    have hsplit : u (g.1 * h.1) ⊗ₖ v (g.2 * h.2) - (u g.1 ⊗ₖ v g.2) * (u h.1 ⊗ₖ v h.2)
        = (u (g.1 * h.1) - u g.1 * u h.1) ⊗ₖ v (g.2 * h.2)
          + (u g.1 * u h.1) ⊗ₖ (v (g.2 * h.2) - v g.2 * v h.2) := by
      rw [← Matrix.mul_kronecker_mul, sub_kron, kron_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    have h1 : nrm (u (g.1 * h.1) ⊗ₖ v (g.2 * h.2)
        - (u g.1 ⊗ₖ v g.2) * (u h.1 ⊗ₖ v h.2)) ≤ 2 * s := by
      rw [hsplit]
      refine (nrm_add_le _ _).trans ?_
      rw [nrm_kronecker, nrm_kronecker, hv1, hu1, mul_one, one_mul]
      have e1 := hum g.1 (hF1 g hg) h.1 (hF1 h hh)
      have e2 := hvm g.2 (hF2 g hg) h.2 (hF2 h hh)
      linarith
    have h2 := pow_le_pow_left₀ (nrm_nonneg _) h1 2
    rw [nrm_sq] at h2
    have h3 : (2 * s) ^ 2 ≤ ε * (1 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 hs.le]
    exact h2.trans h3
  · intro g hg h hh hne
    have h1 : (u g.1 ⊗ₖ v g.2) * (u h.1 ⊗ₖ v h.2)ᴴ
        = (u g.1 * (u h.1)ᴴ) ⊗ₖ (v g.2 * (v h.2)ᴴ) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    show Complex.normSq (normTrace (asModel (Y × Z))
      ((u g.1 ⊗ₖ v g.2) * (u h.1 ⊗ₖ v h.2)ᴴ)) ≤ 1 - 1 / 2
    rw [h1, normTrace_kronecker, Complex.normSq_mul]
    have ha : Complex.normSq (normTrace Y (u g.1 * (u h.1)ᴴ)) ≤ 1 :=
      normSq_normTrace_le_one Y
        (Submonoid.mul_mem _ (hu g.1) (conjTranspose_mem (hu h.1))) hY
    have hb : Complex.normSq (normTrace Z (v g.2 * (v h.2)ᴴ)) ≤ 1 :=
      normSq_normTrace_le_one Z
        (Submonoid.mul_mem _ (hv g.2) (conjTranspose_mem (hv h.2))) hZ
    by_cases h2 : g.1 = h.1
    · have h3 : g.2 ≠ h.2 := fun h4 ↦ hne (Prod.ext h2 h4)
      have e := mul_le_mul ha (hvs g.2 (hF2 g hg) h.2 (hF2 h hh) h3)
        (Complex.normSq_nonneg _) zero_le_one
      linarith
    · have e := mul_le_mul (hus g.1 (hF1 g hg) h.1 (hF1 h hh) h2) hb
        (Complex.normSq_nonneg _) hs.le
      linarith

/-- A direct product of two groups is hyperlinear if and only if both factors are. -/
theorem isHyperlinear_prod_iff {A B : Type*} [Group A] [Group B] :
    IsHyperlinear (A × B) ↔ IsHyperlinear A ∧ IsHyperlinear B :=
  ⟨fun h ↦ ⟨isHyperlinear_of_injective (MonoidHom.inl A B) (fun _ _ e ↦ congrArg Prod.fst e) h,
      isHyperlinear_of_injective (MonoidHom.inr A B) (fun _ _ e ↦ congrArg Prod.snd e) h⟩,
    fun h ↦ isHyperlinear_prod h.1 h.2⟩

end GroupApproximation
