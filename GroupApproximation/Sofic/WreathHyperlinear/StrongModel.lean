import GroupApproximation.Sofic.HyperlinearRatio
import GroupApproximation.Sofic.WreathHyperlinear.HilbertSchmidt

/-!
# Strong models of a hyperlinear group

`exists_strongModel`: a hyperlinear group has models with `u 1 = 1` in which
the traces of `u_g u_h^*`, for distinct `g` and `h`, are small in absolute
value.  A `HyperlinearModel` only controls their real parts.
-/

namespace GroupApproximation.WreathHyp

open Matrix

/-- **Strong models.**  A hyperlinear group has unitary models with `u 1 = 1`,
small multiplicative defect, and traces `τ(u_g u_h^*)` small in absolute value. -/
theorem exists_strongModel {G : Type*} [Group G] (hG : IsHyperlinear G)
    (F : Finset G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : FiniteModel) (u : G → Matrix Y Y ℂ),
      0 < Fintype.card Y ∧ (∀ g, u g ∈ Matrix.unitaryGroup Y ℂ) ∧ u 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, nrm (u (g * h) - u g * u h) ≤ ε) ∧
      (∀ g ∈ F, ∀ h ∈ F, g ≠ h →
        Complex.normSq (normTrace Y (u g * (u h)ᴴ)) ≤ ε) := by
  classical
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
  have hk0 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hε₀ : 0 < min ((ε / 2) ^ 2 / (2 * ((k : ℝ) + 1))) 1 :=
    lt_min (by positivity) one_pos
  obtain ⟨L⟩ := hG (insert 1 F) _ hε₀
  set ε₀ : ℝ := min ((ε / 2) ^ 2 / (2 * ((k : ℝ) + 1))) 1
  have hε₀1 : ε₀ ≤ 1 := min_le_right _ _
  let M₀ : WeakHyperlinearModel G (insert 1 F) 1 ε₀ :=
    { carrier := L.carrier
      nonempty := L.nonempty
      map := L.map
      isUnitary := L.isUnitary
      multiplicative := L.multiplicative
      separated := fun g hg h hh hne ↦ by
        have h1 := L.separated g hg h hh hne
        linarith }
  have hε₀k : 2 * ((k : ℝ) * ε₀) ≤ (ε / 2) ^ 2 := by
    have h1 : ε₀ ≤ (ε / 2) ^ 2 / (2 * ((k : ℝ) + 1)) := min_le_left _ _
    rw [le_div_iff₀ hk0] at h1
    nlinarith
  let M := M₀.padToNonScalar
  let Z : FiniteModel := tensorModel (doubleModel M.carrier) k
  let w : G → Matrix Z Z ℂ := fun g ↦ tensorPow (conjDouble (M.map g)) k
  have hZ : 0 < Fintype.card Z := by
    show 0 < Fintype.card (tensorModel (doubleModel M.carrier) k)
    rw [card_tensorModel, card_doubleModel]
    exact pow_pos (Nat.mul_pos M.nonempty M.nonempty) k
  haveI : Nonempty Z := Fintype.card_pos_iff.mp hZ
  have hw : ∀ g, w g ∈ Matrix.unitaryGroup Z ℂ := fun g ↦
    tensorPow_mem_unitaryGroup (conjDouble_mem_unitaryGroup (M.isUnitary g)) k
  have hwmul : ∀ g ∈ insert 1 F, ∀ h ∈ insert 1 F,
      nrm (w (g * h) - w g * w h) ≤ ε / 2 := by
    intro g hg h hh
    have hcomb : w g * w h = tensorPow (conjDouble (M.map g * M.map h)) k := by
      show tensorPow (conjDouble (M.map g)) k * tensorPow (conjDouble (M.map h)) k = _
      rw [← tensorPow_mul, ← conjDouble_mul]
    apply nrm_le_of_hsq_le (by linarith)
    have h1 : hsDistSq Z (w (g * h)) (tensorPow (conjDouble (M.map g * M.map h)) k)
        ≤ 2 * ((k : ℝ) * ε₀) :=
      hsDistSq_amplified_le M.carrier (M.isUnitary (g * h))
        (Submonoid.mul_mem _ (M.isUnitary g) (M.isUnitary h)) M.nonempty k
        (M.multiplicative g hg h hh) (by linarith)
    rw [hcomb]
    exact (hsq_sub_eq Z _ _).le.trans (h1.trans hε₀k)
  have hwtr : ∀ g ∈ F, ∀ h ∈ F, g ≠ h →
      Complex.normSq (normTrace Z (w g * (w h)ᴴ)) ≤ ε := by
    intro g hg h hh hne
    have hcomb : w g * (w h)ᴴ = tensorPow (conjDouble (M.map g * (M.map h)ᴴ)) k := by
      show tensorPow (conjDouble (M.map g)) k
        * (tensorPow (conjDouble (M.map h)) k)ᴴ = _
      rw [tensorPow_conjTranspose, ← conjDouble_conjTranspose, ← tensorPow_mul,
        ← conjDouble_mul]
    have htr : normTrace Z (w g * (w h)ᴴ)
        = ((Complex.normSq (normTrace M.carrier (M.map g * (M.map h)ᴴ)) ^ k : ℝ) : ℂ) := by
      rw [hcomb]
      have h1 := normTrace_tensorPow (doubleModel M.carrier)
        (conjDouble (M.map g * (M.map h)ᴴ)) k
      rw [normTrace_conjDouble, ← Complex.ofReal_pow] at h1
      exact h1
    have hns := M.nonScalar g (Finset.mem_insert_of_mem hg) h
      (Finset.mem_insert_of_mem hh) hne
    have hns' : Complex.normSq (normTrace M.carrier (M.map g * (M.map h)ᴴ)) ≤ 3 / 4 := by
      linarith
    have hx0 : 0 ≤ Complex.normSq (normTrace M.carrier (M.map g * (M.map h)ᴴ)) ^ k :=
      pow_nonneg (Complex.normSq_nonneg _) k
    have hx1 : Complex.normSq (normTrace M.carrier (M.map g * (M.map h)ᴴ)) ^ k
        ≤ (3 / 4 : ℝ) ^ k := pow_le_pow_left₀ (Complex.normSq_nonneg _) hns' k
    have hx2 : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [htr, Complex.normSq_ofReal]
    refine (mul_le_mul_of_nonneg_left (hx1.trans hx2) hx0).trans ?_
    rw [mul_one]
    exact hx1.trans hk.le
  have hone : nrm (w 1 - 1) ≤ ε / 2 := by
    have h1 := hwmul 1 (Finset.mem_insert_self 1 F) 1 (Finset.mem_insert_self 1 F)
    have h2 : w (1 * 1) - w 1 * w 1 = -(w 1 * (w 1 - 1)) := by
      rw [one_mul, Matrix.mul_sub, Matrix.mul_one, neg_sub]
    rwa [h2, nrm_neg, nrm_mul_left (hw 1)] at h1
  have hw1s : (w 1)ᴴ ∈ Matrix.unitaryGroup Z ℂ := conjTranspose_mem (hw 1)
  have hones : nrm (1 - (w 1)ᴴ) ≤ ε / 2 := by
    have h1 : (1 : Matrix Z Z ℂ) - (w 1)ᴴ = -(w 1 - 1)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, neg_sub]
    rw [h1, nrm_neg, nrm_conjTranspose]
    exact hone
  refine ⟨Z, fun g ↦ (w 1)ᴴ * w g, hZ, fun g ↦ Submonoid.mul_mem _ hw1s (hw g),
    conjTranspose_mul_of_mem (hw 1), ?_, ?_⟩
  · intro g hg h hh
    have hsplit : (w 1)ᴴ * w (g * h) - (w 1)ᴴ * w g * ((w 1)ᴴ * w h)
        = (w 1)ᴴ * ((w (g * h) - w g * w h) + w g * ((1 - (w 1)ᴴ) * w h)) := by
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc]
      abel
    show nrm ((w 1)ᴴ * w (g * h) - (w 1)ᴴ * w g * ((w 1)ᴴ * w h)) ≤ ε
    rw [hsplit, nrm_mul_left hw1s]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_mul_left (hw g), nrm_mul_right (hw h)]
    have h1 := hwmul g (Finset.mem_insert_of_mem hg) h (Finset.mem_insert_of_mem hh)
    linarith
  · intro g hg h hh hne
    have hcyc : normTrace Z ((w 1)ᴴ * w g * ((w 1)ᴴ * w h)ᴴ)
        = normTrace Z (w g * (w h)ᴴ) := by
      have h1 : Matrix.trace ((w 1)ᴴ * w g * ((w 1)ᴴ * w h)ᴴ)
          = Matrix.trace (w g * (w h)ᴴ) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
          Matrix.mul_assoc, mul_conjTranspose_of_mem (hw 1), Matrix.mul_one]
      rw [normTrace, normTrace, h1]
    show Complex.normSq (normTrace Z ((w 1)ᴴ * w g * ((w 1)ᴴ * w h)ᴴ)) ≤ ε
    rw [hcyc]
    exact hwtr g hg h hh hne

end GroupApproximation.WreathHyp
