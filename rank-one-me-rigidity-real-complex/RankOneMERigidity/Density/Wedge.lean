/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The pairing of two middle-degree forms

On a space of dimension `k + k` with a basis `e`, the wedge of two complex valued `k`-forms is a
top form. `pair e A B` is `k! k!` times its value on the basis, written as a sum over all
permutations. It is multiplied by `det M` under pullback by `M`, and if `A` and `B` are determinants
of complex functionals `f_i` and `g_i`, it is `k! k!` times the determinant of all of them.
-/

set_option autoImplicit false

@[expose] public section

open Equiv Finset
open scoped ContDiff

namespace RankOneMERigidity.Lib.Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- Complex valued `k`-forms. -/
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) : Type _ :=
  E [⋀^Fin k]→L[ℝ] ℂ

/-- Forms on a finite dimensional space are a finite dimensional space. -/
noncomputable def evalBasis [FiniteDimensional ℝ E] (k : ℕ) :
    Form E k →L[ℝ] ((Fin k → Fin (Module.finrank ℝ E)) → ℂ) :=
  ContinuousLinearMap.pi fun σ => ContinuousAlternatingMap.apply ℝ E ℂ
    fun i => Module.finBasis ℝ E (σ i)

theorem evalBasis_injective [FiniteDimensional ℝ E] :
    Function.Injective (evalBasis (E := E) k) := by
  intro A C h
  refine ContinuousAlternatingMap.toAlternatingMap_injective ?_
  exact (Module.finBasis ℝ E).ext_alternating fun σ _ => congrFun h σ

theorem coe_le_infty (j : ℕ∞) : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top

/-- Pullback of a form by a linear map is smooth in the pair. -/
theorem contDiff_compForm [FiniteDimensional ℝ E] {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : Form E k × (E →L[ℝ] E) => p.1.compContinuousLinearMap p.2 := by
  obtain ⟨S, hS⟩ := (evalBasis (E := E) k).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 evalBasis_injective)
  have h1 : ContDiff ℝ n fun p : Form E k × (E →L[ℝ] E) =>
      evalBasis k (p.1.compContinuousLinearMap p.2) := by
    refine contDiff_pi.2 fun σ => ?_
    set L : Form E k × (E →L[ℝ] E) →L[ℝ] Form E k × (Fin k → E) :=
      (ContinuousLinearMap.fst ℝ (Form E k) (E →L[ℝ] E)).prod (ContinuousLinearMap.pi fun i =>
        (ContinuousLinearMap.apply ℝ E (Module.finBasis ℝ E (σ i))).comp
          (ContinuousLinearMap.snd ℝ (Form E k) (E →L[ℝ] E))) with hL
    have h2 : ContDiff ℝ n fun q : Form E k × (Fin k → E) => q.1 q.2 :=
      contDiff_iff_contDiffAt.2 fun q =>
        (ContinuousAlternatingMap.cpolynomialAt_apply (𝕜 := ℝ) (f := q)).analyticAt.contDiffAt
    exact h2.comp L.contDiff
  have h3 := (LinearMap.toContinuousLinearMap S).contDiff.comp h1
  have h4 : (LinearMap.toContinuousLinearMap S ∘ fun p : Form E k × (E →L[ℝ] E) =>
      evalBasis k (p.1.compContinuousLinearMap p.2)) =
      fun p => p.1.compContinuousLinearMap p.2 := by
    funext p
    exact DFunLike.congr_fun hS (p.1.compContinuousLinearMap p.2)
  rwa [h4] at h3

theorem tendsto_compForm [FiniteDimensional ℝ E] {α : Type*} {l : Filter α} {f : α → Form E k}
    {g : α → E →L[ℝ] E} {A : Form E k} {M : E →L[ℝ] E} (hf : Filter.Tendsto f l (nhds A))
    (hg : Filter.Tendsto g l (nhds M)) :
    Filter.Tendsto (fun x => (f x).compContinuousLinearMap (g x)) l
      (nhds (A.compContinuousLinearMap M)) :=
  ((contDiff_compForm (E := E) (k := k) (n := 0)).continuous.tendsto (A, M)).comp
    (hf.prodMk_nhds hg)

/-- The pairing `∑ σ, sign σ * A (first half) * B (second half)`. -/
noncomputable def pair (e : Module.Basis (Fin (k + k)) ℝ E) (A B : Form E k) : ℂ :=
  ∑ σ : Perm (Fin (k + k)), ((Perm.sign σ : ℤ) : ℂ) *
    (A (fun i => e (σ (Fin.castAdd k i))) * B (fun i => e (σ (Fin.natAdd k i))))

/-- The multilinear map whose alternatization is the pairing. -/
noncomputable def tensorMap (A B : Form E k) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin (k + k) => E) ℂ :=
  (((LinearMap.mul' ℝ ℂ).compMultilinearMap
    (A.toContinuousMultilinearMap.toMultilinearMap.domCoprod
      B.toContinuousMultilinearMap.toMultilinearMap)).domDomCongr finSumFinEquiv)

theorem tensorMap_apply (A B : Form E k) (v : Fin (k + k) → E) :
    tensorMap A B v = A (fun i => v (Fin.castAdd k i)) * B (fun i => v (Fin.natAdd k i)) := by
  rfl

theorem alternatization_apply_pair (e : Module.Basis (Fin (k + k)) ℝ E) (A B : Form E k)
    (v : Fin (k + k) → E) :
    MultilinearMap.alternatization (tensorMap A B) v =
      ∑ σ : Perm (Fin (k + k)), ((Perm.sign σ : ℤ) : ℂ) *
        (A (fun i => v (σ (Fin.castAdd k i))) * B (fun i => v (σ (Fin.natAdd k i)))) := by
  rw [MultilinearMap.alternatization_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, tensorMap_apply, Units.smul_def, zsmul_eq_mul]

theorem pair_eq_alternatization (e : Module.Basis (Fin (k + k)) ℝ E) (A B : Form E k) :
    pair e A B = MultilinearMap.alternatization (tensorMap A B) e := by
  rw [alternatization_apply_pair e]
  rfl

/-- The pairing is multiplied by the determinant under pullback. -/
theorem pair_comp (e : Module.Basis (Fin (k + k)) ℝ E) (A B : Form E k) (M : E →L[ℝ] E) :
    pair e (A.compContinuousLinearMap M) (B.compContinuousLinearMap M) =
      ((LinearMap.det (M : E →ₗ[ℝ] E) : ℝ) : ℂ) * pair e A B := by
  set g := MultilinearMap.alternatization (tensorMap A B) with hg
  have h1 : pair e (A.compContinuousLinearMap M) (B.compContinuousLinearMap M) =
      g (fun i => M (e i)) := by
    rw [hg, alternatization_apply_pair e]
    rfl
  have h2 : ∀ φ : ℂ →ₗ[ℝ] ℝ, φ (g (fun i => M (e i))) =
      LinearMap.det (M : E →ₗ[ℝ] E) * φ (g e) := by
    intro φ
    have h3 := (φ.compAlternatingMap g).eq_smul_basis_det e
    have h4 := congrArg (fun a : E [⋀^Fin (k + k)]→ₗ[ℝ] ℝ => a (fun i => M (e i))) h3
    have h5 : e.det (fun i => M (e i)) = LinearMap.det (M : E →ₗ[ℝ] E) := by
      have := e.det_comp (M : E →ₗ[ℝ] E) e
      rw [e.det_self, mul_one] at this
      exact this
    simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, h5,
      smul_eq_mul] at h4
    rw [h4, mul_comm]
  rw [h1, pair_eq_alternatization e A B]
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul]
    exact h2 Complex.reLm
  · rw [Complex.im_ofReal_mul]
    exact h2 Complex.imLm

/-- The pairing is bounded. -/
theorem norm_pair_le (e : Module.Basis (Fin (k + k)) ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Form E k, ‖pair e A B‖ ≤ C * (‖A‖ * ‖B‖) := by
  refine ⟨∑ σ : Perm (Fin (k + k)), (∏ i, ‖e (σ (Fin.castAdd k i))‖) *
    ∏ i, ‖e (σ (Fin.natAdd k i))‖, sum_nonneg fun σ _ => by positivity, fun A B => ?_⟩
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
  have hs : ‖((Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [norm_mul, hs, one_mul, norm_mul]
  refine (mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

/-- The permutation that exchanges the two halves. -/
def swapHalves (k : ℕ) : Perm (Fin (k + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

theorem swapHalves_castAdd (i : Fin k) : swapHalves k (Fin.castAdd k i) = Fin.natAdd k i := by
  unfold swapHalves
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem swapHalves_natAdd (i : Fin k) : swapHalves k (Fin.natAdd k i) = Fin.castAdd k i := by
  unfold swapHalves
  rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Exchanging the two forms multiplies the pairing by a sign. -/
theorem pair_swap (e : Module.Basis (Fin (k + k)) ℝ E) (A B : Form E k) :
    pair e A B = ((Perm.sign (swapHalves k) : ℤ) : ℂ) * pair e B A := by
  unfold pair
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (swapHalves k)) _ _ fun σ => ?_
  have h : ((Perm.sign (swapHalves k) : ℤ) : ℂ) * ((Perm.sign (swapHalves k) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign (swapHalves k)) with h | h <;> simp [h]
  simp only [Equiv.coe_mulRight, Perm.mul_apply, swapHalves_castAdd, swapHalves_natAdd,
    Perm.sign_mul, Units.val_mul, Int.cast_mul]
  linear_combination (-(((Perm.sign σ : ℤ) : ℂ)) *
    (A (fun i => e (σ (Fin.castAdd k i))) * B (fun i => e (σ (Fin.natAdd k i))))) * h

/-! ### Forms that are determinants of functionals -/

/-- The determinant of `k` complex valued real linear functionals, as an alternating map. -/
noncomputable def detAlt (f : Fin k → E →L[ℝ] ℂ) : E [⋀^Fin k]→ₗ[ℝ] ℂ where
  toFun v := Matrix.det (Matrix.of fun j i => f i (v j))
  map_update_add' := by
    intro inst v i x y
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    have h : ∀ z, (Matrix.of fun j c => f c (Function.update v i z j)) =
        (Matrix.of fun j c => f c (v j)).updateRow i fun c => f c z := by
      intro z
      ext j c
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [Matrix.updateRow_ne hj, Function.update_of_ne hj]
    have hadd : (fun c => f c (x + y)) = (fun c => f c x) + fun c => f c y :=
      funext fun c => map_add (f c) x y
    simp only [h, hadd, Matrix.det_updateRow_add]
  map_update_smul' := by
    intro inst v i a x
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    have h : ∀ z, (Matrix.of fun j c => f c (Function.update v i z j)) =
        (Matrix.of fun j c => f c (v j)).updateRow i fun c => f c z := by
      intro z
      ext j c
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [Matrix.updateRow_ne hj, Function.update_of_ne hj]
    have hsmul : (fun c => f c (a • x)) = (a : ℂ) • fun c => f c x :=
      funext fun c => by rw [map_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    simp only [h, hsmul, Matrix.det_updateRow_smul, Complex.real_smul]
    rfl
  map_eq_zero_of_eq' := fun _ _ _ h hij =>
    Matrix.det_zero_of_row_eq hij (funext fun c => congrArg (f c) h)

theorem detAlt_apply (f : Fin k → E →L[ℝ] ℂ) (v : Fin k → E) :
    detAlt f v = Matrix.det (Matrix.of fun j i => f i (v j)) := rfl

/-- The determinant of `k` complex valued real linear functionals. -/
noncomputable def detForm (f : Fin k → E →L[ℝ] ℂ) : Form E k where
  toAlternatingMap := detAlt f
  cont := by
    have h : Continuous fun v : Fin k → E => Matrix.det (Matrix.of fun j i => f i (v j)) :=
      Continuous.matrix_det (continuous_matrix fun j i =>
        (f i).continuous.comp (continuous_apply j))
    exact h.congr fun v => (detAlt_apply f v).symm

theorem detForm_apply (f : Fin k → E →L[ℝ] ℂ) (v : Fin k → E) :
    detForm f v = Matrix.det (Matrix.of fun j i => f i (v j)) := detAlt_apply f v

/-- The pairing of two determinants is the determinant of all the functionals. -/
theorem pair_detForm (e : Module.Basis (Fin (k + k)) ℝ E) (f g : Fin k → E →L[ℝ] ℂ) :
    pair e (detForm f) (detForm g) = (k.factorial : ℂ) * (k.factorial : ℂ) *
      Matrix.det (Matrix.of fun (a c : Fin (k + k)) => Fin.append f g a (e c)) := by
  set Z := Matrix.of fun (a c : Fin (k + k)) => Fin.append f g a (e c) with hZ
  have hterm : ∀ τ₁ τ₂ : Perm (Fin k),
      ∑ σ : Perm (Fin (k + k)), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ j, f j (e (σ (Fin.castAdd k (τ₁ j))))) *
          ∏ j, g j (e (σ (Fin.natAdd k (τ₂ j))))) =
      ((Perm.sign τ₁ : ℤ) : ℂ) * ((Perm.sign τ₂ : ℤ) : ℂ) * Z.det := by
    intro τ₁ τ₂
    set π : Perm (Fin (k + k)) := finSumFinEquiv.permCongr (Equiv.sumCongr τ₁ τ₂) with hπ
    have hsign : Perm.sign π = Perm.sign τ₁ * Perm.sign τ₂ := by
      rw [hπ, Perm.sign_permCongr, Perm.sign_sumCongr]
    have hprod : ∀ σ : Perm (Fin (k + k)),
        (∏ j, f j (e (σ (Fin.castAdd k (τ₁ j))))) * ∏ j, g j (e (σ (Fin.natAdd k (τ₂ j)))) =
          ∏ a, Z a (σ (π a)) := by
      intro σ
      rw [Fin.prod_univ_add]
      congr 1
      · refine prod_congr rfl fun j _ => ?_
        have h : π (Fin.castAdd k j) = Fin.castAdd k (τ₁ j) := by
          rw [hπ, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
          rfl
        rw [h, hZ, Matrix.of_apply, Fin.append_left]
      · refine prod_congr rfl fun j _ => ?_
        have h : π (Fin.natAdd k j) = Fin.natAdd k (τ₂ j) := by
          rw [hπ, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
          rfl
        rw [h, hZ, Matrix.of_apply, Fin.append_right]
    have hdet : ∑ σ : Perm (Fin (k + k)), ((Perm.sign σ : ℤ) : ℂ) * ∏ a, Z a (σ (π a)) =
        ((Perm.sign π : ℤ) : ℂ) * Z.det := by
      rw [← Matrix.det_transpose, Matrix.det_apply', mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight π) _ _ fun σ => ?_
      have h : ((Perm.sign π : ℤ) : ℂ) * ((Perm.sign π : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
      simp only [Equiv.coe_mulRight, Perm.mul_apply, Perm.sign_mul, Units.val_mul, Int.cast_mul,
        Matrix.transpose_apply]
      linear_combination (-(((Perm.sign σ : ℤ) : ℂ) * ∏ a, Z a (σ (π a)))) * h
    simp only [hprod]
    rw [hdet, hsign, Units.val_mul, Int.cast_mul]
  have hexp : ∀ (h : Fin k → E →L[ℝ] ℂ) (w : Fin k → E),
      detForm h w = ∑ τ : Perm (Fin k), ((Perm.sign τ : ℤ) : ℂ) * ∏ j, h j (w (τ j)) := by
    intro h w
    rw [detForm_apply, Matrix.det_apply']
    rfl
  have hsq : ∀ τ : Perm (Fin k), ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) = 1 := by
    intro τ
    rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> simp [h]
  calc pair e (detForm f) (detForm g)
      = ∑ τ₁ : Perm (Fin k), ∑ τ₂ : Perm (Fin k),
          ((Perm.sign τ₁ : ℤ) : ℂ) * ((Perm.sign τ₂ : ℤ) : ℂ) *
          ∑ σ : Perm (Fin (k + k)), ((Perm.sign σ : ℤ) : ℂ) *
            ((∏ j, f j (e (σ (Fin.castAdd k (τ₁ j))))) *
              ∏ j, g j (e (σ (Fin.natAdd k (τ₂ j))))) := by
        unfold pair
        simp only [hexp, sum_mul_sum]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun τ₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun τ₂ _ => sum_congr rfl fun σ _ => ?_
        ring
    _ = ∑ _τ₁ : Perm (Fin k), ∑ _τ₂ : Perm (Fin k), Z.det := by
        refine sum_congr rfl fun τ₁ _ => sum_congr rfl fun τ₂ _ => ?_
        rw [hterm]
        linear_combination (((Perm.sign τ₂ : ℤ) : ℂ) * ((Perm.sign τ₂ : ℤ) : ℂ) * Z.det) *
          hsq τ₁ + Z.det * hsq τ₂
    _ = (k.factorial : ℂ) * (k.factorial : ℂ) * Z.det := by
        simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

end RankOneMERigidity.Lib.Forms
