/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JewettKriegerFreeGroups.PingPong

/-!
# `SL₂(ℤ)` on a torus: spectral gap, ergodicity and free points

`SL₂(ℤ)` acts on the torus `(ℝ/ℤ)² × (ℝ/ℤ)²` by automorphisms, on both factors in the same way. The
measure is the Haar probability measure `lam`.

* `gap`: for every measurable set `C` with measure `p`, the number `p (1 - p)` is at most
  `32` times the sum of the measures of `a⁻¹ C ∆ C` and `b⁻¹ C ∆ C`, for the matrices
  `a = (10 33; 3 10)` and `b = (1 0; 3 1)`. These are `gen 1` and `gen 0` from the file `PingPong`.
* `null_or_conull`: the matrix `(10 33; 3 10)` acts ergodically.
* `null_fixed`: a matrix `M ≠ 1` fixes the second factor of almost no point.

The proof of the first two facts uses Fourier coefficients: they turn the action on the torus into
the action of `SL₂(ℤ)` on pairs of integer vectors.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped symmDiff

noncomputable section

namespace JewettKriegerFreeGroups

/-! ### The torus and the action -/

/-- The coordinates of the torus; the second entry is the number of the factor. -/
abbrev Ix := Fin 2 × Fin 2

/-- The torus `(ℝ/ℤ)² × (ℝ/ℤ)²`. -/
abbrev Torus := UnitAddTorus Ix

/-- The Haar probability measure on the torus. -/
def lam : Measure Torus := Measure.pi fun _ => AddCircle.haarAddCircle

instance : IsProbabilityMeasure lam :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _ : Ix => (AddCircle.haarAddCircle : Measure UnitAddCircle)))

instance : Measure.IsAddHaarMeasure lam :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    (Measure.pi fun _ : Ix => (AddCircle.haarAddCircle : Measure UnitAddCircle)))

/-- Statements about all coordinates are four statements. -/
theorem forall_ix {p : Ix → Prop} (h00 : p (0, 0)) (h01 : p (0, 1)) (h10 : p (1, 0))
    (h11 : p (1, 1)) : ∀ i, p i :=
  Prod.forall.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)

/-- The action of a matrix on the torus. -/
def act (M : SL2Z) (z : Torus) : Torus :=
  fun p => M.1 p.1 0 • z (0, p.2) + M.1 p.1 1 • z (1, p.2)

theorem act_one (z : Torus) : act 1 z = z :=
  funext (forall_ix (by simp [act]) (by simp [act])
    (by simp [act]) (by simp [act]))

theorem act_mul (M N : SL2Z) (z : Torus) : act (M * N) z = act M (act N z) := by
  funext p
  simp only [act, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, add_smul,
    smul_add, mul_smul]
  abel

theorem act_inv_act (M : SL2Z) (z : Torus) : act M⁻¹ (act M z) = z := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem act_act_inv (M : SL2Z) (z : Torus) : act M (act M⁻¹ z) = z := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- Multiples of coordinates are continuous. -/
theorem continuous_smul_coord (k : ℤ) (i : Ix) : Continuous fun z : Torus => k • z i := by
  have h : Continuous fun z : Torus => z i := continuous_apply i
  exact h.zsmul k

theorem continuous_act (M : SL2Z) : Continuous (act M) :=
  continuous_pi fun p => (continuous_smul_coord (M.1 p.1 0) (0, p.2)).add
    (continuous_smul_coord (M.1 p.1 1) (1, p.2))

theorem measurable_act (M : SL2Z) : Measurable (act M) := (continuous_act M).measurable

/-- A matrix acts by an automorphism of the group. -/
def actHom (M : SL2Z) : Torus →+ Torus where
  toFun := act M
  map_zero' := by
    funext p
    simp [act]
  map_add' z w := by
    funext p
    change act M (z + w) p = act M z p + act M w p
    simp only [act, Pi.add_apply, smul_add]
    abel

/-- The Haar measure is invariant. -/
theorem measurePreserving_act (M : SL2Z) : MeasurePreserving (act M) lam lam :=
  AddMonoidHom.measurePreserving (f := actHom M) (continuous_act M)
    (fun z => ⟨act M⁻¹ z, act_act_inv M z⟩) rfl

/-- The action of a matrix as a measurable equivalence. -/
def actEquiv (M : SL2Z) : Torus ≃ᵐ Torus where
  toFun := act M
  invFun := act M⁻¹
  left_inv := act_inv_act M
  right_inv := act_act_inv M
  measurable_toFun := measurable_act M
  measurable_invFun := measurable_act M⁻¹

/-! ### The dual action on characters -/

/-- The transpose of a matrix acts on the characters. -/
def dual (M : SL2Z) (n : Ix → ℤ) : Ix → ℤ :=
  fun p => M.1 0 p.1 * n (0, p.2) + M.1 1 p.1 * n (1, p.2)

theorem dual_one (n : Ix → ℤ) : dual 1 n = n :=
  funext (forall_ix (by simp [dual]) (by simp [dual])
    (by simp [dual]) (by simp [dual]))

theorem dual_mul (M N : SL2Z) (n : Ix → ℤ) : dual (M * N) n = dual N (dual M n) := by
  funext p
  simp only [dual, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem dual_neg (M : SL2Z) (n : Ix → ℤ) : dual M (-n) = -dual M n := by
  funext p
  simp only [dual, Pi.neg_apply]
  ring

theorem dual_inv_dual (M : SL2Z) (n : Ix → ℤ) : dual M⁻¹ (dual M n) = n := by
  rw [← dual_mul, mul_inv_cancel, dual_one]

theorem dual_dual_inv (M : SL2Z) (n : Ix → ℤ) : dual M (dual M⁻¹ n) = n := by
  rw [← dual_mul, inv_mul_cancel, dual_one]

/-- The dual action as a permutation. -/
def dualPerm (M : SL2Z) : Equiv.Perm (Ix → ℤ) :=
  ⟨dual M, dual M⁻¹, dual_inv_dual M, dual_dual_inv M⟩

theorem fourier_smul_add_smul (k p q : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier k (p • x + q • y) =
      AddCircle.fourier (p * k) x * AddCircle.fourier (q * k) y := by
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, AddCircle.fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, smul_smul, smul_smul, mul_comm k p, mul_comm k q]

theorem mFourier_eq (n : Ix → ℤ) (x : Torus) : mFourier n x =
    (AddCircle.fourier (n (0, 0)) (x (0, 0)) * AddCircle.fourier (n (0, 1)) (x (0, 1))) *
      (AddCircle.fourier (n (1, 0)) (x (1, 0)) * AddCircle.fourier (n (1, 1)) (x (1, 1))) := by
  change ∏ i : Ix, AddCircle.fourier (n i) (x i) = _
  rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]

/-- A character composed with the action of a matrix is a character. -/
theorem mFourier_act (M : SL2Z) (n : Ix → ℤ) (z : Torus) :
    mFourier n (act M z) = mFourier (dual M n) z := by
  rw [mFourier_eq, mFourier_eq]
  simp only [act, dual, fourier_smul_add_smul, AddCircle.fourier_add]
  ring

/-! ### Fourier coefficients -/

/-- The Fourier coefficients of a function on the torus. -/
def coef (f : Torus → ℂ) (n : Ix → ℤ) : ℂ := ∫ t, mFourier (-n) t * f t ∂lam

/-- **Parseval's identity**, from Mathlib. -/
theorem hasSum_sq_coef {f : Torus → ℂ} (hf : MemLp f 2 lam) :
    HasSum (fun n => ‖coef f n‖ ^ 2) (∫ t, ‖f t‖ ^ 2 ∂lam) := by
  have e := hf.coeFn_toLp
  have h : HasSum (fun n => ‖mFourierCoeff (⇑(hf.toLp f)) n‖ ^ 2)
      (∫ t, ‖(hf.toLp f) t‖ ^ 2 ∂lam) := hasSum_sq_mFourierCoeff (hf.toLp f)
  have h1 : ∀ n, mFourierCoeff (⇑(hf.toLp f)) n = coef f n := by
    intro n
    change ∫ t, mFourier (-n) t * (hf.toLp f) t ∂lam = ∫ t, mFourier (-n) t * f t ∂lam
    exact integral_congr_ae (e.mono fun _ ht => by simp only [ht])
  have h2 : ∫ t, ‖(hf.toLp f) t‖ ^ 2 ∂lam = ∫ t, ‖f t‖ ^ 2 ∂lam :=
    integral_congr_ae (e.mono fun _ ht => by simp only [ht])
  simp only [h1] at h
  rw [h2] at h
  exact h

theorem coef_sub {f g : Torus → ℂ} (hf : Integrable f lam) (hg : Integrable g lam) (n : Ix → ℤ) :
    coef (fun t => f t - g t) n = coef f n - coef g n := by
  have i : ∀ {h : Torus → ℂ}, Integrable h lam →
      Integrable (fun t => mFourier (-n) t * h t) lam := fun hh =>
    hh.bdd_mul (c := 1) (mFourier (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun t => ((mFourier (-n)).norm_coe_le_norm t).trans mFourier_norm.le)
  unfold coef
  rw [← integral_sub (i hf) (i hg)]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_sub _ _ _)

/-- The coefficients of a function composed with the action of a matrix. -/
theorem coef_act (f : Torus → ℂ) (M : SL2Z) (n : Ix → ℤ) :
    coef (fun t => f (act M t)) n = coef f (dual M⁻¹ n) := by
  have h : ∫ t, mFourier (-dual M⁻¹ n) (act M t) * f (act M t) ∂lam =
      ∫ s, mFourier (-dual M⁻¹ n) s * f s ∂lam :=
    (measurePreserving_act M).integral_comp (actEquiv M).measurableEmbedding
      fun s => mFourier (-dual M⁻¹ n) s * f s
  unfold coef
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change mFourier (-n) t * f (act M t) = mFourier (-dual M⁻¹ n) (act M t) * f (act M t)
  rw [mFourier_act, dual_neg, dual_dual_inv]

/-! ### The coefficients of a set -/

/-- The indicator function of a set. -/
def ind (C : Set Torus) : Torus → ℝ := C.indicator fun _ => 1

theorem ind_eq (C : Set Torus) (t : Torus) : ind C t = 0 ∨ ind C t = 1 := by
  by_cases h : t ∈ C
  · exact Or.inr (Set.indicator_of_mem h _)
  · exact Or.inl (Set.indicator_of_notMem h _)

theorem measurable_ind {C : Set Torus} (hC : MeasurableSet C) : Measurable (ind C) :=
  measurable_const.indicator hC

theorem integral_ind {C : Set Torus} (hC : MeasurableSet C) :
    ∫ t, ind C t ∂lam = lam.real C := by
  unfold ind
  rw [integral_indicator_const _ hC, smul_eq_mul, mul_one]

theorem integrable_ind {C : Set Torus} (hC : MeasurableSet C) : Integrable (ind C) lam := by
  refine Integrable.of_bound (measurable_ind hC).aestronglyMeasurable 1 (ae_of_all _ fun t => ?_)
  rcases ind_eq C t with h | h <;> simp [h]

/-- The indicator function of a set minus its integral. -/
def cent (C : Set Torus) (t : Torus) : ℂ := ((ind C t - lam.real C : ℝ) : ℂ)

theorem measurable_cent {C : Set Torus} (hC : MeasurableSet C) : Measurable (cent C) :=
  Complex.measurable_ofReal.comp ((measurable_ind hC).sub measurable_const)

theorem norm_cent_le (C : Set Torus) (t : Torus) : ‖cent C t‖ ≤ 1 := by
  have h0 : 0 ≤ lam.real C := measureReal_nonneg
  have h1 : lam.real C ≤ 1 := measureReal_le_one
  unfold cent
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  rcases ind_eq C t with h | h <;> rw [h] <;> constructor <;> linarith

theorem memLp_cent {C : Set Torus} (hC : MeasurableSet C) : MemLp (cent C) 2 lam :=
  MemLp.of_bound (measurable_cent hC).aestronglyMeasurable 1 (ae_of_all _ (norm_cent_le C))

theorem integrable_cent {C : Set Torus} (hC : MeasurableSet C) : Integrable (cent C) lam :=
  Integrable.of_bound (measurable_cent hC).aestronglyMeasurable 1 (ae_of_all _ (norm_cent_le C))

theorem norm_cent_sub_sq (C : Set Torus) (s t : Torus) :
    ‖cent C s - cent C t‖ ^ 2 = (ind C s - ind C t) ^ 2 := by
  have h : cent C s - cent C t = ((ind C s - ind C t : ℝ) : ℂ) := by
    unfold cent
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Coefficients of a set.** For every measurable set `C` of measure `p` there is a square
summable family `c` with `c 0 = 0` and `∑ |c|² = p (1 - p)`, such that the mean square change of
`c` under the dual action of a matrix is the measure of a symmetric difference. -/
theorem exists_coefficients {C : Set Torus} (hC : MeasurableSet C) : ∃ c : (Ix → ℤ) → ℂ, c 0 = 0 ∧
    HasSum (fun n => ‖c n‖ ^ 2) (lam.real C * (1 - lam.real C)) ∧
    ∀ M, HasSum (fun n => ‖c (dual M n) - c n‖ ^ 2) (lam.real ((act M⁻¹ ⁻¹' C) ∆ C)) := by
  refine ⟨coef (cent C), ?_, ?_, fun M => ?_⟩
  · have h1 : coef (cent C) 0 = ∫ t, cent C t ∂lam := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change mFourier (-0) t * cent C t = cent C t
      rw [neg_zero, mFourier_zero, one_apply, one_mul]
    rw [h1]
    unfold cent
    rw [integral_complex_ofReal, integral_sub (integrable_ind hC) (integrable_const _),
      integral_ind hC, integral_const, probReal_univ, one_smul, sub_self, Complex.ofReal_zero]
  · have h := hasSum_sq_coef (memLp_cent hC)
    have e : ∫ t, ‖cent C t‖ ^ 2 ∂lam = lam.real C * (1 - lam.real C) := by
      have e1 : ∫ t, ‖cent C t‖ ^ 2 ∂lam =
          ∫ t, ((1 - 2 * lam.real C) * ind C t + lam.real C ^ 2) ∂lam := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        change ‖cent C t‖ ^ 2 = (1 - 2 * lam.real C) * ind C t + lam.real C ^ 2
        unfold cent
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        rcases ind_eq C t with h | h <;> rw [h] <;> ring
      rw [e1, integral_add ((integrable_ind hC).const_mul _) (integrable_const _),
        integral_const_mul, integral_ind hC, integral_const, probReal_univ, one_smul]
      ring
    rw [e] at h
    exact h
  · have hi : Integrable (fun t => cent C (act M⁻¹ t)) lam :=
      (measurePreserving_act M⁻¹).integrable_comp_of_integrable (integrable_cent hC)
    have hd : ∀ n, coef (cent C) (dual M n) - coef (cent C) n =
        coef (fun t => cent C (act M⁻¹ t) - cent C t) n := by
      intro n
      rw [coef_sub hi (integrable_cent hC), coef_act, inv_inv]
    have hL : MemLp (fun t => cent C (act M⁻¹ t) - cent C t) 2 lam := by
      refine MemLp.of_bound (((measurable_cent hC).comp (measurable_act M⁻¹)).sub
        (measurable_cent hC)).aestronglyMeasurable 2 (ae_of_all _ fun t => ?_)
      have h1 := norm_sub_le (cent C (act M⁻¹ t)) (cent C t)
      have h2 := norm_cent_le C (act M⁻¹ t)
      have h3 := norm_cent_le C t
      linarith
    have h := hasSum_sq_coef hL
    have hm : MeasurableSet ((act M⁻¹ ⁻¹' C) ∆ C) := (measurable_act M⁻¹ hC).symmDiff hC
    have e : ∫ t, ‖cent C (act M⁻¹ t) - cent C t‖ ^ 2 ∂lam =
        lam.real ((act M⁻¹ ⁻¹' C) ∆ C) := by
      rw [← integral_ind hm]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change ‖cent C (act M⁻¹ t) - cent C t‖ ^ 2 = ind ((act M⁻¹ ⁻¹' C) ∆ C) t
      rw [norm_cent_sub_sq]
      by_cases h1 : act M⁻¹ t ∈ C <;> by_cases h2 : t ∈ C <;>
        simp [ind, Set.mem_symmDiff, h1, h2]
    rw [e] at h
    simp only [hd]
    exact h

/-- A set changes as much under a matrix as under its inverse. -/
theorem change_inv (M : SL2Z) {C : Set Torus} (hC : MeasurableSet C) :
    lam.real ((act M⁻¹ ⁻¹' C) ∆ C) = lam.real ((act M ⁻¹' C) ∆ C) := by
  have hm : MeasurableSet ((act M⁻¹ ⁻¹' C) ∆ C) := (measurable_act M⁻¹ hC).symmDiff hC
  rw [← (measurePreserving_act M).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext t
  simp only [Set.mem_preimage, Set.mem_symmDiff, act_inv_act]
  exact or_comm

/-! ### The spectral gap -/

/-- Pairs of integer vectors for which the first nonzero vector of the pair has coordinates of the
same sign. -/
def InP (x y x' y' : ℤ) : Prop :=
  ((x ≠ 0 ∨ y ≠ 0) ∧ ((0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0))) ∨
    ((x = 0 ∧ y = 0) ∧ (x' ≠ 0 ∨ y' ≠ 0) ∧ ((0 ≤ x' ∧ 0 ≤ y') ∨ (x' ≤ 0 ∧ y' ≤ 0)))

/-- Pairs of integer vectors for which the first nonzero vector of the pair has coordinates of
opposite signs. -/
def InQ (x y x' y' : ℤ) : Prop :=
  ((x ≠ 0 ∨ y ≠ 0) ∧ ((0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y))) ∨
    ((x = 0 ∧ y = 0) ∧ (x' ≠ 0 ∨ y' ≠ 0) ∧ ((0 ≤ x' ∧ y' ≤ 0) ∨ (x' ≤ 0 ∧ 0 ≤ y')))

/-- The characters in the cone `P`. -/
def coneP : Set (Ix → ℤ) := {n | InP (n (0, 0)) (n (1, 0)) (n (0, 1)) (n (1, 1))}

/-- The characters in the cone `Q`. -/
def coneQ : Set (Ix → ℤ) := {n | InQ (n (0, 0)) (n (1, 0)) (n (0, 1)) (n (1, 1))}

theorem mem_coneP (n : Ix → ℤ) :
    n ∈ coneP ↔ InP (n (0, 0)) (n (1, 0)) (n (0, 1)) (n (1, 1)) := Iff.rfl

theorem mem_coneQ (n : Ix → ℤ) :
    n ∈ coneQ ↔ InQ (n (0, 0)) (n (1, 0)) (n (0, 1)) (n (1, 1)) := Iff.rfl

theorem dual_matU (n : Ix → ℤ) (c : Fin 2) :
    dual matU n (0, c) = n (0, c) ∧ dual matU n (1, c) = 3 * n (0, c) + n (1, c) := by
  simp [dual, matU]

theorem dual_matV (n : Ix → ℤ) (c : Fin 2) :
    dual matV n (0, c) = n (0, c) + 3 * n (1, c) ∧ dual matV n (1, c) = n (1, c) := by
  simp [dual, matV]

/-- The matrix `(1 0; 3 1)` acts on the characters. -/
theorem dual_gen_zero (n : Ix → ℤ) (c : Fin 2) :
    dual (gen 0) n (0, c) = n (0, c) + 3 * n (1, c) ∧ dual (gen 0) n (1, c) = n (1, c) := by
  rw [gen_zero]
  exact dual_matV n c

/-- The matrix `(10 33; 3 10)` acts on the characters. -/
theorem dual_gen_one (n : Ix → ℤ) (c : Fin 2) :
    dual (gen 1) n (0, c) = 10 * n (0, c) + 3 * n (1, c) ∧
      dual (gen 1) n (1, c) = 33 * n (0, c) + 10 * n (1, c) := by
  have h : dual (gen 1) n = dual matU (dual matV (dual matU n)) := by
    rw [gen_one, dual_mul, dual_mul]
  have h1 := dual_matU n c
  have h2 := dual_matV (dual matU n) c
  have h3 := dual_matU (dual matV (dual matU n)) c
  rw [h, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2]
  constructor <;> ring

/-- **The spectral gap.** If a set of measure `p` is almost invariant under `(10 33; 3 10)` and
`(1 0; 3 1)`, then `p (1 - p)` is small. -/
theorem gap {C : Set Torus} (hC : MeasurableSet C) : lam.real C * (1 - lam.real C) ≤
    32 * (lam.real ((act (gen 1) ⁻¹' C) ∆ C) + lam.real ((act (gen 0) ⁻¹' C) ∆ C)) := by
  obtain ⟨c, hc0, hc, hM⟩ := exists_coefficients hC
  have hu : ∑' n, ‖c (dualPerm (gen 1) n) - c n‖ ^ 2 = lam.real ((act (gen 1) ⁻¹' C) ∆ C) :=
    (hM (gen 1)).tsum_eq.trans (change_inv (gen 1) hC)
  have hv : ∑' n, ‖c (dualPerm (gen 0) n) - c n‖ ^ 2 = lam.real ((act (gen 0) ⁻¹' C) ∆ C) :=
    (hM (gen 0)).tsum_eq.trans (change_inv (gen 0) hC)
  rw [← hc.tsum_eq, ← hu, ← hv]
  refine tsum_le_of_pingPong hc.summable (dualPerm (gen 1)) (dualPerm (gen 0)) coneP coneQ
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n hn
    have h1 : ¬(n (0, 0) = 0 ∧ n (0, 1) = 0 ∧ n (1, 0) = 0 ∧ n (1, 1) = 0) := by
      rintro ⟨h00, h01, h10, h11⟩
      have h2 : n = 0 := funext (forall_ix h00 h01 h10 h11)
      apply hn
      rw [h2]
      exact hc0
    rw [mem_coneP, mem_coneQ]
    unfold InP InQ
    omega
  · intro n hn
    have h0 := dual_gen_one n 0
    have h1 := dual_gen_one n 1
    change dual (gen 1) n ∈ coneP
    rw [mem_coneP] at hn ⊢
    unfold InP at hn ⊢
    omega
  · intro n hn
    have h0 := dual_gen_zero n 0
    have h1 := dual_gen_zero n 1
    change dual (gen 0) n ∈ coneP
    rw [mem_coneP] at hn ⊢
    unfold InP at hn ⊢
    omega
  · intro n hn m hm hnm
    have h0 := dual_gen_one n 0
    have h1 := dual_gen_one n 1
    have h2 := dual_gen_zero m 0
    have h3 := dual_gen_zero m 1
    have h : dual (gen 1) n = dual (gen 0) m := hnm
    rw [h] at h0 h1
    rw [mem_coneP] at hn hm
    unfold InP at hn hm
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ := (dualPerm (gen 1)).surjective n
    rw [Equiv.symm_apply_apply]
    have h0 := dual_gen_one m 0
    have h1 := dual_gen_one m 1
    have hn' : dual (gen 1) m ∈ coneQ := hn
    rw [mem_coneQ] at hn' ⊢
    unfold InQ at hn' ⊢
    omega
  · intro n hn
    obtain ⟨m, rfl⟩ := (dualPerm (gen 0)).surjective n
    rw [Equiv.symm_apply_apply]
    have h0 := dual_gen_zero m 0
    have h1 := dual_gen_zero m 1
    have hn' : dual (gen 0) m ∈ coneQ := hn
    rw [mem_coneQ] at hn' ⊢
    unfold InQ at hn' ⊢
    omega
  · intro n hn m hm hnm
    obtain ⟨k, rfl⟩ := (dualPerm (gen 1)).surjective n
    obtain ⟨l, rfl⟩ := (dualPerm (gen 0)).surjective m
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hnm
    subst hnm
    have h0 := dual_gen_one k 0
    have h1 := dual_gen_one k 1
    have h2 := dual_gen_zero k 0
    have h3 := dual_gen_zero k 1
    have hn' : dual (gen 1) k ∈ coneQ := hn
    have hm' : dual (gen 0) k ∈ coneQ := hm
    rw [mem_coneQ] at hn' hm'
    unfold InQ at hn' hm'
    omega

/-! ### An ergodic matrix -/

/-- For the transpose `A` of `(10 33; 3 10)` the sum of `A²` and the identity is `20 A`. So the
square of the length is strictly convex along the orbits of `A`. -/
theorem convex_aux (x y : ℤ) : 3 * ((10 * x + 3 * y) ^ 2 + (33 * x + 10 * y) ^ 2) ≤
    (10 * (10 * x + 3 * y) + 3 * (33 * x + 10 * y)) ^ 2 +
      (33 * (10 * x + 3 * y) + 10 * (33 * x + 10 * y)) ^ 2 + (x ^ 2 + y ^ 2) := by
  have e : (10 * (10 * x + 3 * y) + 3 * (33 * x + 10 * y)) ^ 2 +
      (33 * (10 * x + 3 * y) + 10 * (33 * x + 10 * y)) ^ 2 + (x ^ 2 + y ^ 2) =
      3 * ((10 * x + 3 * y) ^ 2 + (33 * x + 10 * y) ^ 2) +
        (2 * (x - 10 * (10 * x + 3 * y)) ^ 2 + 2 * (y - 10 * (33 * x + 10 * y)) ^ 2 +
          197 * (10 * x + 3 * y) ^ 2 + 197 * (33 * x + 10 * y) ^ 2) := by ring
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

/-- **The matrix `(10 33; 3 10)` acts ergodically.** -/
theorem null_or_conull {C : Set Torus} (hC : MeasurableSet C)
    (h : lam ((act (gen 1) ⁻¹' C) ∆ C) = 0) : lam C = 0 ∨ lam Cᶜ = 0 := by
  obtain ⟨c, hc0, hc, hM⟩ := exists_coefficients hC
  have h1 := hM (gen 1)
  rw [change_inv (gen 1) hC, measureReal_def, h, ENNReal.toReal_zero] at h1
  have hinv : ∀ n, c (dualPerm (gen 1) n) = c n := by
    intro n
    have h2 := le_hasSum h1 n fun _ _ => sq_nonneg _
    have h3 : ‖c (dual (gen 1) n) - c n‖ = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  have hzero : ∀ n, c n = 0 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0]
    refine eq_zero_of_invariant hc.summable (dualPerm (gen 1)) hinv
      (fun n => n (0, 0) ^ 2 + n (1, 0) ^ 2 + n (0, 1) ^ 2 + n (1, 1) ^ 2) (fun k => ?_) ?_
    · obtain ⟨m, rfl⟩ := (dualPerm (gen 1)).surjective k
      rw [Equiv.symm_apply_apply]
      change 3 * (dual (gen 1) m (0, 0) ^ 2 + dual (gen 1) m (1, 0) ^ 2 +
          dual (gen 1) m (0, 1) ^ 2 + dual (gen 1) m (1, 1) ^ 2) ≤
        dual (gen 1) (dual (gen 1) m) (0, 0) ^ 2 + dual (gen 1) (dual (gen 1) m) (1, 0) ^ 2 +
          dual (gen 1) (dual (gen 1) m) (0, 1) ^ 2 + dual (gen 1) (dual (gen 1) m) (1, 1) ^ 2 +
          (m (0, 0) ^ 2 + m (1, 0) ^ 2 + m (0, 1) ^ 2 + m (1, 1) ^ 2)
      have e0 := dual_gen_one (dual (gen 1) m) 0
      have e1 := dual_gen_one (dual (gen 1) m) 1
      have f0 := dual_gen_one m 0
      have f1 := dual_gen_one m 1
      rw [e0.1, e0.2, e1.1, e1.2, f0.1, f0.2, f1.1, f1.2]
      linarith [convex_aux (m (0, 0)) (m (1, 0)), convex_aux (m (0, 1)) (m (1, 1))]
    · have h2 : ¬(n (0, 0) = 0 ∧ n (0, 1) = 0 ∧ n (1, 0) = 0 ∧ n (1, 1) = 0) := by
        rintro ⟨h00, h01, h10, h11⟩
        exact hn (funext (forall_ix h00 h01 h10 h11))
      have s1 := sq_nonneg (n (0, 0))
      have s2 := sq_nonneg (n (1, 0))
      have s3 := sq_nonneg (n (0, 1))
      have s4 := sq_nonneg (n (1, 1))
      by_contra hcon
      apply h2
      have hle : n (0, 0) ^ 2 + n (1, 0) ^ 2 + n (0, 1) ^ 2 + n (1, 1) ^ 2 ≤ 0 := not_lt.mp hcon
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith),
        (pow_eq_zero_iff two_ne_zero).mp (by linarith),
        (pow_eq_zero_iff two_ne_zero).mp (by linarith),
        (pow_eq_zero_iff two_ne_zero).mp (by linarith)⟩
  have hsum : lam.real C * (1 - lam.real C) = 0 := by
    refine hc.unique ?_
    simp only [hzero, norm_zero, zero_pow two_ne_zero]
    exact hasSum_zero
  rcases mul_eq_zero.mp hsum with h2 | h2
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2)
  · refine Or.inr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_)
    rw [probReal_compl_eq_one_sub hC]
    exact h2

/-! ### Fixed points -/

/-- A point of the circle has measure zero. -/
theorem haar_singleton : AddCircle.haarAddCircle ({0} : Set UnitAddCircle) = 0 := by
  have h2 : (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {0}).Countable := by
    refine (Set.countable_range fun n : ℤ => n • (1 : ℝ)).mono fun _ hx => ?_
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hx
  have h1 : (volume : Measure (AddCircle (1 : ℝ))) {0} = 0 :=
    ((AddCircle.measurePreserving_mk (1 : ℝ) 0).measure_preimage
      (measurableSet_singleton (0 : AddCircle (1 : ℝ))).nullMeasurableSet).symm.trans
        (h2.measure_zero _)
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h1
  exact h1

/-- A nontrivial character of the second factor vanishes at almost no point. -/
theorem null_ker (p q : ℤ) (h : p ≠ 0 ∨ q ≠ 0) :
    lam {z | p • z (0, 1) + q • z (1, 1) = 0} = 0 := by
  let χ : Torus →+ UnitAddCircle :=
    { toFun := fun z => p • z (0, 1) + q • z (1, 1)
      map_zero' := by simp
      map_add' := fun z w => by
        change p • (z (0, 1) + w (0, 1)) + q • (z (1, 1) + w (1, 1)) =
          p • z (0, 1) + q • z (1, 1) + (p • w (0, 1) + q • w (1, 1))
        rw [smul_add, smul_add, add_add_add_comm] }
  have hc : Continuous χ := (continuous_smul_coord p (0, 1)).add (continuous_smul_coord q (1, 1))
  have hdiv : ∀ k : ℤ, k ≠ 0 → ∀ t : UnitAddCircle, ∃ s : UnitAddCircle, k • s = t := by
    intro k hk t
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨((r / k : ℝ) : UnitAddCircle), ?_⟩
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ r (Int.cast_ne_zero.mpr hk)]
  have ne1 : ((1, 1) : Ix) ≠ (0, 1) := by decide
  have ne2 : ((0, 1) : Ix) ≠ (1, 1) := by decide
  have hs : Function.Surjective χ := by
    intro t
    rcases h with h | h
    · obtain ⟨s, hs⟩ := hdiv p h t
      refine ⟨fun i => if i = (0, 1) then s else 0, ?_⟩
      change p • (if ((0, 1) : Ix) = (0, 1) then s else 0)
        + q • (if ((1, 1) : Ix) = (0, 1) then s else 0) = t
      rw [ite_eq_left rfl, ite_eq_right ne1, smul_zero, add_zero, hs]
    · obtain ⟨s, hs⟩ := hdiv q h t
      refine ⟨fun i => if i = (1, 1) then s else 0, ?_⟩
      change p • (if ((0, 1) : Ix) = (1, 1) then s else 0)
        + q • (if ((1, 1) : Ix) = (1, 1) then s else 0) = t
      rw [ite_eq_left rfl, ite_eq_right ne2, smul_zero, zero_add, hs]
  have hmp : MeasurePreserving χ lam AddCircle.haarAddCircle :=
    AddMonoidHom.measurePreserving hc hs (by rw [measure_univ, measure_univ])
  exact (hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet).trans haar_singleton

/-- **Free points.** A matrix `M ≠ 1` fixes the second factor of almost no point. -/
theorem null_fixed {M : SL2Z} (hM : M ≠ 1) : lam {z | ∀ i, act M z (i, 1) = z (i, 1)} = 0 := by
  have h : (M.1 0 0 - 1 ≠ 0 ∨ M.1 0 1 ≠ 0) ∨ (M.1 1 0 ≠ 0 ∨ M.1 1 1 - 1 ≠ 0) := by
    by_contra hcon
    apply hM
    have h00 : M.1 0 0 = 1 := by omega
    have h01 : M.1 0 1 = 0 := by omega
    have h10 : M.1 1 0 = 0 := by omega
    have h11 : M.1 1 1 = 1 := by omega
    refine Matrix.SpecialLinearGroup.ext _ _ (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨h00.trans ?_, h01.trans ?_⟩,
        Fin.forall_fin_two.mpr ⟨h10.trans ?_, h11.trans ?_⟩⟩) <;> simp
  rcases h with h | h
  · refine measure_mono_null (fun z hz => ?_) (null_ker (M.1 0 0 - 1) (M.1 0 1) h)
    have h1 : M.1 0 0 • z (0, 1) + M.1 0 1 • z (1, 1) = z (0, 1) := hz 0
    change (M.1 0 0 - 1) • z (0, 1) + M.1 0 1 • z (1, 1) = 0
    rw [sub_smul, one_smul, sub_add_eq_add_sub, h1, sub_self]
  · refine measure_mono_null (fun z hz => ?_) (null_ker (M.1 1 0) (M.1 1 1 - 1) h)
    have h1 : M.1 1 0 • z (0, 1) + M.1 1 1 • z (1, 1) = z (1, 1) := hz 1
    change M.1 1 0 • z (0, 1) + (M.1 1 1 - 1) • z (1, 1) = 0
    rw [sub_smul, one_smul, ← add_sub_assoc, h1, sub_self]

end JewettKriegerFreeGroups
