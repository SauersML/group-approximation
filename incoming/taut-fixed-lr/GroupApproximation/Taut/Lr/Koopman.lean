import GroupApproximation.Taut.Lr.Power
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic

set_option autoImplicit false

/-!
# The Koopman representation on `L ^ 2`

A group that preserves a measure acts on the real `L ^ 2` by isometries (`koopman`). If no invariant
set has finite positive measure, there is no invariant vector (`koopman_eq_zero`). An isometry of
`L ^ r` that moves the norms of the values in the same way corresponds to the Koopman representation
under the map `u ↦ ‖u‖ ^ (r / 2)` (`power_eq_koopman`).
-/

open Filter MeasureTheory

noncomputable section

namespace GroupApproximation.Taut.Lr

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] [MulAction Γ X]
  [MeasurableConstSMul Γ X]

/-- No invariant set has finite positive measure. -/
def NoFinitePart (Γ : Type*) {X : Type*} [MeasurableSpace X] [SMul Γ X] (m : Measure X) : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ γ : Γ, (fun x => γ • x) ⁻¹' s =ᵐ[m] s) → m s ≠ ⊤ → m s = 0

variable (Γ) in
/-- The action on the real `L ^ 2` by translation. -/
def koopman (m : Measure X) [SMulInvariantMeasure Γ X m] : Γ →* (Lp ℝ 2 m ≃ₗᵢ[ℝ] Lp ℝ 2 m) where
  toFun γ :=
    { toFun := fun F => DomMulAct.mk γ⁻¹ • F
      map_add' := fun F F' => smul_add _ F F'
      map_smul' := fun c F => smul_comm _ c F
      invFun := fun F => DomMulAct.mk γ • F
      left_inv := fun F => by
        change DomMulAct.mk γ • DomMulAct.mk γ⁻¹ • F = F
        rw [DomMulAct.mk_inv, smul_inv_smul]
      right_inv := fun F => by
        change DomMulAct.mk γ⁻¹ • DomMulAct.mk γ • F = F
        rw [DomMulAct.mk_inv, inv_smul_smul]
      norm_map' := fun F => DomMulAct.norm_smul_Lp _ F }
  map_one' := LinearIsometryEquiv.ext fun F => by
    change DomMulAct.mk (1 : Γ)⁻¹ • F = F
    rw [inv_one, DomMulAct.mk_one, one_smul]
  map_mul' γ δ := LinearIsometryEquiv.ext fun F => by
    change DomMulAct.mk (γ * δ)⁻¹ • F = DomMulAct.mk γ⁻¹ • DomMulAct.mk δ⁻¹ • F
    rw [mul_inv_rev, DomMulAct.mk_mul, mul_smul]

variable {m : Measure X} [SMulInvariantMeasure Γ X m]

theorem koopman_ae (γ : Γ) (F : Lp ℝ 2 m) : koopman Γ m γ F =ᵐ[m] fun x => F (γ⁻¹ • x) :=
  DomMulAct.smul_Lp_ae_eq (DomMulAct.mk γ⁻¹) F

/-- Without an invariant set of finite positive measure there is no invariant vector. -/
theorem koopman_eq_zero (h : NoFinitePart Γ m) {F : Lp ℝ 2 m} (hF : ∀ γ, koopman Γ m γ F = F) :
    F = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hm : StronglyMeasurable F := Lp.stronglyMeasurable F
  have hi : Integrable (fun x => F x ^ 2) m :=
    (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂m, F x ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h2 : m {x | 1 / ((n : ℝ) + 1) < F x ^ 2} = 0 := by
      refine h _ (measurableSet_lt measurable_const (hm.measurable.pow_const 2)) (fun γ => ?_)
        (hi.measure_gt_lt_top hpos).ne
      have h3 := koopman_ae γ⁻¹ F
      rw [hF, inv_inv] at h3
      filter_upwards [h3] with x hx
      change (1 / ((n : ℝ) + 1) < F (γ • x) ^ 2) = (1 / ((n : ℝ) + 1) < F x ^ 2)
      rw [hx]
    rw [ae_iff]
    simpa only [not_le] using h2
  filter_upwards [ae_all_iff.2 h1] with x hx
  have h4 : F x ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    linarith [hx n]
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h4 (sq_nonneg _))

variable {H : Type*} [NormedAddCommGroup H] {r : ℝ}

theorem power_eq_koopman (hr : 0 < r) (γ : Γ) {u v : Lp H (ENNReal.ofReal r) m}
    (h : ∀ᵐ x ∂m, ‖v x‖ = ‖u (γ⁻¹ • x)‖) : power hr v = koopman Γ m γ (power hr u) := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_smul γ⁻¹ m).quasiMeasurePreserving.ae (coeFn_power hr u)
  filter_upwards [coeFn_power hr v, koopman_ae γ (power hr u), h, h1] with x h2 h3 h4 h5
  rw [h2, h3, h5, h4]

end GroupApproximation.Taut.Lr
