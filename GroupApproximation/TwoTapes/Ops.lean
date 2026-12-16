import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Averages of commuting switches in a real inner product space

Two estimates, both exact.
`sum_norm_sq_sector_le`: if `B` is the product of commuting isometric involutions `Aᵢ` and `Pᵢ` projects to the vectors fixed by all `Aⱼ`, `j ≠ i`,
then the vectors `Pᵢ (Aᵢ - 1) v` are orthogonal and together no longer than `(B - 1) v`.
`norm_sq_cesaro_sub_le`: a Cesàro average of the mean `M` of finitely many projections nearly absorbs each of them.
-/

namespace GroupApproximation.TwoTapes

open scoped InnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

/-- Uniform average of a finite family. -/
def uavg {κ A : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] (f : κ → A) : A := (Fintype.card κ : ℝ)⁻¹ • ∑ k, f k

section uavg
variable {κ A A' : Type*} [Fintype κ] [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

theorem map_uavg {F : Type*} [FunLike F A A'] [LinearMapClass F ℝ A A'] (T : F) (f : κ → A) :
    T (uavg f) = uavg fun k => T (f k) := by simp [uavg]
theorem uavg_apply {H : Type*} [AddCommGroup H] [Module ℝ H] (f : κ → Module.End ℝ H) (v : H) :
    (uavg f) v = uavg fun k => f k v := by simp [uavg, LinearMap.sum_apply]
theorem uavg_const [Nonempty κ] (a : A) : uavg (fun _ : κ => a) = a := by
  rw [uavg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
theorem uavg_sub (f g : κ → A) : uavg f - uavg g = uavg fun k => f k - g k := by
  simp [uavg, Finset.sum_sub_distrib, smul_sub]
theorem uavg_comp_equiv (e : κ ≃ κ) (f : κ → A) : uavg (fun k => f (e k)) = uavg f := by
  rw [uavg, uavg, e.sum_comp f]
end uavg

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

theorem norm_uavg_le [Nonempty κ] {f : κ → H} {r : ℝ} (h : ∀ k, ‖f k‖ ≤ r) : ‖uavg f‖ ≤ r := by
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  rw [uavg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
  calc ‖∑ k, f k‖ ≤ ∑ k, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : κ, r := Finset.sum_le_sum fun k _ => h k
    _ = Fintype.card κ * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_sq_uavg_le (f : κ → H) : ‖uavg f‖ ^ 2 ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [uavg]
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ‖∑ k, f k‖ ^ 2 ≤ Fintype.card κ * ∑ k, ‖f k‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => ‖f k‖))
  rw [uavg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ‖∑ k, f k‖ ^ 2 ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (Fintype.card κ * ∑ k, ‖f k‖ ^ 2) := by
        gcongr
    _ = (Fintype.card κ : ℝ)⁻¹ * ∑ k, ‖f k‖ ^ 2 := by field_simp

theorem norm_sq_add_le (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- A symmetric idempotent splits squared norms. -/
theorem norm_sq_sub_proj {P : Module.End ℝ H} (hs : P.IsSymmetric) (hi : P * P = P) (w : H) :
    ‖w - P w‖ ^ 2 = ⟪w, w - P w⟫_ℝ := by
  have h1 : ⟪P w, w - P w⟫_ℝ = 0 := by
    rw [hs w (w - P w), map_sub, ← Module.End.mul_apply, hi, sub_self, inner_zero_right]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, h1, sub_zero]

theorem norm_proj_le {P : Module.End ℝ H} (hs : P.IsSymmetric) (hi : P * P = P) (w : H) : ‖P w‖ ≤ ‖w‖ := by
  have h1 : ‖P w‖ ^ 2 = ⟪w, P w⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hs w (P w), ← Module.End.mul_apply, hi]
  have h2 := real_inner_le_norm w (P w)
  by_contra h3
  rw [not_le] at h3
  nlinarith [norm_nonneg w, norm_nonneg (P w)]

/-- The vectors with exactly one minus sign. -/
theorem sum_norm_sq_sector_le (A P : ι → Module.End ℝ H) (B : Module.End ℝ H) (hA : ∀ i v, ‖A i v‖ = ‖v‖)
    (hAA : ∀ i, A i * A i = 1) (hs : ∀ i, (P i).IsSymmetric) (hi : ∀ i, P i * P i = P i)
    (hAP : ∀ i j, i ≠ j → A i * P j = P j) (hPB : ∀ i, P i * B = P i * A i) (hc : ∀ i, A i * P i = P i * A i) (v : H) :
    ∑ i, ‖P i (A i v - v)‖ ^ 2 ≤ ‖B v - v‖ ^ 2 := by
  classical
  set u := B v - v with hu
  set w : ι → H := fun i => P i (A i v - v) with hw
  have hPu : ∀ i, P i u = w i := by
    intro i
    have := congrArg (fun T : Module.End ℝ H => T v) (hPB i)
    simp only [Module.End.mul_apply] at this
    simp only [hu, hw, map_sub, this]
  have hAw : ∀ i, A i (w i) = - w i := by
    intro i
    have h1 := congrArg (fun T : Module.End ℝ H => T (A i v - v)) (hc i)
    have h2 := congrArg (fun T : Module.End ℝ H => T v) (hAA i)
    simp only [Module.End.mul_apply, Module.End.one_apply] at h1 h2
    simp only [hw]
    rw [h1, map_sub, h2, ← map_neg, neg_sub]
  have hAw' : ∀ i j, i ≠ j → A i (w j) = w j := by
    intro i j hij
    have := congrArg (fun T : Module.End ℝ H => T (A j v - v)) (hAP i j hij)
    simpa only [Module.End.mul_apply] using this
  have horth : ∀ i j, i ≠ j → ⟪w i, w j⟫_ℝ = 0 := by
    intro i j hij
    have h := (⟨A i, hA i⟩ : H →ₗᵢ[ℝ] H).inner_map_map (w i) (w j)
    change ⟪A i (w i), A i (w j)⟫_ℝ = _ at h
    rw [hAw, hAw' i j hij, inner_neg_left] at h; linarith
  have hwu : ∀ i, ⟪w i, u⟫_ℝ = ‖w i‖ ^ 2 := by
    intro i
    have h1 : P i (w i) = w i := by
      simp only [hw]; rw [← Module.End.mul_apply, hi]
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← h1]
    rw [hs i (w i) u, hPu]
  have h1 : ⟪∑ i, w i, u⟫_ℝ = ∑ i, ‖w i‖ ^ 2 := by rw [sum_inner]; exact Finset.sum_congr rfl fun i _ => hwu i
  have h2 : ‖∑ i, w i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hj => horth i j hj.symm) (fun h => absurd (Finset.mem_univ i) h),
      real_inner_self_eq_norm_sq]
  have h3 := real_inner_le_norm (∑ i, w i) u
  rw [h1] at h3
  nlinarith [sq_nonneg (‖∑ i, w i‖ - ‖u‖)]

/-- The Cesàro average of the powers of `M` up to `p`. -/
def cesaro {A : Type*} [Ring A] [Algebra ℝ A] (M : A) (p : ℕ) : A := uavg fun k : Fin (p + 1) => M ^ (k : ℕ)

theorem isSymmetric_uavg {f : κ → Module.End ℝ H} (h : ∀ k, (f k).IsSymmetric) : (uavg f).IsSymmetric := by
  intro u v
  simp only [uavg, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    RCLike.conj_to_real]
  congr 1; exact Finset.sum_congr rfl fun k _ => h k u v

theorem isSymmetric_pow {M : Module.End ℝ H} (h : M.IsSymmetric) (k : ℕ) : (M ^ k).IsSymmetric := by
  induction k with
  | zero => intro u v; simp
  | succ k ih => intro u v; rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ', pow_succ]

theorem norm_pow_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (k : ℕ) (v : H) : ‖(M ^ k) v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact (h _).trans ih

theorem norm_cesaro_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (p : ℕ) (v : H) : ‖cesaro M p v‖ ≤ ‖v‖ := by
  rw [cesaro, uavg_apply]; exact norm_uavg_le fun k => norm_pow_le h _ _

theorem norm_sub_cesaro_le {M : Module.End ℝ H} (h : ∀ v, ‖M v‖ ≤ ‖v‖) (p : ℕ) (v : H) :
    ‖cesaro M p v - M (cesaro M p v)‖ ≤ 2 / (p + 1) * ‖v‖ := by
  have e : (1 - M) * cesaro M p = ((p + 1 : ℕ) : ℝ)⁻¹ • (1 - M ^ (p + 1)) := by
    rw [cesaro, uavg, mul_smul_comm, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => M ^ k) (p + 1), mul_neg_geom_sum]
  have e2 : cesaro M p v - M (cesaro M p v) = ((p + 1 : ℕ) : ℝ)⁻¹ • (v - (M ^ (p + 1)) v) := by
    have := congrArg (fun T : Module.End ℝ H => T v) e
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  have h1 : ‖v - (M ^ (p + 1)) v‖ ≤ 2 * ‖v‖ := by
    linarith [norm_sub_le v ((M ^ (p + 1)) v), norm_pow_le h (p + 1) v]
  calc (((p + 1 : ℕ) : ℝ))⁻¹ * ‖v - (M ^ (p + 1)) v‖ ≤ (((p + 1 : ℕ) : ℝ))⁻¹ * (2 * ‖v‖) := by gcongr
    _ = 2 / (p + 1) * ‖v‖ := by push_cast; ring

/-- One Cesàro average nearly absorbs every projection in the mean. -/
theorem norm_sq_cesaro_sub_le [Nonempty σ] (P : σ → Module.End ℝ H) (hs : ∀ x, (P x).IsSymmetric)
    (hi : ∀ x, P x * P x = P x) (p : ℕ) (x : σ) (v : H) :
    ‖cesaro (uavg P) p (v - P x v)‖ ^ 2 ≤ 2 * Fintype.card σ / (p + 1) * ‖v‖ ^ 2 := by
  set M := uavg P with hM
  set R := cesaro M p with hR
  have hMs : M.IsSymmetric := isSymmetric_uavg hs
  have hRs : R.IsSymmetric := isSymmetric_uavg fun k => isSymmetric_pow hMs _
  have hMn : ∀ v, ‖M v‖ ≤ ‖v‖ := fun v => by rw [hM, uavg_apply]; exact norm_uavg_le fun x => norm_proj_le (hs x) (hi x) v
  have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
  -- the estimate on the range of `R`
  have key : ∀ u, ‖R u - P x (R u)‖ ^ 2 ≤ 2 * Fintype.card σ / (p + 1) * ‖u‖ ^ 2 := by
    intro u
    have h1 : ∑ y, ‖R u - P y (R u)‖ ^ 2 = Fintype.card σ * ⟪R u, R u - M (R u)⟫_ℝ := by
      have e : R u - M (R u) = uavg fun y => R u - P y (R u) := by rw [← uavg_sub, uavg_const, hM, uavg_apply]
      rw [e, uavg, inner_smul_right, inner_sum, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      exact Finset.sum_congr rfl fun y _ => norm_sq_sub_proj (hs y) (hi y) (R u)
    have h2 : ‖R u - P x (R u)‖ ^ 2 ≤ ∑ y, ‖R u - P y (R u)‖ ^ 2 :=
      Finset.single_le_sum (f := fun y => ‖R u - P y (R u)‖ ^ 2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    have h3 : ⟪R u, R u - M (R u)⟫_ℝ ≤ ‖u‖ * (2 / (p + 1) * ‖u‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul (norm_cesaro_le hMn p u) (norm_sub_cesaro_le hMn p u) (norm_nonneg _) (norm_nonneg _))
    calc _ ≤ Fintype.card σ * ⟪R u, R u - M (R u)⟫_ℝ := h2.trans h1.le
      _ ≤ Fintype.card σ * (‖u‖ * (2 / (p + 1) * ‖u‖)) := by gcongr
      _ = _ := by ring
  -- duality
  set y := R (v - P x v) with hy
  have h1 : ‖y‖ ^ 2 = ⟪v, R y - P x (R y)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [hy]
    rw [hRs, inner_sub_left, inner_sub_right, hs x v (R y)]
  have h2 : ‖y‖ ^ 2 ≤ ‖v‖ * ‖R y - P x (R y)‖ := h1.le.trans (real_inner_le_norm _ _)
  have h3 := key y
  set c : ℝ := 2 * Fintype.card σ / (p + 1) with hcdef
  have h4 : (‖y‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * (c * ‖y‖ ^ 2) := by
    calc (‖y‖ ^ 2) ^ 2 ≤ (‖v‖ * ‖R y - P x (R y)‖) ^ 2 := by gcongr
      _ = ‖v‖ ^ 2 * ‖R y - P x (R y)‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  rcases (sq_nonneg ‖y‖).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · nlinarith

end

end GroupApproximation.TwoTapes
