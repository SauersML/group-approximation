import GroupApproximation.TwoTapes.Reciprocity
import GroupApproximation.TwoTapes.Energy

/-!
# What a cheap test list says about its predictor

`ofit v a v a` is the best predictor on `v` itself, where the bill is exactly `d / 2`. If the
test list `mix (v, v², v³, v Q v)` costs at most `t` more, its predictor `T` nearly commutes
with hiding each of the moves `1`, `v l`, `v l * B`, `v l * v j`.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

noncomputable section

section Bill

variable {d : ℕ} {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-! ### The covariance of a list of products -/

theorem cov_lmul_eq_sum (Z : κ → Mat d) (v : ι → Mat d) :
    cov (lmul Z v) = ∑ z, Lm (Z z) * cov v * (Lm (Z z))ᴴ := by
  have h1 : ∀ z, Lm (Z z) * cov v * (Lm (Z z))ᴴ = cov fun i => Z z * v i := fun z => by
    rw [cov_eq v, cov_eq (fun i => Z z * v i), ← Lm_mul_col (Z z) v, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [h1]
  exact cov_lcat fun z i => Z z * v i

theorem cov_sum_lmul (X : κ → Mat d) (Y : κ' → Mat d) (v : ι → Mat d) :
    cov (lmul (Sum.elim X Y) v) = cov (lmul X v) + cov (lmul Y v) := by
  simp only [cov_lmul_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem cov_rsmul_lmul (c : ℝ) (X : κ → Mat d) (v : ι → Mat d) :
    cov (lmul (c • X) v) = (c ^ 2) • cov (lmul X v) := by
  have h1 : lmul (c • X) v = c • lmul X v := funext fun p => Matrix.smul_mul c (X p.1) (v p.2)
  rw [h1, cov_rsmul]

theorem cov_one_lmul (v : ι → Mat d) : cov (lmul (fun _ : Unit => (1 : Mat d)) v) = cov v := by
  simp [cov_lmul_eq_sum]

/-- the hidden moves: `1`, `v l`, `v l * v j`, `v l * Q`, as an equal mixture -/
def moves (v : ι → Mat d) (B : UMat d) : Unit ⊕ ι ⊕ (ι × ι) ⊕ (ι × (Unit ⊕ Unit)) → Mat d :=
  lmix4 (fun _ : Unit => (1 : Mat d)) v (lmul v v) (lmul v (pairQ B))

theorem full_moves {v : ι → Mat d} (hv : Full v) (B : UMat d) : Full (moves v B) :=
  Full.lmix4 (by simpa using Full.unit (1 : UMat d)) hv (hv.lmul hv) (hv.lmul (Full.pairQ B))

/-- the test list consists of the hidden moves times `v` -/
theorem cov_testList (v : ι → Mat d) (B : UMat d) :
    cov (testList v B) = cov (lmul (moves v B) v) := by
  rw [testList, moves, lmix4, lmix4, cov_rsmul_lmul, cov_sum_lmul, cov_sum_lmul, cov_sum_lmul,
    cov_one_lmul, cov_rsmul, cov_sum, cov_sum, cov_sum]

/-! ### Splitting one cost over the hidden moves -/

/-- The cost of `T` on the list of all `Z z * v i` is the best cost on `v` plus what `T` loses by
not commuting with the moves `Z z`. -/
theorem rcost_hidden (v : ι → Mat d) {Z : κ → Mat d} (hZ : Full Z)
    {R F : Matrix (Vx d) (Vx d) ℂ} {c : ℝ} (hcomm : ∀ z : Mat d, Lm z * R = R * Lm z)
    (hn : (R - F) * cov v = (c : ℂ) • F) (T : Matrix (Vx d) (Vx d) ℂ) :
    rcost R (cov (lmul Z v)) c T = rcost R (cov v) c F +
      ∑ z, (fsq ((T * Lm (Z z) - Lm (Z z) * F) * colMat v) +
        c * fsq (T * Lm (Z z) - Lm (Z z) * F)) := by
  have hL : ∑ z, (Lm (Z z))ᴴ * Lm (Z z) = 1 := sum_Lm_conj_mul (z := Z) hZ.1
  have hL' : ∑ z, Lm (Z z) * (Lm (Z z))ᴴ = 1 := sum_Lm_mul_conj (z := Z) hZ.2
  -- complete the square for each move
  have h1 : ∀ z, rcost (Lm (Z z) * R) (cov v) c (T * Lm (Z z)) =
      rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) +
        (fsq ((T * Lm (Z z) - Lm (Z z) * F) * colMat v) +
          c * fsq (T * Lm (Z z) - Lm (Z z) * F)) := by
    intro z
    have hn' : (Lm (Z z) * R - Lm (Z z) * F) * cov v = (c : ℂ) • (Lm (Z z) * F) := by
      rw [← Matrix.mul_sub, Matrix.mul_assoc, hn, Matrix.mul_smul]
    have h2 := rcost_add (cov_posSemidef v).isHermitian hn' (T * Lm (Z z) - Lm (Z z) * F)
    rw [add_sub_cancel] at h2
    rw [h2, fsq_mul_col, add_assoc]
  -- the cost of `T` is the sum of the costs over all moves
  have h3 : rcost R (cov (lmul Z v)) c T =
      ∑ z, rcost (Lm (Z z) * R) (cov v) c (T * Lm (Z z)) := by
    have h4 : ∀ z, (R - T) * (Lm (Z z) * cov v * (Lm (Z z))ᴴ) * (R - T)ᴴ =
        (Lm (Z z) * R - T * Lm (Z z)) * cov v * (Lm (Z z) * R - T * Lm (Z z))ᴴ := by
      intro z
      have h5 : Lm (Z z) * R - T * Lm (Z z) = (R - T) * Lm (Z z) := by
        rw [Matrix.sub_mul, hcomm]
      rw [h5, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have h7 : ∑ z, fsq (T * Lm (Z z)) = fsq T := sum_fsq_mul_right (fun z => Lm (Z z)) hL' T
    have h8 : (trace ((R - T) * cov (lmul Z v) * (R - T)ᴴ)).re =
        ∑ z, (trace ((Lm (Z z) * R - T * Lm (Z z)) * cov v *
          (Lm (Z z) * R - T * Lm (Z z))ᴴ)).re := by
      rw [cov_lmul_eq_sum, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun z _ => by rw [h4 z]
    simp only [rcost, Finset.sum_add_distrib]
    rw [h8, ← Finset.mul_sum, h7]
  -- the best costs add up to the best cost on `v`
  have h6 : ∑ z, rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) = rcost R (cov v) c F := by
    have h9 : ∀ z, rcost (Lm (Z z) * R) (cov v) c (Lm (Z z) * F) =
        fsq (Lm (Z z) * ((R - F) * colMat v)) + c * fsq (Lm (Z z) * F) := by
      intro z
      rw [rcost, ← fsq_mul_col, ← Matrix.mul_sub, Matrix.mul_assoc]
    have h10 : ∑ z, fsq (Lm (Z z) * ((R - F) * colMat v)) = fsq ((R - F) * colMat v) :=
      sum_fsq_mul_left (fun z => Lm (Z z)) hL _
    have h11 : ∑ z, fsq (Lm (Z z) * F) = fsq F := sum_fsq_mul_left (fun z => Lm (Z z)) hL F
    simp only [h9, Finset.sum_add_distrib]
    rw [h10, ← Finset.mul_sum, h11, rcost, ← fsq_mul_col]
  rw [h3, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib, h6]

/-! ### The loss at one move -/

/-- what the predictors `T` lose at the hidden move `z`, compared with the best predictors `F` -/
def loss (v : ι → Mat d) (a : ι → ℝ) (T F : ι → Matrix (Vx d) (Vx d) ℂ) (z : Mat d) : ℝ :=
  ∑ h, (fsq ((T h * Lm z - Lm z * F h) * colMat v) + a h * fsq (T h * Lm z - Lm z * F h))

variable {v : ι → Mat d} {a : ι → ℝ} {T F : ι → Matrix (Vx d) (Vx d) ℂ}

theorem loss_nonneg (ha : ∀ i, 0 < a i) (z : Mat d) : 0 ≤ loss v a T F z :=
  Finset.sum_nonneg fun h _ => add_nonneg (fsq_nonneg _) (mul_nonneg (ha h).le (fsq_nonneg _))

theorem price_le_loss (z : Mat d) :
    ∑ h, a h * fsq (T h * Lm z - Lm z * F h) ≤ loss v a T F z :=
  Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (fsq_nonneg _)

theorem data_le_loss (ha : ∀ i, 0 < a i) (z : Mat d) :
    ∑ h, fsq ((T h * Lm z - Lm z * F h) * colMat v) ≤ loss v a T F z :=
  Finset.sum_le_sum fun h _ => le_add_of_nonneg_right (mul_nonneg (ha h).le (fsq_nonneg _))

theorem loss_rsmul (c : ℝ) (z : Mat d) : loss v a T F (c • z) = c ^ 2 * loss v a T F z := by
  have h1 : Lm (c • z) = (c : ℂ) • Lm z := by
    rw [← Lm_smul]
    congr 1
  have h2 : ∀ h, T h * Lm (c • z) - Lm (c • z) * F h = (c : ℂ) • (T h * Lm z - Lm z * F h) := by
    intro h
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  have h3 : ‖(c : ℂ)‖ ^ 2 = c ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [loss, loss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [h2, Matrix.smul_mul, fsq_smul, fsq_smul, h3]
  ring

theorem sum_loss_lmix4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (A : ι₁ → Mat d) (B : ι₂ → Mat d) (C : ι₃ → Mat d) (D : ι₄ → Mat d) :
    ∑ z, loss v a T F (lmix4 A B C D z) = (∑ i, loss v a T F (A i) + ∑ i, loss v a T F (B i) +
      ∑ i, loss v a T F (C i) + ∑ i, loss v a T F (D i)) / 4 := by
  simp only [lmix4, Pi.smul_apply, loss_rsmul, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [← Finset.mul_sum]
  ring

/-- the `B` half of `Q` carries half of the weight -/
theorem half_loss_le (ha : ∀ i, 0 < a i) (B : UMat d) :
    (∑ l, loss v a T F (v l * (B : Mat d))) / 2 ≤ ∑ p, loss v a T F (lmul v (pairQ B) p) := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_le_sum fun l _ => ?_
  have h1 : lmul v (pairQ B) (l, Sum.inl ()) = ((√2 : ℝ)⁻¹ : ℝ) • (v l * (B : Mat d)) := by
    have h2 : pairQ B (Sum.inl ()) = ((√2 : ℝ)⁻¹ : ℝ) • (B : Mat d) := rfl
    show v l * pairQ B (Sum.inl ()) = _
    rw [h2, Matrix.mul_smul]
  have h3 : loss v a T F (v l * (B : Mat d)) / 2 =
      loss v a T F (lmul v (pairQ B) (l, Sum.inl ())) := by
    rw [h1, loss_rsmul, inv_sqrt_two_sq]
    ring
  rw [h3]
  exact Finset.single_le_sum (f := fun y => loss v a T F (lmul v (pairQ B) (l, y)))
    (fun y _ => loss_nonneg ha _) (Finset.mem_univ (Sum.inl ()))

end Bill

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- plain norms throughout; `t` is the excess over `d / 2` -/
structure NearFit (v : ι → Mat d) (a : ι → ℝ) (B : UMat d)
    (T : ι → Matrix (Vx d) (Vx d) ℂ) (t : ℝ) : Prop where
  one : ∑ h, a h * fsq (T h - ofit v a v a h) ≤ 4 * t
  left : ∑ l, ∑ h, a h * fsq (T h * Lm (v l) - Lm (v l) * ofit v a v a h) ≤ 4 * t
  leftB : ∑ l, ∑ h, a h * fsq (T h * Lm (v l * (B : Mat d))
    - Lm (v l * (B : Mat d)) * ofit v a v a h) ≤ 8 * t
  data : ∑ l, ∑ j, ∑ h, fsq ((T h * Lm (v l * v j) - Lm (v l * v j) * ofit v a v a h) * colMat v)
    ≤ 4 * t

theorem exists_nearFit {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) (B : UMat d) {t : ℝ}
    (h : sc v a (cov (testList v B)) ≤ d / 2 + t) :
    ∃ T : ι → Matrix (Vx d) (Vx d) ℂ, NearFit v a B T t := by
  -- the best predictors on the test list
  obtain ⟨T, hT⟩ : ∃ T : ι → Matrix (Vx d) (Vx d) ℂ,
      ∑ i, rcost (Rm (v i)) (cov (testList v B)) (a i) (T i) ≤ d / 2 + t :=
    ⟨fun i => rfit (Rm (v i)) (cov (testList v B)) (a i), h⟩
  have h1 : ∑ i, rcost (Rm (v i)) (cov v) (a i) (ofit v a v a i) = d / 2 :=
    (score_eq (R := fun i => Rm (v i)) (cov_posSemidef v) hv.pos (F := ofit v a v a)
      (ofit_normal hv hv)).symm.trans (sc_self hv)
  -- the excess is the sum of the losses at the hidden moves
  have h2 : ∑ i, rcost (Rm (v i)) (cov (testList v B)) (a i) (T i) =
      ∑ i, rcost (Rm (v i)) (cov v) (a i) (ofit v a v a i) +
        ∑ z, loss v a T (ofit v a v a) (moves v B z) := by
    have h3 : ∑ z, loss v a T (ofit v a v a) (moves v B z) =
        ∑ i, ∑ z, (fsq ((T i * Lm (moves v B z) - Lm (moves v B z) * ofit v a v a i) * colMat v) +
          a i * fsq (T i * Lm (moves v B z) - Lm (moves v B z) * ofit v a v a i)) := by
      simp only [loss]
      exact Finset.sum_comm
    rw [cov_testList, h3, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rcost_hidden v (full_moves hv.full B)
      (fun z => Lm_Rm_comm z (v i)) (ofit_normal hv hv i) (T i)
  have h4 : ∑ z, loss v a T (ofit v a v a) (moves v B z) ≤ t := by
    rw [h2, h1] at hT
    linarith
  rw [moves, sum_loss_lmix4, Fintype.sum_prod_type (f := fun p => loss v a T (ofit v a v a)
    (lmul v v p))] at h4
  have h5 := half_loss_le (v := v) (T := T) (F := ofit v a v a) hv.pos B
  have p0 : 0 ≤ loss v a T (ofit v a v a) 1 := loss_nonneg hv.pos 1
  have p1 : 0 ≤ ∑ l, loss v a T (ofit v a v a) (v l) :=
    Finset.sum_nonneg fun l _ => loss_nonneg hv.pos _
  have p2 : 0 ≤ ∑ l, ∑ j, loss v a T (ofit v a v a) (v l * v j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => loss_nonneg hv.pos _
  have p3 : 0 ≤ ∑ l, loss v a T (ofit v a v a) (v l * (B : Mat d)) :=
    Finset.sum_nonneg fun l _ => loss_nonneg hv.pos _
  have h6 : loss v a T (ofit v a v a) 1 + ∑ l, loss v a T (ofit v a v a) (v l) +
      ∑ l, ∑ j, loss v a T (ofit v a v a) (v l * v j) +
        ∑ p, loss v a T (ofit v a v a) (lmul v (pairQ B) p) ≤ 4 * t := by
    have h7 : ∑ _i : Unit, loss v a T (ofit v a v a) 1 = loss v a T (ofit v a v a) 1 := by
      simp
    rw [h7] at h4
    have h8 : ∀ l j, lmul v v (l, j) = v l * v j := fun _ _ => rfl
    simp only [h8] at h4
    linarith
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · have h7 := price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) 1
    simp only [Lm_one, Matrix.mul_one, Matrix.one_mul] at h7
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) (v l)
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      price_le_loss (v := v) (a := a) (T := T) (F := ofit v a v a) (v l * (B : Mat d))
    linarith
  · have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        data_le_loss (v := v) (T := T) (F := ofit v a v a) hv.pos (v l * v j)
    linarith

end

end GroupApproximation.TwoTapes
