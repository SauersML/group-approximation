import GroupApproximation.TwoTapes.Interface
import GroupApproximation.TwoTapes.PickSide
import GroupApproximation.TwoTapes.DropRoom
import GroupApproximation.TwoTapes.Lipschitz
import Mathlib.Analysis.Convex.Jensen

/-!
# Hiding a move costs almost nothing

Average the winner of `pick_side` over the rooms. Each room is invisible to the test list
without that room, which is close to a good list of the opposite half.

* `sum_comm_le`, `lnorm_comm_lavg_le`: commutators with a fixed matrix depend on the covariance only
  and average over the rooms;
* `sc_lip`: the score of an orthogonal list is `2 d`-Lipschitz in full lists;
* `sc_lavg_le`: the score of a mixture is at most the largest score of its parts, by reciprocity and
  concavity;
* `sc_room_le`: the estimate for one room;
* `hide`: the conclusion.
-/

namespace GroupApproximation.TwoTapes

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

section general
variable {d : ℕ} {ι μ ν τ : Type*} [Fintype ι] [Fintype μ] [Fintype ν] [Fintype τ]

theorem comm_mul_col (U : Mat d) (Z : ι → Mat d) :
    (Lm U - Rm U) * colMat Z = colMat fun i => U * Z i - Z i * U := by
  rw [Matrix.sub_mul, Lm_mul_col, Rm_mul_col]
  ext p i
  simp only [Matrix.sub_apply, colMat_apply]

/-- The commutators of the entries with `U` depend on the covariance only. -/
theorem sum_comm_le {v : ι → Mat d} {Y : μ → Mat d} (h : cov v = cov Y) (U : Mat d) {ε : ℝ}
    (hY : lnorm (fun p => U * Y p - Y p * U) ≤ ε) :
    ∑ i, fsq (U * v i - v i * U) ≤ ε ^ 2 * d := by
  calc ∑ i, fsq (U * v i - v i * U) = fsq ((Lm U - Rm U) * colMat v) := by
        rw [comm_mul_col, fsq_col]
    _ = fsq ((Lm U - Rm U) * colMat Y) := fsq_mul_col_congr _ h
    _ = d * lnorm (fun p => U * Y p - Y p * U) ^ 2 := by
        rw [comm_mul_col, fsq_col, sum_fsq_eq, lnorm_sq]
    _ ≤ d * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lnorm_nonneg _) hY 2) (Nat.cast_nonneg d)
    _ = ε ^ 2 * d := mul_comm _ _

/-- A matrix that nearly commutes with every part nearly commutes with the mixture. -/
theorem lnorm_comm_lavg_le {X : μ → ι → Mat d} (U : Mat d) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, lnorm (fun i => U * X k i - X k i * U) ≤ ε) :
    lnorm (fun p => U * lavg X p - lavg X p * U) ≤ ε := by
  have e : (fun p => U * lavg X p - lavg X p * U)
      = (lavg fun k i => U * X k i) - lavg fun k i => X k i * U := by
    funext p
    simp only [lavg, lcat, Pi.sub_apply, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [e]
  exact lnorm_lavg_sub_le hε fun k => h k

/-- The score of an orthogonal list is Lipschitz in full lists. -/
theorem sc_lip {v : ι → Mat d} {a : ι → ℝ} (hv : IsOrth v a) {D E : μ → Mat d} (hD : Full D)
    (hE : Full E) : sc v a (cov D) ≤ sc v a (cov E) + 2 * d * lnorm (D - E) := by
  have h1 := score_lip (R := fun i => Rm (v i)) (a := a) (sum_Rm_conj_mul hv.right) hv.pos
    (n := (d : ℝ)) (D := colMat D) (E := colMat E)
    (by rw [fsq_col]; exact hD.sum_fsq.le) (by rw [fsq_col]; exact hE.sum_fsq.le)
  have h2 : fsq (colMat D - colMat E) = d * lnorm (D - E) ^ 2 := by
    rw [show colMat D - colMat E = colMat (D - E) from rfl, fsq_col, sum_fsq_eq, lnorm_sq]
  have h3 : 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E)) = 2 * d * lnorm (D - E) := by
    have h4 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)
    calc 2 * √(d : ℝ) * (√(d : ℝ) * lnorm (D - E))
        = 2 * (√(d : ℝ) * √(d : ℝ)) * lnorm (D - E) := by ring
      _ = 2 * d * lnorm (D - E) := by rw [h4]
  rw [h2, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (lnorm_nonneg _), h3, ← cov_eq,
    ← cov_eq] at h1
  exact h1

theorem cov_lavg (X : μ → ι → Mat d) :
    cov (lavg X) = ∑ k, (Fintype.card μ : ℝ)⁻¹ • cov (X k) := by
  rw [lavg, cov_rsmul, inv_sqrt_card_sq, cov_lcat, Finset.smul_sum]

/-- The score of a mixture is at most the largest score of its parts. -/
theorem sc_lavg_le [Nonempty μ] {X : μ → ι → Mat d} {a : ι → ℝ} (hX : ∀ k, IsOrth (X k) a)
    {v : ν → Mat d} {b : ν → ℝ} (hv : IsOrth v b) (hvX : cov v = cov (lavg X))
    {w : τ → Mat d} {c : τ → ℝ} (hw : IsOrth w c) {r : ℝ}
    (h : ∀ k, sc (X k) a (cov w) ≤ r) : sc v b (cov w) ≤ r := by
  have hc : (0 : ℝ) < Fintype.card μ := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∀ t : ℝ, ∑ _k : μ, (Fintype.card μ : ℝ)⁻¹ * t = t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc.ne']
  have hone : ∑ _k : μ, (Fintype.card μ : ℝ)⁻¹ = 1 := by
    have h0 := hsum 1
    simp only [mul_one] at h0
    exact h0
  have h1 : ∀ k, (d : ℝ) - r ≤ sc w c (cov (X k)) := fun k => by
    linarith [sc_recip (hX k) hw, h k]
  have h2 := (score_concave (R := fun i => Rm (w i)) hw.pos).le_map_sum (t := Finset.univ)
    (w := fun _ : μ => (Fintype.card μ : ℝ)⁻¹) (p := fun k => cov (X k))
    (fun _ _ => inv_nonneg.2 hc.le) hone fun k _ => cov_posSemidef (X k)
  simp only [smul_eq_mul] at h2
  have h3 : (d : ℝ) - r ≤ sc w c (cov v) := by
    rw [hvX, cov_lavg]
    refine le_trans ?_ h2
    rw [← hsum ((d : ℝ) - r)]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h1 k) (inv_nonneg.2 hc.le)
  linarith [sc_recip hv hw]

end general

variable {d m : ℕ} {ε κ : ℝ}

/-- One room: drop it from the test list, go back to its own coordinates, and compare with a good
list of the opposite half. -/
theorem sc_room_le (R : Rooms d m ε κ) (hm : 2 ≤ m) {s : Bool} {ι : Type} [Fintype ι]
    {x : ι → Mat d} {a : ι → ℝ} (hx : IsOrth x a) (hxG : Good (R.gen s) R.α x)
    (hwin : ∀ (μ : Type) [Fintype μ] (D : μ → Mat d), Good (R.gen (!s)) R.α D →
      sc x a (cov D) ≤ d / 2) (j : Fin m) :
    sc (lconj (R.p s j) x) a (cov (testList (lavg fun k => lconj (R.p s k) x) (R.B s)))
      ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  have hX : ∀ k, Full (lconj (R.p s k) x) := fun k => hx.full.lconj _
  have hcard : 1 < Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  haveI : Nonempty (Fin m) := ⟨j⟩
  haveI : Nonempty {k : Fin m // k ≠ j} := by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hcard j
    exact ⟨⟨k, hk⟩⟩
  have hYf : Full (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    Full.lavg fun k => hX k.1
  have hYs : LSym (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) :=
    LSym.lavg fun k => hxG.1.lconj _
  -- drop the room
  have h1 := sc_lip (hx.lconj (R.p s j)) ((Full.lavg hX).testList (R.B s))
    ((full_drop hX j hcard).testList (R.B s))
  have h2 := drop_close hX (R.B s) j hcard
  have h3 : cov (testList (wcat (dropAmp j) fun k => lconj (R.p s k) x) (R.B s))
      = cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)) :=
    cov_testList_congr (cov_drop (fun k => lconj (R.p s k) x) j) (R.B s)
  -- go back to the coordinates of the room
  obtain ⟨μ, iμ, E, D, hE, hD, hED⟩ := R.leave s x hxG j
  obtain ⟨ν, iν, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  have h4 : sc (lconj (R.p s j) x) a
      (cov (testList (lavg fun k : {k : Fin m // k ≠ j} => lconj (R.p s k) x) (R.B s)))
        = sc x a (cov E) := by
    have h5 := sc_lconj (hx.lconj (R.p s j)) hw (R.p s j)⁻¹
    rw [lconj_inv_lconj, cov_lconj_congr _ hwY, hwY] at h5
    rw [hE]
    exact h5.symm
  -- compare with the good list of the opposite half
  have hEf : Full E := by
    have h5 := (hYf.testList (R.B s)).lconj (R.p s j)⁻¹
    exact ⟨(gramR_congr hE).trans h5.1, (gramL_congr hE).trans h5.2⟩
  have h6 := sc_lip hx hEf hD.2.1
  have h7 := hwin μ D hD
  have hd : (0 : ℝ) ≤ 2 * d := mul_nonneg zero_le_two (Nat.cast_nonneg d)
  have h8 := mul_le_mul_of_nonneg_left h2 hd
  have h9 := mul_le_mul_of_nonneg_left hED hd
  rw [h3, h4] at h1
  rw [Fintype.card_fin] at h8
  linarith

theorem hide (R : Rooms d m ε κ) (hm : 2 ≤ m) :
    ∃ s : Bool, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Mat d) (a : ι → ℝ), IsOrth v a ∧
      ∑ i, fsq ((R.H s : Mat d) * v i - v i * (R.H s : Mat d)) ≤ ε ^ 2 * d ∧
      ∑ i, fsq ((R.B s : Mat d) * v i - v i * (R.B s : Mat d)) ≤ ε ^ 2 * d ∧
      sc v a (cov (testList v (R.B s))) ≤ d / 2 + d * (6 * √(2 / m) + 2 * ε) := by
  obtain ⟨s, ι, iι, x, a, hx, hxG, hwin⟩ := pick_side R.gen R.hα
  have j₀ : Fin m := ⟨0, by omega⟩
  haveI : Nonempty (Fin m) := ⟨j₀⟩
  have hX : ∀ k, IsOrth (lconj (R.p s k) x) a := fun k => hx.lconj _
  have hYs : LSym (lavg fun k => lconj (R.p s k) x) := LSym.lavg fun k => hxG.1.lconj _
  have hYf : Full (lavg fun k => lconj (R.p s k) x) := Full.lavg fun k => (hX k).full
  have hε : 0 ≤ ε := (lnorm_nonneg _).trans (R.commH s x hxG j₀)
  obtain ⟨ν, iν, v, b, hv, hvY⟩ := exists_orth hYs hYf
  obtain ⟨τ, iτ, w, c, hw, hwY⟩ := exists_orth (hYs.testList (R.B s)) (hYf.testList (R.B s))
  refine ⟨s, ν, iν, v, b, hv, ?_, ?_, ?_⟩
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commH s x hxG k)
  · exact sum_comm_le hvY _ (lnorm_comm_lavg_le _ hε fun k => R.commB s x hxG k)
  · rw [cov_testList_congr hvY (R.B s), ← hwY]
    refine sc_lavg_le hX hv hvY hw fun k => ?_
    rw [hwY]
    exact sc_room_le R hm hx hxG (fun μ _ D hD => hwin D hD) k

end

end GroupApproximation.TwoTapes
