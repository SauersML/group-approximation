/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LocallyIndicableNonsofic.Hotel.View
public import LocallyIndicableNonsofic.Perfect.Phase
public import Mathlib

/-!
# The switches and their inverses

No switch needs to be Hermitian.  So the list with the hidden switches uses each switch `x e` and its inverse,
all equally likely: `both x`.

* `lsym_hidden_both`: then `H(Y) = YYYQYYY` is symmetric if `Y` is;
* `both_close`: what hardly moves the switches hardly moves their inverses;
* `notice_both`: the proposition "hidden switches are noticed" for this mixture.  For the switches the checks multiply by
  `ω`, for the inverses by the conjugate of `ω`, and the score of a mixture is at least the average score.
-/

@[expose] public section

namespace LocallyIndicableNonsofic.Perfect

open Hotel Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

variable {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}

/-- `u` for `true` and `u⁻¹` for `false`. -/
def side (u : UMat d) (b : Bool) : UMat d := if b = true then u else u⁻¹

theorem side_true (u : UMat d) : side u true = u := ite_eq_left rfl

theorem side_false (u : UMat d) : side u false = u⁻¹ := ite_eq_right Bool.false_ne_true

theorem coe_side_star (u : UMat d) (b : Bool) : (side u b : Mat d)ᴴ = (side u (!b) : Mat d) := by
  cases b
  · show (side u false : Mat d)ᴴ = (side u true : Mat d)
    rw [side_true, side_false, coe_inv_eq, conjTranspose_conjTranspose]
  · show (side u true : Mat d)ᴴ = (side u false : Mat d)
    rw [side_true, side_false, coe_inv_eq]

/-- All switches and their inverses. -/
def both (x : Fin N → UMat d) : Fin N × Bool → UMat d := fun e => side (x e.1) e.2

/-! ### Symmetry -/

theorem cov_ladj_around1 (x : Mat d) {Y : ι → Mat d} (hY : LSym Y) :
    cov (ladj (around1 x Y)) = cov (around1 xᴴ Y) := by
  have h1 : ladj (fun p => cube Y p * x) = fun p => xᴴ * ladj (cube Y) p := by
    funext p
    simp only [ladj, conjTranspose_mul]
  have h2 : cov (fun p => xᴴ * ladj (cube Y) p) = cov fun p => xᴴ * cube Y p :=
    cov_map_congr (LinearMap.mulLeft ℂ xᴴ) (lsym_cube hY)
  have h3 : lmul (cube Y) (fun p => xᴴ * cube Y p) = around1 xᴴ Y := by
    funext q
    exact (Matrix.mul_assoc _ _ _).symm
  calc cov (ladj (around1 x Y)) = cov (lmul (ladj (cube Y)) (ladj fun p => cube Y p * x)) :=
        cov_ladj_lmul _ _
    _ = cov (lmul (cube Y) fun p => xᴴ * cube Y p) := by
        rw [h1]
        exact cov_lmul_congr (lsym_cube hY) h2
    _ = cov (around1 xᴴ Y) := by rw [h3]

theorem lsym_hidden_both (x : Fin N → UMat d) {Y : ι → Mat d} (hY : LSym Y) : LSym (Hotel.hidden (both x) Y) := by
  refine LSym.rsmul (X := lcat fun e => around1 (both x e : Mat d) Y) ?_ _
  have e1 : ladj (lcat fun e => around1 (both x e : Mat d) Y) = lcat fun e => ladj (around1 (both x e : Mat d) Y) :=
    rfl
  rw [LSym, e1, cov_lcat, cov_lcat]
  have h1 : ∀ e : Fin N × Bool, cov (ladj (around1 (both x e : Mat d) Y))
      = cov (around1 (both x (e.1, !e.2) : Mat d) Y) := fun e => by
    rw [cov_ladj_around1 _ hY, both, coe_side_star]
    rfl
  simp only [h1]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  exact add_comm _ _

/-! ### Movements of the inverses -/

theorem mnorm_star_sub (x y : Mat d) : mnorm (xᴴ - yᴴ) = mnorm (x - y) := by
  rw [← conjTranspose_sub, mnorm_conjTranspose]

theorem coe_conj_inv (A x : UMat d) :
    ((A * x⁻¹ * A⁻¹ : UMat d) : Mat d) = ((A * x * A⁻¹ : UMat d) : Mat d)ᴴ := by
  have h : A * x⁻¹ * A⁻¹ = (A * x * A⁻¹)⁻¹ := by group
  rw [h, coe_inv_eq]

theorem both_close {A x : UMat d} {ε : ℝ}
    (h : mnorm (((A * x * A⁻¹ : UMat d) : Mat d) - (x : Mat d)) ≤ ε) (b : Bool) :
    mnorm (((A * side x b * A⁻¹ : UMat d) : Mat d) - (side x b : Mat d)) ≤ ε := by
  cases b
  · rw [side_false, coe_conj_inv, coe_inv_eq, mnorm_star_sub]
    exact h
  · rw [side_true]
    exact h

theorem both_self {A x : UMat d} {ω : ℂ} {ε : ℝ}
    (h : mnorm (((A * x * A⁻¹ : UMat d) : Mat d) - ω • (x : Mat d)) ≤ ε) :
    mnorm (((A * x⁻¹ * A⁻¹ : UMat d) : Mat d) - star ω • ((x⁻¹ : UMat d) : Mat d)) ≤ ε := by
  rw [coe_conj_inv, coe_inv_eq, ← conjTranspose_smul, mnorm_star_sub]
  exact h

/-! ### Hidden switches are noticed -/

theorem cov_hidden_both (x : Fin N → UMat d) (Y : ι → Mat d) :
    cov (Hotel.hidden (both x) Y) = cov (lavg fun b : Bool => Hotel.hidden (fun k => side (x k) b) Y) := by
  have h : ((Fintype.card (Fin N × Bool) : ℕ) : ℝ)⁻¹
      = (Fintype.card Bool : ℝ)⁻¹ * (Fintype.card (Fin N) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, mul_comm]
  have h1 : cov (Hotel.hidden (both x) Y)
      = ∑ e, ((Fintype.card (Fin N × Bool) : ℕ) : ℝ)⁻¹ • cov (around1 (both x e : Mat d) Y) := cov_lavg _
  have h2 : ∀ b : Bool, cov (Hotel.hidden (fun k => side (x k) b) Y)
      = ∑ k, (Fintype.card (Fin N) : ℝ)⁻¹ • cov (around1 (side (x k) b : Mat d) Y) := fun b => cov_lavg _
  rw [h1, cov_lavg, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, h]
  rfl

variable {v : ι → Mat d} {a : ι → ℝ}

/-- **Hidden switches are noticed.** -/
theorem notice_both (hN : 0 < N) (hv : IsOrth v a) {x w : Fin N → UMat d} {ε : ℝ} {ω : ℂ} (hω : ‖ω‖ = 1) (hω1 : ω ≠ 1)
    (hw : ∀ e, lnorm (lconj (w e) v - v) ≤ ε)
    (hself : ∀ e, mnorm (((w e * x e * (w e)⁻¹ : UMat d) : Mat d) - ω • (x e : Mat d)) ≤ ε)
    (hother : ∀ e f, f ≠ e → mnorm (((w e * x f * (w e)⁻¹ : UMat d) : Mat d) - (x f : Mat d)) ≤ ε)
    (hδ : 7 * N * ε / ‖1 - ω‖ ≤ 1) :
    d * (5 / 8 - 12 / (N * ‖1 - ω‖ ^ 2) - 7 * (7 * N * ε / ‖1 - ω‖)) ≤ sc v a (cov (Hotel.hidden (both x) v)) := by
  classical
  have hs : ‖star ω‖ = 1 := by rw [norm_star, hω]
  have hs1 : star ω ≠ 1 := fun h => hω1 (by rw [← star_star ω, h, star_one])
  have hn : ‖1 - star ω‖ = ‖1 - ω‖ := by
    have e : 1 - star ω = star (1 - ω) := by rw [star_sub, star_one]
    rw [e, norm_star]
  have h1 := notice_phase (x := x) hN hv rfl hω hω1 hw hself hother hδ
  have h2 := notice_phase (x := fun k => (x k)⁻¹) (ω := star ω) hN hv rfl hs hs1 hw (fun e => both_self (hself e))
    (fun e f hf => by
      have h3 := both_close (hother e f hf) false
      rw [side_false] at h3
      exact h3) (by rw [hn]; exact hδ)
  rw [hn] at h2
  have h3 := avg_le_sc_lavg hv fun b : Bool => Hotel.hidden (fun k => side (x k) b) v
  rw [← cov_hidden_both, Fintype.sum_bool, Fintype.card_bool] at h3
  simp only [side_true, side_false] at h3
  refine le_trans ?_ h3
  push_cast
  linarith

end

end LocallyIndicableNonsofic.Perfect
