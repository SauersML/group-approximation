import Mathlib
import GroupApproximation.Growth.Corner.BoxMean
import GroupApproximation.Growth.Variance.Flips
import GroupApproximation.Growth.Variance.Steps

/-!
# The steps in a box as shapes with flips

The shape of a front in a box is the list of its `n + 1` steps, each up or down.  There are `n`
sites between two steps and two ends.

* At a site between two steps the flip exchanges the two steps.  The sign is `1` if the first goes
  down and the second goes up (a minimum), `-1` in the opposite case, and `0` if they agree.
* At an end the flip turns the one step there.  The sign is `1` if this lifts the end, and the
  place has the weight `1 / 2`.

`lineFlips` puts this together as a structure `Variance.Flips`.  The balance of the signs is a
telescoping sum (`line_balance`). -/

set_option autoImplicit false

open Finset

namespace GroupApproximation.Growth.Squeeze

open Corner

variable {n : ℕ}

theorem sign_or (s : Bool) : sgn s = 1 ∨ sgn s = -1 := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The flip of the steps at a site or at an end; `true` is the right end. -/
def lineFlip : Fin n ⊕ Bool → (Fin (n + 1) → Bool) → Fin (n + 1) → Bool :=
  Sum.elim (fun i σ ↦ σ ∘ Equiv.swap i.castSucc i.succ) fun b ↦ turn (cond b (Fin.last n) 0)

/-- The sign of a site or of an end. -/
def lineSign : Fin n ⊕ Bool → (Fin (n + 1) → Bool) → ℤ :=
  Sum.elim (fun i σ ↦ if σ i.succ = σ i.castSucc then 0 else sgn (σ i.succ))
    fun b σ ↦ cond b (-sgn (σ (Fin.last n))) (sgn (σ 0))

/-- Half of the change of the height at the site `o`. -/
def lineLift (o : Fin n) : Fin n ⊕ Bool → ℤ :=
  Sum.elim (fun i ↦ if i = o then 1 else 0) fun _ ↦ 0

/-- The weight of a site or of an end. -/
noncomputable def lineCoef : Fin n ⊕ Bool → ℝ :=
  Sum.elim (fun _ ↦ 1) fun _ ↦ 1 / 2

theorem lineSign_inner (i : Fin n) (σ : Fin (n + 1) → Bool) :
    2 * lineSign (Sum.inl i) σ = sgn (σ i.succ) - sgn (σ i.castSucc) := by
  change 2 * (if σ i.succ = σ i.castSucc then (0 : ℤ) else sgn (σ i.succ)) = _
  generalize σ i.succ = x
  generalize σ i.castSucc = y
  cases x <;> cases y <;> rfl

theorem lineFlip_lineFlip (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) :
    lineFlip y (lineFlip y σ) = σ := by
  rcases y with i | b
  · funext j
    exact congrArg σ (Equiv.congr_fun (Equiv.swap_swap i.castSucc i.succ) j)
  · exact turn_turn _ σ

theorem lineSign_lineFlip (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) :
    lineSign y (lineFlip y σ) = -lineSign y σ := by
  rcases y with i | b
  · have h1 := lineSign_inner i σ
    have h2 := lineSign_inner i (lineFlip (Sum.inl i) σ)
    have e1 : lineFlip (Sum.inl i) σ i.succ = σ i.castSucc :=
      congrArg σ (Equiv.swap_apply_right _ _)
    have e2 : lineFlip (Sum.inl i) σ i.castSucc = σ i.succ :=
      congrArg σ (Equiv.swap_apply_left _ _)
    rw [e1, e2] at h2
    omega
  · cases b
    · change sgn (turn 0 σ 0) = -sgn (σ 0)
      rw [turn_self, sgn_not]
    · change -sgn (turn (Fin.last n) σ (Fin.last n)) = - -sgn (σ (Fin.last n))
      rw [turn_self, sgn_not]

theorem lineSign_end (b : Bool) (σ : Fin (n + 1) → Bool) :
    lineSign (Sum.inr b) σ = 1 ∨ lineSign (Sum.inr b) σ = -1 := by
  cases b
  · exact sign_or (σ 0)
  · change -sgn (σ (Fin.last n)) = 1 ∨ -sgn (σ (Fin.last n)) = -1
    have h := sign_or (σ (Fin.last n))
    omega

theorem lineSign_cases (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) :
    lineSign y σ = 0 ∨ lineSign y σ = 1 ∨ lineSign y σ = -1 := by
  rcases y with i | b
  · have h1 := lineSign_inner i σ
    have h2 := sign_or (σ i.succ)
    have h3 := sign_or (σ i.castSucc)
    omega
  · exact Or.inr (lineSign_end b σ)

theorem lineFlip_of_zero (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) (h : lineSign y σ = 0) :
    lineFlip y σ = σ := by
  rcases y with i | b
  · have h1 := lineSign_inner i σ
    have h2 : σ i.succ = σ i.castSucc := sgn_injective (by omega)
    funext j
    change σ (Equiv.swap i.castSucc i.succ j) = σ j
    by_cases h3 : j = i.castSucc
    · rw [h3, Equiv.swap_apply_left, h2]
    · by_cases h4 : j = i.succ
      · rw [h4, Equiv.swap_apply_right, h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
  · have h1 := lineSign_end b σ
    exact absurd h (by omega)

theorem lineFlip_opp (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) :
    lineFlip y (fun j ↦ !σ j) = fun j ↦ !lineFlip y σ j := by
  rcases y with i | b
  · rfl
  · funext j
    change turn (cond b (Fin.last n) 0) (fun j ↦ !σ j) j = !turn (cond b (Fin.last n) 0) σ j
    by_cases h : j = cond b (Fin.last n) 0
    · rw [h, turn_self, turn_self]
    · rw [turn_of_ne h, turn_of_ne h]

theorem lineSign_opp (y : Fin n ⊕ Bool) (σ : Fin (n + 1) → Bool) :
    lineSign y (fun j ↦ !σ j) = -lineSign y σ := by
  rcases y with i | b
  · have h1 := lineSign_inner i σ
    have h2 : 2 * lineSign (Sum.inl i) (fun j ↦ !σ j) =
        sgn (!σ i.succ) - sgn (!σ i.castSucc) := lineSign_inner i fun j ↦ !σ j
    rw [sgn_not, sgn_not] at h2
    omega
  · cases b
    · exact sgn_not (σ 0)
    · change -sgn (!σ (Fin.last n)) = - -sgn (σ (Fin.last n))
      rw [sgn_not]

/-- **Balance**: there are as many minima as maxima, if the ends are counted with weight `1 / 2`. -/
theorem line_balance (σ : Fin (n + 1) → Bool) :
    ∑ y : Fin n ⊕ Bool, lineCoef y * (lineSign y σ : ℝ) = 0 := by
  have h1 : ∀ i : Fin n, (lineSign (Sum.inl i) σ : ℝ) =
      ((sgn (σ i.succ) : ℝ) - (sgn (σ i.castSucc) : ℝ)) / 2 := by
    intro i
    have h : (2 : ℝ) * (lineSign (Sum.inl i) σ : ℝ) =
        (sgn (σ i.succ) : ℝ) - (sgn (σ i.castSucc) : ℝ) := by
      exact_mod_cast lineSign_inner i σ
    linarith
  have h2 : ∑ j, (sgn (σ j) : ℝ) =
      ∑ i : Fin n, (sgn (σ i.castSucc) : ℝ) + (sgn (σ (Fin.last n)) : ℝ) :=
    Fin.sum_univ_castSucc _
  have h3 : ∑ j, (sgn (σ j) : ℝ) = (sgn (σ 0) : ℝ) + ∑ i : Fin n, (sgn (σ i.succ) : ℝ) :=
    Fin.sum_univ_succ _
  have h4 : ∑ i : Fin n, (1 : ℝ) * (lineSign (Sum.inl i) σ : ℝ) =
      (∑ i : Fin n, (sgn (σ i.succ) : ℝ) - ∑ i : Fin n, (sgn (σ i.castSucc) : ℝ)) / 2 := by
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun i _ ↦ by rw [one_mul, h1]
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  change ∑ i : Fin n, (1 : ℝ) * (lineSign (Sum.inl i) σ : ℝ) +
    (1 / 2 * ((-sgn (σ (Fin.last n)) : ℤ) : ℝ) + 1 / 2 * ((sgn (σ 0) : ℤ) : ℝ)) = 0
  rw [h4, Int.cast_neg]
  linarith

/-- The steps in a box, with the flips at the sites and at the ends. -/
noncomputable def lineFlips (n : ℕ) (o : Fin n) :
    Variance.Flips (Fin (n + 1) → Bool) (Fin n ⊕ Bool) where
  flip := lineFlip
  sgn := lineSign
  lift := lineLift o
  coef := lineCoef
  opp σ j := !σ j
  flip_flip := lineFlip_lineFlip
  sgn_flip := lineSign_lineFlip
  sgn_cases := lineSign_cases
  flip_of_zero := lineFlip_of_zero
  lift_le := by
    rintro (i | b)
    · change -2 ≤ (if i = o then (1 : ℤ) else 0) ∧ (if i = o then (1 : ℤ) else 0) ≤ 2
      split_ifs <;> omega
    · change -2 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 2
      omega
  coef_nonneg := by
    rintro (i | b)
    · exact zero_le_one
    · exact one_half_pos.le
  balance := line_balance
  opp_opp σ := funext fun j ↦ Bool.not_not (σ j)
  sgn_opp := lineSign_opp
  flip_opp := lineFlip_opp

end GroupApproximation.Growth.Squeeze
