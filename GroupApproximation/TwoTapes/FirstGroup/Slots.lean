import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Double commutators

The rooms of the first group are the points of `Place × Slot` with `Slot = ℤ × ℤ`.  Something that is done in the quarter
`0 ≤ k`, `0 ≤ l` of all slots can be cut down to the slot `(0, 0)` by commutators with two shifts: `S` moves `k` to `k + 1`, and `s`
moves `l` to `l + 1` where `0 ≤ k`.  If `x` works in the quarter, then `⁅x, S⁆` works in the slots `(0, l)` with `0 ≤ l`; the
commutator `⁅s, S⁆` moves `l` to `l + 1` where `k = 0`; and `⁅⁅x, S⁆, ⁅s, S⁆⁆` works in the slot `(0, 0)` only.

`double_commutator` says this for families of elements of any group `K`, one for each slot.  It is used twice: for permutations of
the places, and for families of elements of the group that is constructed.
-/

namespace GroupApproximation.TwoTapes.FirstGroup

open scoped commutatorElement

abbrev Slot : Type := ℤ × ℤ

variable {K H : Type*} [Group K] [Group H]

/-- `t` in the quarter of all slots -/
def quarter (t : K) : Slot → K := fun z => if 0 ≤ z.1 ∧ 0 ≤ z.2 then t else 1

/-- `t` in the slot `(0, 0)` -/
def corner (t : K) : Slot → K := fun z => if z.1 = 0 ∧ z.2 = 0 then t else 1

/-- the inverse of the shift `S` -/
def backS (z : Slot) : Slot := (z.1 - 1, z.2)

/-- the inverse of the shift `s` -/
def backs (z : Slot) : Slot := (z.1, if 0 ≤ z.1 then z.2 - 1 else z.2)

theorem commutator_of_semiconj {q x y : H} (h : SemiconjBy q x y) : ⁅x, q⁆ = x * y⁻¹ := by
  rw [commutatorElement_def, mul_assoc x q, (h.inv_right).eq, ← mul_assoc, mul_inv_cancel_right]

/-- **Double commutators.**  `Θ` turns a family of elements of `K`, one for each slot, into one element of `H`; and `S`, `s` shift
the slots. -/
theorem double_commutator (Θ : (Slot → K) →* H) {S s : H} (hS : ∀ e, SemiconjBy S (Θ e) (Θ (e ∘ backS)))
    (hs : ∀ e, SemiconjBy s (Θ e) (Θ (e ∘ backs))) (t : K) : ⁅⁅Θ (quarter t), S⁆, ⁅s, S⁆⁆ = Θ (corner t) := by
  let row : ℤ → ℤ → Slot → K := fun k l z => if z.1 = k ∧ l ≤ z.2 then t else 1
  have h1 : ⁅Θ (quarter t), S⁆ = Θ (row 0 0) := by
    rw [commutator_of_semiconj (hS _), ← map_inv, ← map_mul]
    congr 1
    funext z
    show (if 0 ≤ z.1 ∧ 0 ≤ z.2 then t else 1) * (if 0 ≤ z.1 - 1 ∧ 0 ≤ z.2 then t else 1)⁻¹ = if z.1 = 0 ∧ 0 ≤ z.2 then t else 1
    split_ifs <;> first | omega | simp
  have h2 : SemiconjBy S (Θ (row (-1) 0)) (Θ (row 0 0)) := by
    have h := hS (row (-1) 0)
    have e : row (-1) 0 ∘ backS = row 0 0 := by
      funext z
      exact if_congr (show z.1 - 1 = -1 ∧ 0 ≤ z.2 ↔ z.1 = 0 ∧ 0 ≤ z.2 by omega) rfl rfl
    rwa [e] at h
  have h3 : SemiconjBy s (Θ (row (-1) 0)) (Θ (row (-1) 0)) := by
    have h := hs (row (-1) 0)
    have e : row (-1) 0 ∘ backs = row (-1) 0 := by
      funext z
      refine if_congr (show z.1 = -1 ∧ 0 ≤ (if 0 ≤ z.1 then z.2 - 1 else z.2) ↔ z.1 = -1 ∧ 0 ≤ z.2 from ?_) rfl rfl
      split_ifs <;> omega
    rwa [e] at h
  have h4 : SemiconjBy s (Θ (row 0 0)) (Θ (row 0 1)) := by
    have h := hs (row 0 0)
    have e : row 0 0 ∘ backs = row 0 1 := by
      funext z
      refine if_congr (show z.1 = 0 ∧ 0 ≤ (if 0 ≤ z.1 then z.2 - 1 else z.2) ↔ z.1 = 0 ∧ 1 ≤ z.2 from ?_) rfl rfl
      split_ifs <;> omega
    rwa [e] at h
  have h5 : SemiconjBy ⁅s, S⁆ (Θ (row 0 0)) (Θ (row 0 1)) := by
    rw [commutatorElement_def]
    exact ((h4.mul_left h2).mul_left h3.inv_symm_left).mul_left h2.inv_symm_left
  rw [h1, commutator_of_semiconj h5, ← map_inv, ← map_mul]
  congr 1
  funext z
  show (if z.1 = 0 ∧ 0 ≤ z.2 then t else 1) * (if z.1 = 0 ∧ 1 ≤ z.2 then t else 1)⁻¹ = if z.1 = 0 ∧ z.2 = 0 then t else 1
  split_ifs <;> first | omega | simp

/-! ### Permutations of the places -/

section perm

variable {Y : Type}

/-- A permutation of `Y` in each slot. -/
def inSlots : (Slot → Equiv.Perm Y) →* Equiv.Perm (Y × Slot) where
  toFun e :=
    { toFun := fun x => (e x.2 x.1, x.2)
      invFun := fun x => ((e x.2)⁻¹ x.1, x.2)
      left_inv := fun _ => Prod.ext (Equiv.symm_apply_apply _ _) rfl
      right_inv := fun _ => Prod.ext (Equiv.apply_symm_apply _ _) rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- the shift `k ↦ k + 1` -/
def shiftS : Equiv.Perm (Y × Slot) where
  toFun x := (x.1, (x.2.1 + 1, x.2.2))
  invFun x := (x.1, backS x.2)
  left_inv _ := Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl)
  right_inv _ := Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)

/-- the shift `l ↦ l + 1` where `0 ≤ k` -/
def shifts : Equiv.Perm (Y × Slot) where
  toFun x := (x.1, (x.2.1, if 0 ≤ x.2.1 then x.2.2 + 1 else x.2.2))
  invFun x := (x.1, backs x.2)
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (if 0 ≤ x.2.1 then (if 0 ≤ x.2.1 then x.2.2 + 1 else x.2.2) - 1 else if 0 ≤ x.2.1 then x.2.2 + 1 else x.2.2) = x.2.2
    split_ifs <;> omega
  right_inv x := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (if 0 ≤ x.2.1 then (if 0 ≤ x.2.1 then x.2.2 - 1 else x.2.2) + 1 else if 0 ≤ x.2.1 then x.2.2 - 1 else x.2.2) = x.2.2
    split_ifs <;> omega

theorem shiftS_inv (x : Y × Slot) : (shiftS : Equiv.Perm (Y × Slot))⁻¹ x = (x.1, backS x.2) := rfl

theorem shifts_inv (x : Y × Slot) : (shifts : Equiv.Perm (Y × Slot))⁻¹ x = (x.1, backs x.2) := rfl

/-- The double commutator of permutations. -/
theorem double_commutator_perm (t : Equiv.Perm Y) :
    ⁅⁅inSlots (quarter t), (shiftS : Equiv.Perm (Y × Slot))⁆, ⁅(shifts : Equiv.Perm (Y × Slot)), (shiftS : Equiv.Perm (Y × Slot))⁆⁆
      = inSlots (corner t) := by
  refine double_commutator inSlots (fun e => ?_) (fun e => ?_) t
  · refine Equiv.ext fun x => ?_
    show (e x.2 x.1, (x.2.1 + 1, x.2.2)) = (e (backS (x.2.1 + 1, x.2.2)) x.1, (x.2.1 + 1, x.2.2))
    have h : backS (x.2.1 + 1, x.2.2) = x.2 := Prod.ext (add_sub_cancel_right _ _) rfl
    rw [h]
  · refine Equiv.ext fun x => ?_
    have h : backs (shifts x).2 = x.2 := congrArg Prod.snd (shifts.symm_apply_apply x)
    show (e x.2 x.1, (shifts x).2) = (e (backs (shifts x).2) x.1, (shifts x).2)
    rw [h]

theorem inSlots_corner_inv (t : Equiv.Perm Y) (y : Y) : (inSlots (corner t))⁻¹ (y, (0, 0)) = (t⁻¹ y, (0, 0)) := rfl

theorem inSlots_corner_inv_of_ne (t : Equiv.Perm Y) (y : Y) {z : Slot} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) :
    (inSlots (corner t))⁻¹ (y, z) = (y, z) := by
  show ((corner t z)⁻¹ y, z) = (y, z)
  rw [corner, if_neg hz, inv_one]; rfl

end perm

end GroupApproximation.TwoTapes.FirstGroup
