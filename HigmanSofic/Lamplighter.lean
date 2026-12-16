/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HigmanSofic.ChainModel

/-!
# The lamplighter on a circle

A lamplighter stands at one of `K` places of a circle; at every place there is a
lamp with `K` states. The first generator moves the lamplighter by one place, the
second one turns the lamp where they stand by one step. A word that fixes one
state of this system fixes all of them, because the symmetries of the system act
transitively.
-/

@[expose] public section

set_option autoImplicit false

open Function
open FreeGroup (of)

namespace HigmanSofic

variable (K : ℕ)

/-- The states: the lamps and the place of the lamplighter. -/
abbrev Lamps : Type := (ZMod K → ZMod K) × ZMod K

/-- Move by one place. -/
def lampWalk : Equiv.Perm (Lamps K) where
  toFun d := (d.1, d.2 + 1)
  invFun d := (d.1, d.2 - 1)
  left_inv d := by simp
  right_inv d := by simp

/-- Turn the lamp at the current place. -/
def lampTurn : Equiv.Perm (Lamps K) where
  toFun d := (update d.1 d.2 (d.1 d.2 + 1), d.2)
  invFun d := (update d.1 d.2 (d.1 d.2 - 1), d.2)
  left_inv d := by simp
  right_inv d := by simp

/-- The action of the free group on two letters. -/
def lampAct : FreeGroup Bool →* Equiv.Perm (Lamps K) :=
  FreeGroup.lift fun b => match b with
    | false => lampWalk K
    | true => lampTurn K

theorem lampAct_walk : lampAct K (of false) = lampWalk K := FreeGroup.lift_apply_of

theorem lampAct_turn : lampAct K (of true) = lampTurn K := FreeGroup.lift_apply_of

variable {K}

/-- A symmetry: rotate the circle by `q` and turn the lamp at `j` by `w j`. -/
def lampSymm (q : ZMod K) (w : ZMod K → ZMod K) (d : Lamps K) : Lamps K :=
  (fun j => d.1 (j - q) + w j, d.2 + q)

theorem lampSymm_act (q : ZMod K) (w : ZMod K → ZMod K) (e : FreeGroup Bool) (d : Lamps K) :
    lampSymm q w (lampAct K e d) = lampAct K e (lampSymm q w d) := by
  refine equivariant (f := lampSymm q w) (fun b d => ?_) e d
  cases b with
  | false =>
    rw [lampAct_walk]
    refine Prod.ext rfl ?_
    change d.2 + 1 + q = d.2 + q + 1
    ring
  | true =>
    rw [lampAct_turn]
    refine Prod.ext (funext fun j => ?_) rfl
    change update d.1 d.2 (d.1 d.2 + 1) (j - q) + w j =
      update (fun j => d.1 (j - q) + w j) (d.2 + q) (d.1 (d.2 + q - q) + w (d.2 + q) + 1) j
    by_cases hj : j = d.2 + q
    · subst hj
      rw [add_sub_cancel_right, update_self, update_self]
      ring
    · have hj' : j - q ≠ d.2 := fun h => hj (by rw [← h, sub_add_cancel])
      rw [update_of_ne hj, update_of_ne hj']

/-- A word that fixes one state fixes all states. -/
theorem lampAct_eq_one {e : FreeGroup Bool} {d : Lamps K} (h : lampAct K e d = d) :
    lampAct K e = 1 := by
  refine Equiv.ext fun d' => ?_
  have h1 : lampSymm (d'.2 - d.2) (fun j => d'.1 j - d.1 (j - (d'.2 - d.2))) d = d' := by
    refine Prod.ext (funext fun j => ?_) ?_
    · change d.1 (j - (d'.2 - d.2)) + (d'.1 j - d.1 (j - (d'.2 - d.2))) = d'.1 j
      ring
    · change d.2 + (d'.2 - d.2) = d'.2
      ring
  rw [← h1, ← lampSymm_act, h, Equiv.Perm.one_apply]

/-- The powers of a generator that act trivially have exponents divisible by `K`. -/
theorem dvd_of_lampAct {b : Bool} {j : ℤ} (h : lampAct K (of b ^ j) = 1) : (K : ℤ) ∣ j := by
  have h1 : (lampAct K (of b) ^ j) ((fun _ => 0, 0) : Lamps K) = (fun _ => 0, 0) := by
    rw [← map_zpow, h, Equiv.Perm.one_apply]
  cases b with
  | false =>
    rw [lampAct_walk] at h1
    exact dvd_of_clock (θ := fun d : Lamps K => d.2) (fun d => rfl) h1
  | true =>
    rw [lampAct_turn] at h1
    exact dvd_of_clock (σ := lampTurn K) (θ := fun d : Lamps K => d.1 d.2)
      (fun d => by
        change update d.1 d.2 (d.1 d.2 + 1) d.2 = d.1 d.2 + 1
        exact update_self _ _ _) h1

end HigmanSofic
