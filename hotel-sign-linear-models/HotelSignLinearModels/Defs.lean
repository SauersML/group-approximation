/-
Copyright (c) 2027 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The group: ten generators and finitely many relations
-/

@[expose] public section

-- BEGIN SHARED BLOCK

set_option autoImplicit false

namespace HotelSignLinearModels

/-- The `i`-th of the ten generators of the free group. The numbers `0, …, 6` are the programs
`f, f', ι, f_+, f'_+, ι_+, z_+`, then `7` is the swap `σ`, `8` is the swap `p` and `9` is the switch `x`. -/
def gen (i : Fin 10) : FreeGroup (Fin 10) := FreeGroup.of i

/-- The step `f' f` from one room to the next. -/
def step : FreeGroup (Fin 10) := gen 1 * gen 0

/-- `ι f u f ι`. -/
def fold (u : FreeGroup (Fin 10)) : FreeGroup (Fin 10) := gen 2 * gen 0 * u * gen 0 * gen 2

/-- The seven words `s_+`: the program `s` in all rooms from the first on. -/
def plusWord : Fin 7 → FreeGroup (Fin 10) :=
  ![gen 3, gen 4, gen 5, fold (gen 3), fold (gen 4), fold (gen 5), fold (gen 6)]

/-- What `u` does, `k` rooms further on. -/
def along (k : ℕ) (u : FreeGroup (Fin 10)) : FreeGroup (Fin 10) := step ^ k * u * (step ^ k)⁻¹

/-- For `u = s_+`, the program `s` in one room alone. -/
def only (u : FreeGroup (Fin 10)) : FreeGroup (Fin 10) := u * along 1 u

/-- The `i`-th program. -/
def prog (i : Fin 7) : FreeGroup (Fin 10) := gen (Fin.castLE (by decide) i)

/-- `σ s σ`. -/
def store (i : Fin 7) : FreeGroup (Fin 10) := gen 7 * prog i * gen 7

/-- The word `c = (σ z_+ σ x) ^ 2`. -/
def sign : FreeGroup (Fin 10) := store 6 * gen 9 * (store 6 * gen 9)

/-- The finitely many relations: each of these words is to be `1`. -/
def relations : List (FreeGroup (Fin 10)) :=
  (List.finRange 10).map (fun l => gen l * gen l) ++
  (List.finRange 7).flatMap (fun i => (List.finRange 7).map fun j =>
    store i * prog j * (prog j * store i)⁻¹) ++
  (List.finRange 7).map (fun i => only (plusWord i) * (gen 8 * store i * gen 8)⁻¹) ++
  (List.finRange 2).flatMap (fun k => (List.finRange 7).map fun i =>
    gen 8 * along (k.val + 1) (plusWord i) * (along (k.val + 1) (plusWord i) * gen 8)⁻¹) ++
  (List.finRange 7).map (fun i => gen 9 * prog i * (prog i * gen 9)⁻¹) ++
  [gen 1 * gen 8 * (gen 8 * gen 1)⁻¹, sign * gen 8 * (gen 8 * sign)⁻¹,
    sign * gen 7 * (gen 7 * sign)⁻¹]

-- END SHARED BLOCK

end HotelSignLinearModels
