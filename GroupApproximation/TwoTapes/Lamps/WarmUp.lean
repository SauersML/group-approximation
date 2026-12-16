import GroupApproximation.TwoTapes.Lamps.Data
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Group

/-!
# The warm-up: finite quotients

In every finite quotient of the lamp group the central element `c` dies.  This is the argument of the
main theorem without errors.  Behind the door `i` there is a group of programs of each half.  A program
of one half behind one door is a program of the other half behind every other door.  All these groups are
finite and of equal size, so three rooms force the two groups behind one door to be equal.  But the switch
`y b` commutes with one of them, and with the other only up to `c`.
-/

namespace GroupApproximation.TwoTapes.Lamps

variable {P G Q : Type*} [Group P] [Group G] [Group Q]

/-- The programs of the half `x` behind the door `i`, in a quotient. -/
def room (D : LampData P G) (f : G →* Q) (b x : Bool) (i : ℕ) : Subgroup Q :=
  ((f.comp (D.half x)).range).map (MulAut.conj (f (D.door b i))).toMonoidHom

theorem room_le (D : LampData P G) (f : G →* Q) (b : Bool) {i j : ℕ} (h : i ≠ j) :
    room D f b (!b) i ≤ room D f b b j := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨a', ha⟩ := D.door_spec b i j h a
  refine ⟨f (D.half b (D.zero a')), ⟨D.zero a', rfl⟩, ?_⟩
  show f (D.door b j) * f (D.half b (D.zero a')) * (f (D.door b j))⁻¹
    = f (D.door b i) * f (D.half (!b) a) * (f (D.door b i))⁻¹
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  refine congrArg f ?_
  have h1 : D.half (!b) a
      = (D.door b i)⁻¹ * D.door b j * D.half b (D.zero a') * ((D.door b i)⁻¹ * D.door b j)⁻¹ := by
    rw [← ha, mul_inv_cancel_right]
  rw [h1]
  group

theorem card_room (D : LampData P G) (f : G →* Q) (b x : Bool) (i : ℕ) :
    Nat.card (room D f b x i) = Nat.card (f.comp (D.half x)).range :=
  Subgroup.card_map_of_injective (MulAut.conj (f (D.door b i))).injective

/-- Every homomorphism to a finite group kills the central element. -/
theorem finite_quotient_central [Finite Q] (D : LampData P G) (f : G →* Q) : f D.c = 1 := by
  have hle : ∀ b, Nat.card (f.comp (D.half (!b))).range ≤ Nat.card (f.comp (D.half b)).range := fun b => by
    rw [← card_room D f b (!b) 0, ← card_room D f b b 1]
    exact Subgroup.card_le_of_le (room_le D f b zero_ne_one)
  -- all the groups have the same size, so the inclusions are equalities
  have hrooms : ∀ {i j : ℕ}, i ≠ j → room D f false (!false) i = room D f false false j := fun {i j} h =>
    Subgroup.eq_of_le_of_card_ge (room_le D f false h) (by
      rw [card_room, card_room]
      exact hle true)
  -- three rooms
  have h0 : room D f false (!false) 0 = room D f false false 0 :=
    ((hrooms (show (0 : ℕ) ≠ 1 by decide)).trans (hrooms (show (2 : ℕ) ≠ 1 by decide)).symm).trans
      (hrooms (show (2 : ℕ) ≠ 0 by decide))
  -- behind the door `0` the two groups are the same
  have h1 : (f.comp (D.half (!false))).range = (f.comp (D.half false)).range :=
    le_antisymm
      ((Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj (f (D.door false 0))).toMonoidHom)
        (MulAut.conj (f (D.door false 0))).injective).1 (le_of_eq h0))
      ((Subgroup.map_le_map_iff_of_injective (f := (MulAut.conj (f (D.door false 0))).toMonoidHom)
        (MulAut.conj (f (D.door false 0))).injective).1 (le_of_eq h0.symm))
  have h2 : f (D.half (!false) D.z) ∈ (f.comp (D.half false)).range := by
    rw [← h1]; exact ⟨D.z, rfl⟩
  obtain ⟨a, ha⟩ := h2
  have h3 : f (D.half (!false) D.z) * f (D.y false) = f (D.y false) * f (D.half (!false) D.z) := by
    rw [← ha]
    show f (D.half false a) * f (D.y false) = f (D.y false) * f (D.half false a)
    rw [← map_mul, (D.y_comm false a).eq, map_mul]
  have h4 := congrArg f (D.sign false)
  rw [map_mul, map_mul, map_mul, h3] at h4
  exact right_eq_mul.1 h4

/-- There is a countable group with an element `c ≠ 1` that every homomorphism to a finite group kills. -/
theorem exists_countable_not_residually_finite : ∃ (G : Type) (_ : Group G) (c : G), Countable G ∧ c ≠ 1 ∧
    ∀ (Q : Type) [Group Q] [Finite Q] (f : G →* Q), f c = 1 := by
  obtain ⟨P, G, _, _, D, hG, hc⟩ := exists_lampData
  exact ⟨G, inferInstance, D.c, hG, hc, fun Q _ _ f => finite_quotient_central D f⟩

end GroupApproximation.TwoTapes.Lamps
