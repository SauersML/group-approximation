import GroupApproximation.TwoTapes.Exact
import GroupApproximation.TwoTapes.Lamps.Data
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Group

/-!
# The warm-up: no errors

Let the lamp group act by invertible matrices of one size, over a field or a commutative Noetherian ring.  Then the
central element `c` acts as the identity.

*Proof.*  A program of one half behind one door is a program of the other half behind every other door.  So each half
contains a conjugate of the other one, and `commute_of_conj_subset` applies: what commutes with one half, seen from one
room, commutes with the other half, seen from another room.  The switch `y` commutes with one half.  Going through
three rooms, its matrix commutes with that of the program `z` of the other half.  But `z y = c y z`.
-/

namespace GroupApproximation.TwoTapes.Lamps

variable {P G E : Type*} [Group P] [Group G] [Ring E]

/-- A program of the half `!b`, seen through two different doors, is a program of the half `b`. -/
theorem LampData.half_eq (D : LampData P G) (b : Bool) {i j : ℕ} (h : i ≠ j) (a : P) :
    ∃ a', D.half (!b) a = (D.door b i)⁻¹ * D.door b j * D.half b a' * ((D.door b i)⁻¹ * D.door b j)⁻¹ := by
  obtain ⟨a', ha⟩ := D.door_spec b i j h a
  exact ⟨D.zero a', by rw [← ha, mul_inv_cancel_right]⟩

/-- The change of all signs in one half and the switch in it commute in every representation of finite dimension
(more generally, in every algebra that is Noetherian as a module). -/
theorem commute_sign_switch (R : Type*) [CommRing R] [Algebra R E] [IsNoetherian R E] (D : LampData P G)
    (f : G →* E) :
    Commute (f (D.half true D.z)) (f (D.y false)) := by
  have hin : ∀ i j : ℕ, i ≠ j → ∀ a, ∃ a', D.half true a = (D.door false i)⁻¹ * D.door false j
      * D.half false a' * ((D.door false i)⁻¹ * D.door false j)⁻¹ := fun _ _ h a => D.half_eq false h a
  have hout : ∀ a, ∃ a', D.half false a = (D.door true 0)⁻¹ * D.door true 1
      * D.half true a' * ((D.door true 0)⁻¹ * D.door true 1)⁻¹ := fun a => D.half_eq true zero_ne_one a
  have key : Commute
      (f ((D.door false 1)⁻¹ * D.door false 0 * D.y false * ((D.door false 1)⁻¹ * D.door false 0)⁻¹))
      (f ((D.door false 1)⁻¹ * D.door false 0 * D.half true D.z
        * ((D.door false 1)⁻¹ * D.door false 0)⁻¹)) := by
    refine commute_of_conj_subset R f
      (V := {h | ∃ a, h = (D.door false 1)⁻¹ * D.door false 2 * D.half true a
        * ((D.door false 1)⁻¹ * D.door false 2)⁻¹})
      (U := Set.range (D.half false)) ?_
      (g := (D.door false 1)⁻¹ * D.door false 2 * ((D.door true 0)⁻¹ * D.door true 1)⁻¹) ?_ ?_ _ ?_
    · -- the other half, seen through the doors 2 and 1, lies in this half
      rintro _ ⟨a, rfl⟩
      obtain ⟨a', ha⟩ := hin 2 1 (by decide) a
      exact ⟨a', by rw [ha]; group⟩
    · -- and it contains a conjugate of this half
      rintro _ ⟨a, rfl⟩
      obtain ⟨a', ha⟩ := hout a
      exact ⟨a', by rw [ha]; group⟩
    · -- seen from the room 0, it commutes with the switch
      rintro _ ⟨a, rfl⟩
      obtain ⟨a', ha⟩ := hin 2 0 (by decide) a
      have h1 : (D.door false 1)⁻¹ * D.door false 2 * D.half true a * ((D.door false 1)⁻¹ * D.door false 2)⁻¹
          = (D.door false 1)⁻¹ * D.door false 0 * D.half false a'
            * ((D.door false 1)⁻¹ * D.door false 0)⁻¹ := by rw [ha]; group
      rw [h1]
      exact ((Commute.conj_iff ((D.door false 1)⁻¹ * D.door false 0)).2 (D.y_comm false a').symm).map f
    · obtain ⟨a', ha⟩ := hin 0 1 (by decide) D.z
      exact ⟨a', by rw [ha]; group⟩
  rw [map_mul f _ ((D.door false 1)⁻¹ * D.door false 0)⁻¹, map_mul f _ (D.y false)] at key
  exact (commute_of_conj key).symm

/-- **The warm-up.**  In every representation of finite dimension (more generally, in every algebra that is
Noetherian as a module) the central element `c` is `1`. -/
theorem hom_central (R : Type*) [CommRing R] [Algebra R E] [IsNoetherian R E] (D : LampData P G)
    (f : G →* E) : f D.c = 1 := by
  have h : D.c = D.half true D.z * D.y false * (D.half true D.z)⁻¹ * (D.y false)⁻¹ := by
    rw [show D.half true D.z * D.y false = D.c * (D.y false * D.half true D.z) from D.sign false]
    group
  rw [h]
  exact map_commutator_eq_one (commute_sign_switch R D f)

/-- There is a countable group with an element `c ≠ 1` which acts trivially in every representation of finite
dimension, over every field.  Such groups are well known, for example every finitely generated infinite simple
group; the point here is the short argument for the lamp group. -/
theorem exists_countable_not_linear : ∃ (G : Type) (_ : Group G) (c : G), Countable G ∧ c ≠ 1 ∧
    ∀ (K : Type*) [Field K] (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) K), ρ c = 1 := by
  obtain ⟨P, G, _, _, D, hG, hc⟩ := exists_lampData
  exact ⟨G, inferInstance, D.c, hG, hc, fun K _ d ρ => Units.ext
    (hom_central K D ((Units.coeHom (Matrix (Fin d) (Fin d) K)).comp ρ))⟩

end GroupApproximation.TwoTapes.Lamps
