import GroupApproximation.TwoTapes.Unseen.General
import GroupApproximation.TwoTapes.Unseen.Rules
import GroupApproximation.TwoTapes.Unseen.Ten

/-!
# Back to the hotel

The hotel has the rooms and copies of the theorem "Cheap copies look commutative", for every number of rooms, and each `s_+` is a
product of at most five elements of `S`.  A product `e` of the two mirrors `f` and `f'` carries room `0` to the next room, and the
check `e z₀ e⁻¹` of the next room does not notice the switch in room `0`.  So the hotel is a special case of
`unseen_of_cheapCopies`: no imitation sees `c`, for either ruler.

The theorem "Cheap copies look commutative" is an argument here, `H`.  It is proved in other files.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Lamps Lamps.SPerm Lamps.Letters Thirteen

variable {T : Type} [DecidableEq T] (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- A product of the two mirrors carries room `0` to the next room.  The check of the next room does not notice the switch. -/
theorem exists_carry : ∃ g ∈ Subgroup.closure (Set.range (prog L e)), Commute (xg L e) (g * zg L e * g⁻¹) := by
  obtain ⟨π, h1, h2⟩ := reach L e 3
  have h3 := L.letter_part π {1} (neg T)
  rw [Set.image_singleton, h2] at h3
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = inG L e (L.part {3} (neg T)) (single_mem L e (four_plus_mem L e .z) 3) := ⟨_, rfl⟩
  have h4 : inG L e _ h1 * zg L e = z₁ * inG L e _ h1 := by
    rw [hz₁, zg, inG_mul, inG_mul]
    exact Subtype.ext (congrArg run h3)
  refine ⟨inG L e _ h1, inG_mem L e h1, ?_⟩
  rw [h4, mul_inv_cancel_right, hz₁]
  exact (commute_of_coe L e (part_comm_switch L (k := 3) (by decide) (neg T)).eq).symm

/-- The hotel has as many cheap copies as one likes. -/
theorem exists_rooms {ε : ℝ} (hε : 0 < ε) :
    ∃ n l : ℕ, 1 ≤ n ∧ (l : ℝ) ≤ ε * √n ∧ Nonempty (Rooms (prog L e) (sig L e) n l) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((5 / ε) ^ 2 + 1)
  have h1 : (1 : ℝ) ≤ n := by linarith [sq_nonneg (5 / ε)]
  have h2 : 5 / ε ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := (div_le_iff₀ hε).1 h2
  refine ⟨n, 5, by exact_mod_cast h1, ?_, ⟨rooms L e n⟩⟩
  rw [mul_comm]
  exact_mod_cast h3

/-- **No imitation of the hotel sees `c`,** for either ruler, if cheap copies look commutative. -/
theorem cg_unseen (H : CheapCopies) :
    (∀ φ : Text.Seq (hotelGroup L e), φ.IsOpModel →
        Tendsto (fun n => ‖(φ.map n (cg L e) : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) ∧
      ∀ φ : Text.Seq (hotelGroup L e), φ.IsModel →
        Tendsto (fun n => mnorm ((φ.map n (cg L e) : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  obtain ⟨g, hg, h⟩ := exists_carry L e
  exact unseen_of_cheapCopies H (rules L e).s_sq (rules L e).σ_sq (mirror_comm L e) (fun ε hε => exists_rooms L e hε)
    (rules L e).c_comm (rules L e).c_sq (rules L e).c_eq (rules L e).z₀_mem (rules L e).z₀_sq (rules L e).x_sq hg h

end GroupApproximation.TwoTapes.Unseen
