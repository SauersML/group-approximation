import GroupApproximation.TwoTapes.Exact
import GroupApproximation.TwoTapes.Hotel.Rooms

/-!
# The warm-up: no errors

This is the warm-up of Section 1.  In a homomorphism from the group of the hotel to the invertible matrices of one
size, `c` goes to `1`.  *What does not feel the first room feels no room at all* (`commute_of_first`).  The switch
of the second room does not feel the first room.  So it commutes with the check of the second room, and then
`c = 1`.

The text has complex matrices and compares dimensions.  Here the matrices may have entries in any commutative
Noetherian ring, and `E` is any algebra that is a finite module over it (`GroupApproximation.TwoTapes.Exact`).
-/

namespace GroupApproximation.TwoTapes.Hotel

variable {S G : Type} [Group G] (D : Hotel S G) {E : Type*} [Ring E]

/-- What does not feel the first room feels no room at all. -/
theorem commute_of_first (R : Type*) [CommRing R] [Algebra R E] [IsNoetherian R E] (f : G →* E) {a : E}
    (ha : ∀ b ∈ D.A, Commute a (f (D.copy 0 b))) : ∀ b ∈ D.A, Commute a (f b) := by
  have h1 : (D.p 0 * D.σ)⁻¹ = D.σ * D.p 0 := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_assoc, D.σ_cancel, D.p_sq]
  have h2 : ∀ b, D.p 0 * D.σ * b * (D.p 0 * D.σ)⁻¹ = D.copy 0 b := fun b => by
    rw [h1, copy]
    simp only [mul_assoc]
  refine commute_of_conj_subset R f (V := D.copy 0 '' (D.A : Set G)) (U := (D.A : Set G))
    (g := D.p 0 * D.σ) ?_ ?_ ?_
  · rintro _ ⟨b, hb, rfl⟩
    exact D.copy_mem' 0 hb
  · intro b hb
    rw [h2]
    exact ⟨b, hb, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ha b hb

/-- **Without errors, `c` goes to `1`.** -/
theorem map_c_eq_one (R : Type*) [CommRing R] [Algebra R E] [IsNoetherian R E] (f : G →* E) :
    f D.c = 1 := by
  -- the switch of the second room does not feel the first room
  have h1 : ∀ b ∈ D.A, Commute (f (D.sw 1)) (f (D.copy 0 b)) := fun b hb =>
    ((D.copy_comm_sw Nat.one_ne_zero hb).map f).symm
  -- so it does not feel the check of the second room
  have h2 : Commute (f (D.check 1)) (f (D.sw 1)) := (D.commute_of_first R f h1 _ (D.check_mem 1)).symm
  have h3 : D.check 1 * D.sw 1 * (D.check 1)⁻¹ * (D.sw 1)⁻¹ = D.c := by
    rw [D.check_sw]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  rw [← h3]
  exact map_commutator_eq_one h2

end GroupApproximation.TwoTapes.Hotel
