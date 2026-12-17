import GroupApproximation.TwoTapes.Unseen.Average
import GroupApproximation.TwoTapes.Unseen.Linear

/-!
# A move that nobody sees, in every group with cheap copies

This is the general form of the theorem about the hotel.  Let `G` be a countable group with the conditions of the theorem "Cheap
copies look commutative".  Let `c` commute with all of `G` and have square `1`.  Suppose that `c = z x z x`, where `z` is in `A`,
both `z` and `x` have square `1`, and `x` commutes with `e z e⁻¹` for some `e` in `A`.  Then no imitation of `G` sees `c`, for
either ruler.

The proof: in the limit `e` and `z` commute, so `z` and `e z e⁻¹` have nearly the same matrix.  This is the case of the average
norm.  So `c` stays away from `-1` in every good enough model for the average norm, and then also in every good enough model for
the operator norm.  This gives the other case.

The theorem "Cheap copies look commutative" is an argument here, `H`.  It is proved in other files.
-/

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

/-- **A move that nobody sees,** in every group with cheap copies, for either ruler. -/
theorem unseen_of_cheapCopies (H : CheapCopies) {S G : Type} [Fintype S] [Group G] [Countable G] {s : S → G} {σ : G}
    (hs : ∀ t, s t * s t = 1) (hσ : σ * σ = 1)
    (hA : ∀ a ∈ Subgroup.closure (Set.range s), ∀ b ∈ Subgroup.closure (Set.range s), Commute a (σ * b * σ))
    (hrooms : ∀ ε : ℝ, 0 < ε → ∃ n l : ℕ, 1 ≤ n ∧ (l : ℝ) ≤ ε * √n ∧ Nonempty (Rooms s σ n l))
    {c z x e : G} (hc : ∀ g, Commute c g) (hc2 : c * c = 1) (hcz : c = z * x * z * x)
    (hz : z ∈ Subgroup.closure (Set.range s)) (hz2 : z * z = 1) (hx2 : x * x = 1)
    (he : e ∈ Subgroup.closure (Set.range s)) (hxe : Commute x (e * z * e⁻¹)) :
    (∀ φ : Text.Seq G, φ.IsOpModel → Tendsto (fun n => ‖(φ.map n c : Mat (φ.d n)) - 1‖) atTop (𝓝 0)) ∧
      ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  have h1 : e * z = e * z * e⁻¹ * e := (inv_mul_cancel_right (e * z) e).symm
  have h3 : z * x = c * (x * z) := by
    have h4 : ∀ g, x * (x * g) = g := fun g => by rw [← mul_assoc, hx2, one_mul]
    rw [hcz]
    simp only [mul_assoc, h4, hz2, mul_one]
  have h5 : ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0) :=
    fun φ hφ => tendsto_of_comm hφ h1 hxe.eq.symm h3 (H S G s σ hs hσ hA hrooms φ hφ e he z hz)
  exact ⟨fun φ hφ => tendsto_of_awayOp (awayFromMinusOne_of_unseen hc2 (fun g => (hc g).eq) h5).awayOp hφ, h5⟩

end GroupApproximation.TwoTapes.Unseen
