import GroupApproximation.TwoTapes.Unseen.Linear
import GroupApproximation.TwoTapes.Unseen.Statement

/-!
# A move that nobody sees, in every group with cheap copies

This is the general form of Theorem 2, the theorem about the hotel.  In the paper it is the paragraph after "Back to the hotel".
Let `G` be a countable group with the conditions of the theorem "Cheap copies look commutative".  Let `c` commute with all of
`G` and have square `1`.  Suppose that `c = z x z x`, where `z` is in `A`, both `z` and `x` have square `1`, and `x` commutes
with `e z e⁻¹` for some `e` in `A`.  Then no imitation of `G` sees `c`, for either ruler.

* `tendsto_of_comm`: in the limit `e` and `z` commute, so `z` and `e z e⁻¹` have nearly the same matrix.  But `e z e⁻¹` commutes
  with `x`, and `z x = c x z`.  So the matrix of `c` is nearly `1`.  This is the case of the average norm;
* `unseen_of_cheapCopies`: both cases.  By the first one, `c` stays away from `-1` in every good enough model for the average
  norm, and so in every good enough model for the operator norm.

The theorem "Cheap copies look commutative" is an argument here, `H`.  It is proved in other files.
-/

open Filter Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

variable {G : Type} [Group G]

/-- Let `e z = z' e`, let `z'` commute with `x`, and let `z x = c x z`.  If `e` and `z` commute in the limit, then `c` is not
seen. -/
theorem tendsto_of_comm {φ : Text.Seq G} (hφ : φ.IsModel) {e z z' x c : G} (h1 : e * z = z' * e) (h2 : z' * x = x * z')
    (h3 : z * x = c * (x * z))
    (h : Tendsto (fun n => mnorm ((φ.map n e : Mat (φ.d n)) * (φ.map n z : Mat (φ.d n))
      - (φ.map n z : Mat (φ.d n)) * (φ.map n e : Mat (φ.d n)))) atTop (𝓝 0)) :
    Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  refine Text.tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
  have hδ : 0 < ε / 8 := by positivity
  filter_upwards [Text.le_of_tendsto_zero h hδ, eventually_late hφ (late_eq h1 hδ), eventually_late hφ (late_eq h2 hδ),
    eventually_late hφ (late_mul z x hδ), eventually_late hφ (late_mul c (x * z) hδ),
    eventually_late hφ (late_mul x z hδ)] with n a1 a2 a3 a4 a5 a6
  obtain ⟨E, hE⟩ : ∃ E : UMat (φ.d n), E = φ.map n e := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : UMat (φ.d n), Z = φ.map n z := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z' : UMat (φ.d n), Z' = φ.map n z' := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : UMat (φ.d n), X = φ.map n x := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : UMat (φ.d n), C = φ.map n c := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : UMat (φ.d n), W = φ.map n (x * z) := ⟨_, rfl⟩
  simp only [h3] at a4
  simp only [← hE, ← hZ, ← hZ', ← hX, ← hC, ← hW] at a1 a2 a3 a4 a5 a6 ⊢
  -- `z` and `z'` have nearly the same matrix
  have b1 : mnorm ((Z : Mat (φ.d n)) - (Z' : Mat (φ.d n))) ≤ 2 * (ε / 8) := by
    rw [← mnorm_mul_unitary _ E, Matrix.sub_mul]
    rw [mnorm_sub_rev] at a1
    linarith [mnorm_sub_le ((Z : Mat (φ.d n)) * (E : Mat (φ.d n))) ((E : Mat (φ.d n)) * (Z : Mat (φ.d n)))
      ((Z' : Mat (φ.d n)) * (E : Mat (φ.d n)))]
  have b2 : mnorm ((Z : Mat (φ.d n)) * (X : Mat (φ.d n)) - (Z' : Mat (φ.d n)) * (X : Mat (φ.d n))) ≤ 2 * (ε / 8) := by
    rw [← Matrix.sub_mul, mnorm_mul_unitary]
    exact b1
  have b3 : mnorm ((X : Mat (φ.d n)) * (Z' : Mat (φ.d n)) - (X : Mat (φ.d n)) * (Z : Mat (φ.d n))) ≤ 2 * (ε / 8) := by
    rw [← Matrix.mul_sub, mnorm_unitary_mul, mnorm_sub_rev]
    exact b1
  -- the way from `c (x z)` to `x z`
  obtain ⟨V, hV⟩ : ∃ V : Mat (φ.d n), V = (φ.map n (c * (x * z)) : Mat (φ.d n)) := ⟨_, rfl⟩
  rw [← hV] at a4 a5
  rw [mnorm_sub_rev] at a5 a6
  have e1 : mnorm ((C : Mat (φ.d n)) - 1) = mnorm ((C : Mat (φ.d n)) * (W : Mat (φ.d n)) - (W : Mat (φ.d n))) := by
    rw [← mnorm_mul_unitary _ W, Matrix.sub_mul, Matrix.one_mul]
  rw [e1]
  have t1 := mnorm_sub_le ((C : Mat (φ.d n)) * (W : Mat (φ.d n))) V (W : Mat (φ.d n))
  have t2 := mnorm_sub_le V ((Z : Mat (φ.d n)) * (X : Mat (φ.d n))) (W : Mat (φ.d n))
  have t3 := mnorm_sub_le ((Z : Mat (φ.d n)) * (X : Mat (φ.d n))) ((Z' : Mat (φ.d n)) * (X : Mat (φ.d n)))
    (W : Mat (φ.d n))
  have t4 := mnorm_sub_le ((Z' : Mat (φ.d n)) * (X : Mat (φ.d n))) ((X : Mat (φ.d n)) * (Z' : Mat (φ.d n)))
    (W : Mat (φ.d n))
  have t5 := mnorm_sub_le ((X : Mat (φ.d n)) * (Z' : Mat (φ.d n))) ((X : Mat (φ.d n)) * (Z : Mat (φ.d n)))
    (W : Mat (φ.d n))
  linarith

/-- **A move that nobody sees,** in every group with cheap copies, for either ruler. -/
theorem unseen_of_cheapCopies (H : CheapCopies) {S : Type} [Fintype S] [Countable G] {s : S → G} {σ : G}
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
