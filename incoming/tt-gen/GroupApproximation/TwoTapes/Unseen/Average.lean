import GroupApproximation.TwoTapes.Unseen.Late
import GroupApproximation.TwoTapes.Unseen.Statement
import GroupApproximation.TwoTapes.Unseen.Ten

/-!
# The hotel, if cheap copies look commutative

The hotel has the rooms and copies of the general theorem `CheapCopies`, for every number of rooms, and each `s_+` is a product of
at most five elements of `S`.  So in every imitation for the average norm the elements of `A` commute in the limit.  In
particular `z₀`, the check of room `0`, commutes in the limit with a product `e` of the two mirrors `f` and `f'` that carries
room `0` to the next room.  So `z₀` has nearly the same matrix as `z₁ = e z₀ e⁻¹`.  But `z₁` does not notice the switch in
room `0`, and `z₀` does.  Hence the matrix of `c = z₀ x z₀ x` is nearly `1`.

* `exists_carry`: the elements `e` and `z₁`;
* `tendsto_of_comm`: the last step, in any group;
* `cg_unseen_average`: no imitation of the hotel for the average norm sees `c`.  Here the general theorem is an argument, `H`.
  It is proved in other files, and the main theorem in `Theorem.lean` has no such argument.
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Lamps Lamps.SPerm Lamps.Letters Thirteen
open Eleven (four)

set_option linter.unusedSectionVars false

/-! ### The last step, in any group -/

/-- Let `e z = z' e`, let `z'` commute with `x`, and let `z x = c x z`.  If `e` and `z` commute in the limit, then `c` is not
seen. -/
theorem tendsto_of_comm {G : Type} [Group G] {φ : Text.Seq G} (hφ : φ.IsModel) {e z z' x c : G} (h1 : e * z = z' * e)
    (h2 : z' * x = x * z') (h3 : z * x = c * (x * z))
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

/-! ### The hotel -/

section Hotel

variable {T : Type} [DecidableEq T] (L : Letters T) (e : ℕ × ℕ ≃ ℕ)

/-- A product of the two mirrors carries room `0` to the next room.  The check of the next room does not notice the switch. -/
theorem exists_carry : ∃ g z₁ : hotelGroup L e, g ∈ Subgroup.closure (Set.range (prog L e)) ∧ g * zg L e = z₁ * g ∧
    z₁ * xg L e = xg L e * z₁ := by
  obtain ⟨π, h1, h2⟩ := reach L e 3
  have h3 := L.letter_part π {1} (neg T)
  rw [Set.image_singleton, h2] at h3
  refine ⟨inG L e _ h1, inG L e (L.part {3} (neg T)) (single_mem L e (four_plus_mem L e .z) 3), inG_mem L e h1, ?_, ?_⟩
  · rw [zg, inG_mul, inG_mul]
    exact Subtype.ext (congrArg run h3)
  · exact (commute_of_coe L e (part_comm_switch L (by decide) (neg T)).eq).eq

/-- The hotel has as many cheap copies as one likes. -/
theorem exists_rooms {ε : ℝ} (hε : 0 < ε) :
    ∃ n l : ℕ, 1 ≤ n ∧ (l : ℝ) ≤ ε * √n ∧ Nonempty (Rooms (prog L e) (sig L e) n l) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((5 / ε) ^ 2 + 1)
  have h0 : 0 < 5 / ε := by positivity
  have h1 : (1 : ℝ) ≤ n := by linarith [sq_nonneg (5 / ε)]
  have h2 : 5 / ε ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
  have h3 := (div_le_iff₀ hε).1 h2
  refine ⟨n, 5, by exact_mod_cast h1, ?_, ⟨rooms L e n⟩⟩
  rw [mul_comm]
  exact_mod_cast h3

/-- **No imitation of the hotel whose errors are small on average sees `c`**, if cheap copies look commutative. -/
theorem cg_unseen_average (H : CheapCopies) {φ : Text.Seq (hotelGroup L e)} (hφ : φ.IsModel) :
    Tendsto (fun n => mnorm ((φ.map n (cg L e) : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  obtain ⟨g, z₁, hg, h1, h2⟩ := exists_carry L e
  have h3 : zg L e * xg L e = cg L e * (xg L e * zg L e) := (rules L e).notice.trans (mul_assoc _ _ _)
  exact tendsto_of_comm hφ h1 h2 h3 (H Seven (hotelGroup L e) (prog L e) (sig L e) (rules L e).s_sq (rules L e).σ_sq
    (mirror_comm L e) (fun ε hε => exists_rooms L e hε) φ hφ g hg (zg L e) (rules L e).z₀_mem)

end Hotel

end GroupApproximation.TwoTapes.Unseen
