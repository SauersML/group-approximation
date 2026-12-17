import GroupApproximation.TwoTapes.Hotel.OpNorm
import GroupApproximation.TwoTapes.Lamps.Text

/-!
# From good models to imitations

`late G` and `lateOp G` are the filters of the models that respect more and more products better and better, for the average
norm and for the operator norm.  An imitation `φ` is a sequence of models.

* `eventually_late`, `eventually_lateOp`: what is true in every good enough model is true in an imitation from some term on;
* `late_eq`, `lateOp_eq`: products that are equal in the group have matrices that are nearly equal;
* `lateOp_one`: the matrix of `1` is near `1` (`late_one` in `Near.lean` says this for the average norm);
* `tendsto_of_awayOp`: if the matrix of `c` stays away from `-1` in every good enough model for the operator norm, then no
  imitation for this norm sees `c`.
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Hotel

set_option linter.unusedSectionVars false

variable {G : Type} [Group G]

/-! ### Imitations -/

/-- What is true in every good enough model for the average norm is true from some term on. -/
theorem eventually_late {φ : Text.Seq G} (hφ : φ.IsModel) {P : Model G → Prop} (h : ∀ᶠ M in late G, P M) :
    ∀ᶠ n in atTop, P ⟨φ.d n, φ.map n⟩ := by
  obtain ⟨F, δ, hδ, h1⟩ := TwoTapes.eventually_late.1 h
  have h2 : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F,
      mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))) ≤ δ :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => Text.le_of_tendsto_zero (hφ a b) hδ
  filter_upwards [h2] with n hn
  refine h1 ⟨φ.d n, φ.map n⟩ fun a ha b hb => ?_
  rw [mnorm_sub_rev]
  exact hn a ha b hb

/-- What is true in every good enough model for the operator norm is true from some term on. -/
theorem eventually_lateOp {φ : Text.Seq G} (hφ : φ.IsOpModel) {P : Model G → Prop} (h : ∀ᶠ M in lateOp G, P M) :
    ∀ᶠ n in atTop, P ⟨φ.d n, φ.map n⟩ := by
  obtain ⟨F, δ, hδ, h1⟩ := Hotel.eventually_lateOp.1 h
  have h2 : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F,
      ‖(φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))‖ ≤ δ :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => Text.le_of_tendsto_zero (hφ a b) hδ
  filter_upwards [h2] with n hn
  refine h1 ⟨φ.d n, φ.map n⟩ fun a ha b hb => ?_
  rw [norm_sub_rev]
  exact hn a ha b hb

/-! ### Products -/

/-- Products that are equal in the group have matrices that are close, for the average norm. -/
theorem late_eq {g k g' k' : G} (h : g * k = g' * k') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in late G,
    mnorm ((M.2 g : Mat M.1) * (M.2 k : Mat M.1) - (M.2 g' : Mat M.1) * (M.2 k' : Mat M.1)) ≤ ε := by
  filter_upwards [late_mul g k (half_pos hε), late_mul g' k' (half_pos hε)] with M h1 h2
  rw [mnorm_sub_rev, h] at h1
  linarith [mnorm_sub_le ((M.2 g : Mat M.1) * (M.2 k : Mat M.1)) (M.2 (g' * k') : Mat M.1)
    ((M.2 g' : Mat M.1) * (M.2 k' : Mat M.1))]

/-- Products that are equal in the group have matrices that are close, for the operator norm. -/
theorem lateOp_eq {g k g' k' : G} (h : g * k = g' * k') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G,
    ‖(M.2 g : Mat M.1) * (M.2 k : Mat M.1) - (M.2 g' : Mat M.1) * (M.2 k' : Mat M.1)‖ ≤ ε := by
  filter_upwards [lateOp_mul g k (half_pos hε), lateOp_mul g' k' (half_pos hε)] with M h1 h2
  rw [norm_sub_rev, h] at h1
  linarith [norm_sub_le_norm_sub_add_norm_sub ((M.2 g : Mat M.1) * (M.2 k : Mat M.1)) (M.2 (g' * k') : Mat M.1)
    ((M.2 g' : Mat M.1) * (M.2 k' : Mat M.1))]

theorem norm_unitary_mul {d : ℕ} (u : UMat d) (x : Mat d) : ‖(u : Mat d) * x‖ = ‖x‖ := CStarRing.norm_coe_unitary_mul u x

theorem norm_mul_unitary {d : ℕ} (x : Mat d) (u : UMat d) : ‖x * (u : Mat d)‖ = ‖x‖ := CStarRing.norm_mul_coe_unitary x u

/-- The matrix of `1` is near `1`. -/
theorem lateOp_one {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M in lateOp G, ‖(M.2 (1 : G) : Mat M.1) - 1‖ ≤ ε := by
  filter_upwards [lateOp_mul (1 : G) 1 hε] with M h1
  have e : (M.2 (1 : G) : Mat M.1) - (M.2 (1 : G) : Mat M.1) * (M.2 (1 : G) : Mat M.1)
      = (M.2 (1 : G) : Mat M.1) * (1 - (M.2 (1 : G) : Mat M.1)) := by rw [Matrix.mul_sub, Matrix.mul_one]
  rwa [mul_one, e, norm_unitary_mul, norm_sub_rev] at h1

/-! ### Elements that no imitation sees -/

/-- If the matrix of `c` stays away from `-1` in every good enough model for the operator norm, then no imitation for this
norm sees `c`. -/
theorem tendsto_of_awayOp {c : G} (A : Lamps.AwayOp c) {φ : Text.Seq G} (hφ : φ.IsOpModel) :
    Tendsto (fun n => ‖(φ.map n c : Mat (φ.d n)) - 1‖) atTop (𝓝 0) := by
  refine Text.tendsto_zero_of_le (fun n => norm_nonneg _) fun ε hε => ?_
  obtain ⟨F, δ, hδ, h⟩ := A.center (half_pos hε)
  have h1 : ∀ᶠ M in lateOp G, ‖(M.2 c : Mat M.1) - (M.2 1 : Mat M.1)‖ ≤ ε / 2 :=
    Hotel.eventually_lateOp.2 ⟨F, δ, hδ, fun M hM => h M.2 fun a ha b hb => hM a ha b hb⟩
  filter_upwards [eventually_lateOp hφ h1, eventually_lateOp hφ (lateOp_one (half_pos hε))] with n h2 h3
  linarith [norm_sub_le_norm_sub_add_norm_sub (φ.map n c : Mat (φ.d n)) (φ.map n 1 : Mat (φ.d n)) 1]

/-- No imitation sees `1`. -/
theorem tendsto_one {φ : Text.Seq G} (hφ : φ.IsOpModel) :
    Tendsto (fun n => ‖(φ.map n (1 : G) : Mat (φ.d n)) - 1‖) atTop (𝓝 0) :=
  Text.tendsto_zero_of_le (fun _ => norm_nonneg _) fun _ hε => eventually_lateOp hφ (lateOp_one hε)

end GroupApproximation.TwoTapes.Unseen
