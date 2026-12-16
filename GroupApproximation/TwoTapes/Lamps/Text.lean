import GroupApproximation.TwoTapes.Lamps.Main
import GroupApproximation.TwoTapes.Near
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Sofic, hyperlinear and MF, in the words of the text

The text defines the three properties by sequences of unitary matrices.  A countable group that is sofic,
hyperlinear or MF in the sense of the repository (`IsSofic`, `IsHyperlinear`, `IsOperatorMF`) is so in the sense of
the text as well.  This comparison is not proved in this file; for the group of the text both versions are excluded
separately.

* `Seq G`: for every `n` a size `d n ≥ 1`, and a unitary `d n × d n` matrix for every `g` in `G`;
* `Seq.IsModel`, `Seq.IsOpModel`: the matrices of `g k` and the products of those of `g` and `k` come together, for
  the norm of an average vector (`mnorm x` is the root of the sum of all `|entry|²`, divided by the size), or for
  the operator norm;
* `Hyperlinear`, `Sofic`, `MF`: there is such a sequence in which the matrix of no `g ≠ 1` tends to `1`; for
  `Sofic` it consists of permutation matrices;
* `no_model`: if `c` stays away from `-1` in every good enough model, then no sequence that respects products has
  the matrix `-1` for `c` throughout;
* `not_hyperlinear`, `not_sofic`, `not_mf`: a group does not have the property if it has a central element `c ≠ 1`
  with square `1` that stays away from `-1` in every good enough model.
-/

namespace GroupApproximation.TwoTapes.Text

open Matrix Filter Topology Lamps
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- For every `n` a size and a unitary matrix of this size for every element of `G`. -/
structure Seq (G : Type) where
  /-- the sizes -/
  d : ℕ → ℕ
  pos : ∀ n, 0 < d n
  /-- the matrices -/
  map : ∀ n, G → UMat (d n)

variable {G : Type} [Group G]

/-- The sequence respects products, for the norm of an average vector. -/
def Seq.IsModel (φ : Seq G) : Prop := ∀ g k : G, Tendsto (fun n =>
  mnorm ((φ.map n g : Mat (φ.d n)) * (φ.map n k : Mat (φ.d n)) - (φ.map n (g * k) : Mat (φ.d n)))) atTop (𝓝 0)

/-- The sequence respects products, for the worst vector. -/
def Seq.IsOpModel (φ : Seq G) : Prop := ∀ g k : G, Tendsto (fun n =>
  ‖(φ.map n g : Mat (φ.d n)) * (φ.map n k : Mat (φ.d n)) - (φ.map n (g * k) : Mat (φ.d n))‖) atTop (𝓝 0)

variable (G)

/-- The group can be imitated by unitary matrices, for the norm of an average vector. -/
def Hyperlinear : Prop := ∃ φ : Seq G, φ.IsModel ∧
  ∀ g : G, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0)

/-- The group can be imitated by permutation matrices. -/
def Sofic : Prop := ∃ φ : Seq G, φ.IsModel ∧
  (∀ n g, ∃ π : Equiv.Perm (Fin (φ.d n)), (φ.map n g : Mat (φ.d n)) = π.permMatrix ℂ) ∧
    ∀ g : G, g ≠ 1 → ¬ Tendsto (fun n => mnorm ((φ.map n g : Mat (φ.d n)) - 1)) atTop (𝓝 0)

/-- The group can be imitated by unitary matrices, for the worst vector. -/
def MF : Prop := ∃ φ : Seq G, φ.IsOpModel ∧
  ∀ g : G, g ≠ 1 → ¬ Tendsto (fun n => ‖(φ.map n g : Mat (φ.d n)) - 1‖) atTop (𝓝 0)

variable {G}

theorem Sofic.hyperlinear (h : Sofic G) : Hyperlinear G := by
  obtain ⟨φ, h1, -, h2⟩ := h
  exact ⟨φ, h1, h2⟩

/-! ### Small numbers -/

theorem tendsto_zero_of_le {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ ε) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 n)]
  linarith

theorem le_of_tendsto_zero {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, f n ≤ ε :=
  (h.eventually (gt_mem_nhds hε)).mono fun _ h1 => h1.le

theorem fsq_le_of_mnorm {d : ℕ} (hd : 0 < d) {x : Mat d} {t : ℝ} (h : mnorm x ≤ t) : fsq x ≤ t ^ 2 * d := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 : fsq x / d ≤ t ^ 2 := by
    rw [← msq_eq_fsq, ← mnorm_sq]
    exact pow_le_pow_left₀ (mnorm_nonneg x) h 2
  exact (div_le_iff₀ hd').1 h1

/-! ### The three theorems -/

variable {c : G}

/-- No model has the matrix `-1` for `c` throughout. -/
theorem no_model (A : AwayFromMinusOne c) {φ : Seq G} (hφ : φ.IsModel) :
    ¬ ∀ n, (φ.map n c : Mat (φ.d n)) = -1 := by
  intro hc
  obtain ⟨ε, hε, h0⟩ := A.away
  obtain ⟨F, δ, hδ, h⟩ := eventually_late.1 h0
  have hev : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F,
      mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))) ≤ δ :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => le_of_tendsto_zero (hφ a b) hδ
  obtain ⟨n, hn⟩ := hev.exists
  have h1 : ε < mnorm ((φ.map n c : Mat (φ.d n)) + 1) := h ⟨φ.d n, φ.map n⟩ (fun a ha b hb => by
    rw [mnorm_sub_rev]
    exact hn a ha b hb) (φ.pos n).ne'
  rw [hc n, neg_add_cancel, mnorm_zero] at h1
  exact lt_asymm hε h1

theorem not_hyperlinear (A : AwayFromMinusOne c) (hc : c ≠ 1) : ¬ Hyperlinear G := by
  classical
  rintro ⟨φ, hφ, hsep⟩
  refine hsep c hc (tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_)
  have hε4 : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨F, δ, hδ, h⟩ := center_hs A hε4
  obtain ⟨t, ht⟩ : ∃ t, t = min δ (ε ^ 2 / 4) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact lt_min hδ hε4
  have ht1 : t ≤ δ := by rw [ht]; exact min_le_left _ _
  have ht2 : t ≤ ε ^ 2 / 4 := by rw [ht]; exact min_le_right _ _
  have hev : ∀ᶠ n in atTop, ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F,
      mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))) ≤ √t :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ =>
      le_of_tendsto_zero (hφ a b) (Real.sqrt_pos.2 ht0)
  filter_upwards [hev] with n hn
  have hd : (0 : ℝ) < φ.d n := Nat.cast_pos.2 (φ.pos n)
  have hF : ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F, fsq (err (φ.map n) a b) ≤ t * φ.d n := fun a ha b hb => by
    have h1 := fsq_le_of_mnorm (φ.pos n) (hn a ha b hb)
    rw [Real.sq_sqrt ht0.le, fsq_sub_comm] at h1
    exact h1
  have h1 := h (φ.map n) fun a ha b hb => by
    rw [Fintype.card_fin]
    exact (hF a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)).trans
      (mul_le_mul_of_nonneg_right ht1 hd.le)
  rw [Fintype.card_fin] at h1
  have h2 := fsq_one_sub_mul (φ.map n) (1 : Mat (φ.d n))
  rw [Matrix.mul_one, Matrix.mul_one] at h2
  have h3 := (hF 1 (Finset.mem_insert_self _ _) 1 (Finset.mem_insert_self _ _)).trans
    (mul_le_mul_of_nonneg_right ht2 hd.le)
  have h4 := fsq_add_le ((φ.map n c : Mat (φ.d n)) - (φ.map n 1 : Mat (φ.d n))) ((φ.map n 1 : Mat (φ.d n)) - 1)
  rw [sub_add_sub_cancel, h2] at h4
  refine mnorm_le_of_fsq (φ.pos n) hε.le ?_
  linarith

theorem not_sofic (A : AwayFromMinusOne c) (hc : c ≠ 1) : ¬ Sofic G := fun h => not_hyperlinear A hc h.hyperlinear

theorem not_mf (A : AwayOp c) (hc : c ≠ 1) : ¬ MF G := by
  classical
  rintro ⟨φ, hφ, hsep⟩
  refine hsep c hc (tendsto_zero_of_le (fun n => norm_nonneg _) fun ε hε => ?_)
  obtain ⟨F, δ, hδ, h⟩ := A.center (half_pos hε)
  have hev : ∀ᶠ n in atTop, ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F,
      ‖(φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n)) - (φ.map n (a * b) : Mat (φ.d n))‖ ≤ min δ (ε / 2) :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ =>
      le_of_tendsto_zero (hφ a b) (lt_min hδ (half_pos hε))
  filter_upwards [hev] with n hn
  have hF : ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F, ‖err (φ.map n) a b‖ ≤ min δ (ε / 2) := fun a ha b hb => by
    have h1 := hn a ha b hb
    rw [norm_sub_rev] at h1
    exact h1
  have h1 := h (φ.map n) fun a ha b hb =>
    (hF a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)).trans (min_le_left _ _)
  have h2 : ‖(φ.map n 1 : Mat (φ.d n)) - 1‖ ≤ ε / 2 :=
    norm_le_of_fsq (half_pos hε).le fun Y => (fsq_one_sub_mul (φ.map n) Y).trans_le (opSmall_of_norm
      ((hF 1 (Finset.mem_insert_self _ _) 1 (Finset.mem_insert_self _ _)).trans (min_le_right _ _)) Y)
  have h3 := norm_add_le ((φ.map n c : Mat (φ.d n)) - (φ.map n 1 : Mat (φ.d n))) ((φ.map n 1 : Mat (φ.d n)) - 1)
  rw [sub_add_sub_cancel] at h3
  linarith

end GroupApproximation.TwoTapes.Text
