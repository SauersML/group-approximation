import GroupApproximation.TwoTapes.Ideal
import GroupApproximation.TwoTapes.Lamps.Text
import GroupApproximation.TwoTapes.Penalty
import GroupApproximation.TwoTapes.Unseen.Late

/-!
# The size of `ĉ - 1` is at most a constant times the errors

Let `c` be central with square `1`.  Suppose that the matrix of `c` stays away from `-1` in every good enough model.  Then the
size of `ĉ - 1` is at most a constant times the greatest error at finitely many products.  No error has to be small.

* `linear_op`: for the operator norm;
* `linear_hs`: for the average norm, with squares;
* `tendsto_of_away`: if `c` stays away from `-1`, then no imitation for the average norm sees `c`;
* `awayFromMinusOne_of_unseen`: if no imitation of a countable group sees `c`, then `c` stays away from `-1`.

The proof is that of the lemma on signed models in the paper.  The matrices are cut down to the space where `ĉ` is near `-1`, and
the errors are compared with the size of this space (`AwayOp.no_cut`, `no_cut`).
-/

open Filter Matrix Topology
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace GroupApproximation.TwoTapes.Unseen

open Lamps

set_option linter.unusedSectionVars false

variable {G : Type} [Group G] {c : G}

/-- **The worst case.**  `‖ĉ - 1‖` is at most `C` times the greatest error at products of elements of `F`. -/
theorem linear_op (A : AwayOp c) : ∃ (F : Finset G) (C : ℝ), 0 ≤ C ∧ ∀ {d : ℕ} (φ : G → UMat d) (M : ℝ),
    (∀ a ∈ F, ∀ b ∈ F, ‖err φ a b‖ ≤ M) → ‖(φ c : Mat d) - 1‖ ≤ C * M := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := A.no_cut
  refine ⟨F, 2 + 2 / √r, by positivity, fun {d} φ M hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 h1F 1 h1F)
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have h0 : 0 ≤ 2 / √r * M := by positivity
  rw [add_mul]
  rcases le_or_gt M √r with h1 | h1
  · -- small errors: there is no part near `-1`
    obtain ⟨k, J, C⟩ := exists_cut φ c
    have hk : k = 0 := h φ C fun a ha b hb => by
      have h2 := opSmall_of_norm ((hM a ha b hb).trans h1)
      rwa [Real.sq_sqrt hr.le] at h2
    subst hk
    have hJ : J * Jᴴ = 0 := by
      ext i j
      rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty]; rfl
    have b1 := opSmall_of_norm (hM 1 h1F 1 h1F)
    have b2 := opSmall_of_norm (hM _ hcF _ hcF)
    have h2 : ‖1 - (φ c : Mat d)‖ ≤ 2 * M :=
      norm_le_of_fsq (by positivity) fun Y => by
        have h3 := (C.near Y).trans (fsq_sq_sub_mul φ A.sq Y)
        rw [hJ, sub_zero, sub_zero] at h3
        have h4 : (2 * M) ^ 2 * fsq Y = 4 * (M ^ 2 * fsq Y) := by ring
        rw [h4]
        linarith [b1 Y, b2 Y]
    rw [norm_sub_rev]
    linarith
  · -- large errors: nothing is larger than `2`
    have h2 : ‖(φ c : Mat d) - 1‖ ≤ 2 := by
      linarith [norm_sub_le (φ c : Mat d) 1, norm_unitary_le (φ c).2, norm_one_matrix_le (n := Fin d)]
    have h3 : 2 ≤ 2 / √r * M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith
    linarith

/-- **The average.**  The same for the average norm, with squares. -/
theorem linear_hs (A : AwayFromMinusOne c) : ∃ (F : Finset G) (C : ℝ), 0 ≤ C ∧ ∀ {d : ℕ} (φ : G → UMat d) (M : ℝ),
    (∀ a ∈ F, ∀ b ∈ F, fsq (err φ a b) ≤ M) → fsq ((φ c : Mat d) - 1) ≤ C * M := by
  obtain ⟨F, r, hr, h1F, hcF, h⟩ := no_cut A
  refine ⟨F, 8 + 8 / r, by positivity, fun {d} φ M hM => ?_⟩
  have hM0 : 0 ≤ M := (fsq_nonneg _).trans (hM 1 h1F 1 h1F)
  obtain ⟨k, J, C⟩ := exists_cut φ c
  -- the part near `-1` is at most as large as the errors
  have hk : (k : ℝ) ≤ M / r := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : M ≤ r * k := by
      have h2 := (div_lt_iff₀ hr).1 hlt
      linarith
    have h2 : k = 0 := h φ C fun a ha b hb => small_of_fsq ((hM a ha b hb).trans h1)
    rw [h2, Nat.cast_zero] at hlt
    exact absurd hlt (not_lt.2 (div_nonneg hM0 hr.le))
  have h1 := (C.near (1 : Mat d)).trans (fsq_sq_sub_mul φ A.sq 1)
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one] at h1
  have h3 : fsq (J * Jᴴ) = k := by
    rw [fsq_mul_coiso (by rw [conjTranspose_conjTranspose]; exact C.iso), fsq_iso C.iso]
  have h4 := fsq_add_le (1 - J * Jᴴ - J * Jᴴ - (φ c : Mat d)) (J * Jᴴ + J * Jᴴ)
  rw [fsq_double, h3] at h4
  have h5 : (φ c : Mat d) - 1 = -((1 - J * Jᴴ - J * Jᴴ - (φ c : Mat d)) + (J * Jᴴ + J * Jᴴ)) := by abel
  have h6 : (8 + 8 / r) * M = 8 * M + 8 * (M / r) := by ring
  rw [h5, fsq_neg, h6]
  linarith [hM 1 h1F 1 h1F, hM _ hcF _ hcF]

/-- **If `c` stays away from `-1`, then no imitation sees it,** for the average norm.  (`tendsto_of_awayOp` in `Late.lean` says this
for the operator norm.) -/
theorem tendsto_of_away (A : AwayFromMinusOne c) {φ : Text.Seq G} (hφ : φ.IsModel) :
    Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0) := by
  obtain ⟨F, C, hC, h⟩ := linear_hs A
  have hC1 : 0 < C + 1 := by linarith
  refine Text.tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
  have hδ : 0 < ε / √(C + 1) := div_pos hε (Real.sqrt_pos.2 hC1)
  have h1 : ∀ᶠ n in atTop, ∀ a ∈ F, ∀ b ∈ F, mnorm ((φ.map n a : Mat (φ.d n)) * (φ.map n b : Mat (φ.d n))
      - (φ.map n (a * b) : Mat (φ.d n))) ≤ ε / √(C + 1) :=
    (eventually_all_finset _).2 fun a _ => (eventually_all_finset _).2 fun b _ => Text.le_of_tendsto_zero (hφ a b) hδ
  filter_upwards [h1] with n hn
  have h2 := h (φ.map n) ((ε / √(C + 1)) ^ 2 * φ.d n) fun a ha b hb => by
    have h3 := hn a ha b hb
    rw [mnorm_sub_rev] at h3
    exact Text.fsq_le_of_mnorm (φ.pos n) h3
  refine mnorm_le_of_fsq (φ.pos n) hε.le (h2.trans ?_)
  have e : (ε / √(C + 1)) ^ 2 = ε ^ 2 / (C + 1) := by rw [div_pow, Real.sq_sqrt hC1.le]
  have h4 : C * (ε ^ 2 / (C + 1)) ≤ ε ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hC1]
    linarith [sq_nonneg ε]
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)

/-- **If no imitation of a countable group sees `c`, then `c` stays away from `-1`** in every good enough model.  Otherwise there
are better and better models with the matrix of `c` near `-1`, and they form an imitation that sees `c`. -/
theorem awayFromMinusOne_of_unseen [Countable G] (hc : c * c = 1) (hcen : ∀ g, c * g = g * c)
    (h : ∀ φ : Text.Seq G, φ.IsModel → Tendsto (fun n => mnorm ((φ.map n c : Mat (φ.d n)) - 1)) atTop (𝓝 0)) :
    AwayFromMinusOne c := by
  classical
  refine ⟨hc, hcen, 1, one_pos, ?_⟩
  by_contra hcon
  obtain ⟨e, he⟩ := exists_surjective_nat G
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
  have hbad : ∀ n : ℕ, ∃ M : Model G, AlmostHom ((Finset.range (n + 1)).image e) (1 / ((n : ℝ) + 1)) M.2 ∧ M.1 ≠ 0 ∧
      mnorm ((M.2 c : Mat M.1) + 1) ≤ 1 := by
    intro n
    by_contra hn
    refine hcon (TwoTapes.eventually_late.2 ⟨(Finset.range (n + 1)).image e, _, hpos n, fun M hM h0 => ?_⟩)
    by_contra h1
    exact hn ⟨M, hM, h0, not_lt.1 h1⟩
  choose M h1 h2 h3 using hbad
  have hF : ∀ g, ∀ᶠ n : ℕ in atTop, g ∈ (Finset.range (n + 1)).image e := fun g => by
    obtain ⟨i, rfl⟩ := he g
    filter_upwards [eventually_ge_atTop i] with n hn
    exact Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have hmod : (⟨fun n => (M n).1, fun n => Nat.pos_of_ne_zero (h2 n), fun n => (M n).2⟩ : Text.Seq G).IsModel := by
    intro g k
    refine Text.tendsto_zero_of_le (fun n => mnorm_nonneg _) fun ε hε => ?_
    have h4 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ ε :=
      Text.le_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat hε
    filter_upwards [h4, hF g, hF k] with n h5 h6 h7
    show mnorm (((M n).2 g : Mat (M n).1) * ((M n).2 k : Mat (M n).1) - ((M n).2 (g * k) : Mat (M n).1)) ≤ ε
    rw [mnorm_sub_rev]
    exact (h1 n g h6 k h7).trans h5
  obtain ⟨n, hn⟩ := (Text.le_of_tendsto_zero (h _ hmod) (half_pos one_pos)).exists
  have h4 : mnorm (((M n).2 c : Mat (M n).1) - 1) ≤ 1 / 2 := hn
  have h5 := mnorm_sub_le (1 : Mat (M n).1) ((M n).2 c : Mat (M n).1) (-1)
  rw [sub_neg_eq_add, sub_neg_eq_add, mnorm_sub_rev 1 ((M n).2 c : Mat (M n).1)] at h5
  have h6 : mnorm (1 + 1 : Mat (M n).1) ^ 2 = 4 := by
    have h7 : ((M n).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (h2 n)
    rw [mnorm_sq, msq_eq_fsq, fsq_double, fsq_one, mul_div_assoc, div_self h7, mul_one]
  have h7 : mnorm (1 + 1 : Mat (M n).1) ≤ 3 / 2 := by linarith [h3 n]
  have h8 := pow_le_pow_left₀ (mnorm_nonneg _) h7 2
  rw [h6] at h8
  norm_num at h8

end GroupApproximation.TwoTapes.Unseen
