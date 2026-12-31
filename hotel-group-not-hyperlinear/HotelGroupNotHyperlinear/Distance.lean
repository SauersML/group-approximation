/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import HotelGroupNotHyperlinear.Matrices
public import HotelGroupNotHyperlinear.Corner
public import HotelGroupNotHyperlinear.Models

/-!
# From the definitions to one element

A sofic group is hyperlinear, because a permutation is a unitary matrix.  And if the matrix of some `c ≠ 1` stays away from `-1` in
every good enough model, then the group is not hyperlinear and not MF.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HotelGroupNotHyperlinear/Challenge.lean` and `HotelGroupNotHyperlinear/Distance.lean`)

set_option autoImplicit false

namespace HotelGroupNotHyperlinear

/-- The normalized Hamming distance: the proportion of points where two permutations differ. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- The normalized Hilbert–Schmidt distance of two unitary matrices. -/
noncomputable def hsDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ :=
  √((∑ i, ∑ j, ‖u.1 i j - v.1 i j‖ ^ 2) / n)

open scoped Matrix.Norms.L2Operator in
/-- The distance of two unitary matrices in the operator norm: the greatest length of `u x - v x`
for vectors `x` of length `1`. -/
noncomputable def opDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) : ℝ := ‖u.1 - v.1‖

/-- A group is sofic if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by permutations of finite sets that keep different elements at distance at least `δ`
(Pestov, Theorem 3.5 and Remark 3.7). The number `δ` depends on the group only. -/
def IsSofic (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
      (1 ∈ F → permDist (θ 1) 1 < ε) ∧
        ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ permDist (θ g) (θ h)

/-- A group is hyperlinear if there is a `δ > 0` such that every finite subset has arbitrarily good
approximations by unitary matrices that keep different elements at distance at least `δ`, for the
Hilbert–Schmidt distance (Pestov, Theorem 3.6 and Remark 3.7). -/
def IsHyperlinear (G : Type) [Group G] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
        (1 ∈ F → hsDist (θ 1) 1 < ε) ∧
          ∀ g ∈ F, ∀ h ∈ F, g ≠ h → δ ≤ hsDist (θ g) (θ h)

/-- A countable group is MF if it embeds in the unitary group of `∏ M_{d n}(ℂ) / ⨁ M_{d n}(ℂ)` for a
sequence of sizes `d n ≥ 1` (Carrión, Dadarlat and Eckhardt, Definition 2.7). The sequence
`θ 0 g, θ 1 g, …` represents the image of `g`. The second line says that `g ↦ θ g` respects products
in the quotient, and the last one that only `1` goes to `1`. -/
def IsMF (G : Type) [Group G] : Prop :=
  ∃ (d : ℕ → ℕ) (θ : ∀ n, G → Matrix.unitaryGroup (Fin (d n)) ℂ), (∀ n, 0 < d n) ∧
    (∀ g h, Filter.Tendsto (fun n => opDist (θ n g * θ n h) (θ n (g * h))) Filter.atTop (nhds 0)) ∧
      ∀ g, g ≠ 1 → ¬ Filter.Tendsto (fun n => opDist (θ n g) 1) Filter.atTop (nhds 0)

-- END SHARED BLOCK

/-! ### Permutations as matrices -/

/-- The matrix of a permutation `σ`: it carries the basis vector `j` to the basis vector `σ j`. -/
noncomputable def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem permMat_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMat σ i j = if i = σ j then 1 else 0 := rfl

theorem permMat_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) : permMat σ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j), Matrix.star_apply, permMat_apply, permMat_apply, Matrix.one_apply]
  · simp [σ.injective.eq_iff]
  · intro i _ hi
    simp [Matrix.star_apply, permMat_apply, hi]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The unitary matrix of a permutation. -/
noncomputable def permU {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ := ⟨permMat σ, permMat_mem σ⟩

theorem permU_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : permU (σ * τ) = permU σ * permU τ := by
  refine Subtype.ext ?_
  show permMat (σ * τ) = permMat σ * permMat τ
  ext i k
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ k), permMat_apply, permMat_apply, permMat_apply]
  · simp
    split_ifs <;> simp [*]
  · intro j _ hj
    simp [permMat_apply, hj]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem permU_one {n : ℕ} : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  refine Subtype.ext ?_
  show permMat (1 : Equiv.Perm (Fin n)) = 1
  ext i k
  rw [permMat_apply, Matrix.one_apply, Equiv.Perm.one_apply]

/-- In each column two permutation matrices agree, or they differ at two places. -/
theorem sum_column {n : ℕ} (a b : Fin n) :
    ∑ i : Fin n, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2 = if a ≠ b then (2 : ℝ) else 0 := by
  by_cases h : a = b
  · subst h
    simp
  · have h1 : ∀ i : Fin n, ‖(if i = a then (1 : ℂ) else 0) - (if i = b then 1 else 0)‖ ^ 2
        = (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) := by
      intro i
      by_cases h2 : i = a
      · have h3 : i ≠ b := fun h4 => h (h2.symm.trans h4)
        simp [h2, h]
      · by_cases h3 : i = b <;> simp [h2, h3, Ne.symm h]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
    simp [h]
    norm_num

/-- The square of the distance of two permutation matrices is twice the proportion of points where the permutations differ. -/
theorem hsDist_permU {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : hsDist (permU σ) (permU τ) = √(2 * permDist σ τ) := by
  have h1 : ∀ j, ∑ i, ‖(permU σ).1 i j - (permU τ).1 i j‖ ^ 2 = if σ j ≠ τ j then (2 : ℝ) else 0 :=
    fun j => sum_column (σ j) (τ j)
  have h : ∑ i, ∑ j, ‖(permU σ).1 i j - (permU τ).1 i j‖ ^ 2
      = 2 * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  rw [hsDist, h, permDist, mul_div_assoc]

/-- A sofic group is hyperlinear. -/
theorem IsSofic.isHyperlinear {G : Type} [Group G] (h : IsSofic G) : IsHyperlinear G := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨√(2 * δ), Real.sqrt_pos.2 (by positivity), fun F ε hε => ?_⟩
  obtain ⟨n, θ, h1, h2, h3⟩ := h F (ε ^ 2 / 2) (by positivity)
  refine ⟨n, fun g => permU (θ g), fun g hg k hk hgk => ?_, fun h1F => ?_, fun g hg k hk hne => ?_⟩
  · rw [← permU_mul, hsDist_permU]
    exact (Real.sqrt_lt' hε).2 (by linarith [h1 g hg k hk hgk])
  · rw [← permU_one, hsDist_permU]
    exact (Real.sqrt_lt' hε).2 (by linarith [h2 h1F])
  · rw [hsDist_permU]
    exact Real.sqrt_le_sqrt (by linarith [h3 g hg k hk hne])

/-! ### An element that stays away from `-1` -/

section Away

open Proof

variable {G : Type} [Group G] {c : G}

theorem fsq_sub_swap {m : Type*} [Fintype m] (A B : Matrix m m ℂ) : fsq (A - B) = fsq (B - A) := by
  rw [← fsq_neg, neg_sub]

theorem hsDist_eq {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u v = √(fsq ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) / n) := rfl

/-- If the matrix of `c ≠ 1` stays away from `-1` in every good enough model, then the group is not hyperlinear: a good enough
model for finitely many elements has nearly the same matrix for `c` and for `1`. -/
theorem not_isHyperlinear (A : Lamps.AwayFromMinusOne c) (hc : c ≠ 1) : ¬ IsHyperlinear G := by
  classical
  rintro ⟨δ, hδ, h⟩
  obtain ⟨F, r, hr, hF⟩ := Lamps.center_hs A (show 0 < δ ^ 2 / 2 by positivity)
  -- the finite set: `1`, `c`, the elements of `F` and their products
  obtain ⟨E, hE⟩ : ∃ E : Finset G, E = insert 1 (insert c (F ∪ Finset.image₂ (fun a b => a * b) F F)) := ⟨_, rfl⟩
  have hE1 : 1 ∈ E := by
    rw [hE]
    exact Finset.mem_insert_self _ _
  have hEc : c ∈ E := by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hEF : ∀ a ∈ F, a ∈ E := fun a ha => by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
  have hEm : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ E := fun a ha b hb => by
    rw [hE]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image₂_of_mem (f := fun a b => a * b) ha hb)))
  obtain ⟨n, θ, h1, _, h3⟩ := h E (√r) (Real.sqrt_pos.2 hr)
  have h4 := h3 c hEc 1 hE1 hc
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h5 : hsDist (θ c) (θ 1) = 0 := by simp [hsDist]
    linarith
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h5 := hF θ fun a ha b hb => by
      have h6 := h1 a (hEF a ha) b (hEF b hb) (hEm a ha b hb)
      rw [hsDist_eq, Real.sqrt_lt_sqrt_iff_of_pos hr, div_lt_iff₀ hn0, fsq_sub_swap] at h6
      rw [Fintype.card_fin]
      exact h6.le
    rw [Fintype.card_fin] at h5
    have h7 : hsDist (θ c) (θ 1) < δ := by
      rw [hsDist_eq, Real.sqrt_lt' hδ, div_lt_iff₀ hn0]
      have h8 : 0 < δ ^ 2 * n := by positivity
      linarith
    linarith

open scoped Matrix.Norms.L2Operator in
/-- The same for the operator norm: the group is not MF. -/
theorem not_isMF (A : Lamps.AwayOp c) (hc : c ≠ 1) : ¬ IsMF G := by
  classical
  rintro ⟨d, θ, _, h1, h2⟩
  refine h2 c hc (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨F, δ, hδ, h⟩ := A.center (show 0 < ε / 3 by positivity)
  have hev : ∀ᶠ n in Filter.atTop, ∀ a ∈ insert 1 F, ∀ b ∈ insert 1 F,
      opDist (θ n a * θ n b) (θ n (a * b)) < min δ (ε / 3) :=
    (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2 fun b _ =>
      (h1 a b).eventually_lt_const (lt_min hδ (by positivity))
  filter_upwards [hev] with n hn
  -- `c` and `1` have nearly the same matrix
  have h3 := h (θ n) fun a ha b hb => by
    have h4 : ‖(θ n a).1 * (θ n b).1 - (θ n (a * b)).1‖ < min δ (ε / 3) :=
      hn a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    rw [norm_sub_rev] at h4
    exact h4.le.trans (min_le_left _ _)
  -- and the matrix of `1` is nearly the matrix `1`
  have h5 : ‖(θ n 1).1 - 1‖ < ε / 3 := by
    have h4 : ‖(θ n 1).1 * (θ n 1).1 - (θ n (1 * 1)).1‖ < min δ (ε / 3) :=
      hn 1 (Finset.mem_insert_self _ _) 1 (Finset.mem_insert_self _ _)
    have h6 : (θ n 1).1 * (θ n 1).1 - (θ n (1 * 1)).1 = (θ n 1).1 * ((θ n 1).1 - 1) := by
      rw [mul_one, Matrix.mul_sub, Matrix.mul_one]
    rw [h6, CStarRing.norm_coe_unitary_mul (θ n 1)] at h4
    exact h4.trans_le (min_le_right _ _)
  have h7 : opDist (θ n c) 1 ≤ ‖(θ n c).1 - (θ n 1).1‖ + ‖(θ n 1).1 - 1‖ :=
    norm_sub_le_norm_sub_add_norm_sub (θ n c).1 (θ n 1).1 1
  have h8 : 0 ≤ opDist (θ n c) 1 := norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h8]
  linarith

end Away

end HotelGroupNotHyperlinear
