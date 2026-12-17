/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LightRoadNetworks.Crowded.Statement
public import LightRoadNetworks.Crowded.Cells
public import LightRoadNetworks.Report
/-!
# Long thin boxes

An orthonormal basis `b` and one of its vectors `b o` give a division of `ℝ ^ d` into boxes of length `h` in the direction
`b o` and of width `s` in all others. The box of a point `y` has the index `boxIndex b o h s y`.

* `corner_spec`: a point is the corner of its box plus at most `h` in the direction `b o` plus an error of size `d * s`.
* `sub_spec`: the same for the difference of two points in one box.
* `abs_index_sub_le`: how far apart the indices of two points are.
* `card_index_le`: at most `(2 * K + 2) ^ d` indices are within `K` of a given one in each coordinate.
-/

@[expose] public section

namespace LightRoadNetworks

variable {d : ℕ}

/-- The corner of the box with the index `n`. -/
noncomputable def corner (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) (h s : ℝ)
    (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, ((if i = o then h else s) * n i) • b i

#report in theorem inner_corner (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) (h s : ℝ)
    (n : Fin d → ℤ) (i : Fin d) : inner ℝ (b i) (corner b o h s n) = (if i = o then h else s) * n i :=
  b.orthonormal.inner_right_fintype (fun i ↦ (if i = o then h else s) * (n i : ℝ)) i

#report in /-- A vector whose coordinates are small, except the one in the direction `b o`, is almost a multiple of `b o`. -/
theorem exists_eq_smul_add (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ∀ i, i ≠ o → |inner ℝ (b i) x| ≤ s) :
    ∃ g : EuclideanSpace ℝ (Fin d), x = (inner ℝ (b o) x : ℝ) • b o + g ∧ ‖g‖ ≤ d * s := by
  classical
  refine ⟨∑ i ∈ Finset.univ.erase o, (inner ℝ (b i) x : ℝ) • b i, ?_, ?_⟩
  · have h1 : x = ∑ i, (inner ℝ (b i) x : ℝ) • b i := by
      refine (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [b.repr_apply_apply]
    exact h1.trans (Finset.add_sum_erase Finset.univ (fun i ↦ (inner ℝ (b i) x : ℝ) • b i) (Finset.mem_univ o)).symm
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ s fun i hi ↦ ?_).trans ?_)
    · rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      exact hx i (Finset.ne_of_mem_erase hi)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hs
      have h1 : (Finset.univ.erase o : Finset (Fin d)).card ≤ d :=
        Finset.card_erase_le.trans (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin]))
      exact_mod_cast h1

#report in /-- The distance from a number to the largest multiple of `r` below it. -/
theorem sub_floor_bounds {r : ℝ} (hr : 0 < r) (c : ℝ) : 0 ≤ c - r * ⌊c / r⌋ ∧ c - r * ⌊c / r⌋ ≤ r := by
  have h1 : r * (c / r) = c := mul_div_cancel₀ c hr.ne'
  have h2 := mul_le_mul_of_nonneg_left (Int.floor_le (c / r)) hr.le
  have h3 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (c / r)).le hr.le
  rw [h1] at h2 h3
  constructor <;> linarith

#report in /-- **A point and the corner of its box.** -/
theorem corner_spec (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {h s : ℝ} (hh : 0 < h)
    (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), y = corner b o h s (boxIndex b o h s y) + t • b o + g ∧ 0 ≤ t ∧ t ≤ h ∧
      ‖g‖ ≤ d * s := by
  have h1 : ∀ i, inner ℝ (b i) (y - corner b o h s (boxIndex b o h s y)) =
      inner ℝ (b i) y - (if i = o then h else s) * ⌊inner ℝ (b i) y / if i = o then h else s⌋ := by
    intro i
    rw [inner_sub_right, inner_corner]
    rfl
  have h2 : ∀ i, 0 < (if i = o then h else s) := by
    intro i
    by_cases hi : i = o
    · rw [ite_eq_left hi]
      exact hh
    · rw [ite_eq_right hi]
      exact hs
  obtain ⟨g, hg, hg'⟩ := exists_eq_smul_add b o hs.le (y - corner b o h s (boxIndex b o h s y)) (by
    intro i hi
    have h3 := sub_floor_bounds (h2 i) (inner ℝ (b i) y)
    rw [h1 i, abs_of_nonneg h3.1]
    refine h3.2.trans (le_of_eq ?_)
    rw [ite_eq_right hi])
  have h4 := sub_floor_bounds (h2 o) (inner ℝ (b o) y)
  refine ⟨inner ℝ (b o) (y - corner b o h s (boxIndex b o h s y)), g, ?_, ?_, ?_, hg'⟩
  · rw [add_assoc, ← hg]
    abel
  · rw [h1 o]
    exact h4.1
  · rw [h1 o]
    refine h4.2.trans (le_of_eq ?_)
    rw [ite_eq_left rfl]

#report in /-- The difference of two points in one box. -/
theorem sub_spec (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {h s : ℝ} (hh : 0 < h)
    (hs : 0 < s) {y y' : EuclideanSpace ℝ (Fin d)} (e : boxIndex b o h s y = boxIndex b o h s y') :
    ∃ (t : ℝ) (g : EuclideanSpace ℝ (Fin d)), y - y' = t • b o + g ∧ |t| ≤ h ∧ ‖g‖ ≤ 2 * (d * s) := by
  obtain ⟨t, g, h1, h2, h3, h4⟩ := corner_spec b o hh hs y
  obtain ⟨t', g', h1', h2', h3', h4'⟩ := corner_spec b o hh hs y'
  refine ⟨t - t', g - g', ?_, ?_, ?_⟩
  · rw [← e] at h1'
    obtain ⟨c, hc⟩ : ∃ c, c = corner b o h s (boxIndex b o h s y) := ⟨_, rfl⟩
    rw [← hc] at h1 h1'
    rw [h1, h1', sub_smul]
    abel
  · rw [abs_le]
    constructor <;> linarith
  · refine (norm_sub_le _ _).trans ?_
    linarith

#report in /-- The coordinates of `t • w' + g` in a basis that contains the unit vector `w = b o`: outside of the direction `w` they are
small if `w'` is close to `w`. -/
theorem abs_inner_le (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {i : Fin d} (hi : i ≠ o)
    (w' g : EuclideanSpace ℝ (Fin d)) (t : ℝ) : |inner ℝ (b i) (t • w' + g)| ≤ |t| * dist w' (b o) + ‖g‖ := by
  have h1 : inner ℝ (b i) (t • w' + g) = t * inner ℝ (b i) (w' - b o) + inner ℝ (b i) g := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, b.inner_eq_zero hi, sub_zero]
  have h2 : ∀ x, |inner ℝ (b i) x| ≤ ‖x‖ := by
    intro x
    have h3 := abs_real_inner_le_norm (b i) x
    rwa [b.norm_eq_one, one_mul] at h3
  rw [h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h2 g))
  rw [abs_mul, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h2 _) (abs_nonneg t)

#report in /-- In the direction `b o` a coordinate is at most the norm. -/
theorem abs_inner_le_norm (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |inner ℝ (b i) x| ≤ ‖x‖ := by
  have h3 := abs_real_inner_le_norm (b i) x
  rwa [b.norm_eq_one, one_mul] at h3

#report in /-- **How far apart the indices of two points are.** -/
theorem abs_index_sub_le (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (o : Fin d) {h s : ℝ} (hh : 0 < h)
    (hs : 0 < s) (y y' : EuclideanSpace ℝ (Fin d)) {K : ℝ} (ho : |inner ℝ (b o) (y - y')| ≤ K * h)
    (hi : ∀ i, i ≠ o → |inner ℝ (b i) (y - y')| ≤ K * s) (i : Fin d) :
    |(boxIndex b o h s y i : ℝ) - boxIndex b o h s y' i| ≤ K + 1 := by
  have key : ∀ (r p p' : ℝ), 0 < r → |p - p'| ≤ K * r → |((⌊p / r⌋ : ℤ) : ℝ) - ⌊p' / r⌋| ≤ K + 1 := by
    intro r p p' hr hp
    have h1 : |p / r - p' / r| ≤ K := by
      rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      exact hp
    have h2 := Int.floor_le (p / r)
    have h3 := Int.lt_floor_add_one (p / r)
    have h4 := Int.floor_le (p' / r)
    have h5 := Int.lt_floor_add_one (p' / r)
    obtain ⟨h6, h7⟩ := abs_le.1 h1
    rw [abs_le]
    constructor <;> linarith
  have h1 : ∀ i, inner ℝ (b i) y - inner ℝ (b i) y' = inner ℝ (b i) (y - y') := fun i ↦ (inner_sub_right _ _ _).symm
  by_cases e : i = o
  · have h2 : boxIndex b o h s y o = ⌊inner ℝ (b o) y / h⌋ := by
      change ⌊inner ℝ (b o) y / (if o = o then h else s)⌋ = _
      rw [ite_eq_left rfl]
    have h3 : boxIndex b o h s y' o = ⌊inner ℝ (b o) y' / h⌋ := by
      change ⌊inner ℝ (b o) y' / (if o = o then h else s)⌋ = _
      rw [ite_eq_left rfl]
    rw [e, h2, h3]
    refine key h _ _ hh ?_
    rw [h1]
    exact ho
  · have h2 : boxIndex b o h s y i = ⌊inner ℝ (b i) y / s⌋ := by
      change ⌊inner ℝ (b i) y / (if i = o then h else s)⌋ = _
      rw [ite_eq_right e]
    have h3 : boxIndex b o h s y' i = ⌊inner ℝ (b i) y' / s⌋ := by
      change ⌊inner ℝ (b i) y' / (if i = o then h else s)⌋ = _
      rw [ite_eq_right e]
    rw [h2, h3]
    refine key s _ _ hs ?_
    rw [h1]
    exact hi i e

#report in /-- **Few indices are near a given one.** -/
theorem card_index_le (T : Finset (Fin d → ℤ)) (n₀ : Fin d → ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ n ∈ T, ∀ i, |(n i : ℝ) - n₀ i| ≤ K) : (T.card : ℝ) ≤ (2 * K + 2) ^ d := by
  have h := card_le_prod_int T (fun i ↦ (n₀ i : ℝ) - K) (fun i ↦ (n₀ i : ℝ) + K) (fun i ↦ by linarith)
    (fun n hn i ↦ by
      have h1 := (abs_le.1 (hT n hn i)).1
      have h2 : ⌊(n₀ i : ℝ) - K⌋ ≤ ⌊(n i : ℝ)⌋ := Int.floor_le_floor (by linarith)
      rwa [Int.floor_intCast] at h2)
    (fun n hn i ↦ by
      have h1 := (abs_le.1 (hT n hn i)).2
      exact Int.le_floor.2 (by linarith))
  refine h.trans (le_of_eq ?_)
  have h3 : ∀ i : Fin d, (n₀ i : ℝ) + K - ((n₀ i : ℝ) - K) + 2 = 2 * K + 2 := fun i ↦ by ring
  rw [Finset.prod_congr rfl fun i _ ↦ h3 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LightRoadNetworks
