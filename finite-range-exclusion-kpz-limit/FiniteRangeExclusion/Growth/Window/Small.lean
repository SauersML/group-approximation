/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.Mixture

/-!
# A small perturbation of the strong move keeps order

`keepsOrder_holds`: let `V` be a matrix on the paths in a window that connects only paths with the
same ends and whose rows sum to zero, with entries of any sign.  If `|k|` is small, `strong m + k V`
has no negative entries and maps increasing functions to increasing functions.

The reason: let one path lie below a different one.  By separation, every difference of an increasing
function over a flip, in the class of the lower path or in that of the higher path, is at most a
constant times what the strong move gains between the two paths.  So the same holds for the
oscillations in both classes, and these bound the change made by `V`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth.Window

variable {m : ℕ}

/-! ### Oscillations -/

/-- A bound for the differences over flips upwards is a bound for the differences over all flips. -/
theorem abs_flip_le {o : Steps m} {φ : Steps m → ℝ} {δ : ℝ} (h0 : 0 ≤ δ) (hφ : IncreasingOn o φ)
    (h : ∀ (w : Steps m) (j : Fin m), SameEnds o w → w j.castSucc = false ∧ w j.succ = true →
      φ (flip j w) - φ w ≤ δ) {w : Steps m} (j : Fin m) (hw : SameEnds o w) :
    |φ (flip j w) - φ w| ≤ δ := by
  have hw' : SameEnds o (flip j w) := hw.trans (sameEnds_flip j w)
  by_cases h1 : w j.castSucc = w j.succ
  · rw [flip_eq_self h1, sub_self, abs_zero]
    exact h0
  · rcases inc_cases (w j.castSucc) with ⟨a, _⟩ | ⟨a, _⟩ <;>
      rcases inc_cases (w j.succ) with ⟨b, _⟩ | ⟨b, _⟩
    · exact absurd (a.trans b.symm) h1
    · have c1 : flip j w j.castSucc = false := (flip_left j w).trans b
      have c2 : flip j w j.succ = true := (flip_right j w).trans a
      have h2 := h (flip j w) j hw' ⟨c1, c2⟩
      have h3 := hφ _ _ hw' (hw'.trans (sameEnds_flip j (flip j w))) (below_flip 0 c1)
      rw [flip_flip] at h2 h3
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)]
      exact h2
    · have h3 := hφ _ _ hw hw' (below_flip 0 a)
      rw [abs_of_nonneg (sub_nonneg.2 h3)]
      exact h w j hw ⟨a, b⟩
    · exact absurd (a.trans b.symm) h1

/-- Along a word of rings a function changes by at most `δ` at each ring. -/
theorem norm_run_sub_le {E : Type*} [SeminormedAddCommGroup E] {o : Steps m} {φ : Steps m → E}
    {δ : ℝ} (h0 : 0 ≤ δ)
    (h : ∀ (w : Steps m) (j : Fin m), SameEnds o w → ‖φ (flip j w) - φ w‖ ≤ δ)
    (u : List (Fin m × Bool)) :
    ∀ {s : Steps m}, SameEnds o s → ‖φ (run u s) - φ s‖ ≤ u.length * δ := by
  induction u with
  | nil =>
    intro s _
    rw [run_nil, sub_self, norm_zero, List.length_nil, Nat.cast_zero, zero_mul]
  | cons r u ih =>
    intro s hs
    have h1 := ih (hs.trans (sameEnds_hit r s))
    have h2 : ‖φ (hit r s) - φ s‖ ≤ δ := by
      rcases hit_eq_or r s with e | e
      · rw [e, sub_self, norm_zero]
        exact h0
      · rw [e]
        exact h s r.1 hs
    have h3 := norm_sub_le_norm_sub_add_norm_sub (φ (run u (hit r s))) (φ (hit r s)) (φ s)
    rw [run_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    linarith

/-- The oscillation is at most a constant times the largest difference over a flip. -/
theorem osc_le {L : ℕ} (hL : WordBound m L) {o : Steps m} {φ : Steps m → ℝ} {δ : ℝ} (h0 : 0 ≤ δ)
    (hφ : IncreasingOn o φ)
    (h : ∀ (w : Steps m) (j : Fin m), SameEnds o w → w j.castSucc = false ∧ w j.succ = true →
      φ (flip j w) - φ w ≤ δ) {s t : Steps m} (hs : SameEnds o s) (ht : SameEnds o t) :
    |φ t - φ s| ≤ L * δ := by
  obtain ⟨u, h1, h2⟩ := hL.connect (hs.symm.trans ht)
  have h3 := norm_run_sub_le (φ := φ) h0 (fun w j hw ↦ abs_flip_le h0 hφ h j hw) u hs
  rw [h2, Real.norm_eq_abs] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h1) h0)

/-! ### The change made by the perturbation -/

/-- The sum of the absolute values of all entries. -/
def mass (V : Matrix (Steps m) (Steps m) ℝ) : ℝ :=
  ∑ s, ∑ t, |V s t|

theorem mass_nonneg (V : Matrix (Steps m) (Steps m) ℝ) : 0 ≤ mass V :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem row_le_mass (V : Matrix (Steps m) (Steps m) ℝ) (s : Steps m) : ∑ t, |V s t| ≤ mass V :=
  Finset.single_le_sum (f := fun s ↦ ∑ t, |V s t|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s)

theorem entry_le_mass (V : Matrix (Steps m) (Steps m) ℝ) (s t : Steps m) : |V s t| ≤ mass V :=
  (Finset.single_le_sum (f := fun t ↦ |V s t|) (fun _ _ ↦ abs_nonneg _) (mem_univ t)).trans
    (row_le_mass V s)

theorem abs_mulVec_le {V : Matrix (Steps m) (Steps m) ℝ} (hV : Balanced V) {φ : Steps m → ℝ}
    {s : Steps m} {D : ℝ} (h : ∀ t, SameEnds s t → |φ t - φ s| ≤ D) :
    |(V *ᵥ φ) s| ≤ mass V * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (h s (SameEnds.refl s))
  have e : (V *ᵥ φ) s = ∑ t, V s t * (φ t - φ s) := by
    have e1 : ∑ t, V s t * (φ t - φ s) = ∑ t, V s t * φ t - (∑ t, V s t) * φ s := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [e1, hV.row_sum, zero_mul, sub_zero]
    rfl
  rw [e]
  calc |∑ t, V s t * (φ t - φ s)| ≤ ∑ t, |V s t * (φ t - φ s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, |V s t| * D := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul]
        by_cases h1 : V s t = 0
        · rw [h1, abs_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h t (hV.sameEnds s t h1)) (abs_nonneg _)
    _ = (∑ t, |V s t|) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ mass V * D := mul_le_mul_of_nonneg_right (row_le_mass V s) hD

/-! ### Order -/

/-- The bound for `|k|`. -/
noncomputable def smallConst (L : ℕ) (V : Matrix (Steps m) (Steps m) ℝ) : ℝ :=
  gapConst m L / (2 * (mass V * L) + mass V + 1)

theorem smallConst_pos (L : ℕ) (V : Matrix (Steps m) (Steps m) ℝ) : 0 < smallConst L V := by
  have h1 := mass_nonneg V
  have h2 : 0 ≤ mass V * L := mul_nonneg h1 (Nat.cast_nonneg _)
  exact div_pos (gapConst_pos m L) (by linarith)

theorem smallConst_mul (L : ℕ) (V : Matrix (Steps m) (Steps m) ℝ) {k : ℝ}
    (hk : |k| ≤ smallConst L V) :
    |k| * mass V ≤ gapConst m L ∧ |k| * (2 * (mass V * L)) ≤ gapConst m L := by
  have h1 := mass_nonneg V
  have h2 : 0 ≤ mass V * L := mul_nonneg h1 (Nat.cast_nonneg _)
  have h3 : 0 < 2 * (mass V * L) + mass V + 1 := by linarith
  have h4 : |k| * (2 * (mass V * L) + mass V + 1) ≤ gapConst m L := (le_div_iff₀ h3).1 hk
  have h5 := abs_nonneg k
  constructor
  · exact (mul_le_mul_of_nonneg_left (by linarith) h5).trans h4
  · exact (mul_le_mul_of_nonneg_left (by linarith) h5).trans h4

/-- The perturbed move has no negative entries. -/
theorem perturbed_nonneg {L : ℕ} (hL : WordBound m L) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) {k : ℝ} (hk : |k| ≤ smallConst L V) (s t : Steps m) :
    0 ≤ (strong m + k • V) s t := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : SameEnds s t
  · have h1 := gapConst_le_strong hL h
    have h2 : |k * V s t| ≤ gapConst m L := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (entry_le_mass V s t) (abs_nonneg k)).trans
        (smallConst_mul L V hk).1
    have h3 := neg_abs_le (k * V s t)
    linarith
  · have h1 : V s t = 0 := by
      by_contra h2
      exact h (hV.sameEnds s t h2)
    rw [strong_eq_zero h, h1, mul_zero, add_zero]

/-- **The perturbed move keeps order.** -/
theorem perturbed_keepsOrder {L : ℕ} (hL : WordBound m L) {V : Matrix (Steps m) (Steps m) ℝ}
    (hV : Balanced V) {k : ℝ} (hk : |k| ≤ smallConst L V) : KeepsOrder (strong m + k • V) := by
  intro a b s t φ ψ he hst hφ hψ hd
  by_cases hsame : a = b ∧ s = t
  · -- the two paths are equal in the window
    obtain ⟨rfl, rfl⟩ := hsame
    change ∑ u, (strong m + k • V) s u * φ u ≤ ∑ u, (strong m + k • V) s u * ψ u
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases h : SameEnds s u
    · exact mul_le_mul_of_nonneg_left (hd u u h h (Below.refl a u)) (perturbed_nonneg hL hV hk s u)
    · have h1 : V s u = 0 := by
        by_contra h2
        exact h (hV.sameEnds s u h2)
      have h2 : (strong m + k • V) s u = 0 := by
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, strong_eq_zero h, h1, mul_zero,
          add_zero]
      rw [h2, zero_mul, zero_mul]
  · -- the two paths are different in the window
    have hd' : Dominated a s b t φ ψ := hd
    have hc := gapConst_pos m L
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (strong m *ᵥ ψ) t - (strong m *ᵥ φ) s := ⟨_, rfl⟩
    have hg0 : 0 ≤ g := by
      rw [hg]
      exact sub_nonneg.2 (strong_mono hst hd')
    have hδ : 0 ≤ g / gapConst m L := div_nonneg hg0 hc.le
    have hgap : ∀ u : List (Fin m × Bool), u.length ≤ L →
        ψ (run u t) - φ (run u s) ≤ g / gapConst m L := by
      intro u hu
      rw [le_div_iff₀ hc, mul_comm, hg]
      exact strong_gap hst hd' hu
    have h1 : ∀ (w : Steps m) (j : Fin m), SameEnds s w →
        w j.castSucc = false ∧ w j.succ = true → φ (flip j w) - φ w ≤ g / gapConst m L := by
      intro w j hw hj
      obtain ⟨u, h2, h3, h4⟩ := hL.separate hst he hsame hw hj
      have h5 := hd _ _ (hw.trans (sameEnds_flip j w)) (sameEnds_run u t) h4
      have h6 := hgap u h2
      rw [h3] at h6
      linarith
    have h1' : ∀ (w : Steps m) (j : Fin m), SameEnds t w →
        w j.castSucc = false ∧ w j.succ = true → ψ (flip j w) - ψ w ≤ g / gapConst m L := by
      intro w j hw hj
      obtain ⟨u, h2, h3, h4⟩ := hL.separate' hst he hsame hw hj
      have h5 := hd _ _ (sameEnds_run u s) hw h4
      have h6 := hgap u h2
      rw [h3] at h6
      linarith
    have h2 := abs_mulVec_le (φ := φ) (s := s) hV fun u hu ↦
      osc_le hL hδ hφ h1 (SameEnds.refl s) hu
    have h2' := abs_mulVec_le (φ := ψ) (s := t) hV fun u hu ↦
      osc_le hL hδ hψ h1' (SameEnds.refl t) hu
    have h3 : |k * ((V *ᵥ ψ) t - (V *ᵥ φ) s)| ≤ g := by
      have h4 : |(V *ᵥ ψ) t - (V *ᵥ φ) s| ≤ 2 * (mass V * L) * (g / gapConst m L) := by
        have h5 := abs_le.1 h2
        have h5' := abs_le.1 h2'
        have h6 : 2 * (mass V * L) * (g / gapConst m L) =
            mass V * (L * (g / gapConst m L)) + mass V * (L * (g / gapConst m L)) := by ring
        rw [h6]
        exact abs_le.2 ⟨by linarith [h5.2, h5'.1], by linarith [h5.1, h5'.2]⟩
      rw [abs_mul]
      calc |k| * |(V *ᵥ ψ) t - (V *ᵥ φ) s|
          ≤ |k| * (2 * (mass V * L) * (g / gapConst m L)) :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg k)
        _ = |k| * (2 * (mass V * L)) * (g / gapConst m L) := by ring
        _ ≤ gapConst m L * (g / gapConst m L) :=
            mul_le_mul_of_nonneg_right (smallConst_mul L V hk).2 hδ
        _ = g := mul_div_cancel₀ g hc.ne'
    have h4 := neg_abs_le (k * ((V *ᵥ ψ) t - (V *ᵥ φ) s))
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [mul_sub] at h3 h4
    linarith

/-- **Lemma 3 in one window**, see `Statement.keepsOrder`. -/
theorem keepsOrder_holds : Statement.keepsOrder := by
  intro m V hV
  obtain ⟨L, hL⟩ := exists_wordBound m
  exact ⟨smallConst L V, smallConst_pos L V,
    fun k hk ↦ ⟨perturbed_keepsOrder hL hV hk, perturbed_nonneg hL hV hk⟩⟩

/-- The properties of the strong move, see `Statement.strongMove`. -/
theorem strongMove_holds : Statement.strongMove := by
  intro m
  obtain ⟨L, hL⟩ := exists_wordBound m
  refine ⟨fun s t h ↦ (gapConst_pos m L).trans_le (gapConst_le_strong hL h),
    fun s t h ↦ strong_eq_zero h, strong_transpose m, strong_row_sum, ?_⟩
  intro a b s t φ ψ _ hst _ _ hd
  exact strong_mono hst hd

end FiniteRangeExclusion.Growth.Window
