/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Dip
public import KExclusionFlux.KExclusion.Price.Ways
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# A nearly best way along an end of the cone is nearly straight

Let `e` be one of the two ends of the cone.  Take a nearly best way in the direction `e` for a very
long time and cut it into `N` pieces of the time `f`.  If `f` is large, and `N` much larger, then
probably the directions of nearly all pieces are near `e`, and the pieces have together only a small
excess (`Cone.exists_straight`).

* The excess of a piece in the direction `v` is at least `f * g v`, up to a deviation (`lack`).
  Large deviations are so rare that no slow way meets many of them (`measure_exists_way_le`).
* So the mean of `g` over the directions of the pieces is small.  The mean of these directions is
  `e`.  As `g` is convex and vanishes only on the cone, and `e` is an end of the cone, nearly all of
  them are near `e` (`Edge.near`).

A very long best way along an end of the cone, which has to keep to its row, is an idea from the
work on first passage percolation:
OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*
(24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar
first-passage percolation* (28 November 2026), Part V.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open Finset (range)
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

/-! ### The two ends of the cone -/

/-- What is used about an end `e` of the cone. -/
structure Edge (a b w : ℝ) (g : ℝ → ℝ) (e : ℝ) : Prop where
  abs_lt_one : |e| < 1
  /-- Directions with a small value of `g` whose mean is `e` are near `e` in the mean. -/
  near : ∃ σ : ℝ, |σ| ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧
    ∀ v, |v - e| ≤ σ * (e - v) + δ + K * g v
  tendsto : Tendsto (fun n : ℕ ↦ (∫ ω, excess a b w ω 0 n 0 ⌊e * n⌋ ∂blockLaw) / n) atTop (𝓝 0)

theorem exists_near_end {g : ℝ → ℝ} (hc : ∀ x y s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      g (s * x + t * y) ≤ s * g x + t * g y) (h₀ : ∀ v, 0 ≤ g v) {e : ℝ} (he : g e = 0)
    (hpos : ∀ v, e < v → 0 < g v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, |v - e| ≤ (e - v) + δ + K * g v := by
  obtain ⟨G, hG⟩ : ∃ G, G = g (e + δ / 2) := ⟨_, rfl⟩
  have h₁ : 0 < G := by
    rw [hG]
    exact hpos _ (by linarith)
  refine ⟨δ / G, (div_pos hδ h₁).le, fun v ↦ ?_⟩
  have h₂ : 0 ≤ δ / G * g v := mul_nonneg (div_pos hδ h₁).le (h₀ v)
  rcases le_or_gt v (e + δ / 2) with h₃ | h₃
  · rcases le_total v e with h₄ | h₄
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  · have h₄ : 0 < v - e := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = δ / 2 / (v - e) := ⟨_, rfl⟩
    have ht₁ : t * (v - e) = δ / 2 := by
      rw [ht]
      exact div_mul_cancel₀ _ h₄.ne'
    have ht₂ : 0 ≤ t := by
      rw [ht]
      exact (div_pos (half_pos hδ) h₄).le
    have ht₃ : t ≤ 1 := by
      rw [ht, div_le_one h₄]
      linarith
    have h₅ := hc e v (1 - t) t (by linarith) ht₂ (by ring)
    have h₆ : (1 - t) * e + t * v = e + δ / 2 := by linarith
    rw [h₆, he, mul_zero, zero_add, ← hG] at h₅
    have h₇ := mul_le_mul_of_nonneg_right h₅ h₄.le
    rw [mul_right_comm, ht₁] at h₇
    have h₈ : 2 * (v - e) ≤ δ / G * g v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h₁]
      linarith
    rw [abs_of_pos h₄]
    linarith

variable {a b w lo hi β ε e : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ}

theorem Cone.convex_le (h : Cone a b w lo hi g) (x y s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : g (s * x + t * y) ≤ s * g x + t * g y := by
  have h₁ := h.convex.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
  rwa [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h₁

theorem Cone.pos_of_notMem (h : Cone a b w lo hi g) {v : ℝ} (hv : v ∉ Set.Icc lo hi) : 0 < g v :=
  lt_of_le_of_ne (h.nonneg v) fun h₁ ↦ hv ((h.eq_zero_iff v).1 h₁.symm)

theorem Cone.edge_hi (h : Cone a b w lo hi g) : Edge a b w g hi where
  abs_lt_one := abs_lt.2 ⟨by linarith [h.neg_one_lt, h.lo_lt_hi], h.lt_one⟩
  near := by
    refine ⟨1, abs_one.le, fun δ hδ ↦ ?_⟩
    simp only [one_mul]
    exact exists_near_end h.convex_le h.nonneg ((h.eq_zero_iff hi).2 ⟨h.lo_lt_hi.le, le_rfl⟩)
      (fun v hv ↦ h.pos_of_notMem fun h₁ ↦ absurd h₁.2 (not_le.2 hv)) hδ
  tendsto := h.tendsto_hi

theorem Cone.edge_lo (h : Cone a b w lo hi g) : Edge a b w g lo where
  abs_lt_one := abs_lt.2 ⟨h.neg_one_lt, by linarith [h.lt_one, h.lo_lt_hi]⟩
  near := by
    refine ⟨-1, by rw [abs_neg, abs_one], fun δ hδ ↦ ?_⟩
    obtain ⟨K, hK, h₁⟩ := exists_near_end (g := fun v ↦ g (-v)) (e := -lo)
      (fun x y s t hs ht hst ↦ by
        have h₂ := h.convex_le (-x) (-y) s t hs ht hst
        have h₃ : s * -x + t * -y = -(s * x + t * y) := by ring
        rwa [h₃] at h₂)
      (fun v ↦ h.nonneg (-v))
      (by
        rw [neg_neg]
        exact (h.eq_zero_iff lo).2 ⟨le_rfl, h.lo_lt_hi.le⟩)
      (fun v hv ↦ h.pos_of_notMem fun h₂ ↦ absurd h₂.1 (not_le.2 (by linarith))) hδ
    refine ⟨K, hK, fun v ↦ ?_⟩
    have h₂ : |-v - -lo| ≤ (-lo - -v) + δ + K * g (- -v) := h₁ (-v)
    have h₃ : -v - -lo = lo - v := by ring
    rw [neg_neg, h₃, abs_sub_comm] at h₂
    linarith
  tendsto := h.tendsto_lo

/-- In all directions between `-1` and `1` the price for each unit of time is bounded. -/
theorem Cone.add_le_max (h : Cone a b w lo hi g) {v : ℝ} (hv : |v| ≤ 1) : w + g v ≤ max a b := by
  have m₁ := le_max_left a b
  have m₂ := le_max_right a b
  have a₀ := h.a_pos
  have b₀ := h.b_pos
  have h₁ : w + g 1 ≤ max a b := (h.far 1 (by norm_num)).trans
    (max_le (by linarith) (by linarith))
  have h₂ : w + g (-1) ≤ max a b := (h.far (-1) (by norm_num)).trans
    (max_le (by linarith) (by linarith))
  obtain ⟨h₃, h₄⟩ := abs_le.1 hv
  have h₅ := h.convex_le (-1) 1 ((1 - v) / 2) ((1 + v) / 2) (by linarith) (by linarith) (by ring)
  have h₆ : (1 - v) / 2 * -1 + (1 + v) / 2 * 1 = v := by ring
  rw [h₆] at h₅
  have h₇ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (1 + v) / 2)
  have h₈ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (1 - v) / 2)
  linarith

/-! ### By how much a piece is below its mean -/

/-- The largest amount by which the excess of a way for the time `f` from the place `y` at the time
`m` is below `f * g v`, where `v` is its direction. -/
noncomputable def lack (a b w : ℝ) (g : ℝ → ℝ) (m f : ℕ) (y : ℤ) (ω : Blocks) : ℝ :=
  cellMax (fun y' ↦ f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y') y f

theorem lack_nonneg (a b w : ℝ) (g : ℝ → ℝ) (m f : ℕ) (y : ℤ) (ω : Blocks) :
    0 ≤ lack a b w g m f y ω :=
  cellMax_nonneg _ _ _

theorem Cone.measurable_lack (h : Cone a b w lo hi g) (m f : ℕ) (y : ℤ) :
    Measurable (lack a b w g m f y) :=
  (hasMoments_cellMax (X := fun y' ω ↦ f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y')
    (fun y' ↦ (HasMoments.const _).sub (hasMoments_excess h.a_pos.le h.b_pos.le w m f y y')) y f).1

theorem Cone.le_excess_add_lack (h : Cone a b w lo hi g) (m : ℕ) {f : ℕ} (hf : 1 ≤ f) (y y' : ℤ)
    (ω : Blocks) :
    f * g (((y' - y : ℤ) : ℝ) / f) ≤ excess a b w ω m f y y' + lack a b w g m f y ω := by
  rcases le_total |y' - y| (f : ℤ) with h₁ | h₁
  · have h₂ : f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y' ≤ lack a b w g m f y ω :=
      le_cellMax (fun y' ↦ f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y') h₁
    linarith
  · have h₂ := h.mul_le_excess_of_far ω m hf h₁
    have h₃ := lack_nonneg a b w g m f y ω
    linarith

/-- A direction for `f` units of time that is not far. -/
theorem abs_div_le_one {f : ℕ} (hf : 1 ≤ f) {d : ℤ} (h : |d| ≤ f) : |(d : ℝ) / f| ≤ 1 := by
  have h₁ : (0 : ℝ) < f := by exact_mod_cast hf
  rw [abs_div, abs_of_pos h₁, div_le_one h₁]
  exact_mod_cast h

theorem Cone.mul_add_mul_le (h : Cone a b w lo hi g) {f : ℕ} (hf : 1 ≤ f) {d : ℤ}
    (hd : |d| ≤ f) : f * g ((d : ℝ) / f) + w * f ≤ max a b * f := by
  have h₁ := mul_le_mul_of_nonneg_right (h.add_le_max (abs_div_le_one hf hd))
    (Nat.cast_nonneg (α := ℝ) f)
  linarith

theorem Cone.lack_congr (h : Cone a b w lo hi g) {A : ℕ} (hA : max a b ≤ min a b * A) {m f : ℕ}
    (hf : 1 ≤ f) {y : ℤ} {ω ω' : Blocks} (hω : ∀ e ∈ block y (A * f) m f, ω e = ω' e) :
    lack a b w g m f y ω = lack a b w g m f y ω' := by
  refine cellMax_congr fun y' hy' ↦ ?_
  refine max_sub_excess_congr h.a_pos.le h.b_pos.le (c := y) (x := y) (L := A * f) (d := 0)
    (by simp) ?_ hω y'
  rw [sub_zero, Nat.cast_mul, ← mul_assoc]
  exact (h.mul_add_mul_le hf hy').trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg f))

theorem disjoint_block {c c' : ℤ} {L m n m' n' : ℕ}
    (h : m + n ≤ m' ∨ m' + n' ≤ m ∨ 2 * L + 1 ≤ (c - c').natAbs) :
    Disjoint (block c L m n) (block c' L m' n') := by
  refine Set.disjoint_left.2 fun e h₁ h₂ ↦ ?_
  obtain ⟨p₁, p₂, p₃⟩ := h₁
  obtain ⟨q₁, q₂, q₃⟩ := h₂
  rw [abs_le] at p₁ q₁
  omega

/-- The deviations of pieces that are far apart are independent. -/
theorem Cone.farIndependent_lack (h : Cone a b w lo hi g) {A : ℕ} (hA : max a b ≤ min a b * A)
    {f : ℕ} (hf : 1 ≤ f) : FarIndependent (2 * (A * f) + 1)
      (fun k y ω ↦ lack a b w g (k * f) f y ω / f) blockLaw := by
  intro F hF
  refine iIndepFun_of_disjoint (A := fun p : F ↦ block p.1.2 (A * f) (p.1.1 * f) f) ?_
    (fun p ↦ (h.measurable_lack _ _ _).div_const _) fun p ω ω' hω ↦ ?_
  · intro p q hpq
    refine disjoint_block ?_
    rcases hF p.1 p.2 q.1 q.2 fun h₁ ↦ hpq (Subtype.ext h₁) with h₁ | h₁
    · rcases lt_trichotomy p.1.1 q.1.1 with h₂ | h₂ | h₂
      · have h₃ : (p.1.1 + 1) * f ≤ q.1.1 * f := Nat.mul_le_mul_right f h₂
        rw [add_mul, one_mul] at h₃
        exact Or.inl h₃
      · omega
      · have h₃ : (q.1.1 + 1) * f ≤ p.1.1 * f := Nat.mul_le_mul_right f h₂
        rw [add_mul, one_mul] at h₃
        exact Or.inr (Or.inl h₃)
    · exact Or.inr (Or.inr h₁)
  · exact congrArg (fun x : ℝ ↦ x / f) (h.lack_congr hA hf hω)

/-- Large deviations are extremely rare. -/
theorem Cone.real_lack_le (h : Cone a b w lo hi g) {c C : ℝ}
    (ht : ∀ (n : ℕ) (y : ℤ) (s : ℝ), 1 ≤ n → 0 ≤ s → s ≤ n →
      blockLaw.real {ω | s ≤ |excess a b w ω 0 n 0 y - ∫ ω', excess a b w ω' 0 n 0 y ∂blockLaw|} ≤
        C * Real.exp (-(c * s ^ 2 / n))) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {f : ℕ} (hf : 1 ≤ f)
    (m : ℕ) (y : ℤ) {u : ℝ} (hu : δ ≤ u) :
    blockLaw.real {ω | u < lack a b w g m f y ω / f} ≤
      3 * f * (|C| + 1) * Real.exp (-(2 * (c * δ ^ 2 / 2 * f))) * (max a b + 1) ^ 3 *
        u ^ (-3 : ℝ) := by
  have hF : (0 : ℝ) < f := by exact_mod_cast hf
  have hF₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hu₀ : 0 < u := hδ.trans_le hu
  have hab : 0 < max a b := lt_max_of_lt_left h.a_pos
  obtain ⟨B, hB⟩ : ∃ B, B = max a b + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 3 * f * (|C| + 1) * Real.exp (-(2 * (c * δ ^ 2 / 2 * f))) := ⟨_, rfl⟩
  have hC : 0 < |C| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos
  have hT₀ : 0 ≤ T := by
    rw [hT]
    positivity
  rw [← hB, ← hT]
  have hu₃ : u ^ (-3 : ℝ) = (u ^ 3)⁻¹ := by
    rw [Real.rpow_neg hu₀.le, Real.rpow_ofNat]
  rcases le_or_gt u (max a b) with h₁ | h₁
  · have h₂ : {ω | u < lack a b w g m f y ω / f} ⊆ ⋃ y' ∈ Finset.Icc (y - f) (y + f),
        {ω | excess a b w ω m f y y' ∈
          {v : ℝ | δ * f ≤ |v - ∫ ω', excess a b w ω' 0 f 0 (y' - y) ∂blockLaw|}} := by
      intro ω hω
      have h₃ : u < lack a b w g m f y ω / f := hω
      rw [lt_div_iff₀ hF] at h₃
      obtain ⟨y', h₄, h₅⟩ := exists_eq_cellMax
        (fun y' ↦ f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y') y f
      refine Set.mem_iUnion₂.2 ⟨y', mem_cell.2 h₄, ?_⟩
      have h₆ : lack a b w g m f y ω =
        max (f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y') 0 := h₅
      rw [h₆] at h₃
      have h₇ : u * f < f * g (((y' - y : ℤ) : ℝ) / f) - excess a b w ω m f y y' := by
        rcases lt_max_iff.1 h₃ with h₈ | h₈
        · exact h₈
        · exact absurd h₈ (not_lt.2 (mul_pos hu₀ hF).le)
      have h₈ := h.mean_ge f (y' - y) hf
      have h₉ := mul_le_mul_of_nonneg_right hu hF.le
      change δ * f ≤ |excess a b w ω m f y y' - ∫ ω', excess a b w ω' 0 f 0 (y' - y) ∂blockLaw|
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have h₃ : ∀ y' : ℤ, blockLaw.real {ω | excess a b w ω m f y y' ∈
        {v : ℝ | δ * f ≤ |v - ∫ ω', excess a b w ω' 0 f 0 (y' - y) ∂blockLaw|}} ≤
          (|C| + 1) * Real.exp (-(2 * (c * δ ^ 2 / 2 * f))) := by
      intro y'
      have h₆ := real_excess_mem a b w m f y y'
        (s := {v : ℝ | δ * f ≤ |v - ∫ ω', excess a b w ω' 0 f 0 (y' - y) ∂blockLaw|})
        (measurableSet_le measurable_const ((measurable_id.sub_const _).abs))
      refine h₆.le.trans ?_
      have h₄ := ht f (y' - y) (δ * f) hf (mul_pos hδ hF).le
        (mul_le_of_le_one_left hF.le hδ₁)
      have h₅ : c * (δ * f) ^ 2 / f = 2 * (c * δ ^ 2 / 2 * f) := by
        rw [div_eq_iff hF.ne']
        ring
      rw [h₅] at h₄
      exact h₄.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans
        (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le)
    have h₄ : blockLaw.real {ω | u < lack a b w g m f y ω / f} ≤ T := by
      refine (measureReal_mono h₂ (measure_ne_top _ _)).trans
        ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y' _ ↦ h₃ y').trans ?_))
      have h₅ : (y + f + 1 - (y - f)).toNat = 2 * f + 1 := by omega
      rw [Finset.sum_const, Int.card_Icc, h₅, nsmul_eq_mul, hT, mul_assoc (3 * (f : ℝ))]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC.le (Real.exp_pos _).le)
      push_cast
      linarith
    refine h₄.trans ?_
    rw [hu₃, mul_assoc]
    refine le_mul_of_one_le_right hT₀ ?_
    rw [← div_eq_mul_inv, one_le_div (pow_pos hu₀ 3)]
    exact pow_le_pow_left₀ hu₀.le (by linarith) 3
  · have h₂ : {ω | u < lack a b w g m f y ω / f} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have h₃ : u < lack a b w g m f y ω / f := hω
      rw [lt_div_iff₀ hF] at h₃
      refine absurd h₃ (not_lt.2 (cellMax_le (mul_pos hu₀ hF).le fun y' hy' ↦ ?_))
      have h₄ := h.mul_add_mul_le hf hy'
      have h₅ := toll_sub_le_excess h.a_pos.le h.b_pos.le w ω m f y y'
      have h₆ := toll_nonneg h.a_pos.le h.b_pos.le y y'
      have h₇ := mul_le_mul_of_nonneg_right h₁.le hF.le
      linarith
    rw [h₂, measureReal_empty]
    have h₃ : 0 < B := by
      rw [hB]
      linarith
    exact mul_nonneg (mul_nonneg hT₀ (pow_pos h₃ 3).le) (Real.rpow_nonneg hu₀.le _)

/-- The constant in `measure_exists_way_le` for the deviations of long pieces is small. -/
theorem exists_wayConst_small {c C B x : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hB : 1 ≤ B) (hx : 0 ≤ x)
    (A D : ℕ) : ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → 1 ≤ f →
      wayConst (2 * (A * f) + 1) 3 (3 * f * C * Real.exp (-(2 * (c * f))) * B) * x *
        (1 + D * f) ≤ 1 / 8 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 1 - (2 : ℝ) ^ (1 - 3 / 2 : ℝ) := ⟨_, rfl⟩
  have hl₀ : 0 < l := by
    rw [hl]
    exact sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 8 * x / l * ((2 * A + 1) ^ 2 * (3 * C * B)) * (1 + D) := ⟨_, rfl⟩
  have A₀ : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hP₀ : 0 ≤ P := by
    rw [hP]
    positivity
  have hc₅ : 0 < c ^ 5 := pow_pos hc 5
  obtain ⟨f₀, hf₀⟩ := exists_nat_ge (960 * P / c ^ 5)
  refine ⟨f₀, fun f hf hf₁ ↦ ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = f := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by
    rw [hF]
    exact_mod_cast hf₁
  have hF₀ : 0 < F := one_pos.trans_le hF₁
  have hF₂ : 960 * P ≤ F * c ^ 5 := by
    rw [← div_le_iff₀ hc₅, hF]
    exact hf₀.trans (by exact_mod_cast hf)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(c * F)) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by
    rw [hE]
    exact Real.exp_pos _
  -- the exponential is smaller than a power
  have k₁ : E * (c * F) ^ 5 ≤ 120 := by
    have h₁ := Real.pow_div_factorial_le_exp (c * F) (mul_pos hc hF₀).le 5
    have h₂ : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [h₂, div_le_iff₀ (by norm_num)] at h₁
    have h₃ : E * Real.exp (c * F) = 1 := by
      rw [hE, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h₄ := mul_le_mul_of_nonneg_left h₁ hE₀.le
    rw [← mul_assoc, h₃, one_mul] at h₄
    exact h₄
  -- the root
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 3 * F * C * B := ⟨_, rfl⟩
  have hq₁ : 1 ≤ q := by
    rw [hq]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hC) hB
  have k₂ : √(3 * F * C * Real.exp (-(2 * (c * F))) * B) ≤ q * E := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) hE₀.le, ?_⟩
    have h₁ : Real.exp (-(2 * (c * F))) = E * E := by
      rw [hE, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have h₂ : 3 * F * C * Real.exp (-(2 * (c * F))) * B = q * (E * E) := by
      rw [h₁, hq]
      ring
    have h₃ : (q * E) ^ 2 = q * q * (E * E) := by ring
    rw [h₂, h₃]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hq₁)
      (mul_pos hE₀ hE₀).le
  have k₃ : ((2 * (A * f) + 1 : ℕ) : ℝ) ≤ (2 * A + 1) * F := by
    push_cast
    rw [← hF]
    linarith
  have k₄ : 1 + D * F ≤ (1 + D) * F := by linarith
  unfold wayConst
  rw [← hl, ← hF]
  have k₅ : ((2 * (A * f) + 1 : ℕ) : ℝ) ^ 2 * √(3 * F * C * Real.exp (-(2 * (c * F))) * B) ≤
      ((2 * A + 1) * F) ^ 2 * (q * E) :=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) k₃ 2) k₂ (Real.sqrt_nonneg _) (sq_nonneg _)
  have k₆ : 0 ≤ 8 * x / l := div_nonneg (mul_nonneg (by norm_num) hx) hl₀.le
  have k₇ : 0 ≤ ((2 * A + 1) * F) ^ 2 * (q * E) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hE₀.le)
  calc 8 * ((2 * (A * f) + 1 : ℕ) : ℝ) ^ 2 * √(3 * F * C * Real.exp (-(2 * (c * F))) * B) / l * x *
        (1 + D * F)
      = 8 * x / l * (((2 * (A * f) + 1 : ℕ) : ℝ) ^ 2 *
          √(3 * F * C * Real.exp (-(2 * (c * F))) * B)) * (1 + D * F) := by ring
    _ ≤ 8 * x / l * (((2 * A + 1) * F) ^ 2 * (q * E)) * ((1 + D) * F) :=
        mul_le_mul (mul_le_mul_of_nonneg_left k₅ k₆) k₄
          (add_nonneg zero_le_one (mul_nonneg D₀ hF₀.le)) (mul_nonneg k₆ k₇)
    _ = P * (F ^ 4 * E) := by
        rw [hP, hq]
        ring
    _ ≤ 1 / 8 := by
        have h₁ : 0 < F * c ^ 5 := mul_pos hF₀ hc₅
        refine le_of_mul_le_mul_right ?_ h₁
        have h₂ := mul_le_mul_of_nonneg_left k₁ hP₀
        have h₃ : P * (F ^ 4 * E) * (F * c ^ 5) = P * (E * (c * F) ^ 5) := by ring
        rw [h₃]
        linarith

/-! ### The nearly best way -/

/-- **A nearly best way along an end of the cone is nearly straight.** -/
theorem Cone.exists_straight (h : Cone a b w lo hi g) (he : Edge a b w g e) {δ : ℝ} (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) : ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → 1 ≤ f → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ∃ E : Set Blocks, blockLaw.real E ≤ 1 / 4 ∧ ∀ ω ∉ E, ∃ z : ℕ → ℤ, z 0 = 0 ∧
        ∑ k ∈ range N, excess a b w ω (k * f) f (z k) (z (k + 1)) ≤ δ * N ∧
        ∑ k ∈ range N, |(z (k + 1) : ℝ) - z k - e * f| ≤ δ * (N * f) ∧
        ∑ k ∈ range N, max (excess a b w ω (k * f) f (z k) (z (k + 1))) 0 ≤ δ * (N * f) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hab : 0 < min a b := lt_min h.a_pos h.b_pos
  obtain ⟨c, C, hc, ht⟩ := h.tail
  obtain ⟨σ, hσ, hnear⟩ := he.near
  obtain ⟨K, hK, hK₁⟩ := hnear (δ / 3) (div_pos hδ three_pos)
  -- the size of the deviations that matter
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / (9 * (K + 1)) := ⟨_, rfl⟩
  have hK₂ : 0 < 9 * (K + 1) := by linarith
  have hη₀ : 0 < η := by
    rw [hη]
    exact div_pos hδ hK₂
  have hη₁ : η * (9 * (K + 1)) = δ := by
    rw [hη]
    exact div_mul_cancel₀ _ hK₂.ne'
  have hηK : 0 ≤ η * K := mul_nonneg hη₀.le hK
  have hη₂ : η ≤ 1 := by linarith
  obtain ⟨A, hA⟩ := exists_nat_ge (max a b / min a b)
  rw [div_le_iff₀ hab, mul_comm] at hA
  obtain ⟨D, hD⟩ := exists_nat_ge ((1 + |w|) / min a b)
  rw [div_le_iff₀ hab, mul_comm] at hD
  have hB : 1 ≤ (max a b + 1) ^ 3 :=
    one_le_pow₀ (by linarith [le_max_left a b])
  obtain ⟨f₁, hf₁⟩ := exists_wayConst_small (c := c * η ^ 2 / 2) (C := |C| + 1)
    (B := (max a b + 1) ^ 3) (x := η ^ (1 - 3 / 2 : ℝ) / η) (by positivity)
    (le_add_of_nonneg_left (abs_nonneg C)) hB (div_nonneg (Real.rpow_nonneg hη₀.le _) hη₀.le) A D
  obtain ⟨f₂, hf₂⟩ := exists_nat_ge (1 / η)
  refine ⟨max f₁ f₂, fun f hf hf' ↦ ?_⟩
  have hff₁ : f₁ ≤ f := (le_max_left _ _).trans hf
  have hff₂ : f₂ ≤ f := (le_max_right _ _).trans hf
  have hF₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf'
  have hF : (0 : ℝ) < f := one_pos.trans_le hF₁
  have hFη : 1 ≤ η * f := by
    rw [div_le_iff₀ hη₀, mul_comm] at hf₂
    exact hf₂.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hff₂) hη₀.le)
  -- the length of the way
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = c * (δ / 3) ^ 2 / f := ⟨_, rfl⟩
  have hκ₀ : 0 < κ := by
    rw [hκ]
    positivity
  have t₁ : Tendsto (fun N : ℕ ↦ N * f) atTop atTop :=
    tendsto_id.atTop_mul_const' (by omega)
  have t₂ := (he.tendsto.comp t₁).eventually_lt_const (div_pos (div_pos hδ three_pos) hF)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 t₂
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (8 * (|C| + 1) / κ)
  obtain ⟨N₃, hN₃⟩ := exists_nat_ge (3 / δ)
  refine ⟨max N₁ (max N₂ N₃), fun N hN hN' ↦ ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN₃ : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have n₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN'
  have n₀ : (0 : ℝ) < N := one_pos.trans_le n₁
  have hNf : 1 ≤ N * f := Nat.mul_pos hN' hf'
  have hNF : (0 : ℝ) < N * f := mul_pos n₀ hF
  have hNδ : 1 ≤ δ / 3 * (N * f) := by
    rw [div_le_iff₀ hδ, mul_comm] at hN₃
    have h₁ : δ * N₃ ≤ δ * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hNN₃) hδ.le
    have h₂ : δ * N * 1 ≤ δ * N * f := mul_le_mul_of_nonneg_left hF₁ (mul_pos hδ n₀).le
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = ⌊e * (N * f : ℕ)⌋ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ ω, excess a b w ω 0 (N * f) 0 Y ∂blockLaw := ⟨_, rfl⟩
  have hm₁ : m ≤ δ / 3 * N := by
    have h₁ : (∫ ω, excess a b w ω 0 (N * f) 0 ⌊e * (N * f : ℕ)⌋ ∂blockLaw) / (N * f : ℕ) <
      δ / 3 / f := hN₁ N hNN₁
    rw [← hY, ← hm, Nat.cast_mul, div_lt_div_iff₀ hNF hF] at h₁
    have h₂ : m * f < δ / 3 * N * f := by linarith
    exact (lt_of_mul_lt_mul_right h₂ hF.le).le
  -- the first exception
  obtain ⟨E₁, hE₁⟩ : ∃ E : Set Blocks, E =
      {ω | δ / 3 * N ≤ |excess a b w ω 0 (N * f) 0 Y - m|} := ⟨_, rfl⟩
  have b₁ : blockLaw.real E₁ ≤ 1 / 8 := by
    have h₁ : δ / 3 * (N : ℝ) ≤ (N * f : ℕ) := by
      rw [Nat.cast_mul]
      have h₂ : (N : ℝ) * 1 ≤ N * f := mul_le_mul_of_nonneg_left hF₁ n₀.le
      have h₃ : δ / 3 * (N : ℝ) ≤ 1 * N := mul_le_mul_of_nonneg_right (by linarith) n₀.le
      linarith
    have h₂ := ht (N * f) Y (δ / 3 * N) hNf (by positivity) h₁
    rw [← hm, ← hE₁] at h₂
    have h₃ : c * (δ / 3 * N) ^ 2 / (N * f : ℕ) = κ * N := by
      rw [hκ, Nat.cast_mul, div_mul_eq_mul_div (c * (δ / 3) ^ 2),
        div_eq_div_iff hNF.ne' hF.ne']
      ring
    rw [h₃] at h₂
    have h₄ : 0 < κ * N := mul_pos hκ₀ n₀
    have h₅ : Real.exp (-(κ * N)) ≤ 1 / (κ * N) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le h₄ (by linarith [Real.add_one_le_exp (κ * N)])
    have h₆ : 8 * (|C| + 1) ≤ κ * N := by
      rw [div_le_iff₀ hκ₀, mul_comm (N₂ : ℝ)] at hN₂
      exact hN₂.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hNN₂) hκ₀.le)
    have h₇ : 0 < |C| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg C) one_pos
    calc blockLaw.real E₁ ≤ C * Real.exp (-(κ * N)) := h₂
      _ ≤ (|C| + 1) * (1 / (κ * N)) :=
          mul_le_mul ((le_abs_self C).trans (by linarith)) h₅ (Real.exp_pos _).le h₇.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ h₄]
          linarith
  -- the second exception
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℤ → Blocks → ℝ, Z = fun k y ω ↦
      lack a b w g (k * f) f y ω / f := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : Set Blocks, E = {ω | ∃ i, IsWay (D * (N * f)) N i ∧
      η * N ≤ ∑ k ∈ range N, max (Z k (i k) ω - η) 0} := ⟨_, rfl⟩
  have b₂ : blockLaw.real E₂ ≤ 1 / 8 := by
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 3 * f * (|C| + 1) *
        Real.exp (-(2 * (c * η ^ 2 / 2 * f))) * (max a b + 1) ^ 3 := ⟨_, rfl⟩
    have h₁ : 0 < C₀ := by
      rw [hC₀]
      have h₂ : 0 < max a b := lt_max_of_lt_left h.a_pos
      positivity
    have h₂ := measure_exists_way_le (μ := blockLaw) (Z := Z) (R := 2 * (A * f) + 1) (κ := 3)
      (C₀ := C₀) (s := η) (fun k y ↦ by
        rw [hZ]
        exact (h.measurable_lack _ _ _).div_const _) (by omega) (by
        rw [hZ]
        exact h.farIndependent_lack hA hf') (by norm_num) h₁ hη₀ (fun u hu k y ↦ by
        rw [hZ, hC₀]
        exact h.real_lack_le ht hη₀ hη₂ hf' (k * f) y hu) (D * (N * f)) N
      (t := η * N) (mul_pos hη₀ n₀)
    rw [← hE₂] at h₂
    have h₃ := hf₁ f hff₁ hf'
    rw [← hC₀] at h₃
    have h₄ : wayConst (2 * (A * f) + 1) 3 C₀ * η ^ (1 - 3 / 2 : ℝ) *
        (N + (D * (N * f) : ℕ)) / (η * N) =
        wayConst (2 * (A * f) + 1) 3 C₀ * (η ^ (1 - 3 / 2 : ℝ) / η) * (1 + D * f) := by
      rw [Nat.cast_mul, Nat.cast_mul, div_eq_iff (mul_pos hη₀ n₀).ne']
      have h₅ : η ^ (1 - 3 / 2 : ℝ) = η ^ (1 - 3 / 2 : ℝ) / η * η :=
        (div_mul_cancel₀ _ hη₀.ne').symm
      nth_rw 1 [h₅]
      ring
    rw [h₄] at h₂
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (h₂.trans (ENNReal.ofReal_le_ofReal h₃))
  refine ⟨E₁ ∪ E₂, (measureReal_union_le E₁ E₂).trans (by linarith), fun ω hω ↦ ?_⟩
  have w₁ : ω ∉ E₁ := fun h₁ ↦ hω (Or.inl h₁)
  have w₂ : ω ∉ E₂ := fun h₁ ↦ hω (Or.inr h₁)
  -- a nearly best way
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨z, z₀, zN, hz⟩ := exists_path ha hb w ω 0 f 0 M Y (div_pos hδ three_pos)
  rw [← hM] at zN hz
  simp only [Nat.zero_add] at hz
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun k ↦ excess a b w ω (k * f) f (z k) (z (k + 1)) := ⟨_, rfl⟩
  have x₀ : ∀ k, x k = excess a b w ω (k * f) f (z k) (z (k + 1)) := fun k ↦ by rw [hx]
  have xs : ∑ k ∈ range N, x k =
      ∑ k ∈ range N, excess a b w ω (k * f) f (z k) (z (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ x₀ k
  have x₁ : ∑ k ∈ range N, x k ≤ δ * N := by
    rw [hE₁] at w₁
    have h₁ : |excess a b w ω 0 (N * f) 0 Y - m| < δ / 3 * N := not_le.1 w₁
    have h₂ := (abs_lt.1 h₁).2
    have h₃ : δ / 3 * 1 ≤ δ / 3 * N := mul_le_mul_of_nonneg_left n₁ (by linarith)
    rw [xs]
    linarith
  -- it is slow
  have x₂ : ∑ k ∈ range N, |(z (k + 1) : ℝ) - z k| ≤ D * (N * f) := by
    refine le_of_mul_le_mul_left ?_ hab
    have h₁ : min a b * ∑ k ∈ range N, |(z (k + 1) : ℝ) - z k| ≤
        ∑ k ∈ range N, (x k + w * f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h₂ := min_mul_le_toll a b (z k) (z (k + 1))
      have h₃ := toll_sub_le_excess ha hb w ω (k * f) f (z k) (z (k + 1))
      rw [x₀]
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
    have h₂ : δ * N ≤ N * f := by
      have h₃ : (N : ℝ) * 1 ≤ N * f := mul_le_mul_of_nonneg_left hF₁ n₀.le
      have h₄ : δ * (N : ℝ) ≤ 1 * N := mul_le_mul_of_nonneg_right hδ₁ n₀.le
      linarith
    have h₃ := mul_le_mul_of_nonneg_right (le_abs_self w) hNF.le
    have h₄ := mul_le_mul_of_nonneg_right hD hNF.le
    linarith
  have x₃ : IsWay (D * (N * f)) N z := by
    have h₁ : ((∑ k ∈ range N, (z (k + 1) - z k).natAbs : ℕ) : ℝ) ≤ ((D * (N * f) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) x₂
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have h₂ : ∑ k ∈ range N, (z (k + 1) - z k).natAbs ≤ D * (N * f) := by exact_mod_cast h₁
    unfold IsWay
    rw [z₀, Int.natAbs_zero, Nat.zero_add]
    exact h₂
  -- it meets few large deviations
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℝ, l = fun k ↦ lack a b w g (k * f) f (z k) ω := ⟨_, rfl⟩
  have l₀ : ∀ k, 0 ≤ l k := fun k ↦ by
    rw [hl]
    exact lack_nonneg _ _ _ _ _ _ _ _
  have l₁ : ∑ k ∈ range N, l k ≤ 2 * η * (N * f) := by
    rw [hE₂] at w₂
    have h₁ : ∑ k ∈ range N, max (l k / f - η) 0 < η * N := by
      refine not_le.1 fun h₂ ↦ w₂ ⟨z, x₃, ?_⟩
      rw [hZ]
      rw [hl] at h₂
      exact h₂
    have h₂ : ∑ k ∈ range N, l k ≤ ∑ k ∈ range N, (max (l k / f - η) 0 * f + η * f) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h₃ := mul_le_mul_of_nonneg_right (le_max_left (l k / f - η) 0) hF.le
      rw [sub_mul, div_mul_cancel₀ _ hF.ne'] at h₃
      linarith
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁.le hF.le
    linarith
  have x₄ : ∑ k ∈ range N, (x k + l k) ≤ 3 * η * (N * f) := by
    rw [Finset.sum_add_distrib]
    have h₁ : 1 * (N : ℝ) ≤ η * f * N := mul_le_mul_of_nonneg_right hFη n₀.le
    have h₂ : δ * (N : ℝ) ≤ 1 * N := mul_le_mul_of_nonneg_right hδ₁ n₀.le
    linarith
  have hηN : 0 ≤ η * (N * f) := (mul_pos hη₀ hNF).le
  have hηKN : 0 ≤ η * K * (N * f) := mul_nonneg hηK hNF.le
  have hδN : δ * (N * f) = 9 * (η * K * (N * f)) + 9 * (η * (N * f)) := by
    rw [← hη₁]
    ring
  have key : ∀ k, f * g (((z (k + 1) - z k : ℤ) : ℝ) / f) ≤ x k + l k := fun k ↦ by
    rw [hx, hl]
    exact h.le_excess_add_lack (k * f) hf' (z k) (z (k + 1)) ω
  have gn : ∀ k, 0 ≤ f * g (((z (k + 1) - z k : ℤ) : ℝ) / f) := fun k ↦
    mul_nonneg hF.le (h.nonneg _)
  refine ⟨z, z₀, ?_, ?_, ?_⟩
  · rwa [xs] at x₁
  · -- its pieces are nearly straight
    have h₁ : ∀ k, |(z (k + 1) : ℝ) - z k - e * f| ≤
        σ * (e * f - (z (k + 1) - z k)) + δ / 3 * f + K * (x k + l k) := by
      intro k
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((z (k + 1) - z k : ℤ) : ℝ) / f := ⟨_, rfl⟩
      have h₂ : v * f = (z (k + 1) : ℝ) - z k := by
        rw [hv, div_mul_cancel₀ _ hF.ne', Int.cast_sub]
      have h₃ := mul_le_mul_of_nonneg_right (hK₁ v) hF.le
      have h₄ : |v - e| * f = |(z (k + 1) : ℝ) - z k - e * f| := by
        rw [← h₂, ← sub_mul, abs_mul, abs_of_pos hF]
      have h₅ := mul_le_mul_of_nonneg_left (key k) hK
      rw [← hv] at h₅
      rw [h₄] at h₃
      have h₆ : (σ * (e - v) + δ / 3 + K * g v) * f =
          σ * (e * f - v * f) + δ / 3 * f + K * (f * g v) := by ring
      rw [h₆, h₂] at h₃
      linarith
    have h₂ : ∑ k ∈ range N, ((z (k + 1) : ℝ) - z k) = Y := by
      have h₃ := Finset.sum_range_sub (fun k ↦ (z k : ℝ)) N
      simp only [zN, z₀, Int.cast_zero, sub_zero] at h₃
      exact h₃
    have e₁ : ∑ k ∈ range N, σ * (e * f - (z (k + 1) - z k)) = σ * (e * (N * f) - Y) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, h₂, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    have e₂ : ∑ _k ∈ range N, δ / 3 * (f : ℝ) = δ / 3 * (N * f) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h₃ : ∑ k ∈ range N, (σ * (e * f - (z (k + 1) - z k)) + δ / 3 * f + K * (x k + l k)) =
        σ * (e * (N * f) - Y) + δ / 3 * (N * f) + K * ∑ k ∈ range N, (x k + l k) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e₁, e₂, ← Finset.mul_sum]
    have h₄ : σ * (e * (N * f) - Y) ≤ 1 := by
      have h₅ := Int.floor_le (e * ((N * f : ℕ) : ℝ))
      have h₆ := Int.lt_floor_add_one (e * ((N * f : ℕ) : ℝ))
      rw [← hY, Nat.cast_mul] at h₅ h₆
      have h₇ : |e * (N * f) - Y| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_one₀ hσ (abs_nonneg _) h₇
    have h₅ := mul_le_mul_of_nonneg_left x₄ hK
    refine (Finset.sum_le_sum fun k _ ↦ h₁ k).trans ?_
    rw [h₃]
    linarith
  · have h₁ : ∀ k, max (excess a b w ω (k * f) f (z k) (z (k + 1))) 0 ≤ x k + l k := by
      intro k
      refine max_le ?_ ((gn k).trans (key k))
      rw [x₀]
      exact le_add_of_nonneg_right (l₀ k)
    refine (Finset.sum_le_sum fun k _ ↦ h₁ k).trans (x₄.trans ?_)
    linarith

end KExclusionFlux.KExclusion.Price
