/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.BoxWindow
public import FiniteRangeExclusion.Growth.Exact.RingWindow

/-!
# From long rings to large boxes and to the line

A long ring and a large box are both compared with the same window (`RingWindow.lean`,
`BoxWindow.lean`), whose size does not depend on them (`exists_gap_window`).  So the means in large
boxes converge, and those on long rings have the same limit.  `lineMean` is linear and keeps
inequalities, because the means in boxes do.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

/-- See `RingBox`. -/
theorem ringBox : RingBox := by
  intro f hf c T hc hT x z ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨M, hM⟩ := exists_gap_window hf hc hT x z h3
  obtain ⟨L₀, hL⟩ := ring_limit hc hM h3
  refine ⟨max L₀ (M + 1), ?_⟩
  intro L _ N m h1 h2 h4
  have h5 : M + 1 ≤ N := (le_max_right _ _).trans h4
  have k1 := abs_le.1 (hL L ((le_max_left _ _).trans h1) h2)
  have k2 := abs_le.1 (box_near hc hM (by omega : 0 < N) (by omega) m)
  exact abs_le.2 ⟨by linarith [k1.1, k2.2], by linarith [k1.2, k2.1]⟩

/-! ### The limit -/

/-- See `LineLimit`. -/
theorem lineLimit : LineLimit := by
  intro f hf c T hc hT x z
  have near : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ N' ≥ N₀, ∀ m m' : ℕ,
      |gapMean N m c T x z f - gapMean N' m' c T x z f| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨N₀, h⟩ := ringBox hf hc hT x z hε
    refine ⟨N₀, fun N hN N' hN' m m' ↦ ?_⟩
    obtain ⟨L, hL⟩ : ∃ L, L = 2 * (N₀ + 1) := ⟨_, rfl⟩
    have hne : NeZero L := ⟨by omega⟩
    have h1 := abs_le.1 (h L N m (by omega) ⟨_, hL⟩ hN)
    have h2 := abs_le.1 (h L N' m' (by omega) ⟨_, hL⟩ hN')
    exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  have hC : CauchySeq fun N : ℕ ↦ gapMean N 0 c T x z f := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N₀, h⟩ := near (ε / 3) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := h N hN N₀ le_rfl 0 0
    linarith
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC
  have e : lineMean c T x z f = l := hl.limUnder_eq
  have onRing : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ∣ L →
      |ringGap L c T x z f - lineMean c T x z f| ≤ ε := by
    intro ε hε
    obtain ⟨N₀, h⟩ := ringBox hf hc hT x z hε
    refine ⟨N₀, ?_⟩
    intro L _ h1 h2
    rw [e]
    exact le_of_tendsto (tendsto_const_nhds.sub hl).abs
      (eventually_atTop.2 ⟨N₀, fun N hN ↦ h L N 0 h1 h2 hN⟩)
  refine ⟨fun m ↦ Metric.tendsto_atTop.2 fun ε hε ↦ ?_, onRing⟩
  obtain ⟨N₀, h⟩ := ringBox hf hc hT x z (by positivity : 0 < ε / 3)
  obtain ⟨L₀, h'⟩ := onRing (by positivity : 0 < ε / 3)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (N₀ + L₀ + 1) := ⟨_, rfl⟩
  have hne : NeZero L := ⟨by omega⟩
  have h1 := abs_le.1 (h L N m (by omega) ⟨_, hL⟩ hN)
  have h2 := abs_le.1 (h' L (by omega) ⟨_, hL⟩)
  rw [Real.dist_eq]
  have h3 : |gapMean N m c T x z f - lineMean c T x z f| ≤ 2 * (ε / 3) :=
    abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  linarith

/-! ### Mild functions -/

theorem mild_const (a : ℝ) : Mild fun _ ↦ a :=
  mild_of_growth (abs_nonneg a) le_rfl fun _ ↦ le_of_eq (by
    rw [zero_mul, Real.exp_zero, mul_one])

theorem mild_mul_left {f : ℤ → ℝ} (hf : Mild f) (a : ℝ) : Mild fun u ↦ a * f u := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_growth hf
  refine mild_of_growth (mul_nonneg (abs_nonneg a) hA) hB fun u ↦ ?_
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg a)

theorem mild_add {f g : ℤ → ℝ} (hf : Mild f) (hg : Mild g) : Mild fun u ↦ f u + g u := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_growth hf
  obtain ⟨A', B', hA', hB', h'⟩ := exists_growth hg
  refine mild_of_growth (add_nonneg hA hA') (add_nonneg hB hB') fun u ↦ ?_
  have hu := abs_nonneg (u : ℝ)
  have k1 : A * Real.exp (B * |(u : ℝ)|) ≤ A * Real.exp ((B + B') * |(u : ℝ)|) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hu)) hA
  have k2 : A' * Real.exp (B' * |(u : ℝ)|) ≤ A' * Real.exp ((B + B') * |(u : ℝ)|) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hu)) hA'
  have k3 := abs_add_le (f u) (g u)
  have k4 := h u
  have k5 := h' u
  linarith

theorem mild_shift {f : ℤ → ℝ} (hf : Mild f) (k : ℤ) : Mild fun u ↦ f (u - k) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_growth hf
  refine mild_of_growth (mul_nonneg hA (Real.exp_pos (B * |(k : ℝ)|)).le) hB fun u ↦ ?_
  refine (h (u - k)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA
  have h1 := mul_le_mul_of_nonneg_left (Rings.abs_sub_le_add (u : ℝ) (k : ℝ)) hB
  rw [Int.cast_sub]
  linarith

/-! ### The means are linear -/

section Linear

variable {f g : ℤ → ℝ} {c T : ℝ} {x z : ℤ}

theorem tame_front_gap {L m : ℕ} (hf : Mild f) (h : Front) :
    (boxRule (L + 1) m 0 0 (1 + c) c 0).Tame fun y : Front ↦ f (y z - h x) :=
  tame_at (f := fun u ↦ f (u - h x)) (mild_shift hf _) z

theorem gapMean_add (hf : Mild f) (hg : Mild g) (L m : ℕ) :
    gapMean (L + 1) m c T x z (fun u ↦ f u + g u) =
      gapMean (L + 1) m c T x z f + gapMean (L + 1) m c T x z g := by
  unfold gapMean
  rw [← flat_add]
  exact flat_congr fun h _ ↦ semi_add_fun (tame_front_gap hf h) (tame_front_gap hg h) T h

theorem gapMean_mul_left (a : ℝ) (f : ℤ → ℝ) (L m : ℕ) :
    gapMean (L + 1) m c T x z (fun u ↦ a * f u) = a * gapMean (L + 1) m c T x z f := by
  unfold gapMean
  rw [← flat_mul_left]
  exact flat_congr fun h _ ↦ semi_mul_left _ T a (fun y : Front ↦ f (y z - h x)) h

theorem gapMean_const (a : ℝ) (L m : ℕ) : gapMean (L + 1) m c T x z (fun _ ↦ a) = a := by
  unfold gapMean
  exact (flat_congr fun h _ ↦ semi_const _ T a h).trans (flat_const L a)

theorem gapMean_mono (hc : 0 ≤ c) (hT : 0 ≤ T) (hf : Mild f) (hg : Mild g) (h : ∀ u, f u ≤ g u)
    (L m : ℕ) : gapMean (L + 1) m c T x z f ≤ gapMean (L + 1) m c T x z g :=
  flat_mono fun y _ ↦ semi_le_semi (boxRule_nonneg (by linarith) hc le_rfl) hT (tame_front_gap hf y)
    (tame_front_gap hg y) (fun _ ↦ h _) y

/-- The means in the boxes of the sizes `1, 2, 3, ...`. -/
theorem tendsto_gapMean (hf : Mild f) (hc : 0 ≤ c) (hT : 0 ≤ T) (m : ℕ) :
    Tendsto (fun L ↦ gapMean (L + 1) m c T x z f) atTop (𝓝 (lineMean c T x z f)) :=
  ((lineLimit hf hc hT x z).1 m).comp (tendsto_add_atTop_nat 1)

theorem lineMean_add (hc : 0 ≤ c) (hT : 0 ≤ T) (hf : Mild f) (hg : Mild g) :
    lineMean c T x z (fun u ↦ f u + g u) = lineMean c T x z f + lineMean c T x z g := by
  have h1 := (tendsto_gapMean (x := x) (z := z) hf hc hT 0).add
    (tendsto_gapMean (x := x) (z := z) hg hc hT 0)
  refine tendsto_nhds_unique (tendsto_gapMean (mild_add hf hg) hc hT 0) (h1.congr fun L ↦ ?_)
  exact (gapMean_add hf hg L 0).symm

theorem lineMean_mul_left (hc : 0 ≤ c) (hT : 0 ≤ T) (hf : Mild f) (a : ℝ) :
    lineMean c T x z (fun u ↦ a * f u) = a * lineMean c T x z f := by
  have h1 := (tendsto_gapMean (x := x) (z := z) hf hc hT 0).const_mul a
  refine tendsto_nhds_unique (tendsto_gapMean (mild_mul_left hf a) hc hT 0) (h1.congr fun L ↦ ?_)
  exact (gapMean_mul_left a f L 0).symm

theorem lineMean_const (hc : 0 ≤ c) (hT : 0 ≤ T) (a : ℝ) : lineMean c T x z (fun _ ↦ a) = a := by
  refine tendsto_nhds_unique (tendsto_gapMean (mild_const a) hc hT 0) ?_
  exact tendsto_const_nhds.congr fun L ↦ (gapMean_const a L 0).symm

theorem lineMean_mono (hc : 0 ≤ c) (hT : 0 ≤ T) (hf : Mild f) (hg : Mild g)
    (h : ∀ u, f u ≤ g u) : lineMean c T x z f ≤ lineMean c T x z g :=
  le_of_tendsto_of_tendsto' (tendsto_gapMean hf hc hT 0) (tendsto_gapMean hg hc hT 0) fun L ↦
    gapMean_mono hc hT hf hg h L 0

end Linear

end FiniteRangeExclusion.Growth.Exact
