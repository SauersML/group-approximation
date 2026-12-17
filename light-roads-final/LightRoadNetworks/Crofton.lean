/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The hyperplanes that meet a finite union of segments

A pair `(n, t)` stands for the hyperplane `{p | ⟪n, p⟫ = t}`, and only `‖n‖ ≤ 1` counts. The set of
these pairs that meet a segment has measure at most the volume of the unit ball times the length of
the segment (`measure_meets_le`). This is the easy half of Crofton's formula.

`sum_measure_hyperplanes_le`: let `W x` be finitely many sets of pairs. If each pair lies in at most
`C * #X` of them, where `X` is any finite set that contains all points in which the hyperplane meets
the segments, then the measures of the `W x` add up to at most `C` times the volume of the unit ball
times the sum of the lengths. Only hyperplanes through none of the points `a i` need to be looked
at, since the others have measure `0`; such a hyperplane meets each segment in at most one point.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The hyperplanes `(n, t)` with `‖n‖ ≤ 1` that meet the segment from `a` to `b`. -/
def meets (a b : E) : Set (E × ℝ) :=
  {x | ‖x.1‖ ≤ 1 ∧ (inner ℝ x.1 a - x.2) * (inner ℝ x.1 b - x.2) ≤ 0}

theorem mem_meets {a b p : E} {x : E × ℝ} (hx : ‖x.1‖ ≤ 1) (hp : p ∈ segment ℝ a b)
    (h : inner ℝ x.1 p = x.2) : x ∈ meets a b := by
  refine ⟨hx, ?_⟩
  rw [segment_eq_image'] at hp
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := hp
  have h4 : inner ℝ x.1 p = inner ℝ x.1 a + s * (inner ℝ x.1 b - inner ℝ x.1 a) := by
    have h3' : a + s • (b - a) = p := h3
    rw [← h3', inner_add_right, real_inner_smul_right, inner_sub_right]
  rw [← h, h4]
  have h5 : (inner ℝ x.1 a - (inner ℝ x.1 a + s * (inner ℝ x.1 b - inner ℝ x.1 a))) *
      (inner ℝ x.1 b - (inner ℝ x.1 a + s * (inner ℝ x.1 b - inner ℝ x.1 a))) =
      -(s * (1 - s) * (inner ℝ x.1 b - inner ℝ x.1 a) ^ 2) := by ring
  rw [h5, neg_nonpos]
  exact mul_nonneg (mul_nonneg h1 (by linarith)) (sq_nonneg _)

/-- A hyperplane that does not pass through `a` meets the segment from `a` to `b` at most once. -/
theorem eq_of_mem_segment {a b p p' n : E} {t : ℝ} (ha : t ≠ inner ℝ n a)
    (hp : p ∈ segment ℝ a b) (hp' : p' ∈ segment ℝ a b) (h : inner ℝ n p = t)
    (h' : inner ℝ n p' = t) : p = p' := by
  rw [segment_eq_image'] at hp hp'
  obtain ⟨s, -, h1'⟩ := hp
  obtain ⟨s', -, h2'⟩ := hp'
  have h1 : a + s • (b - a) = p := h1'
  have h2 : a + s' • (b - a) = p' := h2'
  rw [← h1, inner_add_right, real_inner_smul_right] at h
  rw [← h2, inner_add_right, real_inner_smul_right] at h'
  have h3 : inner ℝ n (b - a) ≠ 0 := by
    intro h4
    rw [h4, mul_zero, add_zero] at h
    exact ha h.symm
  have h5 : s = s' := by
    apply mul_right_cancel₀ h3
    linarith
  rw [← h1, ← h2, h5]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_meets (a b : E) : MeasurableSet (meets a b) := by
  have h1 : IsClosed {x : E × ℝ | ‖x.1‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : E × ℝ | (inner ℝ x.1 a - x.2) * (inner ℝ x.1 b - x.2) ≤ 0} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem measure_meets_le (a b : E) :
    volume (meets a b) ≤ ENNReal.ofReal (dist a b) * volume (closedBall (0 : E) 1) := by
  have h1 : ∀ n : E, volume (Prod.mk n ⁻¹' meets a b) ≤
      (closedBall (0 : E) 1).indicator (fun _ => ENNReal.ofReal (dist a b)) n := by
    intro n
    by_cases hn : ‖n‖ ≤ 1
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hn)]
      have h2 : Prod.mk n ⁻¹' meets a b ⊆ uIcc (inner ℝ n a) (inner ℝ n b) := by
        rintro t ⟨-, h3⟩
        have h3' : (inner ℝ n a - t) * (inner ℝ n b - t) ≤ 0 := h3
        rcases mul_nonpos_iff.1 h3' with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      refine (measure_mono h2).trans ?_
      rw [Real.volume_interval]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← inner_sub_right, dist_comm, dist_eq_norm]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) hn
    · have h2 : Prod.mk n ⁻¹' meets a b = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => hn ?_
        exact ht.1
      rw [h2, measure_empty]
      exact zero_le
  calc volume (meets a b) = ∫⁻ n, volume (Prod.mk n ⁻¹' meets a b) := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_meets a b)]
    _ ≤ ∫⁻ n, (closedBall (0 : E) 1).indicator (fun _ => ENNReal.ofReal (dist a b)) n :=
        lintegral_mono h1
    _ = ENNReal.ofReal (dist a b) * volume (closedBall (0 : E) 1) := by
        rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]

/-- Almost no hyperplane passes through a given point. -/
theorem ae_ne_inner (a : E) : ∀ᵐ x : E × ℝ, x.2 ≠ inner ℝ x.1 a := by
  have h1 : IsClosed {x : E × ℝ | x.2 = inner ℝ x.1 a} := isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : volume {x : E × ℝ | x.2 = inner ℝ x.1 a} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply h1.measurableSet]
    have h3 : ∀ n : E, volume (Prod.mk n ⁻¹' {x : E × ℝ | x.2 = inner ℝ x.1 a}) = 0 := by
      intro n
      have h4 : Prod.mk n ⁻¹' {x : E × ℝ | x.2 = inner ℝ x.1 a} = {(inner ℝ n a : ℝ)} := by
        ext t
        rfl
      rw [h4, Real.volume_singleton]
    simp only [h3, lintegral_zero]
  rw [ae_iff]
  simpa only [ne_eq, not_not] using h2

/-- **Sets of hyperplanes that are counted by the crossing points.** -/
theorem sum_measure_hyperplanes_le {κ : Type*} {n : ℕ} (a b : Fin n → E) (s : Finset κ)
    (W : κ → Set (E × ℝ))
    (hW : ∀ x ∈ s, MeasurableSet (W x)) (hW1 : ∀ x ∈ s, ∀ w ∈ W x, ‖w.1‖ ≤ 1) (C : ℕ)
    (hC : ∀ (w : E × ℝ) (X : Finset E) (s' : Finset κ), s' ⊆ s → (∀ x ∈ s', w ∈ W x) →
      (∀ p ∈ ⋃ i, segment ℝ (a i) (b i), inner ℝ w.1 p = w.2 → p ∈ X) → s'.card ≤ C * X.card) :
    ∑ x ∈ s, volume (W x) ≤
      C * (volume (closedBall (0 : E) 1) * ENNReal.ofReal (∑ i, dist (a i) (b i))) := by
  classical
  -- for almost every hyperplane
  have hae : ∀ᵐ w : E × ℝ, ∑ x ∈ s, (W x).indicator (1 : E × ℝ → ENNReal) w ≤
      (C : ENNReal) * ∑ i, (meets (a i) (b i)).indicator (1 : E × ℝ → ENNReal) w := by
    have h1 : ∀ᵐ w : E × ℝ, ∀ i, w.2 ≠ inner ℝ w.1 (a i) := ae_all_iff.2 fun i => ae_ne_inner (a i)
    filter_upwards [h1] with w hw
    have h2 : ∑ x ∈ s, (W x).indicator (1 : E × ℝ → ENNReal) w =
        ((s.filter fun x => w ∈ W x).card : ENNReal) := by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun x _ => by rw [indicator_apply, Pi.one_apply]
    have h3 : ∑ i, (meets (a i) (b i)).indicator (1 : E × ℝ → ENNReal) w =
        ((Finset.univ.filter fun i => w ∈ meets (a i) (b i)).card : ENNReal) := by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun x _ => by rw [indicator_apply, Pi.one_apply]
    rw [h2, h3]
    by_cases hw1 : ‖w.1‖ ≤ 1
    · -- the point in which the hyperplane meets the segment number `i`
      have h4 : ∀ i, ∃ p : E, ∀ p' ∈ segment ℝ (a i) (b i), inner ℝ w.1 p' = w.2 → p' = p := by
        intro i
        by_cases h5 : ∃ p ∈ segment ℝ (a i) (b i), inner ℝ w.1 p = w.2
        · obtain ⟨p, hp, h6⟩ := h5
          exact ⟨p, fun p' hp' h7 => eq_of_mem_segment (hw i) hp' hp h7 h6⟩
        · exact ⟨0, fun p' hp' h7 => absurd ⟨p', hp', h7⟩ h5⟩
      choose P hP using h4
      have h5 := hC w ((Finset.univ.filter fun i => w ∈ meets (a i) (b i)).image P)
        (s.filter fun x => w ∈ W x) (Finset.filter_subset _ _)
        (fun x hx => (Finset.mem_filter.1 hx).2) (by
          intro p hp h6
          obtain ⟨i, hi⟩ := mem_iUnion.1 hp
          exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, mem_meets hw1 hi h6⟩,
            (hP i p hi h6).symm⟩)
      have h6 := h5.trans (Nat.mul_le_mul_left C Finset.card_image_le)
      exact_mod_cast h6
    · have h4 : s.filter (fun x => w ∈ W x) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun x hx h5 => hw1 (hW1 x hx w h5)
      rw [h4, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  have hmeas : ∀ i, Measurable ((meets (a i) (b i)).indicator (1 : E × ℝ → ENNReal)) := fun i =>
    measurable_one.indicator (measurableSet_meets (a i) (b i))
  calc ∑ x ∈ s, volume (W x)
      = ∑ x ∈ s, ∫⁻ w, (W x).indicator (1 : E × ℝ → ENNReal) w :=
        Finset.sum_congr rfl fun x hx => (lintegral_indicator_one (hW x hx)).symm
    _ = ∫⁻ w, ∑ x ∈ s, (W x).indicator (1 : E × ℝ → ENNReal) w :=
        (lintegral_finsetSum s fun x hx => measurable_one.indicator (hW x hx)).symm
    _ ≤ ∫⁻ w, (C : ENNReal) * ∑ i, (meets (a i) (b i)).indicator (1 : E × ℝ → ENNReal) w :=
        lintegral_mono_ae hae
    _ = C * ∑ i, volume (meets (a i) (b i)) := by
        rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hmeas i),
          lintegral_finsetSum _ fun i _ => hmeas i]
        congr 1
        exact Finset.sum_congr rfl fun i _ =>
          lintegral_indicator_one (measurableSet_meets (a i) (b i))
    _ ≤ C * ∑ i, ENNReal.ofReal (dist (a i) (b i)) * volume (closedBall (0 : E) 1) := by
        gcongr with i _
        exact measure_meets_le (a i) (b i)
    _ = C * (volume (closedBall (0 : E) 1) * ENNReal.ofReal (∑ i, dist (a i) (b i))) := by
        have h1 : ENNReal.ofReal (∑ i, dist (a i) (b i)) = ∑ i, ENNReal.ofReal (dist (a i) (b i)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => dist_nonneg
        rw [← Finset.sum_mul, h1, mul_comm (∑ i, ENNReal.ofReal (dist (a i) (b i)))]

end LightRoadNetworks
