/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Envelope
public import FiniteRangeExclusion.Donsker.SeveralTimes

/-!
# The envelope property and the crossing lemma for TASEP on the line

Almost surely the heights of TASEP started from `f`, from the part of `f` on the left of `z` and
from the part on the right satisfy `h_f = min (h_left) (h_right)`, and two starts satisfy the
crossing lemma.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion FiniteRangeExclusion.Bridge

/-- The totally asymmetric jump law. -/
noncomputable abbrev jumpOne : ℤ →₀ ℝ≥0 := Finsupp.single 1 1

theorem jumpOne_support : jumpOne.support = {1} := Finsupp.support_single _ one_ne_zero

theorem jumpOne_nonempty : jumpOne.support.Nonempty := by
  rw [jumpOne_support]
  exact Finset.singleton_nonempty _

/-- All marks are below `1`. -/
def Small {n : ℕ} (w : Waits n) : Prop := ∀ k m, ((w k m).2 : ℝ) < 1

theorem small_after {n : ℕ} (e : Fin (n + 1)) {w : Waits n} (h : Small w) :
    Small (after e w) := by
  intro k m
  rcases Fin.eq_self_or_eq_succAbove e k with rfl | ⟨j, rfl⟩
  · simp only [after, Fin.insertNth_apply_same]
    exact h _ _
  · simp only [after, Fin.insertNth_apply_succAbove]
    cases m with
    | zero => exact h _ _
    | succ m => exact h _ _

theorem runW_small {n : ℕ} {X : Type*} (a : Fin (n + 1) → ℝ) (ha : ∀ k, a k = 1)
    (move : Fin (n + 1) → X → X) :
    ∀ (l : List (Fin (n + 1))) (w : Waits n), Small w → ∀ x : X,
      runW a move l (marks l w) x = l.foldl (fun x k => move k x) x := by
  intro l
  induction l with
  | nil => intro w _ x; simp [runW]
  | cons k l ih =>
    intro w hw x
    have e : step a move k (w k 0).2 x = move k x := by
      unfold step
      rw [if_pos (by rw [ha]; exact hw k 0)]
    simp only [marks, runW, List.foldl_cons, e]
    exact ih _ (small_after k hw) _

theorem ae_marks_lt_one :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ i : ℤ × ℤ × ℕ, ((ω i).2 : ℝ) < 1 := by
  rw [ae_all_iff]
  intro i
  have := isProbabilityMeasure_expMeasure one_pos
  have h : ∀ᵐ x ∂((expMeasure 1).prod (volume : Measure unitInterval)), (x.2 : ℝ) < 1 := by
    have v : ∀ᵐ u ∂(volume : Measure unitInterval), (u : ℝ) < 1 := by
      rw [ae_iff]
      refine measure_mono_null (t := ((↑) : unitInterval → ℝ) ⁻¹' {1}) ?_ ?_
      · intro u hu
        exact le_antisymm (unitInterval.le_one u) (not_lt.1 hu)
      · rw [unitInterval.measurePreserving_coe.measure_preimage
          (measurableSet_singleton _).nullMeasurableSet]
        exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans
          (by rw [Real.volume_singleton]))
    exact Measure.quasiMeasurePreserving_snd.ae v
  have mp : MeasurePreserving (fun ω : Marks ℤ => ω i) (clockLaw ℤ)
      ((expMeasure 1).prod (volume : Measure unitInterval)) :=
    measurePreserving_eval_infinitePi _ i
  exact mp.quasiMeasurePreserving.ae h

theorem foldl_heightAt {n : ℕ} (c : Fin (n + 1) → ℤ × ℤ) (hc : ∀ k, (c k).2 = 1) (a : ℤ) :
    ∀ (l : List (Fin (n + 1))) (S : Config × ℤ),
      heightAt a (l.foldl (fun S k => jumpMove c k S) S) =
        run (l.map fun k => (c k).1) (heightAt a S) := by
  intro l
  induction l with
  | nil => intro S; rfl
  | cons k l ih =>
    intro S
    have e : jumpMove c k S = jumpAt (c k).1 S := by
      unfold jumpMove jumpAt
      rw [hc k]
    rw [List.foldl_cons, List.map_cons, run_cons, ih, e, heightAt_jumpAt]

/-- The box processes are sequences of rings of the height, the same for all starts. -/
theorem ae_box_run {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ N : ℕ, ∃ l : List ℤ, ∀ (η : Config) (a : ℤ),
      heightAt a (runFinite (exclusion jumpOne) ω N t η) = run l (heightAt a (η, 0)) := by
  filter_upwards [ae_all_iff.2 fun N => ae_runFinite_eq jumpOne_nonempty N ht, ae_marks_lt_one]
    with ω h hm N
  obtain ⟨⟨l, hl⟩, e⟩ := h N
  set c := boxClock jumpOne_nonempty N with hc
  have c2 : ∀ k, (c k).2 = 1 := by
    intro k
    have := ((isBox jumpOne_nonempty N).mem (c k)).1 ⟨k, rfl⟩
    have h2 := this.2
    rw [jumpOne_support, Finset.mem_singleton] at h2
    exact h2
  have a1 : ∀ k, accept c jumpOne k = 1 := by
    intro k
    have b : (exclusion jumpOne).bound = 1 := by
      change ∑ v ∈ jumpOne.support, (jumpOne v : ℝ) = 1
      rw [jumpOne_support, Finset.sum_singleton]
      simp
    unfold accept
    rw [c2, b]
    simp
  refine ⟨l.map fun k => (c k).1, fun η a => ?_⟩
  rw [e η, stateAt_eq _ _ hl, runW_small _ a1 _ l (pick c ω) (fun k m => hm _),
    foldl_heightAt c c2]

theorem heightAt_congr {L : ℝ} {S T : Config × ℤ} (h : AgreeOn L S T) (a : ℤ) {y : ℤ}
    (hy : |(y : ℝ)| ≤ L) : heightAt a S y = heightAt a T y := by
  unfold heightAt
  rw [h.2]
  exact heightOf_congr h.1 _ hy

/-- The box processes have the heights of the process from some box on. -/
theorem ae_state_heights {p : ℤ →₀ ℝ≥0} (hp : p.support.Nonempty) (η : Config) {t : ℝ}
    (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ (a y : ℤ), ∀ᶠ N in atTop,
      heightAt a (runFinite (exclusion p) ω N t η) y = heightAt a (full p t ω η) y := by
  have key : ∀ L : ℕ, ∀ᵐ ω ∂(clockLaw ℤ), ∀ᶠ N in atTop,
      AgreeOn L (runFinite (exclusion p) ω N t η) (state (exclusion p) ω t η) := by
    intro L
    obtain ⟨C, C0, h⟩ := measure_state_ne hp ht L
    have hfin : ∑' N : ℕ, clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t η)
        (state (exclusion p) ω t η)} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (h η))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => mul_nonneg C0 (Real.exp_pos _).le)
        (summable_exp_neg.mul_left C)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    filter_upwards [hω] with N hN
    exact not_not.1 hN
  filter_upwards [ae_all_iff.2 key] with ω h a y
  obtain ⟨L, hL⟩ := exists_nat_ge |(y : ℝ)|
  exact (h L).mono fun N hN => heightAt_congr hN a hL

/-- `η` on the left of `z`, holes from `z` on. -/
def cutLeft (η : Config) (z : ℤ) : Config := fun y => if y < z then η y else false

/-- `η` from `z` on, particles on the left of `z`. -/
def cutRight (η : Config) (z : ℤ) : Config := fun y => if z ≤ y then η y else true

theorem heightAt_cutLeft (η : Config) (a z : ℤ) :
    heightAt (leftPart (heightAt a (η, 0)) z 0) (cutLeft η z, 0) =
      leftPart (heightAt a (η, 0)) z := by
  refine eq_of_steps (by rw [heightAt_zero]; ring) fun y => ?_
  rw [heightAt_succ, add_sub_cancel_left]
  change stepOf (cutLeft η z y) = _
  unfold leftPart cutLeft
  rcases lt_or_ge y z with h | h
  · rw [if_pos h, if_pos (by omega : y + 1 ≤ z), if_pos h.le, heightAt_succ]
    ring
  · rw [if_neg (not_lt.2 h), if_neg (by omega : ¬ y + 1 ≤ z)]
    have e : stepOf false = 1 := rfl
    rw [e]
    split
    · have ey : y = z := by omega
      rw [ey]
      ring
    · ring

theorem heightAt_cutRight (η : Config) (a z : ℤ) :
    heightAt (rightPart (heightAt a (η, 0)) z 0) (cutRight η z, 0) =
      rightPart (heightAt a (η, 0)) z := by
  refine eq_of_steps (by rw [heightAt_zero]; ring) fun y => ?_
  rw [heightAt_succ, add_sub_cancel_left]
  change stepOf (cutRight η z y) = _
  unfold rightPart cutRight
  rcases lt_or_ge y z with h | h
  · rw [if_neg (not_le.2 h), if_neg (not_le.2 h)]
    have e : stepOf true = -1 := rfl
    rw [e]
    split
    · have ey : y + 1 = z := by omega
      rw [ey]
      omega
    · ring
  · rw [if_pos h, if_pos (by omega : z ≤ y + 1), if_pos h, heightAt_succ]
    ring

/-- **The envelope property on the line.** -/
theorem ae_envelope {t : ℝ} (ht : 0 ≤ t) (η : Config) (a z : ℤ) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ y : ℤ,
      heightAt a (full jumpOne t ω η) y =
        min (heightAt (leftPart (heightAt a (η, 0)) z 0)
              (full jumpOne t ω (cutLeft η z)) y)
          (heightAt (rightPart (heightAt a (η, 0)) z 0)
              (full jumpOne t ω (cutRight η z)) y) := by
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty η ht,
    ae_state_heights jumpOne_nonempty (cutLeft η z) ht,
    ae_state_heights jumpOne_nonempty (cutRight η z) ht] with ω hr h1 h2 h3 y
  obtain ⟨N, e1, e2, e3⟩ := ((h1 a y).and ((h2 (leftPart (heightAt a (η, 0)) z 0) y).and
    (h3 (rightPart (heightAt a (η, 0)) z 0) y))).exists
  obtain ⟨l, hl⟩ := hr N
  rw [← e1, ← e2, ← e3, hl, hl, hl, heightAt_cutLeft, heightAt_cutRight]
  exact run_parts l (isHeight_heightAt _ _) z y

/-- **The crossing lemma on the line.** -/
theorem ae_crossing {t : ℝ} (ht : 0 ≤ t) (η ζ : Config) (a b z : ℤ) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ x₁ x₂ : ℤ, x₁ ≤ x₂ →
      heightAt a (full jumpOne t ω η) x₂ =
        heightAt (leftPart (heightAt a (η, 0)) z 0) (full jumpOne t ω (cutLeft η z)) x₂ →
      heightAt b (full jumpOne t ω ζ) x₁ =
        heightAt (rightPart (heightAt b (ζ, 0)) z 0) (full jumpOne t ω (cutRight ζ z)) x₁ →
      heightAt b (full jumpOne t ω ζ) x₂ - heightAt b (full jumpOne t ω ζ) x₁ ≤
        heightAt a (full jumpOne t ω η) x₂ - heightAt a (full jumpOne t ω η) x₁ := by
  filter_upwards [ae_box_run ht, ae_state_heights jumpOne_nonempty η ht,
    ae_state_heights jumpOne_nonempty ζ ht,
    ae_state_heights jumpOne_nonempty (cutLeft η z) ht,
    ae_state_heights jumpOne_nonempty (cutRight ζ z) ht] with ω hr h1 h2 h3 h4 x₁ x₂ hx c1 c2
  obtain ⟨N, e1, e2, e3, e4, e5, e6⟩ := ((h1 a x₁).and ((h1 a x₂).and ((h2 b x₁).and
    ((h2 b x₂).and ((h3 (leftPart (heightAt a (η, 0)) z 0) x₂).and
    (h4 (rightPart (heightAt b (ζ, 0)) z 0) x₁)))))).exists
  obtain ⟨l, hl⟩ := hr N
  rw [← e2, ← e5, hl, hl, heightAt_cutLeft] at c1
  rw [← e3, ← e6, hl, hl, heightAt_cutRight] at c2
  rw [← e1, ← e2, ← e3, ← e4, hl, hl]
  exact crossing l (isHeight_heightAt _ _) (isHeight_heightAt _ _) z hx c1 c2

end FiniteRangeExclusion.Donsker
