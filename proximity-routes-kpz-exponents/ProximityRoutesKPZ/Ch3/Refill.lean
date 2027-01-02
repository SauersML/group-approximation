/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Chapter 3, §4: the change of a region, as an inequality of probabilities

A change replaces part of the configuration by fresh contents and keeps the law. If for every
configuration of an event some change, out of a finite family, reaches a target event with
probability at least `p` over the fresh contents, then `p` times the probability of the event is at
most the sum of the probabilities of the targets.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch3

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] {P : Measure α} {Q : Measure β}
  [SFinite P] [IsProbabilityMeasure Q]

/-- **The change of a region.** -/
lemma refill {s : Finset ι} {F : ι → α × β → α}
    (hF : ∀ X ∈ s, MeasurePreserving (F X) (P.prod Q) P) {A : Set α} (T : ι → Set α)
    (hT : ∀ X ∈ s, MeasurableSet (T X)) (p : ℝ≥0∞)
    (reach : ∀ᵐ a ∂P, a ∈ A → ∃ X ∈ s, p ≤ Q {b | F X (a, b) ∈ T X}) :
    p * P A ≤ ∑ X ∈ s, P (T X) := by
  set f : ι → α → ℝ≥0∞ := fun X a => Q {b | F X (a, b) ∈ T X} with hf
  have meas : ∀ X ∈ s, Measurable (f X) := fun X hX =>
    measurable_measure_prodMk_left ((hF X hX).measurable (hT X hX))
  have total : ∀ X ∈ s, ∫⁻ a, f X a ∂P = P (T X) := by
    intro X hX
    have m := (hF X hX).measurable (hT X hX)
    rw [← (hF X hX).measure_preimage (hT X hX).nullMeasurableSet, Measure.prod_apply m]
    rfl
  set g : α → ℝ≥0∞ := fun a => ∑ X ∈ s, f X a with hg
  have gm : Measurable g := Finset.measurable_sum s meas
  have le : ∀ᵐ a ∂P, a ∈ A → p ≤ g a := by
    filter_upwards [reach] with a ha m
    obtain ⟨X, hX, h⟩ := ha m
    exact h.trans (Finset.single_le_sum (f := fun X => f X a) (fun _ _ => zero_le) hX)
  have sub : P A ≤ P {a | p ≤ g a} := measure_mono_ae le
  refine (mul_le_mul_right sub p).trans ?_
  refine (mul_meas_ge_le_lintegral gm p).trans ?_
  rw [hg, lintegral_finsetSum s meas]
  exact le_of_eq (Finset.sum_congr rfl total)

end Ch3
end ProximityRoutesKPZ
