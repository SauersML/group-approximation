import GroupApproximation.Dye.Ergodic
import GroupApproximation.Dye.Haar

/-!
# The factor map of an extension of the odometer preserves the measure

If `T` preserves a probability measure and `π (T z) = π z + 1`, then all positions `pos n (π z)` are
equally likely, so `π` maps the measure to the Haar measure (`measurePreserving_factor`).
-/

open Filter Finset MeasureTheory MeasurableSpace

namespace NoQuantitativeDye

/-- A map to the `2`-adic integers preserves the measure if it does so for all positions. -/
theorem measurePreserving_of_pos {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    [IsProbabilityMeasure m] {π : Z → ℤ_[2]} (hπ : Measurable π)
    (h : ∀ n p, m.real {z | pos n (π z) = p} = haar.real {x | pos n x = p}) :
    MeasurePreserving π m haar := by
  refine ⟨hπ, ?_⟩
  let C : Set (Set ℤ_[2]) := {U | ∃ n p, U = {x | pos n x = p}}
  have hC : ∀ n p, MeasurableSet {x : ℤ_[2] | pos n x = p} := fun n p ↦
    (measurable_pos n) (measurableSet_singleton p)
  have hgen : (inferInstance : MeasurableSpace ℤ_[2]) = generateFrom C := by
    refine le_antisymm (fun s hs ↦ ?_) (generateFrom_le ?_)
    · have h : @Measurable ℤ_[2] ℤ_[2] (generateFrom C) _ id :=
        @measurable_of_pos ℤ_[2] (generateFrom C) id fun n p ↦
          measurableSet_generateFrom ⟨n, p, rfl⟩
      exact h hs
    · rintro _ ⟨n, p, rfl⟩
      exact hC n p
  have hpi : IsPiSystem C := by
    rintro _ ⟨n, p, rfl⟩ _ ⟨n', p', rfl⟩ ⟨x, hx, hx'⟩
    have hx1 : pos n x = p := hx
    have hx2 : pos n' x = p' := hx'
    rcases le_total n n' with h | h
    · refine ⟨n', p', Set.ext fun y ↦ ⟨fun hy ↦ hy.2, fun hy ↦ ⟨?_, hy⟩⟩⟩
      have hy' : pos n' y = p' := hy
      change pos n y = p
      rw [← pos_mod h y, hy', ← hx2, pos_mod h x, hx1]
    · refine ⟨n, p, Set.ext fun y ↦ ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, ?_⟩⟩⟩
      have hy' : pos n y = p := hy
      change pos n' y = p'
      rw [← pos_mod h y, hy', ← hx1, pos_mod h x, hx2]
  have : IsProbabilityMeasure (m.map π) := Measure.isProbabilityMeasure_map hπ.aemeasurable
  refine ext_of_generate_finite C hgen hpi ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨n, p, rfl⟩
  rw [Measure.map_apply hπ (hC n p)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h n p)

variable {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [IsProbabilityMeasure m] {T : Z ≃ᵐ Z}
  (hT : MeasurePreserving T m m) {π : Z → ℤ_[2]} (hπ : Measurable π)
  (hπT : ∀ z, π (T z) = π z + 1)

include hT hπ hπT

/-- All positions in a tile have the same probability. -/
theorem measureReal_pos_eq (n p : ℕ) :
    m.real {z | pos n (π z) = p} = if p < 2 ^ n then (1 / 2) ^ n else 0 := by
  split_ifs with hp
  · have hms : MeasurableSet {z | pos n (π z) = p} :=
      ((measurable_pos n).comp hπ) (measurableSet_singleton p)
    have h1 := measureReal_eq_of_tower hT hπ hπT n hms (E' := Set.univ) MeasurableSet.univ
      (c := (1 / 2) ^ n) (by positivity) (Eventually.of_forall fun z h0 ↦ by
        have h2 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | pos n (π z) = p}) = 1 := by
          have h3 : cnt (2 ^ n) (fun q ↦ T^[q] z ∈ {z | pos n (π z) = p}) =
              cnt (2 ^ n) fun q ↦ q = p := cnt_congr fun q hq ↦ by
            change pos n (π (T^[q] z)) = p ↔ q = p
            rw [map_iterate T hπT, pos_add_of_base h0 hq]
          rw [h3, cnt_eq_card, filter_eq', if_pos (mem_range.2 hp), card_singleton]
        rw [h2, cnt_of_forall (P := fun q ↦ T^[q] z ∈ Set.univ) fun q _ ↦ Set.mem_univ _]
        push_cast
        rw [← mul_pow, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_pow])
    rwa [probReal_univ, mul_one] at h1
  · have h1 : {z | pos n (π z) = p} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ hp (by
        rw [← (show pos n (π z) = p from hz)]
        exact pos_lt _ _)
    rw [h1, measureReal_empty]

theorem measurePreserving_factor : MeasurePreserving π m haar :=
  measurePreserving_of_pos hπ fun n p ↦ (measureReal_pos_eq hT hπ hπT n p).trans
    (measureReal_pos_eq measurePreserving_odometer (π := id) measurable_id odometer_apply n p).symm

end NoQuantitativeDye
