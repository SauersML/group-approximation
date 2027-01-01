/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Frame.Two
public import QuaternionicCayleyMERigidity.Taut.Integrable.Domain
public import QuaternionicCayleyMERigidity.Taut.Integrable.Statement
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Couplings of hyperbolic groups with property (T) are integrable

`kazhdanStatement_of_integrability` proves `KazhdanStatement` from `IntegrabilityStatement`: an
ergodic coupling of a hyperbolic group that has property (T) with itself is integrable. The cocycle
of a fundamental domain `X` is cohomologous to one in `L ^ p`, with `p > 1`; the change of
coordinates `f` is a change of the fundamental domain, from `X` to the points `(1, f x) • x`; and a
function with natural values is at most its `p`-th power.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open QuaternionicCayleyMERigidity.Lib.WordMetric
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Integrable

universe u u' v

theorem natCast_le_ofReal_rpow (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    (n : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ p) := by
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Nat.cast_zero, Real.zero_rpow (by linarith)]
  · exact Real.self_le_rpow_of_one_le (by exact_mod_cast h) hp

/-- One half of the integrability, for two groups. -/
theorem isRightIntegrable_of_integrability (hI : IntegrabilityStatement.{u, u', v}) {A : Type u}
    {B : Type u'} [Group A] [Group B] (hA : HasKazhdanPropertyT.{u, u} A) {S : Finset A}
    (hS : IsSymmetricGeneratingSet (S : Set A)) (hB : Hyperbolic.IsHyperbolicGroup B) {Ω : Type v}
    [MeasurableSpace Ω] [MulAction (A × B) Ω] {m : Measure Ω} (hc : IsCoupling A B m)
    (he : IsErgodic A B m) : IsRightIntegrable A B m := by
  obtain ⟨T, hT, δ, hδ⟩ := hB
  obtain ⟨p, hp, h⟩ := hI A hA
  have : Countable A := countable_of_generatingSet hS
  have : Countable B := countable_of_generatingSet hT
  have : MeasurableConstSMul (A × B) Ω := hc.measurableConstSMul
  have : SMulInvariantMeasure (A × B) Ω m := hc.smulInvariantMeasure
  obtain ⟨X, hX⟩ := hc.right
  have hXm := hX.measurableSet
  have : MeasurableConstSMul A (Dom A B X) := measurableConstSMul_dom hXm
  have hν : ErgodicSMul A (Dom A B X) (domMeasure A B X m) := ergodicSMul_dom hXm he
  -- the normalized measure
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0∞, t = (domMeasure A B X m Set.univ)⁻¹ := ⟨_, rfl⟩
  have hfin := domMeasure_univ_ne_top hX
  have ht0 : t ≠ 0 := by rw [ht]; exact ENNReal.inv_ne_zero.2 hfin
  have hprob : IsProbabilityMeasure (t • domMeasure A B X m) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ht]
    exact ENNReal.inv_mul_cancel (domMeasure_univ_ne_zero hX hc.ne_zero) hfin⟩
  have herg : ErgodicSMul A (Dom A B X) (t • domMeasure A B X m) :=
    { toSMulInvariantMeasure := inferInstance
      aeconst_of_forall_preimage_smul_ae_eq := fun {s} hs hinv => by
        rw [Measure.ae_ennreal_smul_measure_eq ht0] at hinv ⊢
        exact hν.aeconst_of_forall_preimage_smul_ae_eq hs hinv }
  -- the new coordinates
  obtain ⟨f, hf, hfi⟩ := h B T δ hT hδ (Dom A B X) (t • domMeasure A B X m) ret
    ⟨fun a => hasLevels_ret hXm a, fun a a' => ae_of_all _ fun x => ret_mul a a' x⟩
  have hback : ∀ (x : Dom A B X) (b : B) (ω : Ω), ((1 : A), f x) • pt x = ((1 : A), b) • ω →
      pt x = ((1 : A), (f x)⁻¹ * b) • ω := fun x b ω hx => by
    have h1 : ((1 : A), (f x)⁻¹) • ((1 : A), f x) • pt x = ((1 : A), (f x)⁻¹) • ((1 : A), b) • ω :=
      congrArg _ hx
    rw [smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, inv_mul_cancel, one_mul,
      mk_one_smul] at h1
    exact h1
  have hinj : Function.Injective fun x : Dom A B X => ((1 : A), f x) • pt x := by
    intro x y hxy
    have h1 := hback x (f y) (pt y) hxy
    have h2 : (f x)⁻¹ * f y = 1 := by
      rw [← ret_one y]
      refine eq_ret ?_
      rw [← h1]
      exact (pt_mem x).1
    rw [h2, mk_one_smul] at h1
    exact pt_injective h1
  obtain ⟨hrm, hmap⟩ := map_move (m := m) hXm 1 hf hinj
  refine ⟨T, Set.range fun x : Dom A B X => ((1 : A), f x) • pt x, hT, ⟨hrm, ?_, ?_⟩, fun a => ?_⟩
  · have h1 := congrArg (fun ν => ν Set.univ) hmap
    simp only [Measure.restrict_apply_univ] at h1
    rw [← h1, Measure.map_apply (measurable_move hXm 1 hf) MeasurableSet.univ, Set.preimage_univ]
    exact hfin
  · filter_upwards [ae_mem_regularSet hX] with ω hω
    obtain ⟨b₀, hb₀, hb₀'⟩ := hω 1
    simp only [one_smul] at hb₀ hb₀'
    obtain ⟨y, hy⟩ : ∃ y : Dom A B X, pt y = ((1 : A), b₀) • ω :=
      ⟨ofMem _ ⟨hb₀, smul_mem_regularSet _ hω⟩, rfl⟩
    refine ⟨f y * b₀, ⟨y, ?_⟩, ?_⟩
    · simp only [hy, smul_smul, Prod.mk_mul_mk, one_mul]
    · rintro b ⟨x, hx⟩
      have h1 := hback x b ω hx
      have h2 : (f x)⁻¹ * b = b₀ := hb₀' _ (by rw [← h1]; exact (pt_mem x).1)
      have h3 : x = y := pt_injective (by rw [h1, h2, hy])
      rw [← h3, ← h2, mul_inv_cancel_left]
  · have h1 := (hfi a).lintegral_lt_top
    rw [lintegral_smul_measure, smul_eq_mul] at h1
    have h2 : ∫⁻ x, ENNReal.ofReal ((wordNorm (T : Set B) (f (a • x) * ret a x * (f x)⁻¹) : ℝ) ^ p)
        ∂domMeasure A B X m ≠ ∞ := (ENNReal.lt_top_of_mul_ne_top_right h1.ne ht0).ne
    rw [← hmap]
    refine ne_top_of_le_ne_top h2 ((lintegral_map_le _
      (measurable_move hXm 1 hf).aemeasurable).trans (lintegral_mono fun x => ?_))
    refine iInf₂_le_of_le (f (a • x) * ret a x * (f x)⁻¹) ⟨a • x, ?_⟩
      (natCast_le_ofReal_rpow _ hp.le)
    simp only [pt_smul, smul_smul, Prod.mk_mul_mk, one_mul, mul_one, inv_mul_cancel_right]

/-- **Couplings of hyperbolic groups with property (T) are integrable.** -/
theorem kazhdanStatement_of_integrability (hI : IntegrabilityStatement.{u, u, v}) :
    KazhdanStatement.{u, v} := by
  intro Γ _ hT hh Ω _ _ _ m hc he
  obtain ⟨S, hS, _⟩ := id hh
  refine ⟨isRightIntegrable_of_integrability hI hT hS hh hc he, ?_⟩
  obtain ⟨T, Y, hT', hY, hi⟩ := isRightIntegrable_of_integrability hI hT hS hh hc.swap he.swap
  exact ⟨T, Y, hT', ⟨hY.measurableSet, hY.measure_ne_top, hY.existsUnique⟩, hi⟩

end QuaternionicCayleyMERigidity.Lib.Taut.Integrable
