/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Lattice sums as integrals of step functions
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace FiniteRangeExclusion.Tasep

theorem measurable_step (f : ℤ → ℝ) (c : ℤ) (δ : ℝ) :
    Measurable fun z : ℝ => f (c + ⌊z / δ⌋) :=
  (measurable_of_countable fun n : ℤ => f (c + n)).comp
    (Int.measurable_floor.comp (measurable_id.div_const δ))

theorem floor_div_preimage {δ : ℝ} (hδ : 0 < δ) (n : ℤ) :
    (fun z : ℝ => ⌊z / δ⌋) ⁻¹' {n} = Ico (δ * n) (δ * (n + 1)) := by
  ext z
  rw [mem_preimage, mem_singleton_iff, Int.floor_eq_iff, mem_Ico, le_div_iff₀ hδ,
    div_lt_iff₀ hδ, mul_comm (n : ℝ), mul_comm ((n : ℝ) + 1)]

/-- The integral of a step function is the lattice sum. -/
theorem hasSum_step (f : ℤ → ℝ) (c : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hf : Integrable fun z : ℝ => f (c + ⌊z / δ⌋)) :
    HasSum (fun w => δ * f w) (∫ z : ℝ, f (c + ⌊z / δ⌋)) := by
  set s : ℤ → Set ℝ := fun n => (fun z : ℝ => ⌊z / δ⌋) ⁻¹' {n} with hs
  have hm : ∀ n, MeasurableSet (s n) := fun n => by
    simp only [hs, floor_div_preimage hδ]
    exact measurableSet_Ico
  have hd : Pairwise (Function.onFun Disjoint s) := fun a b hab =>
    Disjoint.preimage _ (disjoint_singleton.2 hab)
  have hU : ⋃ n, s n = univ := eq_univ_of_forall fun z => mem_iUnion.2 ⟨⌊z / δ⌋, rfl⟩
  have h := hasSum_integral_iUnion (μ := volume) (f := fun z : ℝ => f (c + ⌊z / δ⌋)) hm hd
    hf.integrableOn
  rw [hU, setIntegral_univ] at h
  have e : ∀ n : ℤ, ∫ z in s n, f (c + ⌊z / δ⌋) = δ * f (c + n) := by
    intro n
    rw [setIntegral_congr_fun (g := fun _ => f (c + n)) (hm n) fun z hz => by
      have : ⌊z / δ⌋ = n := hz
      simp only [this]]
    rw [setIntegral_const]
    simp only [hs, floor_div_preimage hδ, Real.volume_real_Ico]
    have : δ * (n + 1) - δ * n = δ := by ring
    rw [this, max_eq_left hδ.le, smul_eq_mul]
  have h2 : HasSum (fun n => δ * f (c + n)) (∫ z : ℝ, f (c + ⌊z / δ⌋)) := h.congr_fun
    fun n => (e n).symm
  exact (Equiv.addLeft c).hasSum_iff.1 h2

/-- **Riemann sums.** Dominated convergence for lattice sums. -/
theorem tendsto_lattice_sum {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {δ : α → ℝ} {c : α → ℤ} {f : α → ℤ → ℝ} {F G : ℝ → ℝ} (hpos : ∀ᶠ i in l, 0 < δ i)
    (hG : Integrable G)
    (hb : ∀ᶠ i in l, ∀ z, |f i (c i + ⌊z / δ i⌋)| ≤ G z)
    (hlim : ∀ᵐ z : ℝ, Tendsto (fun i => f i (c i + ⌊z / δ i⌋)) l (𝓝 (F z))) :
    Tendsto (fun i => δ i * ∑' w, f i w) l (𝓝 (∫ z, F z)) := by
  have h : Tendsto (fun i => ∫ z : ℝ, f i (c i + ⌊z / δ i⌋)) l (𝓝 (∫ z, F z)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (.of_forall fun i => (measurable_step (f i) (c i) (δ i)).aestronglyMeasurable) ?_ hG hlim
    exact hb.mono fun i hi => ae_of_all _ fun z => by simpa using hi z
  refine h.congr' ?_
  filter_upwards [hpos, hb] with i hp hi
  have hint : Integrable fun z : ℝ => f i (c i + ⌊z / δ i⌋) :=
    hG.mono' (measurable_step (f i) (c i) (δ i)).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa using hi z)
  rw [← (hasSum_step (f i) (c i) hp hint).tsum_eq, tsum_mul_left]

end FiniteRangeExclusion.Tasep
