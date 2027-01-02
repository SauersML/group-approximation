/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Statement
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Sequences

/-!
# From fixed starts to random starts

On a compact set of rescaled starts the difference of the two means is uniformly small: otherwise
there would be starts in this set with a large difference, and some of them would converge.  A tight
family of random starts lies in one compact set, up to a small mass.
-/

@[expose] public section


set_option autoImplicit false

open Filter Set Topology

namespace FiniteRangeExclusion.Growth.Law

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {E : ℕ → Type}
  {ι : ∀ n, E n → X} {D : ∀ n, E n → ℝ}

/-- Along convergent starts means uniformly on compact sets. -/
lemma eventually_small_on_compact {K : Set X} (hK : IsCompact K)
    (h : ∀ (φ : ℕ → ℕ) (v : ∀ i, E (φ i)) (f : X), StrictMono φ → (∀ i, ι (φ i) (v i) ∈ K) →
      Tendsto (fun i ↦ ι (φ i) (v i)) atTop (𝓝 f) → Tendsto (fun i ↦ D (φ i) (v i)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ v, ι n v ∈ K → |D n v| ≤ ε := by
  by_contra hne
  have hf : ∃ᶠ n in atTop, ∃ v, ι n v ∈ K ∧ ε < |D n v| := by
    refine (not_eventually.1 hne).mono fun n hn ↦ ?_
    by_contra hv
    exact hn fun v hvK ↦ not_lt.1 fun hlt ↦ hv ⟨v, hvK, hlt⟩
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hf
  choose v hvK hv using hP
  obtain ⟨f, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq hvK
  have h0 := h (fun i ↦ φ (ψ i)) (fun i ↦ v (ψ i)) f (hφ.comp hψ) (fun i ↦ hvK (ψ i)) hlim
  have h1 : Tendsto (fun i ↦ |D (φ (ψ i)) (v (ψ i))|) atTop (𝓝 0) := by
    simpa only [abs_zero] using h0.abs
  obtain ⟨i, hi⟩ := (h1.eventually_lt_const hε).exists
  exact lt_asymm hi (hv (ψ i))

/-- See `MeansOfRandomStarts`. -/
theorem meansOfRandomStarts : MeansOfRandomStarts := by
  intro X _ _ E ι D p 𝒦 C B hC hp hs hB hK h ht
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (tsum_nonneg fun v ↦ mul_nonneg (hp n v) (abs_nonneg (D n v))), fun a ha ↦ ?_⟩
  have hC1 : 0 < |C| + 1 := by positivity
  have hB1 : 0 < |B| + 1 := by positivity
  obtain ⟨K, hK𝒦, hKμ⟩ := ht (a / 3 / (|C| + 1)) (by positivity)
  have h5 : (|C| + 1) * (a / 3 / (|C| + 1)) = a / 3 := mul_div_cancel₀ _ hC1.ne'
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ (|B| + 1) * δ = a / 3 :=
    ⟨a / 3 / (|B| + 1), by positivity, mul_div_cancel₀ _ hB1.ne'⟩
  filter_upwards [hKμ, eventually_small_on_compact (hK K hK𝒦) (h K hK𝒦) hδ, hB] with n h1 h2 h0
  have hi : Summable ({v | ι n v ∉ K}.indicator (p n)) := (hs n).indicator _
  have hi0 : ∀ v, 0 ≤ {v | ι n v ∉ K}.indicator (p n) v := fun v ↦
    indicator_nonneg (fun v _ ↦ hp n v) v
  have h3 : ∀ v, p n v * |D n v| ≤
      δ * p n v + (|C| + 1) * {v | ι n v ∉ K}.indicator (p n) v := by
    intro v
    by_cases hv : ι n v ∈ K
    · have h4 := mul_le_mul_of_nonneg_left (h2 v hv) (hp n v)
      have h6 := mul_nonneg hC1.le (hi0 v)
      linarith
    · have e : {v | ι n v ∉ K}.indicator (p n) v = p n v := indicator_of_mem hv _
      rw [e]
      have h4 := mul_le_mul_of_nonneg_left
        ((hC n v).trans ((le_abs_self C).trans (lt_add_one |C|).le)) (hp n v)
      have h6 := mul_nonneg hδ.le (hp n v)
      linarith
  have hr : Summable fun v ↦ δ * p n v + (|C| + 1) * {v | ι n v ∉ K}.indicator (p n) v :=
    ((hs n).mul_left δ).add (hi.mul_left (|C| + 1))
  have hl : Summable fun v ↦ p n v * |D n v| :=
    Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (hp n v) (abs_nonneg _)) h3 hr
  have h6 := hl.tsum_le_tsum h3 hr
  rw [((hs n).mul_left δ).tsum_add (hi.mul_left (|C| + 1)), tsum_mul_left, tsum_mul_left] at h6
  have h7 : (|C| + 1) * ∑' v, {v | ι n v ∉ K}.indicator (p n) v ≤ a / 3 := by
    rw [← h5]
    exact mul_le_mul_of_nonneg_left h1 hC1.le
  have h8 : δ * ∑' v, p n v ≤ a / 3 := by
    rw [← hδB, mul_comm (|B| + 1) δ]
    exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hδ.le
  linarith

end FiniteRangeExclusion.Growth.Law
