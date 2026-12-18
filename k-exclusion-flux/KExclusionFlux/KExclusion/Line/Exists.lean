/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.BorelCantelli
public import KExclusionFlux.KExclusion.Line.Path

/-!
# K-exclusion: almost all readings of the clocks determine the course of events

`pathsExist` proves the statement `PathsExist`: for every start and almost all readings of the
clocks there is exactly one course of events.

By `existsUnique_runs` it is enough that almost all readings are `Sparse`.  The main point is that
for each `N` there are bonds arbitrarily far to the left and to the right that don't ring up to the
time `N`.  Each bond is silent up to `N` with the same positive probability `quiet N`, independently
of the others (`law_silent`), so by the second lemma of Borel and Cantelli infinitely many bonds of
every sequence of different bonds are silent (`ae_exists_silent`).
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading field poissonClock)
open Growth.Neighbours (Sparse)

/-! ### One clock -/

/-- The readings of a clock that doesn't ring. -/
def noRing : Set Reading :=
  {r | r.1 = 0}

theorem measurableSet_noRing : MeasurableSet noRing :=
  Growth.Line.measurableSet_rings.2 fun k ↦ MeasurableSet.const (k = 0)

/-- With positive probability a clock doesn't ring. -/
theorem poissonClock_noRing_ne_zero (ν : Measure ℝ) [IsFiniteMeasure ν] :
    poissonClock ν noRing ≠ 0 := by
  intro h
  rw [← lintegral_indicator_one measurableSet_noRing, Growth.Line.lintegral_poissonClock,
    ENNReal.tsum_eq_zero] at h
  have h₀ : Growth.Line.ringWeight ν 0 *
      ∫⁻ g : Fin 0 → ℝ, noRing.indicator (1 : Reading → ℝ≥0∞) ⟨0, g⟩ ∂Measure.pi (fun _ ↦ ν) = 0 :=
    h 0
  have h₁ : ∀ g : Fin 0 → ℝ, noRing.indicator (1 : Reading → ℝ≥0∞) ⟨0, g⟩ = 1 := fun g ↦
    indicator_of_mem (show (⟨0, g⟩ : Reading) ∈ noRing from rfl) _
  rw [lintegral_congr h₁, lintegral_one, Measure.pi_univ, Fin.prod_univ_zero, mul_one,
    Growth.Line.ringWeight, ENNReal.div_eq_zero_iff] at h₀
  rcases h₀ with h₂ | h₂
  · exact absurd (ENNReal.ofReal_eq_zero.1 h₂) (not_le.2 (Real.exp_pos _))
  · exact ENNReal.natCast_ne_top _ h₂

/-! ### Silent bonds -/

/-- The bond `i` doesn't ring up to the time `N`. -/
def Silent (ω : Clocks) (N : ℕ) (i : ℤ) : Prop :=
  ∀ n, n < N → ω (i, n) ∈ noRing

/-- The probability that a bond doesn't ring up to the time `N`. -/
noncomputable def quiet (N : ℕ) : ℝ≥0∞ :=
  ∏ n ∈ Finset.range N, poissonClock (volume.restrict (Ioc (n : ℝ) (n + 1))) noRing

theorem quiet_ne_zero (N : ℕ) : quiet N ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ ↦ poissonClock_noRing_ne_zero _

instance isProbabilityMeasure_law : IsProbabilityMeasure law := by
  unfold law
  infer_instance

/-- Different bonds are silent independently of each other. -/
theorem law_silent (N : ℕ) (A : Finset ℤ) :
    law {ω | ∀ i ∈ A, Silent ω N i} = quiet N ^ A.card := by
  have h : {ω : Clocks | ∀ i ∈ A, Silent ω N i} =
      Set.pi (↑(A ×ˢ Finset.range N) : Set (ℤ × ℕ)) fun _ ↦ noRing := by
    ext ω
    constructor
    · intro hω e he
      have h₁ := Finset.mem_product.1 (Finset.mem_coe.1 he)
      exact hω e.1 h₁.1 e.2 (Finset.mem_range.1 h₁.2)
    · intro hω i hi n hn
      exact hω (i, n) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hi, Finset.mem_range.2 hn⟩))
  rw [h, law, field,
    Measure.infinitePi_pi (μ := _) fun _ _ ↦ measurableSet_noRing, Finset.prod_product]
  exact Finset.prod_eq_pow_card fun _ _ ↦ rfl

theorem measurableSet_silent (N : ℕ) (i : ℤ) : MeasurableSet {ω : Clocks | Silent ω N i} := by
  have h : {ω : Clocks | Silent ω N i} =
      ⋂ n ∈ Finset.range N, (fun ω : Clocks ↦ ω (i, n)) ⁻¹' noRing := by
    ext ω
    simp only [Silent, mem_setOf_eq, mem_iInter, Finset.mem_range, mem_preimage]
  rw [h]
  exact Finset.measurableSet_biInter _ fun n _ ↦ measurable_pi_apply (i, n) measurableSet_noRing

/-- In a sequence of different bonds there is almost surely one that is silent up to `N`. -/
theorem ae_exists_silent (N : ℕ) {g : ℕ → ℤ} (hg : Function.Injective g) :
    ∀ᵐ ω ∂law, ∃ k, Silent ω N (g k) := by
  classical
  have h₁ : ∀ k, MeasurableSet {ω : Clocks | Silent ω N (g k)} := fun k ↦
    measurableSet_silent N (g k)
  have h₂ : ∀ k, law {ω : Clocks | Silent ω N (g k)} = quiet N := by
    intro k
    have h := law_silent N {g k}
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at h
    exact h
  have h₃ : ProbabilityTheory.iIndepSet (fun k ↦ {ω : Clocks | Silent ω N (g k)}) law := by
    refine (ProbabilityTheory.iIndepSet_iff_meas_biInter h₁).2 fun s ↦ ?_
    have e : (⋂ k ∈ s, {ω : Clocks | Silent ω N (g k)}) =
        {ω | ∀ i ∈ s.image g, Silent ω N i} := by
      ext ω
      simp only [mem_iInter, mem_setOf_eq, Finset.forall_mem_image]
    rw [e, law_silent, Finset.card_image_of_injective s hg]
    exact (Finset.prod_eq_pow_card fun k _ ↦ h₂ k).symm
  have h₄ : ∑' k, law {ω : Clocks | Silent ω N (g k)} = ∞ :=
    (tsum_congr h₂).trans (ENNReal.tsum_const_eq_top_of_ne_zero (quiet_ne_zero N))
  have h₅ := ProbabilityTheory.measure_limsup_eq_one h₁ h₃ h₄
  have h₆ : law (⋃ k, {ω : Clocks | Silent ω N (g k)}) = 1 := by
    refine le_antisymm prob_le_one (h₅.symm.le.trans (measure_mono fun ω hω ↦ ?_))
    obtain ⟨k, hk⟩ := (mem_limsup_iff_frequently_mem.1 hω).exists
    exact mem_iUnion.2 ⟨k, hk⟩
  filter_upwards [(mem_ae_iff_prob_eq_one (MeasurableSet.iUnion h₁)).2 h₆] with ω hω
  exact mem_iUnion.1 hω

/-! ### Almost all readings -/

/-- The rings in the list `(i, n)` lie between `n` and `n + 1`. -/
def Proper (ω : Clocks) : Prop :=
  ∀ (e : ℤ × ℕ) (k : Fin (ω e).1), (ω e).2 k ∈ Ioc (e.2 : ℝ) (e.2 + 1)

theorem ae_proper : ∀ᵐ ω ∂law, Proper ω := by
  unfold law Proper
  rw [ae_all_iff]
  intro e
  exact Growth.Line.ae_forall_ring _ e (Q := fun t _ ↦ t ∈ Ioc (e.2 : ℝ) (e.2 + 1))
    (measurable_fst measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ ae_of_all _ fun _ ↦ ht)

theorem Proper.lt {ω : Clocks} (hω : Proper ω) {i : ℤ} {n : ℕ} {k : Fin (ω (i, n)).1} {r : ℝ≥0}
    (hk : (ω (i, n)).2 k = r) : (n : ℝ) < r := by
  have h : (n : ℝ) < (ω (i, n)).2 k := (hω (i, n) k).1
  rwa [hk] at h

/-- A ring up to the time `N` is in one of the first `N` lists. -/
theorem Proper.exists_lt {ω : Clocks} (hω : Proper ω) {i : ℤ} {r : ℝ≥0} (hr : RingsAt ω i r) {N : ℕ}
    (hN : r ≤ N) : ∃ n, n < N ∧ ∃ k : Fin (ω (i, n)).1, (ω (i, n)).2 k = r := by
  obtain ⟨n, k, hk⟩ := hr
  have hN' : (r : ℝ) ≤ N := by exact_mod_cast hN
  have h : (n : ℝ) < N := (hω.lt hk).trans_le hN'
  exact ⟨n, by exact_mod_cast h, k, hk⟩

/-- Almost all readings have the properties that are needed for exactly one course of events. -/
theorem ae_sparse : ∀ᵐ ω ∂law, Sparse (RingsAt ω) := by
  have hl : ∀ᵐ ω ∂law, ∀ (N : ℕ) (m : ℤ), ∃ k : ℕ, Silent ω N (m - k) := by
    refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun m ↦ ?_
    refine ae_exists_silent N (g := fun k : ℕ ↦ m - k) fun a b h ↦ ?_
    have h' : m - (a : ℤ) = m - (b : ℤ) := h
    omega
  have hr : ∀ᵐ ω ∂law, ∀ (N : ℕ) (m : ℤ), ∃ k : ℕ, Silent ω N (m + k) := by
    refine ae_all_iff.2 fun N ↦ ae_all_iff.2 fun m ↦ ?_
    refine ae_exists_silent N (g := fun k : ℕ ↦ m + k) fun a b h ↦ ?_
    have h' : m + (a : ℤ) = m + (b : ℤ) := h
    omega
  filter_upwards [ae_proper, hl, hr] with ω h₁ h₂ h₃
  have silent : ∀ (i : ℤ) (N : ℕ), Silent ω N i → ∀ r : ℝ≥0, r ≤ N → ¬ RingsAt ω i r := by
    intro i N hi r hr hr'
    obtain ⟨n, hn, k, -⟩ := h₁.exists_lt hr' hr
    have h : (ω (i, n)).1 = 0 := hi n hn
    exact (Fin.cast h k).elim0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro i r ⟨n, k, hk⟩
    have h : (0 : ℝ) < r := lt_of_le_of_lt (Nat.cast_nonneg n) (h₁.lt hk)
    exact_mod_cast h
  · intro i t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine ((Finset.range N).finite_toSet.biUnion fun n _ ↦
      finite_range fun k ↦ Real.toNNReal ((ω (i, n)).2 k)).subset ?_
    rintro r ⟨hr, hr'⟩
    obtain ⟨n, hn, k, hk⟩ := h₁.exists_lt hr' (hr.trans hN)
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hn))
      ⟨k, (congrArg Real.toNNReal hk).trans Real.toNNReal_coe⟩
  · intro i t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨k, hk⟩ := h₂ N i
    exact ⟨i - k, by omega, fun r hr ↦ silent _ N hk r (hr.trans hN)⟩
  · intro i t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨k, hk⟩ := h₃ N i
    exact ⟨i + k, by omega, fun r hr ↦ silent _ N hk r (hr.trans hN)⟩

/-- **Almost surely the clocks and the start determine what happens, for all times.** -/
theorem pathsExist : PathsExist := fun K η _ ↦
  ae_sparse.mono fun _ h ↦ existsUnique_runs K η h

end KExclusionFlux.KExclusion
