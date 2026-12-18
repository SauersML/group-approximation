/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Whole.Bridge

/-!
# Tests of the definitions in the statement on K-exclusion

For the definitions in `KExclusion/Whole/Statement`: a case where they say yes and one where they say no,
or their value in a case where it is known.

* `law_silent`: the probability that none of finitely many clocks rings is `exp (-1)` for each of them.  So
  the clocks ring at rate one, independently.
* `ringsAt_once`: a reading in which each bond rings at most once, at a given time.
* `load_moved`: if a particle crosses the bond `i`, the place `i` has one fewer and the place `i + 1` one
  more.  So the particles move to the right.
* `canMove_single`, `runs_iff_once`, `crossed_once`: for one particle at the place `0` and one ring of the bond
  `0` there is exactly one course of events, and the particle crosses the bond at the ring.
* `not_existsUnique_runs`: there are readings of the clocks for which the course of events is not
  determined.  So `PathsExist` has to say "almost surely".
* `evenly_const`, `not_evenly`, `evenStart_mem`: starts that are evenly spread, and one that is not.
* `flux_zero`, `flux_full`, `flux_pos`: the flux is zero for no particles and for `K` at every place, and
  positive in between.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KExclusionFlux.KExclusion.Whole

/-! ### The clocks -/

/-- The readings without a ring. -/
def silent : Set Reading :=
  {r | r.1 = 0}

theorem measurableSet_silent : MeasurableSet silent :=
  Growth.Line.measurableSet_rings.2 fun k ↦ MeasurableSet.const (k = 0)

/-- A clock whose mean number of rings is `m` stays silent with probability `exp (-m)`. -/
theorem clock_silent (ν : Measure ℝ) [IsFiniteMeasure ν] :
    clock ν silent = ENNReal.ofReal (Real.exp (-ν.real univ)) := by
  have h0 : ∀ g : Fin 0 → ℝ, silent.indicator (1 : Reading → ℝ≥0∞) ⟨0, g⟩ = 1 := fun g ↦
    indicator_of_mem (show (⟨0, g⟩ : Reading) ∈ silent from rfl) _
  have h1 : ∀ k : ℕ, k ≠ 0 → ∀ g : Fin k → ℝ, silent.indicator (1 : Reading → ℝ≥0∞) ⟨k, g⟩ = 0 :=
    fun k hk g ↦ indicator_of_notMem (show (⟨k, g⟩ : Reading) ∉ silent from hk) _
  have h2 : ∫⁻ r, silent.indicator 1 r ∂Growth.Line.poissonClock ν =
      ENNReal.ofReal (Real.exp (-ν.real univ)) := by
    rw [Growth.Line.lintegral_poissonClock, tsum_eq_single 0]
    · rw [lintegral_congr h0, lintegral_one, Measure.pi_empty_univ, mul_one, Growth.Line.ringWeight,
        Nat.factorial_zero, Nat.cast_one, div_one]
    · intro k hk
      rw [lintegral_congr (h1 k hk), lintegral_zero, mul_zero]
  rw [lintegral_indicator_one measurableSet_silent] at h2
  exact h2

/-- **The clocks ring at rate one, independently:** none of finitely many clocks rings in its unit of time
with probability `exp (-1)` for each of them. -/
theorem law_silent (s : Finset (ℤ × ℕ)) :
    law {ω | ∀ e ∈ s, ω e ∈ silent} = ENNReal.ofReal (Real.exp (-1)) ^ s.card := by
  have h1 : ∀ e : ℤ × ℕ, Growth.Line.poissonClock (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1))) silent =
      ENNReal.ofReal (Real.exp (-1)) := by
    intro e
    refine (clock_silent (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))).trans ?_
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]
  have h2 := Measure.infinitePi_pi (X := fun _ : ℤ × ℕ ↦ Reading)
    (μ := fun e : ℤ × ℕ ↦ Growth.Line.poissonClock (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1))))
    (s := s) (t := fun _ ↦ silent) fun _ _ ↦ measurableSet_silent
  exact h2.trans ((Finset.prod_congr rfl fun e _ ↦ h1 e).trans (Finset.prod_const _))

open Classical in
/-- A reading in which the bonds in `A` ring once, the bond `i` at the time `τ i`, and the others
never. -/
noncomputable def once (A : ℤ → Prop) (τ : ℤ → ℝ≥0) : Clocks :=
  fun e ↦ if A e.1 ∧ e.2 = 0 then ⟨1, fun _ ↦ τ e.1⟩ else ⟨0, fun k ↦ k.elim0⟩

variable {A : ℤ → Prop} {τ : ℤ → ℝ≥0}

theorem ringsAt_once {i : ℤ} {t : ℝ≥0} : RingsAt (once A τ) i t ↔ A i ∧ t = τ i := by
  constructor
  · rintro ⟨n, h⟩
    by_cases h1 : A i ∧ n = 0
    · have h2 : once A τ (i, n) = ⟨1, fun _ ↦ τ i⟩ := if_pos h1
      rw [h2] at h
      obtain ⟨_, h3⟩ := h
      exact ⟨h1.1, (NNReal.coe_injective h3).symm⟩
    · have h2 : once A τ (i, n) = ⟨0, fun k ↦ k.elim0⟩ := if_neg h1
      rw [h2] at h
      exact h.choose.elim0
  · rintro ⟨h1, rfl⟩
    have h2 : once A τ (i, 0) = ⟨1, fun _ ↦ τ i⟩ := if_pos ⟨h1, rfl⟩
    refine ⟨0, ?_⟩
    rw [h2]
    exact ⟨(0 : Fin 1), rfl⟩

/-! ### The particles -/

theorem load_start (η : ℤ → ℕ) (i : ℤ) : load η (fun _ ↦ 0) i = η i := by
  have h : (η i : ℤ) + ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = η i := by
    rw [Nat.cast_zero, add_zero, sub_zero]
  exact h

/-- **The particles move to the right.** -/
theorem load_moved (η c : ℤ → ℕ) (i j : ℤ) :
    load η (Function.update c i (c i + 1)) j =
      load η c j + (if j = i + 1 then 1 else 0) - (if j = i then 1 else 0) := by
  unfold load
  by_cases h1 : j = i
  · have h2 : j - 1 ≠ i := by omega
    have h3 : j ≠ i + 1 := by omega
    rw [if_neg h3, if_pos h1, Function.update_of_ne h2, h1, Function.update_self]
    push_cast
    ring
  · rw [if_neg h1, Function.update_of_ne h1]
    by_cases h2 : j = i + 1
    · have h3 : j - 1 = i := by omega
      rw [if_pos h2, h3, Function.update_self]
      push_cast
      ring
    · have h3 : j - 1 ≠ i := by omega
      rw [if_neg h2, Function.update_of_ne h3]
      ring

/-- One particle, at the place `0`. -/
def single (i : ℤ) : ℕ :=
  if i = 0 then 1 else 0

/-- A single particle at `0` can cross the bond `0`, and no other. -/
theorem canMove_single (i : ℤ) : CanMove 1 single (fun _ ↦ 0) i ↔ i = 0 := by
  unfold CanMove
  rw [load_start, load_start]
  unfold single
  constructor
  · rintro ⟨h1, -⟩
    by_contra h2
    rw [if_neg h2] at h1
    exact absurd h1 (by norm_num)
  · rintro rfl
    norm_num

/-! ### Courses of events -/

open Classical in
/-- The course of events in which every bond in `A` is crossed at its ring. -/
noncomputable def moved (A : ℤ → Prop) (τ : ℤ → ℝ≥0) (t : ℝ≥0) (i : ℤ) : ℕ :=
  if A i ∧ τ i ≤ t then 1 else 0

theorem moved_before {t : ℝ≥0} {i : ℤ} (h : t < τ i) : moved A τ t i = 0 :=
  if_neg fun h1 ↦ not_le.2 h h1.2

theorem moved_after {t : ℝ≥0} {i : ℤ} (hi : A i) (h : τ i ≤ t) : moved A τ t i = 1 :=
  if_pos ⟨hi, h⟩

theorem runs_moved {K : ℕ} {η : ℤ → ℕ} (hτ : ∀ i, 0 < τ i)
    (h : ∀ i, A i → ∀ᶠ s in 𝓝[<] τ i, CanMove K η (moved A τ s) i) :
    Runs K η (once A τ) (moved A τ) where
  start i := moved_before (hτ i)
  still i s t hst hr := by
    by_cases h1 : A i ∧ τ i ≤ t
    · have h2 : τ i ≤ s := by
        by_contra h3
        exact hr (τ i) (not_le.1 h3) h1.2 (ringsAt_once.2 ⟨h1.1, rfl⟩)
      exact (moved_after h1.1 h1.2).trans (moved_after h1.1 h2).symm
    · exact (if_neg h1).trans (if_neg fun h2 ↦ h1 ⟨h2.1, h2.2.trans hst⟩).symm
  ring i t hr := by
    obtain ⟨hi, rfl⟩ := ringsAt_once.1 hr
    filter_upwards [h i hi, self_mem_nhdsWithin] with s h1 h2
    have e1 : moved A τ (τ i) i = 1 := moved_after hi le_rfl
    have e2 : moved A τ s i = 0 := moved_before h2
    rw [if_pos h1, e1, e2, zero_add]

/-- If no particle can move at the start, nothing happens. -/
theorem runs_stuck {K : ℕ} {η : ℤ → ℕ} (h : ∀ i, ¬ CanMove K η (fun _ ↦ 0) i) (ω : Clocks) :
    Runs K η ω fun _ _ ↦ 0 where
  start _ := rfl
  still _ _ _ _ _ := rfl
  ring i _ _ := Eventually.of_forall fun _ ↦ (if_neg (h i)).symm

/-- **One particle and one ring.**  The particle starts at `0`, and the bond `0` rings at the time `1 / 2`. -/
theorem runs_iff_once {c : ℝ≥0 → ℤ → ℕ} :
    Runs 1 single (once (· = 0) fun _ ↦ 1 / 2) c ↔ c = moved (· = 0) fun _ ↦ 1 / 2 := by
  have pos : (0 : ℝ≥0) < 1 / 2 := by positivity
  constructor
  · intro h
    have before : ∀ s < 1 / 2, c s = fun _ ↦ 0 := fun s hs ↦ funext fun i ↦
      (h.still i 0 s zero_le fun r _ h1 h2 ↦
        (h1.trans_lt hs).ne (ringsAt_once.1 h2).2).trans (h.start i)
    have at_half : c (1 / 2) 0 = 1 := by
      have h1 := h.ring 0 (1 / 2) (ringsAt_once.2 ⟨rfl, rfl⟩)
      haveI : (𝓝[<] (1 / 2 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
      obtain ⟨s, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      rw [before s h3, if_pos ((canMove_single 0).2 rfl)] at h2
      exact h2
    funext t i
    by_cases hi : i = 0
    · rw [hi]
      by_cases ht : 1 / 2 ≤ t
      · have h1 := h.still 0 (1 / 2) t ht fun r h2 _ h3 ↦ h2.ne' (ringsAt_once.1 h3).2
        rw [h1, at_half]
        exact Eq.symm (moved_after rfl ht)
      · rw [before t (not_le.1 ht)]
        exact Eq.symm (moved_before (not_le.1 ht))
    · have h1 := h.still i 0 t zero_le fun r _ _ h2 ↦ hi (ringsAt_once.1 h2).1
      rw [h1, h.start i]
      exact (if_neg fun h2 ↦ hi h2.1).symm
  · rintro rfl
    refine runs_moved (fun _ ↦ pos) fun i hi ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 : moved (· = 0) (fun _ ↦ 1 / 2) s = fun _ ↦ 0 := funext fun j ↦ moved_before hs
    rw [h1]
    exact (canMove_single i).2 hi

open Classical in
/-- The particle crosses the bond `0` at the ring. -/
theorem crossed_once (T : ℝ≥0) :
    crossed 1 single T (once (· = 0) fun _ ↦ 1 / 2) = if 1 / 2 ≤ T then 1 else 0 := by
  have h : ∃! c, Runs 1 single (once (· = 0) fun _ ↦ 1 / 2) c :=
    ⟨_, runs_iff_once.2 rfl, fun _ hc ↦ runs_iff_once.1 hc⟩
  unfold crossed
  rw [dif_pos h, runs_iff_once.1 h.choose_spec.1]
  by_cases hT : 1 / 2 ≤ T
  · rw [if_pos hT]
    exact moved_after rfl hT
  · rw [if_neg hT]
    exact moved_before (not_le.1 hT)

/-! ### A reading that does not determine what happens -/

/-- The times `1 / 2, 1 / 3, 1 / 4, …` for the bonds `0, 1, 2, …`. -/
noncomputable def chain (i : ℤ) : ℝ≥0 :=
  1 / ((i.toNat : ℝ≥0) + 2)

theorem chain_lt {i j : ℤ} (hi : 0 ≤ i) (h : i < j) : chain j < chain i := by
  have h1 : (i.toNat : ℝ) < j.toNat := Nat.cast_lt.2 (by omega)
  rw [← NNReal.coe_lt_coe]
  unfold chain
  push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- **Exceptional readings exist.**  There is one particle at every place, and there is room for one.  The bond `i ≥ 0`
rings once, at the time `1 / (i + 2)`, so each bond rings after the one to its right.  If no particle moves, no
place gets free, and nothing contradicts this.  But every particle may as well move at the ring of its bond,
because the place to its right has become free just before. -/
theorem not_existsUnique_runs : ¬ ∃! c, Runs 1 (fun _ ↦ 1) (once (0 ≤ ·) chain) c := by
  intro h
  have pos : ∀ i, 0 < chain i := fun i ↦ by
    unfold chain
    positivity
  have h1 : Runs 1 (fun _ ↦ 1) (once (0 ≤ ·) chain) fun _ _ ↦ 0 := by
    refine runs_stuck (fun i h1 ↦ ?_) _
    have h2 := h1.2
    rw [load_start] at h2
    exact lt_irrefl _ h2
  have h2 : Runs 1 (fun _ ↦ 1) (once (0 ≤ ·) chain) (moved (0 ≤ ·) chain) := by
    refine runs_moved pos fun i hi' ↦ ?_
    have hi : 0 ≤ i := hi'
    have hi1 : 0 ≤ i + 1 := by omega
    filter_upwards [Ioo_mem_nhdsLT (chain_lt hi (lt_add_one i))] with s hs
    have e1 : moved (0 ≤ ·) chain s i = 0 := moved_before hs.2
    have e2 : moved (0 ≤ ·) chain s (i + 1) = 1 := moved_after hi1 hs.1.le
    have e3 : moved (0 ≤ ·) chain s (i - 1) = 0 := by
      by_cases h3 : 0 ≤ i - 1
      · exact moved_before (hs.2.trans (chain_lt h3 (by omega)))
      · exact if_neg fun h4 ↦ h3 h4.1
    have e4 : i + 1 - 1 = i := by ring
    unfold CanMove load
    rw [e4, e1, e2, e3]
    norm_num
  have h3 := congrFun (congrFun (h.unique h1 h2) (chain 0)) 0
  have h4 : moved (0 ≤ ·) chain (chain 0) 0 = 1 := moved_after (le_refl (0 : ℤ)) le_rfl
  exact Nat.zero_ne_one (h3.trans h4)

/-! ### Starts -/

theorem evenly_const (m : ℕ) : Evenly m fun _ ↦ m := by
  refine ⟨0, fun i k ↦ ?_⟩
  have h : ∑ _j ∈ Finset.range k, (m : ℝ) - m * k = 0 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, sub_self]
  exact (abs_eq_zero.2 h).le

theorem not_evenly : ¬ Evenly 0 fun _ ↦ 1 := by
  rintro ⟨D, hD⟩
  obtain ⟨k, hk⟩ := exists_nat_gt D
  have h1 : |∑ _j ∈ Finset.range k, ((1 : ℕ) : ℝ) - 0 * k| ≤ D := hD 0 k
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_one, mul_one, zero_mul, sub_zero,
    abs_of_nonneg (Nat.cast_nonneg k)] at h1
  exact absurd hk (not_lt.2 h1)

/-- For every density in `[0, K]` the start `evenStart ρ` has at most `K` particles at a place and is evenly
spread.  So `FluxIsLimit` speaks about every density. -/
theorem evenStart_mem {ρ : ℝ} {K : ℕ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ K) :
    (∀ i, evenStart ρ i ≤ K) ∧ Evenly ρ (evenStart ρ) :=
  ⟨evenStart_le h0 hρ, evenly_evenStart h0⟩

theorem evenStart_natCast (m : ℕ) (i : ℤ) : evenStart m i = m := by
  have h1 : (m : ℝ) * i = ((m * i : ℤ) : ℝ) := by rw [Int.cast_mul, Int.cast_natCast]
  have h2 : (m : ℝ) * (i - 1) = ((m * (i - 1) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]
  have h3 : (m : ℤ) * i - m * (i - 1) = m := by ring
  unfold evenStart
  rw [h1, h2, Int.floor_intCast, Int.floor_intCast, h3, Int.toNat_natCast]

/-! ### The flux -/

/-- If no particle can move at the start, no particle crosses the bond `0`. -/
theorem crossed_stuck {K : ℕ} {η : ℤ → ℕ} (h : ∀ i, ¬ CanMove K η (fun _ ↦ 0) i) (T : ℝ≥0)
    (ω : Clocks) : crossed K η T ω = 0 := by
  unfold crossed
  by_cases h1 : ∃! c, Runs K η ω c
  · rw [dif_pos h1]
    exact congrFun (congrFun (h1.unique h1.choose_spec.1 (runs_stuck h ω)) T) 0
  · exact dif_neg h1

theorem flux_stuck {K : ℕ} {ρ : ℝ} (h : ∀ i, ¬ CanMove K (evenStart ρ) (fun _ ↦ 0) i) :
    flux K ρ = 0 := by
  have h1 : rateUpTo K (evenStart ρ) = fun _ ↦ 0 := funext fun T ↦ by
    have e : (fun ω ↦ (crossed K (evenStart ρ) T ω : ℝ)) = fun _ ↦ 0 := funext fun ω ↦ by
      rw [crossed_stuck h T ω, Nat.cast_zero]
    unfold rateUpTo
    rw [e, integral_zero, zero_div]
  unfold flux
  rw [h1]
  exact Tendsto.limUnder_eq tendsto_const_nhds

/-- Without particles nothing moves. -/
theorem flux_zero (K : ℕ) : flux K 0 = 0 := by
  refine flux_stuck fun i h ↦ ?_
  have e := evenStart_natCast 0 i
  rw [Nat.cast_zero] at e
  have h1 := h.1
  rw [load_start, e, Nat.cast_zero] at h1
  exact lt_irrefl _ h1

/-- With `K` particles at every place nothing moves. -/
theorem flux_full (K : ℕ) : flux K K = 0 := by
  refine flux_stuck fun i h ↦ ?_
  have h1 := h.2
  rw [load_start, evenStart_natCast] at h1
  exact lt_irrefl _ h1

/-- In between the flux is positive. -/
theorem flux_pos {K : ℕ} {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ < K) : 0 < flux K ρ := by
  have hK : (0 : ℝ) < K := h0.trans hρ
  have h1 : 1 ≤ K := Nat.cast_pos.1 hK
  have h2 := (strictConcaveOn_flux h1).2 (left_mem_Icc.2 hK.le) (right_mem_Icc.2 hK.le) hK.ne
    (sub_pos.2 ((div_lt_one hK).2 hρ)) (div_pos h0 hK) (sub_add_cancel 1 (ρ / K))
  rw [flux_zero, flux_full, smul_zero, smul_zero, add_zero, zero_add, smul_eq_mul,
    div_mul_cancel₀ _ hK.ne'] at h2
  exact h2

end KExclusionFlux.KExclusion.Whole
