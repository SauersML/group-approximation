/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Donsker.Start
public import FiniteRangeExclusion.Bridge.Walk
public import FiniteRangeExclusion.Bridge.State

/-!
# The Markov property of the process on the line

`lintegral_state_add_local`: for the exclusion process constructed from the clocks, the states at
the times `s + u i` have, given the state at time `s`, the law of the process run for the times
`u i` from that state, with fresh clocks. It is proved for the box processes, which are chains with finitely many clocks,
and passed to the limit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Donsker

open FiniteRangeExclusion FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0} {ι : Type} [Fintype ι]

/-- Add `f` to the flux. -/
def shiftFlux (f : ℤ) (S : Config × ℤ) : Config × ℤ := (S.1, f + S.2)

theorem measurable_shiftFlux : Measurable fun q : ℤ × (Config × ℤ) => shiftFlux q.1 q.2 :=
  measurable_snd.fst.prodMk (measurable_fst.add measurable_snd.snd)

theorem agreeOn_shiftFlux {L : ℝ} {S T : Config × ℤ} (h : AgreeOn L S T) (f : ℤ) :
    AgreeOn L (shiftFlux f S) (shiftFlux f T) :=
  ⟨h.1, congrArg (f + ·) h.2⟩

/-- The process at time `t` from the configuration `η`, with the flux. -/
noncomputable def full (p : ℤ →₀ ℝ≥0) (t : ℝ) (ω : Marks ℤ) (η : Config) : Config × ℤ :=
  state (exclusion p) ω t η

theorem measurable_full (t : ℝ) :
    Measurable fun q : Config × Marks ℤ => full p t q.2 q.1 :=
  measurable_state _ (measurable_rate_exclusion p) t

/-! ## One ring -/

section Rings

variable {n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

theorem jumpMove_shiftFlux (k : Fin (n + 1)) (f : ℤ) (S : Config × ℤ) :
    jumpMove c k (shiftFlux f S) = shiftFlux f (jumpMove c k S) := by
  unfold jumpMove shiftFlux
  by_cases h : S.1 (c k).1 = true ∧ S.1 ((c k).1 + (c k).2) = false
  · simp only [if_pos h, add_assoc]
  · simp only [if_neg h]

theorem runW_shiftFlux (a : Fin (n + 1) → ℝ) (f : ℤ) :
    ∀ (l : List (Fin (n + 1))) (v : List unitInterval) (S : Config × ℤ),
      runW a (jumpMove c) l v (shiftFlux f S) = shiftFlux f (runW a (jumpMove c) l v S) := by
  intro l
  induction l with
  | nil => intro v S; simp [runW]
  | cons k l ih =>
    intro v S
    cases v with
    | nil => simp [runW]
    | cons u v =>
      have e : step a (jumpMove c) k u (shiftFlux f S) =
          shiftFlux f (step a (jumpMove c) k u S) := by
        unfold step
        split
        · exact jumpMove_shiftFlux c k f S
        · rfl
      simp only [runW]
      rw [e, ih]

/-- The state as a finite set of flipped sites and a flux: a countable space. -/
def orbit (η : Config) (z : Finset ℤ × ℤ) : Config × ℤ := (flipSites η z.1, z.2)

theorem flipSites_symmDiff (η : Config) (s t : Finset ℤ) :
    flipSites η (symmDiff s t) = flipSites (flipSites η s) t := by
  funext y
  unfold flipSites
  by_cases h1 : y ∈ s <;> by_cases h2 : y ∈ t <;> simp [Finset.mem_symmDiff, h1, h2]

open Classical in
/-- `jumpMove` on the countable space. -/
noncomputable def orbMove (η : Config) (k : Fin (n + 1)) (z : Finset ℤ × ℤ) : Finset ℤ × ℤ :=
  if flipSites η z.1 (c k).1 = true ∧ flipSites η z.1 ((c k).1 + (c k).2) = false then
    (symmDiff z.1 {(c k).1, (c k).1 + (c k).2},
      z.2 + gain (flipSites η z.1) {(c k).1, (c k).1 + (c k).2})
  else z

theorem orbit_orbMove (η : Config) (k : Fin (n + 1)) (z : Finset ℤ × ℤ) :
    orbit η (orbMove c η k z) = jumpMove c k (orbit η z) := by
  unfold orbMove jumpMove orbit
  by_cases h : flipSites η z.1 (c k).1 = true ∧ flipSites η z.1 ((c k).1 + (c k).2) = false
  · simp only [if_pos h, flipSites_symmDiff]
  · simp only [if_neg h]

theorem orbit_runW (a : Fin (n + 1) → ℝ) (η : Config) :
    ∀ (l : List (Fin (n + 1))) (v : List unitInterval) (z : Finset ℤ × ℤ),
      orbit η (runW a (orbMove c η) l v z) = runW a (jumpMove c) l v (orbit η z) := by
  intro l
  induction l with
  | nil => intro v z; simp [runW]
  | cons k l ih =>
    intro v z
    cases v with
    | nil => simp [runW]
    | cons u v =>
      have e : orbit η (step a (orbMove c η) k u z) = step a (jumpMove c) k u (orbit η z) := by
        unfold step
        split
        · exact orbit_orbMove c η k z
        · rfl
      simp only [runW]
      rw [ih, e]

theorem orbit_stateAt (a : Fin (n + 1) → ℝ) (η : Config) (d : ℝ) (z : Finset ℤ × ℤ)
    (w : Waits n) :
    orbit η (stateAt a (orbMove c η) d z w) = stateAt a (jumpMove c) d (orbit η z) w := by
  unfold stateAt
  split
  · exact orbit_runW c a η _ _ _
  · rfl

theorem stateAt_shiftFlux {a : Fin (n + 1) → ℝ} {d : ℝ} {w : Waits n}
    {l : List (Fin (n + 1))} (h : Hist d l w) (S : Config × ℤ) :
    stateAt a (jumpMove c) d S w = shiftFlux S.2 (stateAt a (jumpMove c) d (S.1, 0) w) := by
  have hS : S = shiftFlux S.2 (S.1, 0) := by
    unfold shiftFlux
    rw [add_zero]
  conv_lhs => rw [hS]
  rw [stateAt_eq a (jumpMove c) h, stateAt_eq a (jumpMove c) h, runW_shiftFlux]

/-- The rings preserve agreement on an interval that contains their sites. -/
theorem agreeOn_jumpMove {L : ℝ} {k : Fin (n + 1)}
    (h1 : |(((c k).1 : ℤ) : ℝ)| ≤ L) (h2 : |(((c k).1 + (c k).2 : ℤ) : ℝ)| ≤ L)
    {S T : Config × ℤ} (h : AgreeOn L S T) : AgreeOn L (jumpMove c k S) (jumpMove c k T) := by
  have e1 := h.1 _ h1
  have e2 := h.1 _ h2
  have hg : gain S.1 {(c k).1, (c k).1 + (c k).2} = gain T.1 {(c k).1, (c k).1 + (c k).2} := by
    unfold gain
    refine Finset.sum_congr rfl fun y hy => ?_
    have := (Finset.mem_filter.1 hy).1
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rw [e1]
    · rw [e2]
  unfold jumpMove
  rw [e1, e2]
  split
  · refine ⟨fun y hy => ?_, ?_⟩
    · change flipSites S.1 _ y = flipSites T.1 _ y
      unfold flipSites
      rw [h.1 y hy]
    · change S.2 + _ = T.2 + _
      rw [h.2, hg]
  · exact h

theorem agreeOn_runW (a : Fin (n + 1) → ℝ) {L : ℝ}
    (hc : ∀ k, |(((c k).1 : ℤ) : ℝ)| ≤ L ∧ |(((c k).1 + (c k).2 : ℤ) : ℝ)| ≤ L) :
    ∀ (l : List (Fin (n + 1))) (v : List unitInterval) (S T : Config × ℤ), AgreeOn L S T →
      AgreeOn L (runW a (jumpMove c) l v S) (runW a (jumpMove c) l v T) := by
  intro l
  induction l with
  | nil => intro v S T h; simpa [runW] using h
  | cons k l ih =>
    intro v S T h
    cases v with
    | nil => simpa [runW] using h
    | cons u v =>
      simp only [runW]
      refine ih v _ _ ?_
      unfold step
      split
      · exact agreeOn_jumpMove c (hc k).1 (hc k).2 h
      · exact h

end Rings

/-! ## The box processes -/

/-- The box process is `stateAt`. -/
theorem ae_runFinite_eq (hp : p.support.Nonempty) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(clockLaw ℤ),
      (∃ l, Hist ((exclusion p).bound * t) l (pick (boxClock hp N) ω)) ∧
      ∀ η : Config, runFinite (exclusion p) ω N t η =
        stateAt (accept (boxClock hp N) p) (jumpMove (boxClock hp N))
          ((exclusion p).bound * t) (η, 0) (pick (boxClock hp N) ω) := by
  have box := isBox hp N
  have hmp := measurePreserving_pick (boxClock hp N) box.injective
  have hd : 0 ≤ (exclusion p).bound * t := mul_nonneg (bound_pos hp).le ht
  filter_upwards [hmp.quasiMeasurePreserving.ae ae_positive,
    hmp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω hpos ⟨l, hl⟩
  refine ⟨⟨l, hl⟩, fun η => ?_⟩
  rw [stateAt_eq _ _ hl, runFinite_eq _ hp box ω hpos hl]

set_option maxHeartbeats 1600000 in
/-- **The Markov property of the box process.** -/
theorem lintegral_box_add (hp : p.support.Nonempty) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (η : Config) (F : Config × ℤ → (ι → Config × ℤ) → ℝ≥0∞) :
    ∫⁻ ω, F (runFinite (exclusion p) ω N s η)
        (fun i => runFinite (exclusion p) ω N (s + u i) η) ∂(clockLaw ℤ) =
      ∫⁻ ω, (∫⁻ ω', F (runFinite (exclusion p) ω N s η)
        (fun i => shiftFlux (runFinite (exclusion p) ω N s η).2
          (runFinite (exclusion p) ω' N (u i) (runFinite (exclusion p) ω N s η).1))
          ∂(clockLaw ℤ)) ∂(clockLaw ℤ) := by
  classical
  set c := boxClock hp N with hc
  set a := accept c p with ha
  set β := (exclusion p).bound with hβ
  have hβ0 : 0 ≤ β := (bound_pos hp).le
  have hmp : MeasurePreserving (pick c) (clockLaw ℤ) (waitLaw _) :=
    measurePreserving_pick c (isBox hp N).injective
  letI : MeasurableSpace (Finset ℤ × ℤ) := ⊤
  set z₀ : Finset ℤ × ℤ := (∅, 0) with hz₀
  have o0 : orbit η z₀ = (η, 0) := by
    unfold orbit
    refine Prod.ext (funext fun y => ?_) rfl
    simp [hz₀, flipSites]
  set Z : ℝ → Waits _ → Finset ℤ × ℤ := fun d w => stateAt a (orbMove c η) d z₀ w with hZ
  have mZ : ∀ d, Measurable (Z d) := fun d => measurable_stateAt a (orbMove c η) d z₀
  set Φ : Finset ℤ × ℤ → Waits _ → ℝ≥0∞ :=
    fun y w => F (orbit η y) (fun i => orbit η (stateAt a (orbMove c η) (β * u i) y w)) with hΦ
  have mΦ : ∀ y, Measurable (Φ y) := fun y =>
    (measurable_of_countable (fun z : ι → Finset ℤ × ℤ =>
        F (orbit η y) (fun i => orbit η (z i)))).comp
      (measurable_pi_iff.2 fun i => measurable_stateAt a (orbMove c η) (β * u i) y)
  -- the left side
  have left : ∫⁻ ω, F (runFinite (exclusion p) ω N s η)
        (fun i => runFinite (exclusion p) ω N (s + u i) η) ∂(clockLaw ℤ) =
      ∫⁻ w, Φ (Z (β * s) w) (restAt (β * s) w) ∂(waitLaw _) := by
    have m2 : Measurable fun w => F (orbit η (Z (β * s) w))
        (fun i => orbit η (Z (β * (s + u i)) w)) :=
      (measurable_of_countable (fun q : (Finset ℤ × ℤ) × (ι → Finset ℤ × ℤ) =>
        F (orbit η q.1) (fun i => orbit η (q.2 i)))).comp
        ((mZ _).prodMk (measurable_pi_iff.2 fun i => mZ _))
    have e1 : ∫⁻ ω, F (runFinite (exclusion p) ω N s η)
          (fun i => runFinite (exclusion p) ω N (s + u i) η) ∂(clockLaw ℤ) =
        ∫⁻ w, F (orbit η (Z (β * s) w)) (fun i => orbit η (Z (β * (s + u i)) w))
          ∂(waitLaw _) := by
      rw [← hmp.lintegral_comp m2]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_runFinite_eq hp N hs,
        ae_all_iff.2 fun i => ae_runFinite_eq hp N (add_nonneg hs (hu i))] with ω h1 h2
      have e2 : (fun i => runFinite (exclusion p) ω N (s + u i) η) =
          fun i => orbit η (Z (β * (s + u i)) (pick c ω)) := by
        funext i
        rw [(h2 i).2]
        simp only [hZ, orbit_stateAt, o0, ← hc, ← ha, ← hβ]
      rw [h1.2, e2]
      simp only [hZ, orbit_stateAt, o0, ← hc, ← ha, ← hβ]
    rw [e1]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i =>
      ae_stateAt_add a (orbMove c η) (mul_nonneg hβ0 hs) (mul_nonneg hβ0 (hu i)) z₀] with w hw
    have e3 : (fun i => orbit η (Z (β * (s + u i)) w)) =
        fun i => orbit η (stateAt a (orbMove c η) (β * u i) (Z (β * s) w)
          (restAt (β * s) w)) := by
      funext i
      simp only [hZ, mul_add]
      rw [(hw i).1]
    simp only [hΦ]
    rw [e3]
  -- the flow of the rings
  have split : ∫⁻ w, Φ (Z (β * s) w) (restAt (β * s) w) ∂(waitLaw _) =
      ∫⁻ w, (∫⁻ w', Φ (Z (β * s) w) w' ∂(waitLaw _)) ∂(waitLaw _) := by
    have h1 := lintegral_stateAt a (orbMove c η) (accept_mem c p) hβ0 hs z₀ (Φ := Φ) mΦ
    have h2 := lintegral_stateAt a (orbMove c η) (accept_mem c p) hβ0 hs z₀
      (Φ := fun y _ => ∫⁻ w', Φ y w' ∂(waitLaw _)) fun _ => measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at h2
    exact h1.trans h2.symm
  rw [left, split]
  have mI : Measurable fun w => ∫⁻ w', Φ (Z (β * s) w) w' ∂(waitLaw _) :=
    (measurable_from_top (f := fun y => ∫⁻ w', Φ y w' ∂(waitLaw _))).comp (mZ _)
  rw [← hmp.lintegral_comp mI]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_runFinite_eq hp N hs] with ω h1
  have X : orbit η (Z (β * s) (pick c ω)) = runFinite (exclusion p) ω N s η := by
    rw [h1.2]
    simp only [hZ, orbit_stateAt, o0, ← hc, ← ha, ← hβ]
  set y := Z (β * s) (pick c ω) with hy
  clear_value y
  have my : Measurable (Φ y) := mΦ y
  rw [← hmp.lintegral_comp my]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => ae_runFinite_eq hp N (hu i)] with ω' h2
  have e4 : (fun i => orbit η (stateAt a (orbMove c η) (β * u i) y (pick c ω'))) =
      fun i => shiftFlux (runFinite (exclusion p) ω N s η).2
        (runFinite (exclusion p) ω' N (u i) (runFinite (exclusion p) ω N s η).1) := by
    funext i
    rw [orbit_stateAt, X]
    obtain ⟨l, hl⟩ := (h2 i).1
    rw [(h2 i).2]
    exact stateAt_shiftFlux c hl _
  simp only [hΦ]
  rw [X, e4]

/-- The box process depends on the start only near the box. -/
theorem ae_box_agree (hp : p.support.Nonempty) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) {L : ℝ}
    (hL : (K : ℝ) + Bridge.range p ≤ L) :
    ∀ᵐ ω ∂(clockLaw ℤ), ∀ η η' : Config, (∀ y : ℤ, |(y : ℝ)| ≤ L → η y = η' y) →
      AgreeOn L (runFinite (exclusion p) ω K t η) (runFinite (exclusion p) ω K t η') := by
  have box := isBox hp K
  have hmp := measurePreserving_pick (boxClock hp K) box.injective
  have hd : 0 ≤ (exclusion p).bound * t := mul_nonneg (bound_pos hp).le ht
  filter_upwards [hmp.quasiMeasurePreserving.ae ae_positive,
    hmp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω hpos ⟨l, hl⟩ η η' h
  rw [runFinite_eq _ hp box ω hpos hl, runFinite_eq _ hp box ω hpos hl]
  refine agreeOn_runW _ _ (fun k => ?_) _ _ _ _ ⟨h, rfl⟩
  obtain ⟨h1, h2⟩ := (box.mem (boxClock hp K k)).1 ⟨k, rfl⟩
  have x : |(((boxClock hp K k).1 : ℤ) : ℝ)| ≤ K := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h1
  have v : |(((boxClock hp K k).2 : ℤ) : ℝ)| ≤ Bridge.range p := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast natAbs_le_range h2
  have r0 : (0 : ℝ) ≤ Bridge.range p := Nat.cast_nonneg _
  refine ⟨by linarith, ?_⟩
  rw [Int.cast_add]
  exact (abs_add_le _ _).trans (by linarith)

/-! ## The limit -/

theorem lintegral_le_of_ne {A : Type*} [MeasurableSpace A] {μ : Measure A} {f g : A → ℝ≥0∞}
    {M ε : ℝ≥0∞} (hf : ∀ x, f x ≤ M) (hg : Measurable g) {S : Set A}
    (h : ∀ᵐ x ∂μ, x ∉ S → f x ≤ g x) (hS : μ S ≤ ε) :
    ∫⁻ x, f x ∂μ ≤ (∫⁻ x, g x ∂μ) + M * ε := by
  set T := toMeasurable μ S with hT
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have le : ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (g x + T.indicator (fun _ => M) x) ∂μ := by
    refine lintegral_mono_ae (h.mono fun x hx => ?_)
    by_cases c : x ∈ T
    · rw [indicator_of_mem c]
      exact (hf x).trans (self_le_add_left _ _)
    · exact (hx fun hs => c (subset_toMeasurable _ _ hs)).trans (self_le_add_right _ _)
  rw [lintegral_add_left hg, lintegral_indicator_const mT, hT, measure_toMeasurable] at le
  exact le.trans (by gcongr)

theorem tendsto_ofReal_exp (M : ℝ≥0∞) (hM : M ≠ ∞) (C : ℝ) :
    Tendsto (fun N : ℕ => M * ENNReal.ofReal (C * Real.exp (-(N : ℝ)))) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => C * Real.exp (-(N : ℝ))) atTop (𝓝 (C * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h) (Or.inr hM)
  simpa using this

/-- The box processes at finitely many times are close to the limit. -/
theorem measure_state_ne_times (hp : p.support.Nonempty) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (L : ℝ) : ∃ C : ℝ, ∀ (η : Config) (N : ℕ),
      clockLaw ℤ {ω | ∃ i, ¬ AgreeOn L (runFinite (exclusion p) ω N (u i) η)
        (state (exclusion p) ω (u i) η)} ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ))) := by
  choose C C0 hC using fun i => measure_state_ne hp (hu i) L
  refine ⟨∑ i, C i, fun η N => ?_⟩
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (C0 i) (Real.exp_pos _).le)]
  have e : {ω : Marks ℤ | ∃ i, ¬ AgreeOn L (runFinite (exclusion p) ω N (u i) η)
        (state (exclusion p) ω (u i) η)} =
      ⋃ i ∈ Finset.univ, {ω : Marks ℤ | ¬ AgreeOn L (runFinite (exclusion p) ω N (u i) η)
        (state (exclusion p) ω (u i) η)} := by
    ext ω
    simp
  rw [e]
  exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => hC i η N)

set_option maxHeartbeats 1600000 in
/-- **The Markov property for local test functions.** -/
theorem lintegral_state_add_local (hp : p.support.Nonempty) {s : ℝ} (hs : 0 ≤ s) {u : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (η : Config) {L : ℝ} {M : ℝ≥0∞} (hM : M ≠ ∞)
    (F : Config × ℤ → (ι → Config × ℤ) → ℝ≥0∞)
    (mF : Measurable fun q : (Config × ℤ) × (ι → Config × ℤ) => F q.1 q.2)
    (bF : ∀ S T, F S T ≤ M)
    (loc : ∀ S S' T T', AgreeOn L S S' → (∀ i, AgreeOn L (T i) (T' i)) → F S T = F S' T') :
    ∫⁻ ω, F (full p s ω η) (fun i => full p (s + u i) ω η) ∂(clockLaw ℤ) =
      ∫⁻ ω, (∫⁻ ω', F (full p s ω η)
        (fun i => shiftFlux (full p s ω η).2 (full p (u i) ω' (full p s ω η).1))
          ∂(clockLaw ℤ)) ∂(clockLaw ℤ) := by
  have := isProbabilityMeasure_clockLaw ℤ
  have hsu : ∀ i, 0 ≤ s + u i := fun i => add_nonneg hs (hu i)
  have mfull : ∀ u, Measurable fun ω => full p u ω η := fun u =>
    (measurable_full u).comp (measurable_const.prodMk measurable_id)
  have mbox : ∀ (N : ℕ) u, Measurable fun ω => runFinite (exclusion p) ω N u η := fun N u =>
    (measurable_runFinite _ (measurable_rate_exclusion p) N u).comp
      (measurable_const.prodMk measurable_id)
  -- the two kernels
  have mK : ∀ Y : ι → Config → Marks ℤ → Config × ℤ,
      (∀ i, Measurable fun q : Config × Marks ℤ => Y i q.1 q.2) →
      Measurable fun X : Config × ℤ =>
        ∫⁻ ω', F X (fun i => shiftFlux X.2 (Y i X.1 ω')) ∂(clockLaw ℤ) := by
    intro Y mY
    refine Measurable.lintegral_prod_right'
      (f := fun q : (Config × ℤ) × Marks ℤ =>
        F q.1 (fun i => shiftFlux q.1.2 (Y i q.1.1 q.2))) ?_
    have h2 : Measurable fun q : (Config × ℤ) × Marks ℤ =>
        fun i => shiftFlux q.1.2 (Y i q.1.1 q.2) := by
      refine measurable_pi_iff.2 fun i => ?_
      have h1 : Measurable fun q : (Config × ℤ) × Marks ℤ => Y i q.1.1 q.2 :=
        (mY i).comp (measurable_fst.fst.prodMk measurable_snd)
      exact measurable_shiftFlux.comp (measurable_fst.snd.prodMk h1)
    exact mF.comp (measurable_fst.prodMk h2)
  set G : Config × ℤ → ℝ≥0∞ := fun X =>
    ∫⁻ ω', F X (fun i => shiftFlux X.2 (full p (u i) ω' X.1)) ∂(clockLaw ℤ) with hG
  set H : ℕ → Config × ℤ → ℝ≥0∞ := fun K X =>
    ∫⁻ ω', F X (fun i => shiftFlux X.2 (runFinite (exclusion p) ω' K (u i) X.1))
      ∂(clockLaw ℤ) with hH
  have mG : Measurable G :=
    mK (fun i η ω => full p (u i) ω η) (fun i => measurable_full (u i))
  have mH : ∀ K, Measurable (H K) := fun K =>
    mK (fun i η ω => runFinite (exclusion p) ω K (u i) η)
      (fun i => measurable_runFinite _ (measurable_rate_exclusion p) K (u i))
  have bG : ∀ X, G X ≤ M := fun X =>
    (lintegral_mono fun _ => bF _ _).trans (by simp)
  have bH : ∀ K X, H K X ≤ M := fun K X =>
    (lintegral_mono fun _ => bF _ _).trans (by simp)
  obtain ⟨Cs, -, hCs⟩ := measure_state_ne hp hs L
  obtain ⟨Cst, hCst⟩ := measure_state_ne_times hp hsu L
  obtain ⟨Ct, hCt⟩ := measure_state_ne_times hp hu L
  set e : ℝ → ℕ → ℝ≥0∞ := fun C N => M * ENNReal.ofReal (C * Real.exp (-(N : ℝ))) with he
  have e0 : ∀ C, Tendsto (e C) atTop (𝓝 0) := fun C => tendsto_ofReal_exp M hM C
  -- the inner kernels are close, uniformly in the start
  have close : ∀ (K : ℕ) (X : Config × ℤ), G X ≤ H K X + e Ct K ∧ H K X ≤ G X + e Ct K := by
    intro K X
    have mY : Measurable fun ω' => F X (fun i => shiftFlux X.2 (full p (u i) ω' X.1)) :=
      mF.comp (measurable_const.prodMk (measurable_pi_iff.2 fun i =>
        measurable_shiftFlux.comp (measurable_const.prodMk
          ((measurable_full (u i)).comp (measurable_const.prodMk measurable_id)))))
    have mY' : Measurable fun ω' =>
        F X (fun i => shiftFlux X.2 (runFinite (exclusion p) ω' K (u i) X.1)) :=
      mF.comp (measurable_const.prodMk (measurable_pi_iff.2 fun i =>
        measurable_shiftFlux.comp (measurable_const.prodMk
          ((measurable_runFinite _ (measurable_rate_exclusion p) K (u i)).comp
            (measurable_const.prodMk measurable_id)))))
    have eq : ∀ ω' : Marks ℤ, ω' ∉ {ω | ∃ i, ¬ AgreeOn L
          (runFinite (exclusion p) ω K (u i) X.1) (state (exclusion p) ω (u i) X.1)} →
        F X (fun i => shiftFlux X.2 (runFinite (exclusion p) ω' K (u i) X.1)) =
          F X (fun i => shiftFlux X.2 (full p (u i) ω' X.1)) := fun ω' h =>
      loc _ _ _ _ (agreeOn_refl _ _) fun i =>
        agreeOn_shiftFlux (not_not.1 (not_exists.1 h i)) _
    exact ⟨lintegral_le_of_ne (fun _ => bF _ _) mY'
        (ae_of_all _ fun ω' h => (eq ω' h).ge) (hCt X.1 K),
      lintegral_le_of_ne (fun _ => bF _ _) mY
        (ae_of_all _ fun ω' h => (eq ω' h).le) (hCt X.1 K)⟩
  have add : ∀ (g : Marks ℤ → ℝ≥0∞) (c : ℝ≥0∞),
      ∫⁻ ω, (g ω + c) ∂(clockLaw ℤ) = (∫⁻ ω, g ω ∂(clockLaw ℤ)) + c := by
    intro g c
    rw [lintegral_add_right _ measurable_const]
    simp
  have shiftInt : ∀ (f g : Marks ℤ → ℝ≥0∞) (c : ℝ≥0∞), (∀ ω, f ω ≤ g ω + c) →
      ∫⁻ ω, f ω ∂(clockLaw ℤ) ≤ (∫⁻ ω, g ω ∂(clockLaw ℤ)) + c := fun f g c h =>
    (lintegral_mono h).trans (add g c).le
  set A := ∫⁻ ω, F (full p s ω η) (fun i => full p (s + u i) ω η) ∂(clockLaw ℤ) with hA
  set B := ∫⁻ ω, G (full p s ω η) ∂(clockLaw ℤ) with hB
  -- the comparison with the box process `N`, through `H K`
  have main : ∀ K : ℕ, ∃ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) ∧
      ∀ N, A ≤ B + (e Ct K + e Ct K) + err N ∧ B ≤ A + (e Ct K + e Ct K) + err N := by
    intro K
    set L' : ℝ := max L ((K : ℝ) + Bridge.range p) with hL'
    obtain ⟨C', -, hC'⟩ := measure_state_ne hp hs L'
    have local' : ∀ᵐ ω' ∂(clockLaw ℤ), ∀ X X' : Config × ℤ, AgreeOn L' X X' →
        F X (fun i => shiftFlux X.2 (runFinite (exclusion p) ω' K (u i) X.1)) =
          F X' (fun i => shiftFlux X'.2 (runFinite (exclusion p) ω' K (u i) X'.1)) := by
      filter_upwards [ae_all_iff.2 fun i => ae_box_agree hp K (hu i) (L := L')
        (le_max_right _ _)] with ω' h X X' hX
      have near : AgreeOn L X X' :=
        ⟨fun y hy => hX.1 y (hy.trans (le_max_left _ _)), hX.2⟩
      refine loc _ _ _ _ near fun i => ?_
      have far := h i X.1 X'.1 hX.1
      rw [hX.2]
      exact agreeOn_shiftFlux ⟨fun y hy => far.1 y (hy.trans (le_max_left _ _)), far.2⟩ _
    have HL : ∀ X X' : Config × ℤ, AgreeOn L' X X' → H K X = H K X' := fun X X' hX =>
      lintegral_congr_ae (local'.mono fun _ h => h X X' hX)
    refine ⟨fun N => e Cs N + e Cst N + e Ct N + e C' N, ?_, fun N => ?_⟩
    · simpa using (((e0 Cs).add (e0 Cst)).add (e0 Ct)).add (e0 C')
    set Abox := ∫⁻ ω, F (runFinite (exclusion p) ω N s η)
      (fun i => runFinite (exclusion p) ω N (s + u i) η) ∂(clockLaw ℤ) with hAbox
    have box : Abox = ∫⁻ ω, H N (runFinite (exclusion p) ω N s η) ∂(clockLaw ℤ) :=
      lintegral_box_add hp N hs hu η F
    set S : Set (Marks ℤ) :=
      {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N s η) (state (exclusion p) ω s η)} ∪
        {ω | ∃ i, ¬ AgreeOn L (runFinite (exclusion p) ω N (s + u i) η)
          (state (exclusion p) ω (s + u i) η)} with hS
    have mS : clockLaw ℤ S ≤ ENNReal.ofReal (Cs * Real.exp (-(N : ℝ))) +
        ENNReal.ofReal (Cst * Real.exp (-(N : ℝ))) :=
      (measure_union_le _ _).trans (add_le_add (hCs η N) (hCst η N))
    have same : ∀ ω, ω ∉ S → F (runFinite (exclusion p) ω N s η)
        (fun i => runFinite (exclusion p) ω N (s + u i) η) =
          F (full p s ω η) (fun i => full p (s + u i) ω η) := by
      intro ω h
      rw [hS, mem_union, not_or] at h
      exact loc _ _ _ _ (not_not.1 h.1) fun i => not_not.1 (not_exists.1 h.2 i)
    have m1 : Measurable fun ω => F (full p s ω η) (fun i => full p (s + u i) ω η) :=
      mF.comp ((mfull s).prodMk (measurable_pi_iff.2 fun i => mfull (s + u i)))
    have m2 : Measurable fun ω => F (runFinite (exclusion p) ω N s η)
        (fun i => runFinite (exclusion p) ω N (s + u i) η) :=
      mF.comp ((mbox N s).prodMk (measurable_pi_iff.2 fun i => mbox N (s + u i)))
    have a1 : A ≤ Abox + (e Cs N + e Cst N) := by
      have := lintegral_le_of_ne (μ := clockLaw ℤ) (fun ω => bF _ _) m2
        (ae_of_all _ fun ω h => (same ω h).ge) mS
      rwa [mul_add] at this
    have a2 : Abox ≤ A + (e Cs N + e Cst N) := by
      have := lintegral_le_of_ne (μ := clockLaw ℤ) (fun ω => bF _ _) m1
        (ae_of_all _ fun ω h => (same ω h).le) mS
      rwa [mul_add] at this
    -- the box start against the true start
    set S' : Set (Marks ℤ) :=
      {ω | ¬ AgreeOn L' (runFinite (exclusion p) ω N s η) (state (exclusion p) ω s η)} with hS'
    have b1 : ∫⁻ ω, H K (runFinite (exclusion p) ω N s η) ∂(clockLaw ℤ) ≤
        (∫⁻ ω, H K (full p s ω η) ∂(clockLaw ℤ)) + e C' N :=
      lintegral_le_of_ne (fun ω => bH K _) ((mH K).comp (mfull s))
        (ae_of_all _ fun ω h => (HL _ _ (not_not.1 h)).le) (hC' η N)
    have b2 : ∫⁻ ω, H K (full p s ω η) ∂(clockLaw ℤ) ≤
        (∫⁻ ω, H K (runFinite (exclusion p) ω N s η) ∂(clockLaw ℤ)) + e C' N :=
      lintegral_le_of_ne (fun ω => bH K _) ((mH K).comp (mbox N s))
        (ae_of_all _ fun ω h => (HL _ _ (not_not.1 h)).ge) (hC' η N)
    -- between the kernels
    have k1 : Abox ≤ (∫⁻ ω, H K (runFinite (exclusion p) ω N s η) ∂(clockLaw ℤ)) +
        (e Ct K + e Ct N) := by
      rw [box]
      refine shiftInt _ _ _ fun ω => ?_
      rw [← add_assoc]
      exact (close N _).2.trans (add_le_add (close K _).1 le_rfl)
    have k2 : ∫⁻ ω, H K (runFinite (exclusion p) ω N s η) ∂(clockLaw ℤ) ≤
        Abox + (e Ct K + e Ct N) := by
      rw [box, add_comm (e Ct K)]
      refine shiftInt _ _ _ fun ω => ?_
      rw [← add_assoc]
      exact (close K _).2.trans (add_le_add (close N _).1 le_rfl)
    have g1 : ∫⁻ ω, H K (full p s ω η) ∂(clockLaw ℤ) ≤ B + e Ct K :=
      shiftInt _ _ _ fun ω => (close K _).2
    have g2 : B ≤ (∫⁻ ω, H K (full p s ω η) ∂(clockLaw ℤ)) + e Ct K :=
      shiftInt _ _ _ fun ω => (close K _).1
    constructor
    · calc A ≤ Abox + (e Cs N + e Cst N) := a1
        _ ≤ ((B + e Ct K + e C' N) + (e Ct K + e Ct N)) + (e Cs N + e Cst N) := by
          refine add_le_add (k1.trans (add_le_add (b1.trans (add_le_add g1 le_rfl)) le_rfl))
            le_rfl
        _ = B + (e Ct K + e Ct K) + (e Cs N + e Cst N + e Ct N + e C' N) := by ring
    · calc B ≤ (∫⁻ ω, H K (full p s ω η) ∂(clockLaw ℤ)) + e Ct K := g2
        _ ≤ ((A + (e Cs N + e Cst N) + (e Ct K + e Ct N)) + e C' N) + e Ct K := by
          refine add_le_add (b2.trans (add_le_add (k2.trans (add_le_add a2 le_rfl)) le_rfl)) le_rfl
        _ = A + (e Ct K + e Ct K) + (e Cs N + e Cst N + e Ct N + e C' N) := by ring
  have final : ∀ X Y : ℝ≥0∞, (∀ K : ℕ, X ≤ Y + (e Ct K + e Ct K)) → X ≤ Y := by
    intro X Y h
    have t0 : Tendsto (fun K => Y + (e Ct K + e Ct K)) atTop (𝓝 (Y + (0 + 0))) :=
      tendsto_const_nhds.add ((e0 Ct).add (e0 Ct))
    rw [add_zero, add_zero] at t0
    exact ge_of_tendsto' t0 h
  have half : ∀ X Y : ℝ≥0∞, ∀ err : ℕ → ℝ≥0∞, Tendsto err atTop (𝓝 0) →
      (∀ N, X ≤ Y + err N) → X ≤ Y := by
    intro X Y err t h
    have t0 : Tendsto (fun N => Y + err N) atTop (𝓝 (Y + 0)) := tendsto_const_nhds.add t
    rw [add_zero] at t0
    exact ge_of_tendsto' t0 h
  refine le_antisymm (final _ _ fun K => ?_) (final _ _ fun K => ?_)
  · obtain ⟨err, t, h⟩ := main K
    exact half _ _ err t fun N => (h N).1
  · obtain ⟨err, t, h⟩ := main K
    exact half _ _ err t fun N => (h N).2

end FiniteRangeExclusion.Donsker
