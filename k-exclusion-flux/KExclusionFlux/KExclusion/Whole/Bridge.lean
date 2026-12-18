/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import KExclusionFlux.KExclusion.Main
public import KExclusionFlux.KExclusion.Whole.Statement

/-!
# The flux of K-exclusion: from particles that move to the left to particles that move to the right

In `KExclusion/Statement` the particles move to the left, in `KExclusion/Whole/Statement` to the
right, as in the paper by T. Seppäläinen that is quoted there.  The mirror image that takes the place
`i` to `1 - i` turns one process into the other.  It takes the bond `i`, between `i` and `i + 1`, to
the bond `-i`.  So the bond `0` stays where it is, and for every reading of the clocks the same
number of particles crosses it (`crossed_eq`).  The clocks are independent with the same law, so
their law does not change when the bonds are renamed (`measurePreserving_mirror`).

* `pathsExist` and `fluxIsLimit`: the first two parts of the statement.
* `flux_eq`: on `[0, K]` the two fluxes are the same function.
* `strictConcaveOn_flux`: so the flux of the statement is strictly concave.
* `statement_iff`: what is left of the statement is that the flux of `KExclusion/Statement` has a
  continuous derivative on `[0, K]`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace KExclusionFlux.KExclusion.Whole

variable {K : ℕ} {η : ℤ → ℕ} {ω : Clocks} {ρ : ℝ}

/-! ### The mirror image -/

/-- The clocks after the mirror image: the bond `i` shows what the bond `-i` showed. -/
def mirror (ω : Clocks) : Clocks :=
  fun e ↦ ω (-e.1, e.2)

/-- The start after the mirror image. -/
def turned (η : ℤ → ℕ) (i : ℤ) : ℕ :=
  η (1 - i)

/-- The numbers of crossings after the mirror image. -/
def turnedRun (c : ℝ≥0 → ℤ → ℕ) (t : ℝ≥0) (i : ℤ) : ℕ :=
  c t (-i)

theorem turnedRun_turnedRun (c : ℝ≥0 → ℤ → ℕ) : turnedRun (turnedRun c) = c :=
  funext fun t ↦ funext fun i ↦ congrArg (c t) (neg_neg i)

theorem load_turned (η c : ℤ → ℕ) (i : ℤ) :
    KExclusion.load (turned η) (fun j ↦ c (-j)) i = load η c (1 - i) := by
  have h1 : 1 - i - 1 = -i := by ring
  have h2 : -(i - 1) = 1 - i := by ring
  change (η (1 - i) : ℤ) + c (-i) - c (-(i - 1)) = η (1 - i) + c (1 - i - 1) - c (1 - i)
  rw [h1, h2]

theorem canMove_turned (K : ℕ) (η c : ℤ → ℕ) (i : ℤ) :
    KExclusion.CanMove K (turned η) (fun j ↦ c (-j)) i ↔ CanMove K η c (-i) := by
  have h1 : 1 - (i + 1) = -i := by ring
  have h2 : 1 - i = -i + 1 := by ring
  unfold KExclusion.CanMove CanMove
  rw [load_turned, load_turned, h1, h2]

open Classical in
/-- The mirror image of a course of events is a course of events. -/
theorem Runs.mirror {c : ℝ≥0 → ℤ → ℕ} (h : Runs K η ω c) :
    KExclusion.Runs K (turned η) (mirror ω) (turnedRun c) where
  start i := h.start (-i)
  still i s t hst hr := h.still (-i) s t hst hr
  ring i t hr := (h.ring (-i) t hr).mono fun s hs ↦
    hs.trans (if_congr (canMove_turned K η (c s) i).symm rfl rfl)

open Classical in
/-- A course of events whose mirror image is one. -/
theorem Runs.of_mirror {c : ℝ≥0 → ℤ → ℕ}
    (h : KExclusion.Runs K (turned η) (Whole.mirror ω) (turnedRun c)) : Runs K η ω c where
  start i := by
    have h1 : c 0 (- -i) = 0 := h.start (-i)
    rwa [neg_neg] at h1
  still i s t hst hr := by
    have h1 : c t (- -i) = c s (- -i) := h.still (-i) s t hst fun r h2 h3 h4 ↦ hr r h2 h3 (by
      have h5 : RingsAt ω (- -i) r := h4
      rwa [neg_neg] at h5)
    rwa [neg_neg] at h1
  ring i t hr := by
    have h1 : RingsAt ω (- -i) t := by rwa [neg_neg]
    refine (h.ring (-i) t h1).mono fun s hs ↦ ?_
    have h2 : c t (- -i) = if CanMove K η (c s) (- -i) then c s (- -i) + 1 else c s (- -i) :=
      hs.trans (if_congr (canMove_turned K η (c s) (-i)) rfl rfl)
    rwa [neg_neg] at h2

theorem existsUnique_mirror :
    (∃! c, KExclusion.Runs K (turned η) (mirror ω) c) ↔ ∃! c, Runs K η ω c := by
  constructor
  · rintro ⟨c, hc, hu⟩
    refine ⟨turnedRun c, Runs.of_mirror ?_, fun c' h ↦ ?_⟩
    · rw [turnedRun_turnedRun]
      exact hc
    · rw [← hu _ h.mirror, turnedRun_turnedRun]
  · rintro ⟨c, hc, hu⟩
    refine ⟨turnedRun c, hc.mirror, fun c' h ↦ ?_⟩
    have h1 : turnedRun c' = c := hu _ (Runs.of_mirror (by
      rw [turnedRun_turnedRun]
      exact h))
    rw [← h1, turnedRun_turnedRun]

/-- **The same number of particles crosses the bond `0`.** -/
theorem crossed_eq (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) (ω : Clocks) :
    crossed K η T ω = KExclusion.crossed K (turned η) T (mirror ω) := by
  unfold crossed KExclusion.crossed
  by_cases h : ∃! c, Runs K η ω c
  · have h' := existsUnique_mirror.2 h
    have e : h'.choose = turnedRun h.choose :=
      h'.unique h'.choose_spec.1 (Runs.mirror h.choose_spec.1)
    rw [dif_pos h, dif_pos h', e]
    exact congrArg (h.choose T) neg_zero.symm
  · rw [dif_neg h, dif_neg fun h' ↦ h (existsUnique_mirror.1 h')]

/-! ### The law of the clocks -/

/-- The two statements speak about the same clocks. -/
theorem law_eq : law = KExclusion.law :=
  rfl

theorem measurable_mirror : Measurable mirror :=
  measurable_pi_lambda _ fun e ↦ measurable_pi_apply (-e.1, e.2)

theorem mirror_mirror : Function.Involutive mirror := fun ω ↦ funext fun e ↦ by
  change ω (- -e.1, e.2) = ω e
  rw [neg_neg]

theorem measurableEmbedding_mirror : MeasurableEmbedding mirror :=
  (MeasurableEquiv.ofInvolutive mirror mirror_mirror measurable_mirror).measurableEmbedding

/-- **The law of the clocks stays the same when the bonds are renamed.** -/
theorem measurePreserving_mirror : MeasurePreserving mirror law KExclusion.law := by
  refine ⟨measurable_mirror, ?_⟩
  have inj : Function.Injective fun e : ℤ × ℕ ↦ (-e.1, e.2) := fun e e' h ↦
    Prod.ext (neg_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  exact Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ : ℤ × ℕ ↦ Reading)
    (P := fun e : ℤ × ℕ ↦
      Growth.Line.poissonClock (volume.restrict (Ioc (e.2 : ℝ) (e.2 + 1)))) inj

/-! ### The means -/

/-- The mirror image of an evenly spread start is evenly spread. -/
theorem Evenly.turned (he : Evenly ρ η) : KExclusion.Evenly ρ (turned η) := by
  obtain ⟨D, hD⟩ := he
  refine ⟨D, fun i k ↦ ?_⟩
  have e : ∑ j ∈ Finset.range k, (Whole.turned η (i + j) : ℝ) =
      ∑ j ∈ Finset.range k, (η (2 - i - k + j) : ℝ) := by
    refine Eq.trans ?_ (Finset.sum_range_reflect (fun j : ℕ ↦ (η (2 - i - k + j) : ℝ)) k)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : 1 - (i + (j : ℤ)) = 2 - i - k + ((k - 1 - j : ℕ) : ℤ) := by
      have h2 := Finset.mem_range.1 hj
      omega
    exact congrArg (fun x : ℤ ↦ (η x : ℝ)) h1
  rw [e]
  exact hD (2 - i - k) k

theorem rateUpTo_eq (K : ℕ) (η : ℤ → ℕ) (T : ℝ≥0) :
    rateUpTo K η T = KExclusion.rateUpTo K (turned η) T := by
  have h1 : ∫ ω, (crossed K η T ω : ℝ) ∂law =
      ∫ ω, (KExclusion.crossed K (turned η) T ω : ℝ) ∂KExclusion.law :=
    (integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg Nat.cast (crossed_eq K η T ω))).trans
      (measurePreserving_mirror.integral_comp measurableEmbedding_mirror
        fun ω ↦ (KExclusion.crossed K (turned η) T ω : ℝ))
  exact congrArg (· / (T : ℝ)) h1

/-- For every evenly spread start the mean number of crossings in a unit of time converges to the
flux of `KExclusion/Statement`. -/
theorem tendsto_rateUpTo (hη : ∀ i, η i ≤ K) (he : Evenly ρ η) :
    Tendsto (rateUpTo K η) atTop (𝓝 (KExclusion.flux K ρ)) := by
  rw [show rateUpTo K η = KExclusion.rateUpTo K (turned η) from funext (rateUpTo_eq K η)]
  exact (KExclusion.fluxIsLimit K ρ (turned η) (fun i ↦ hη (1 - i)) he.turned).2

/-- **On `[0, K]` the two fluxes are the same function.** -/
theorem flux_eq (h0 : 0 ≤ ρ) (hρ : ρ ≤ K) : flux K ρ = KExclusion.flux K ρ :=
  (tendsto_rateUpTo (evenStart_le h0 hρ) (evenly_evenStart h0)).limUnder_eq

/-! ### The parts of the statement -/

/-- **Almost surely the clocks and the start determine what happens.** -/
theorem pathsExist : PathsExist := fun K η hη ↦
  (measurePreserving_mirror.quasiMeasurePreserving.ae
    (KExclusion.pathsExist K (turned η) fun i ↦ hη (1 - i))).mono fun _ h ↦ existsUnique_mirror.1 h

/-- **The flux exists as a limit, and it depends on the density only.** -/
theorem fluxIsLimit : FluxIsLimit := by
  intro K ρ η hη he
  obtain ⟨h0, hρ⟩ := KExclusion.Evenly.density_mem (K := K) (η := η) (ρ := ρ) he hη
  refine ⟨fun T ↦ ?_, ?_⟩
  · have h1 := (measurePreserving_mirror.integrable_comp_emb measurableEmbedding_mirror).2
      ((KExclusion.fluxIsLimit K ρ (turned η) (fun i ↦ hη (1 - i)) he.turned).1 T)
    exact h1.congr (Eventually.of_forall fun ω ↦ congrArg Nat.cast (crossed_eq K η T ω).symm)
  · rw [flux_eq h0 hρ]
    exact tendsto_rateUpTo hη he

/-- **The flux is strictly concave on `[0, K]`.** -/
theorem strictConcaveOn_flux (hK : 1 ≤ K) : StrictConcaveOn ℝ (Icc (0 : ℝ) K) (flux K) :=
  (fluxStrictlyConcave K hK).congr fun _ h ↦ (flux_eq h.1 h.2).symm

theorem contDiffOn_flux_iff :
    ContDiffOn ℝ 1 (flux K) (Icc (0 : ℝ) K) ↔
      ContDiffOn ℝ 1 (KExclusion.flux K) (Icc (0 : ℝ) K) :=
  contDiffOn_congr fun _ h ↦ flux_eq h.1 h.2

/-- **What is left of the statement** is the continuous derivative of the flux of
`KExclusion/Statement`. -/
theorem statement_iff :
    Statement ↔ ∀ K : ℕ, 1 ≤ K → ContDiffOn ℝ 1 (KExclusion.flux K) (Icc (0 : ℝ) K) :=
  ⟨fun h K hK ↦ contDiffOn_flux_iff.1 (h.2.2 K hK).2, fun h ↦
    ⟨pathsExist, fluxIsLimit, fun K hK ↦ ⟨strictConcaveOn_flux hK, contDiffOn_flux_iff.2 (h K hK)⟩⟩⟩

end KExclusionFlux.KExclusion.Whole
