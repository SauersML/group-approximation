/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Solution
public import KExclusionFlux.KExclusion.Whole.StatementTests

/-!
# Tests of the definitions in the statement

For each definition a case where it says yes and one where it says no, or its value where that is
known.

* `law_quiet`: the probability that there is no attempt in finitely many stretches of time of length
  one is `exp (-1)` for each of them, as it must be for independent attempts at rate one.
* `epoch_once`: the attempts, if each place has at most one, at a given time.
* `wedge_right`, `wedge_left`: the start of the processes `ξ^k`.
* `wedgeRuns_quiet`, `not_wedgeRuns_zero`: without attempts nothing changes, and the function zero
  is not a process `ξ^k`.
* `isShape_unique`: at most one function `g` has (5.2).
* `IsFlux.ends`, `IsFlux.pos`: the flux is zero without particles and with `K` particles at every
  place, and positive in between. So the function zero is not a flux.
* `IsFlux.mean_crossings`: the flux is the mean number of particles that cross a bond in a unit of
  time, in the limit of long times, for every evenly spread start. In
  `KExclusion/Whole/Statement` the process with its particles is defined.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace KExclusionFlux

theorem law_quiet (s : Finset (ℤ × ℕ)) :
    law {ω | ∀ e ∈ s, (ω e).1 = 0} = ENNReal.ofReal (Real.exp (-1)) ^ s.card :=
  KExclusion.Whole.law_silent s

theorem epoch_once {A : ℤ → Prop} {τ : ℤ → ℝ≥0} {i : ℤ} {t : ℝ≥0} :
    Epoch (KExclusion.Whole.once A τ) i t ↔ A i ∧ t = τ i :=
  KExclusion.Whole.ringsAt_once

theorem wedge_right (K : ℕ) {i : ℤ} (hi : 0 ≤ i) : wedge K i = 0 :=
  if_pos hi

theorem wedge_left (K : ℕ) {i : ℤ} (hi : i < 0) : wedge K i = -(K * i) :=
  if_neg (not_le.2 hi)

/-- No attempts at all. -/
def quiet : Clocks :=
  fun _ ↦ ⟨0, fun k ↦ k.elim0⟩

theorem not_epoch_quiet (i : ℤ) (t : ℝ≥0) : ¬ Epoch quiet i t := by
  rintro ⟨n, k, -⟩
  exact Fin.elim0 k

theorem wedgeRuns_quiet (K : ℕ) (k : ℤ) : WedgeRuns K k quiet fun _ ↦ wedge K where
  start _ := rfl
  still _ _ _ _ _ := rfl
  jump i t h := absurd h (not_epoch_quiet (i + k) t)

theorem not_wedgeRuns_zero {K : ℕ} (hK : 1 ≤ K) (k : ℤ) (ω : Clocks) :
    ¬ WedgeRuns K k ω fun _ _ ↦ 0 := by
  intro h
  have h1 : (0 : ℤ) = wedge K (-1) := h.start (-1)
  rw [wedge_left K (by norm_num)] at h1
  have h2 : (1 : ℤ) ≤ K := by exact_mod_cast hK
  linarith

theorem isShape_unique {K : ℕ} {g g' : ℝ → ℝ} (hK : 1 ≤ K) (h : IsShape K g) (h' : IsShape K g') :
    g = g' := by
  obtain ⟨-, g₀, -, h1, -⟩ := KExclusion.Whole.sameFlux K hK
  exact (h1 g ((isShape_iff K g).1 h)).trans (h1 g' ((isShape_iff K g').1 h')).symm

variable {K : ℕ} {f : ℝ → ℝ}

theorem IsFlux.ends (hf : IsFlux K f) (hK : 1 ≤ K) : f 0 = 0 ∧ f K = 0 := by
  have h := (isFlux_iff K f).1 hf
  have h0 : (0 : ℝ) ≤ K := K.cast_nonneg
  exact ⟨(h.eq_flux hK (left_mem_Icc.2 h0)).trans (KExclusion.Whole.flux_zero K),
    (h.eq_flux hK (right_mem_Icc.2 h0)).trans (KExclusion.Whole.flux_full K)⟩

theorem IsFlux.pos (hf : IsFlux K f) (hK : 1 ≤ K) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < K) : 0 < f ρ := by
  rw [((isFlux_iff K f).1 hf).eq_flux hK ⟨h0.le, h1.le⟩]
  exact KExclusion.Whole.flux_pos h0 h1

theorem IsFlux.mean_crossings (hf : IsFlux K f) (hK : 1 ≤ K) {ρ : ℝ} {η : ℤ → ℕ}
    (hη : ∀ i, η i ≤ K) (he : KExclusion.Whole.Evenly ρ η) :
    Tendsto (KExclusion.Whole.rateUpTo K η) atTop (𝓝 (f ρ)) :=
  ((isFlux_iff K f).1 hf).tendsto_rateUpTo hK hη he

end KExclusionFlux
