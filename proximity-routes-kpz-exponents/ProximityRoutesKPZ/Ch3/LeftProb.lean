/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Ch3.LeftFace
public import ProximityRoutesKPZ.Ch2.Prop33
public import ProximityRoutesKPZ.Prop81

/-!
# Chapter 3, §4: contacts near the left face are rare

A cell near the left face and far from the source has a contact only if the conclusion of Lemma 5.1
of chapter 2 fails, and this has a stretched exponentially small probability.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Metric Filter Real
open ProximityRoutesKPZ.Irregular ProximityRoutesKPZ.Cells ProximityRoutesKPZ.Fence
open ProximityRoutesKPZ.Cut ProximityRoutesKPZ.Law
open scoped ENNReal

namespace ProximityRoutesKPZ
namespace Ch3

open Explore PoissonContent

/-- **A contact near the left face, far from the source, is rare.** -/
theorem exists_left_bound (E : Set ℂ → ℂ → ℂ → Prop) (hE : IsNetworkRule E) :
    ∃ μ : ℝ, 1 < μ ∧ ∀ K : ℝ, 1 ≤ K → ∃ C c R1 : ℝ, 0 < C ∧ 0 < c ∧
      ∀ R0 : ℝ, R1 ≤ R0 → ∀ (N : ℕ) (a b : ℤ) (t : ℝ) (L : ℕ) (q : ℤ × ℤ) (D : ℝ), 0 ≤ D →
        1000 * K ≤ sa L → 0 ≤ q.1 → q.1 < N → (xc q).re ≤ D →
        (sa L ^ 7) ^ 6 + 2 * gap L + 1 ≤ √R0 →
        R0 + 2 * D + 3 * sa L ^ 7 < dist (xc q) (edge a) →
        P0 {w | Reg (Law.glue w) L q ∧
            Contact (mapOf E N μ K (Law.glue w)) (pair a b t) (xc q) (sa L ^ 7) ((sa L ^ 7) ^ 6)}
          ≤ ENNReal.ofReal (C * exp (-c * R0 ^ (1 / 60 : ℝ))) := by
  obtain ⟨μ, μ1, ratio⟩ := Ch2.exists_ratio.{0} E hE (1 / 3) (by norm_num) le_rfl
  refine ⟨μ, μ1, fun K K1 => ?_⟩
  have hr := (ratio Contents P0 Law.glue isPoisson0).2
  obtain ⟨C, c, R1, C0, c0, h⟩ := Ch2.exists_directions.{0} E hE (1 / 3) (by norm_num) le_rfl μ
    μ1.le K K1 Contents P0 Law.glue isPoisson0 hr
  refine ⟨C, c, R1, C0, c0, fun R0 hR N a b t L q D D0 price q0 qN left tolerance far => ?_⟩
  have valid : Valid ⟨E, ∅, (N : ℝ), μ, K⟩ := ⟨μ1.le, K1, Nat.cast_nonneg N⟩
  refine le_trans (measure_mono_ae ?_) (h R0 hR N (a : ℝ))
  filter_upwards [ae_typical (N := N) hE valid] with w typ
  rintro ⟨reg, con⟩ dirs
  have qs : xc q ∈ strip (mapOf E N μ K (Law.glue w)) := by
    have r0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q0
    have r1 : (q.1 : ℝ) + 1 ≤ (N : ℝ) := by
      have : q.1 + 1 ≤ (N : ℤ) := qN
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ (q.1 : ℝ) + 1 / 2
      linarith
    · change (q.1 : ℝ) + 1 / 2 ≤ (N : ℝ)
      linarith
  have R : Regular (mapOf E N μ K (Law.glue w)) L q :=
    ⟨valid_mapOf valid _, hE, typ.2.1, fun R => isPoisson0.locallyFinite w R, reg, qs, price⟩
  have k := contact_left R typ.1 (S := pair a b t) (a := (a : ℝ)) rfl rfl D0 con dirs tolerance
    left
  have e : (pair a b t).o₁ = edge a := rfl
  rw [e] at k
  exact absurd k (not_le.2 far)

end Ch3
end ProximityRoutesKPZ
