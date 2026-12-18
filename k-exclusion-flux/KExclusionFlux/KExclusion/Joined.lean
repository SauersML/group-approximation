/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.NearlyShort
public import KExclusionFlux.KExclusion.Price.Around
public import KExclusionFlux.KExclusion.Price.CountContacts
public import KExclusionFlux.KExclusion.Price.FlatEnd
public import KExclusionFlux.KExclusion.Price.Last
public import KExclusionFlux.KExclusion.Price.Merge
public import KExclusionFlux.KExclusion.Price.Mirror
public import KExclusionFlux.KExclusion.Price.RowsGrow
public import KExclusionFlux.KExclusion.Price.Serving
public import KExclusionFlux.KExclusion.Reduce

/-!
# At a corner of the flux, two families of ways meet at a typical place

Suppose that the flux of K-exclusion has no derivative at a density `p` between `0` and `K`.  This
file puts together what is known then about the best ways from two places to a flat end:

* `servesInside_of_corner`: in some direction inside the cone small savings are cheap;
* `fewContacts_of_corner`: the two families have few contacts;
* `typicalMeeting_of_corner`: they meet early, and at a typical place.

`statement_of_gain`: the whole statement about the flux follows if one more thing is true, which is
a hypothesis here: if two families of ways meet at a typical place, then the variance grows with
the distance (`VarianceGrows`).  That prices of ways don't have a cone of directions with one price
is `noCone`.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace KExclusionFlux.KExclusion

namespace Price

variable {K : ℕ} {p : ℝ}

theorem servesInside_of_corner (hp : p ∈ Ioo 0 (K : ℝ))
    (h : ¬ DifferentiableAt ℝ (speed K) p) : ServesInside K p := by
  have hf := shape_speed K
  have hlt : coneLo (speed K) p < coneHi (speed K) K p :=
    (coneLo_le_coneHi hf hp).lt_of_ne fun h1 ↦ h (hasDerivAt_of_eq hf hp h1).differentiableAt
  obtain ⟨v, hv, hserve⟩ := (heightsArePrices hp.1.le hp.2.le).exists_serves_of_corner hp hlt
  intro M b₀ hM hb₀
  obtain ⟨x, β, ρ, θ, h₁, hx, hβ, hβb, hρ, hθ, -, hS⟩ := hserve M b₀ hM hb₀
  exact ⟨v, x, β, ρ, θ, h₁, hv.1, hv.2, hx, hβ, hβb, hρ, hθ, hS⟩

/-- **At a corner of the flux two families of ways have few contacts.** -/
theorem fewContacts_of_corner (hp : p ∈ Ioo 0 (K : ℝ))
    (h : ¬ DifferentiableAt ℝ (speed K) p) : FewContacts K p :=
  ((heightsArePrices hp.1.le hp.2.le).nearlyLast hp (cheapStarts_nat K hp.1 hp.2)
    (servesInside_of_corner hp h)).fewContacts hp.1 hp.2

/-- **At a corner of the flux two families of ways meet at a typical place.** -/
theorem typicalMeeting_of_corner (hp : p ∈ Ioo 0 (K : ℝ))
    (h : ¬ DifferentiableAt ℝ (speed K) p) : TypicalMeeting K p := by
  have H := heightsArePrices hp.1.le hp.2.le
  have hM := flatMoments K hp.1.le hp.2.le
  exact H.typicalMeeting hp.1 hp.2 hM (earlyMeeting K hp.1 hp.2 hM) (fewContacts_of_corner hp h)
    (H.typicalPrices hp)

end Price

open Price

/-- **The statement about the flux follows from the gain.** -/
theorem statement_of_gain
    (hG : ∀ (K : ℕ) (p : ℝ), p ∈ Ioo 0 (K : ℝ) → TypicalMeeting K p → VarianceGrows K p) :
    Whole.Statement := by
  refine statement_of (fun K p hp h ↦ ?_) noCone
  have hp' : (K : ℝ) - p ∈ Ioo 0 (K : ℝ) := ⟨sub_pos.2 hp.2, sub_lt_self _ hp.1⟩
  exact (hG K _ hp' (typicalMeeting_of_corner hp' (not_differentiableAt_mirror hp h))).roughRows
    hp.1.le hp.2.le

end KExclusionFlux.KExclusion
