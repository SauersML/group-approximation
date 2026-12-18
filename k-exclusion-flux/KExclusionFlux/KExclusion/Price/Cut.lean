/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Contact

/-!
# Few contacts, cut in two

`LastContact`: the time `k` is a contact with some whole allowance `j ≤ J`, and from `k + R` on
there is no contact with this allowance.

`NearlyLast` is a statement on one time, one place and one handicap: a contact with the allowance
`h` is at most `L ^ ε * exp (b * h)` times as likely as a last contact, up to a term that is smaller
than all others that matter.  For each allowance at most `R` times are last contacts, so this gives
`FewContacts` by counting.

Statements only.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- For some whole number `j ≤ J` the time `k` is a contact with the allowance `j`, and no time from
`k + R` on and before `T₀` is one. -/
def LastContact (K p : ℝ) (ω : Blocks) (l : ℤ) (c : ℝ) (N T₀ J R k : ℕ) : Prop :=
  ∃ j : ℕ, j ≤ J ∧ Contact K p ω l c N j k ∧
    ∀ k', k + R ≤ k' → k' < T₀ → ¬ Contact K p ω l c N j k'

/-- **A contact is nearly a last contact,** for every place `z` of the border. -/
def NearlyLast (K p : ℝ) : Prop :=
  ∀ (A : ℕ) (b ε B : ℝ), 1 ≤ A → 0 < b → 0 < ε → ∃ h₁ : ℝ, ∀ᶠ L : ℕ in atTop, ∀ l : ℕ, l ≤ L →
    ∀ N : ℕ, 2 * L ^ A ≤ N → ∀ h : ℝ, h₁ ≤ h → h ≤ B * Real.log L →
      ∃ J R : ℕ, (J : ℝ) ≤ (L : ℝ) ^ ε ∧ (R : ℝ) ≤ (L : ℝ) ^ ε ∧
        ∀ (c : ℝ) (k : ℕ) (z : ℤ), k < L ^ A →
          blockLaw {ω | IsBorder K p ω l c k z ∧ Contact K p ω l c N h k} ≤
            ENNReal.ofReal ((L : ℝ) ^ ε * Real.exp (b * h)) *
                blockLaw {ω | IsBorder K p ω l c k z ∧ LastContact K p ω l c N (L ^ A) J R k} +
              ENNReal.ofReal (1 / (L : ℝ) ^ (A + 1)) * blockLaw {ω | IsBorder K p ω l c k z}

end KExclusionFlux.KExclusion.Price
