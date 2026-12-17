import GroupApproximation.NetworkMemory.Hold

/-!
# Which networks can hold a bit for ever

The three propositions of `Statement.lean`, proved.

* `lostAtOnce`: a network that can be cut into small pieces loses everything within `5 / ε` steps.
* `heldForEver`: a network that cannot be cut into small pieces holds a bit for ever.
* `dichotomy`: for a family of graphs of bounded degree, either all of them hold a bit for ever with one
  radius and one `ε`, or for each `ε ≤ 1` and each radius some graph of the family loses everything
  within `5 / ε` steps.
-/

namespace GroupApproximation.NetworkMemory

/-- **Lost at once.**  See `LostAtOnce`. -/
theorem lostAtOnce : LostAtOnce := by
  intro V _ G r B ε hε hε1 hB h
  exact erased_of_cuttable G r B hε hε1 hB h

/-- **Held for ever.**  See `HeldForEver`. -/
theorem heldForEver : HeldForEver := by
  intro V _ G D K η δ hD0 hη hδ hD hG hK
  exact holdsBit_of_not_cuttable G hD0 hη hδ hD hG hK

/-- **The alternative for families.**  See `Dichotomy`. -/
theorem dichotomy : Dichotomy := by
  intro ι V _ G D hD
  -- if no graph of the family can be cut, all hold a bit
  have hold : (∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ i, ¬ Cuttable (G i) η δ) →
      ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, ∀ i, HoldsBit (G i) r ε := by
    rintro ⟨η, δ, hη, hδ, h⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (2 ^ 24 * ((D + 1 : ℕ) : ℝ) ^ 2 / (δ ^ 2 * η))
    exact ⟨η / 128, by positivity, K, fun i => holdsBit_of_not_cuttable (G i) (Nat.succ_pos D) hη hδ
      (fun v => (hD i v).trans (Nat.le_succ D)) (h i) hK⟩
  -- if some graph can be cut for all `η` and `δ`, some graph erases everything for all `ε` and `r`
  have lost : (∀ η δ : ℝ, 0 < η → 0 < δ → ∃ i, Cuttable (G i) η δ) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ r : ℕ, ∃ i, Erased (G i) r ε (5 / ε) := by
    intro h ε hε hε1 r
    have hB : (0 : ℝ) < ((D + 1) ^ r : ℕ) := by exact_mod_cast Nat.pow_pos (Nat.succ_pos D)
    obtain ⟨i, hi⟩ := h (ε / 2) (ε / (2 * ((D + 1) ^ r : ℕ))) (by positivity) (by positivity)
    exact ⟨i, erased_of_cuttable (G i) r ((D + 1) ^ r) hε hε1 (ncard_ball_le (hD i) r) hi⟩
  -- both cannot happen
  have excl : (∃ ε : ℝ, 0 < ε ∧ ∃ r : ℕ, ∀ i, HoldsBit (G i) r ε) →
      ¬ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ r : ℕ, ∃ i, Erased (G i) r ε (5 / ε) := by
    rintro ⟨ε, hε, r, h⟩ h'
    obtain ⟨i, hi⟩ := h' (min ε 1) (lt_min hε one_pos) (min_le_right _ _) r
    exact not_holdsBit_of_erased hi ((h i).mono (min_le_left _ _))
  -- the two conditions on the family are the negations of each other
  have hcut : (¬ ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ∀ i, ¬ Cuttable (G i) η δ) →
      ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ i, Cuttable (G i) η δ := by
    intro h η δ hη hδ
    by_contra hno
    exact h ⟨η, δ, hη, hδ, fun i hi => hno ⟨i, hi⟩⟩
  refine ⟨⟨fun h => ?_, hold⟩, ⟨fun h => ?_, lost⟩⟩
  · by_contra hno
    exact excl h (lost (hcut hno))
  · exact hcut fun h' => excl (hold h') h

end GroupApproximation.NetworkMemory
