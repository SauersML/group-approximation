import GroupApproximation.Dye.CheapStatement
import GroupApproximation.Dye.Walks

/-!
# The cost of a change of the walk

Let `S` follow the walk `w` and let `T` follow the walk `w'`.  They have the same orbits, so
`T z = S ^ a (z) z` with an integer `a z`, the number of steps of `w` from `z` to the next point of
`w'`.  If long jumps are rare, then `φ |a|` has a finite integral (`Walk.exists_cocycle`).  Used in
both directions, this gives a `φ`-integrable orbit equivalence, and the isomorphism is the identity
(`Walk.integrablyOrbitEquivalent`).
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace NoQuantitativeDye

namespace Walk

variable {φ : ℝ≥0 → ℝ≥0} {h : ℕ → ℕ} {w w' : Walk h} {S T : ℤ_[2] ≃ᵐ ℤ_[2]}

/-- The steps of `w'` are *cheap* along `w`: there is a list of lengths `J n` with weights
`1 / 2 ^ e n` and a finite cost, such that a step of `w'` from one block of level `i` to another one
has at most one of these lengths along `w`, and the next place of `w'` is divisible by `2 ^ e n`. -/
def Cheap (φ : ℝ≥0 → ℝ≥0) (w w' : Walk h) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (J e : ι → ℕ),
    ∑' n, ((φ (J n) * (1 / 2) ^ e n : ℝ≥0) : ℝ≥0∞) ≠ ∞ ∧
    ∀ i z z', AgreeFrom (h (i + 1)) z z' → ¬ AgreeFrom (h i) z z' →
      w'.p (i + 1) z' = w'.p (i + 1) z + 1 →
      ∃ n, e n ≤ h (i + 1) ∧ 2 ^ e n ∣ w'.p (i + 1) z + 1 ∧
        ((w.p (i + 1) z' : ℤ) - w.p (i + 1) z).natAbs ≤ J n

theorem exists_cocycle (hφ : Monotone φ) (hS : w.Follows S) (hT : w'.Follows T)
    (hc : Cheap φ w w') :
    ∃ a : ℤ_[2] → ℤ, (∀ᵐ z ∂haar, T z = (S.toEquiv ^ a z) z) ∧
      ∫⁻ z, φ (a z).natAbs ∂haar < ∞ := by
  classical
  obtain ⟨ι, _, J, e, hsum, hjump⟩ := hc
  let a : ℤ_[2] → ℤ := fun z ↦ if h : ∃ n, w.Rel n z (T z) then h.choose else 0
  have ha : ∀ z n, w.Rel n z (T z) → a z = n := by
    intro z n hn
    have hex : ∃ n, w.Rel n z (T z) := ⟨n, hn⟩
    have h1 : a z = hex.choose := dif_pos hex
    rw [h1]
    exact hex.choose_spec.exponent_unique hn
  let B : ι → Set ℤ_[2] := fun n ↦ {z | 2 ^ e n ∣ w'.p (e n) z + 1}
  have hB : ∀ n, MeasurableSet (B n) := fun n ↦
    w'.measurable_p (e n) (MeasurableSet.of_discrete (s := {v : ℕ | 2 ^ e n ∣ v + 1}))
  have hBm : ∀ n, haar (B n) ≤ (((1 / 2) ^ e n : ℝ≥0) : ℝ≥0∞) := by
    intro n
    have h1 := w'.measureReal_dvd_le (i := e n) (e := e n) w'.strictMono_h.le_apply
    rw [← ENNReal.ofReal_coe_nnreal, ← ofReal_measureReal (μ := haar) (s := B n)]
    refine ENNReal.ofReal_le_ofReal (h1.trans_eq ?_)
    push_cast
    rfl
  -- the jump at `z` is bounded by a number of the list
  have key : ∀ᵐ z ∂haar, w.Rel (a z) z (T z) ∧
      (φ (a z).natAbs : ℝ≥0∞) ≤ ∑' n, (B n).indicator (fun _ ↦ (φ (J n) : ℝ≥0∞)) z := by
    filter_upwards [hT.rel] with z hz
    have hex : ∃ i, AgreeFrom (h i) z (T z) := by
      obtain ⟨i, hi⟩ := hz.exists_agree
      exact ⟨i, hi i le_rfl⟩
    obtain ⟨i, hi, hmin⟩ : ∃ i, AgreeFrom (h i) z (T z) ∧ ∀ j < i, ¬ AgreeFrom (h j) z (T z) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
    have h1 : w.Rel (a z) z (T z) := by
      rw [ha z _ (rel_of_agree hi)]
      exact rel_of_agree hi
    refine ⟨h1, ?_⟩
    cases i with
    | zero =>
      rw [w.h_zero] at hi
      have h2 : z = T z := hi.eq_of_pos_eq (by
        have h3 := pos_lt 0 z
        have h4 := pos_lt 0 (T z)
        omega)
      rw [← h2] at hz
      exact absurd hz.eq_zero one_ne_zero
    | succ i =>
      have h2 := hz.at_level hi
      obtain ⟨n, h3, h4, h5⟩ := hjump i z (T z) hi (hmin i (Nat.lt_succ_self i)) (by omega)
      have h6 : z ∈ B n := by
        rcases le_total (i + 1) (e n) with h7 | h7
        · exact (w'.dvd_iff h7 h3 z).2 h4
        · exact (w'.dvd_iff h7 w'.strictMono_h.le_apply z).1 h4
      have h7 : (a z).natAbs ≤ J n := by
        rw [ha z _ (rel_of_agree hi)]
        exact h5
      have h8 : (φ (a z).natAbs : ℝ≥0∞) ≤ (B n).indicator (fun _ ↦ (φ (J n) : ℝ≥0∞)) z := by
        rw [Set.indicator_of_mem h6]
        exact ENNReal.coe_le_coe.2 (hφ (Nat.cast_le.2 h7))
      exact h8.trans (ENNReal.le_tsum n)
  refine ⟨a, ?_, ?_⟩
  · filter_upwards [key, hS.ae_rel_zpow] with z h1 h2
    exact h1.1.unique (h2 (a z))
  · calc ∫⁻ z, φ (a z).natAbs ∂haar
        ≤ ∫⁻ z, ∑' n, (B n).indicator (fun _ ↦ (φ (J n) : ℝ≥0∞)) z ∂haar :=
          lintegral_mono_ae (key.mono fun z hz ↦ hz.2)
      _ = ∑' n, ∫⁻ z, (B n).indicator (fun _ ↦ (φ (J n) : ℝ≥0∞)) z ∂haar :=
          lintegral_tsum fun n ↦ (measurable_const.indicator (hB n)).aemeasurable
      _ = ∑' n, (φ (J n) : ℝ≥0∞) * haar (B n) :=
          tsum_congr fun n ↦ lintegral_indicator_const (hB n) _
      _ ≤ ∑' n, ((φ (J n) * (1 / 2) ^ e n : ℝ≥0) : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun n ↦ ?_
          rw [ENNReal.coe_mul]
          exact mul_le_mul_right (hBm n) _
      _ < ∞ := lt_top_iff_ne_top.2 hsum

/-- **Two transformations whose walks are cheap along each other are `φ`-integrably orbit
equivalent.** -/
theorem integrablyOrbitEquivalent (hφ : Monotone φ) (hS : w.Follows S) (hT : w'.Follows T)
    (h1 : Cheap φ w w') (h2 : Cheap φ w' w) : IntegrablyOrbitEquivalent φ haar S haar T := by
  obtain ⟨a, ha, hIa⟩ := exists_cocycle hφ hS hT h1
  obtain ⟨b, hb, hIb⟩ := exists_cocycle hφ hT hS h2
  exact ⟨id, id, a, b, 1, MeasurePreserving.id _, MeasurePreserving.id _,
    Eventually.of_forall fun _ ↦ rfl, Eventually.of_forall fun _ ↦ rfl, ha, hb, one_pos,
    by simpa only [div_one] using hIa, by simpa only [div_one] using hIb⟩

end Walk

end NoQuantitativeDye
