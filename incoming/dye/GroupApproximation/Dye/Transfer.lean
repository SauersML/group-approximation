import GroupApproximation.Dye.Bad

/-!
# Pairs of points: from one level to the next

Let `w` be divisible by a high power of `2`, so that `x` and `x + w` always have the same position
in their tiles.  `Agree i w` is the set of all `x` such that `x` and `x + w` have the same type of
level `i`.  The main step of the proof is

`haar (Agree i w) ≤ haar (Agree (i + 1) w) + small`     (`measureReal_agree_le`).

Suppose that `x` has the type `k` at level `i + 1`, and `x + w` has a larger type.  Look at the two
tiles whose size lies between the runs of the type `k` and the runs of all later types.  Outside the
bad sets there is only one type of level `i` along the tile of `x + w`, and along the tile of `x`
no type of level `i` fills more than twice its share.  So the two types of level `i` agree at few
positions.
-/

open Filter Finset MeasureTheory
open scoped NNReal

namespace NoQuantitativeDye

namespace Link

variable {R : ℕ → ℕ} {φ : ℝ≥0 → ℝ≥0} {M : TypeModel R} (E : Link φ M)

/-- The union of the bad sets for the step from level `i` to level `i + 1`.  Here `2 ^ U t` is the
size of tiles that belongs to the run number `t`. -/
def Bad (U : ℕ → ℕ) (i : ℕ) : Set ℤ_[2] :=
  E.Mixed (U (2 ^ (i + 1 + 1) - 1)) (i + 1) (2 ^ (i + 1 + 1) - 1) ∪
    ⋃ k ∈ range (2 ^ (i + 1)),
      (E.Mixed (U (2 ^ (i + 1) + k)) i (2 ^ (i + 1) + k) ∪ E.Crowded (U (2 ^ (i + 1) + k)) i k)

theorem measurableSet_bad (U : ℕ → ℕ) (i : ℕ) : MeasurableSet (E.Bad U i) :=
  (E.measurableSet_mixed _ _ _).union (Finset.measurableSet_biUnion _ fun _ _ ↦
    (E.measurableSet_mixed _ _ _).union (E.measurableSet_crowded _ _ _))

/-- `x` and `x + w` have the same type of level `i`. -/
def Agree (i : ℕ) (w : ℤ_[2]) : Set ℤ_[2] :=
  {x | E.L i x = E.L i (x + w)}

/-- They have the same type of level `i`, and `x` has the smaller type of level `i + 1`. -/
def AgreeBelow (i : ℕ) (w : ℤ_[2]) : Set ℤ_[2] :=
  {x | E.L i x = E.L i (x + w) ∧ E.L (i + 1) x < E.L (i + 1) (x + w)}

theorem measurable_L_add (i : ℕ) (w : ℤ_[2]) : Measurable fun x ↦ E.L i (x + w) :=
  (E.measurable_L i).comp (measurePreserving_add w).measurable

theorem measurableSet_agreeBelow (i : ℕ) (w : ℤ_[2]) : MeasurableSet (E.AgreeBelow i w) :=
  (measurableSet_eq_fun (E.measurable_L i) (E.measurable_L_add i w)).inter
    (measurableSet_lt (E.measurable_L (i + 1)) (E.measurable_L_add (i + 1) w))

/-- What is left of `AgreeBelow` outside the bad sets, for the type `k` of level `i + 1` and the
tiles of size `2 ^ u`. -/
def Core (u i k : ℕ) (w : ℤ_[2]) : Set ℤ_[2] :=
  {x | (∀ q < 2 ^ u, E.L (i + 1) (base u x + (q : ℕ)) = k) ∧
    (∀ q < 2 ^ u, E.L i (base u x + (q : ℕ) + w) = E.L i (x + w)) ∧
    x ∉ E.Crowded u i k ∧ E.L i x = E.L i (x + w)}

theorem measurableSet_core (u i k : ℕ) (w : ℤ_[2]) : MeasurableSet (E.Core u i k w) := by
  refine MeasurableSet.inter (measurableSet_forall_lt _ fun q ↦
    measurableSet_discrete (E.measurable_L_base u (i + 1) q) fun a ↦ a = k)
    (MeasurableSet.inter (measurableSet_forall_lt _ fun q ↦ ?_)
      ((E.measurableSet_crowded u i k).compl.inter
        (measurableSet_eq_fun (E.measurable_L i) (E.measurable_L_add i w))))
  exact measurableSet_eq_fun ((E.measurable_L i).comp
    (((measurable_base u).add_const (q : ℤ_[2])).add_const w)) (E.measurable_L_add i w)

theorem measureReal_core_le (u i k : ℕ) (w : ℤ_[2]) :
    haar.real (E.Core u i k w) ≤ 2 * (1 / 2) ^ i * haar.real (E.L (i + 1) ⁻¹' {k}) := by
  refine haar_le_of_tiles u (E.measurableSet_core u i k w)
    (E.measurable_L (i + 1) (measurableSet_singleton k)) (by positivity)
    (Eventually.of_forall fun z hz0 ↦ ?_)
  by_cases h : ∃ q < 2 ^ u, z + ((q : ℕ) : ℤ_[2]) ∈ E.Core u i k w
  · obtain ⟨q₀, hq₀, h1, h2, h3, -⟩ := h
    have hb := base_add_of_base hz0 hq₀
    rw [hb] at h1 h2
    have hG : cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.L (i + 1) ⁻¹' {k}) = 2 ^ u :=
      cnt_of_forall h1
    have hle : 2 ^ i * cnt (2 ^ u) (fun q ↦ E.L i (z + (q : ℕ)) = E.L i (z + (q₀ : ℕ) + w)) ≤
        2 * 2 ^ u := by
      by_contra hcon
      refine h3 ⟨?_, E.L i (z + (q₀ : ℕ) + w), E.L_lt i _, ?_⟩
      · rw [hb]
        exact h1
      · rw [hb]
        exact not_le.1 hcon
    have hmono : cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Core u i k w) ≤
        cnt (2 ^ u) fun q ↦ E.L i (z + (q : ℕ)) = E.L i (z + (q₀ : ℕ) + w) :=
      cnt_mono fun q hq hmem ↦ hmem.2.2.2.trans (h2 q hq)
    have h4 : 2 ^ i * cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Core u i k w) ≤ 2 * 2 ^ u :=
      (Nat.mul_le_mul_left _ hmono).trans hle
    have h5 : (2 : ℝ) ^ i * cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Core u i k w) ≤
        2 * 2 ^ u := by exact_mod_cast h4
    rw [hG]
    push_cast
    have h6 : (0 : ℝ) < 2 ^ i := by positivity
    calc (cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Core u i k w) : ℝ)
        ≤ 2 * 2 ^ u / 2 ^ i := by
          rw [le_div_iff₀ h6, mul_comm]
          exact h5
      _ = 2 * (1 / 2) ^ i * 2 ^ u := by
          rw [div_pow, one_pow]
          ring
  · have h1 : cnt (2 ^ u) (fun q ↦ z + (q : ℤ_[2]) ∈ E.Core u i k w) = 0 :=
      cnt_of_forall_not fun q hq hmem ↦ h ⟨q, hq, hmem⟩
    rw [h1, Nat.cast_zero]
    positivity

theorem measureReal_agreeBelow_le {U : ℕ → ℕ} (hU : Monotone U) {i n : ℕ}
    (hn : U (2 ^ (i + 1 + 1) - 1) ≤ n) {w : ℤ_[2]} (hw : pos n w = 0) :
    haar.real (E.AgreeBelow i w) ≤ 2 * haar.real (E.Bad U i) + 2 * (1 / 2) ^ i := by
  have hpow : 2 ^ (i + 1 + 1) = 2 * 2 ^ (i + 1) := by ring
  have hsub : E.AgreeBelow i w ⊆ (E.Bad U i ∪ (fun x ↦ x + w) ⁻¹' E.Bad U i) ∪
      ⋃ k ∈ range (2 ^ (i + 1)), E.Core (U (2 ^ (i + 1) + k)) i k w := by
    intro x hx
    by_cases hx1 : x ∈ E.Bad U i
    · exact Or.inl (Or.inl hx1)
    by_cases hx2 : x + w ∈ E.Bad U i
    · exact Or.inl (Or.inr hx2)
    refine Or.inr ?_
    obtain ⟨hx3, hx4⟩ := hx
    set k := E.L (i + 1) x with hk
    have hklt : k < 2 ^ (i + 1) := E.L_lt _ x
    set u := U (2 ^ (i + 1) + k) with hu
    have huv : u ≤ U (2 ^ (i + 1 + 1) - 1) := hU (by omega)
    refine Set.mem_iUnion₂.2 ⟨k, mem_range.2 hklt, ?_, ?_, ?_, hx3⟩
    · -- the tile of `x` has one type of level `i + 1`
      intro q hq
      obtain ⟨q', hq', hqq⟩ := exists_base_add huv x hq
      rw [hqq]
      by_contra hne
      exact hx1 (Or.inl ⟨by omega, q', hq', hne⟩)
    · -- the tile of `x + w` has one type of level `i`
      intro q hq
      by_contra hne
      refine hx2 (Or.inr (Set.mem_iUnion₂.2 ⟨k, mem_range.2 hklt, Or.inl ⟨by omega, q, hq, ?_⟩⟩))
      have hb : base u (x + w) + (q : ℤ_[2]) = base u x + (q : ℤ_[2]) + w := by
        rw [base_add_of_pos_eq_zero x (pos_zero_of_le (huv.trans hn) hw)]
        ring
      change E.L i (base u (x + w) + (q : ℤ_[2])) ≠ E.L i (x + w)
      rw [hb]
      exact hne
    · exact fun h ↦ hx1 (Or.inr (Set.mem_iUnion₂.2 ⟨k, mem_range.2 hklt, Or.inr h⟩))
  have h1 : haar.real ((fun x ↦ x + w) ⁻¹' E.Bad U i) = haar.real (E.Bad U i) :=
    (measurePreserving_add w).measureReal_preimage (E.measurableSet_bad U i).nullMeasurableSet
  have h2 : haar.real (⋃ k ∈ range (2 ^ (i + 1)), E.Core (U (2 ^ (i + 1) + k)) i k w) ≤
      2 * (1 / 2) ^ i := by
    calc haar.real (⋃ k ∈ range (2 ^ (i + 1)), E.Core (U (2 ^ (i + 1) + k)) i k w)
        ≤ ∑ k ∈ range (2 ^ (i + 1)), haar.real (E.Core (U (2 ^ (i + 1) + k)) i k w) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ range (2 ^ (i + 1)), 2 * (1 / 2) ^ i * haar.real (E.L (i + 1) ⁻¹' {k}) :=
          sum_le_sum fun k _ ↦ E.measureReal_core_le _ i k w
      _ = 2 * (1 / 2) ^ i * haar.real (E.L (i + 1) ⁻¹' ↑(range (2 ^ (i + 1)))) := by
          rw [← mul_sum, sum_measureReal_preimage_singleton _ fun k _ ↦
            E.measurable_L (i + 1) (measurableSet_singleton k)]
      _ ≤ 2 * (1 / 2) ^ i := mul_le_of_le_one_right (by positivity) measureReal_le_one
  have h3 := measureReal_mono (μ := haar) hsub
  have h4 := measureReal_union_le (μ := haar) (E.Bad U i ∪ (fun x ↦ x + w) ⁻¹' E.Bad U i)
    (⋃ k ∈ range (2 ^ (i + 1)), E.Core (U (2 ^ (i + 1) + k)) i k w)
  have h5 := measureReal_union_le (μ := haar) (E.Bad U i) ((fun x ↦ x + w) ⁻¹' E.Bad U i)
  linarith

/-- **From one level to the next.** -/
theorem measureReal_agree_le {U : ℕ → ℕ} (hU : Monotone U) {i n : ℕ}
    (hn : U (2 ^ (i + 1 + 1) - 1) ≤ n) {w : ℤ_[2]} (hw : pos n w = 0) :
    haar.real (E.Agree i w) ≤
      haar.real (E.Agree (i + 1) w) + 4 * (haar.real (E.Bad U i) + (1 / 2) ^ i) := by
  have hsub : E.Agree i w ⊆ (E.Agree (i + 1) w ∪ E.AgreeBelow i w) ∪
      (fun x ↦ x + w) ⁻¹' E.AgreeBelow i (-w) := by
    intro x hx
    have hx' : E.L i x = E.L i (x + w) := hx
    rcases lt_trichotomy (E.L (i + 1) x) (E.L (i + 1) (x + w)) with h | h | h
    · exact Or.inl (Or.inr ⟨hx', h⟩)
    · exact Or.inl (Or.inl h)
    · refine Or.inr ?_
      change E.L i (x + w) = E.L i (x + w + -w) ∧ E.L (i + 1) (x + w) < E.L (i + 1) (x + w + -w)
      rw [add_neg_cancel_right]
      exact ⟨hx'.symm, h⟩
  have h1 := E.measureReal_agreeBelow_le hU hn hw
  have h2 := E.measureReal_agreeBelow_le hU hn (pos_neg_of_pos_eq_zero hw)
  have h3 : haar.real ((fun x ↦ x + w) ⁻¹' E.AgreeBelow i (-w)) =
      haar.real (E.AgreeBelow i (-w)) :=
    (measurePreserving_add w).measureReal_preimage
      (E.measurableSet_agreeBelow i (-w)).nullMeasurableSet
  have h4 := measureReal_mono (μ := haar) hsub
  have h5 := measureReal_union_le (μ := haar) (E.Agree (i + 1) w ∪ E.AgreeBelow i w)
    ((fun x ↦ x + w) ⁻¹' E.AgreeBelow i (-w))
  have h6 := measureReal_union_le (μ := haar) (E.Agree (i + 1) w) (E.AgreeBelow i w)
  linarith

/-- From one level to a much later one. -/
theorem measureReal_agree_le_add {U : ℕ → ℕ} (hU : Monotone U) {B : ℝ} {i₀ : ℕ}
    (hB : ∀ i, i₀ ≤ i → haar.real (E.Bad U i) ≤ B * (1 / 2) ^ i) (m : ℕ) {n : ℕ}
    (hn : U (2 ^ (i₀ + m + 1) - 1) ≤ n) {w : ℤ_[2]} (hw : pos n w = 0) :
    haar.real (E.Agree i₀ w) ≤ haar.real (E.Agree (i₀ + m) w) +
      8 * (B + 1) * ((1 / 2) ^ i₀ - (1 / 2) ^ (i₀ + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : 2 ^ (i₀ + m + 1) ≤ 2 ^ (i₀ + (m + 1) + 1) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h1 := ih ((hU (Nat.sub_le_sub_right hle 1)).trans hn)
    have h2 := E.measureReal_agree_le hU (i := i₀ + m) hn hw
    have h3 := hB (i₀ + m) (Nat.le_add_right _ _)
    have h4 : (1 / 2 : ℝ) ^ (i₀ + (m + 1)) = 1 / 2 * (1 / 2) ^ (i₀ + m) := by
      rw [← add_assoc, pow_succ]
      ring
    rw [h4]
    change haar.real (E.Agree i₀ w) ≤ haar.real (E.Agree (i₀ + m + 1) w) + _
    linarith

end Link

end NoQuantitativeDye
