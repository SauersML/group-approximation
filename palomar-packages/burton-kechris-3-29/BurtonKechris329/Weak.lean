/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Statistics

/-!
# Weak containment gives graphs with nearly the same statistics

Weak containment of actions is defined with the measures of the sets `g A_i ∩ A_j`, for two sets at a
time. Applied to the partition of the space by the behaviour of a family `D` in a finite window, it
gives a family `E` on the other space such that all events that look at this window have nearly the
same probabilities for `D` and for `E` (`exists_statClose_of_weakIn`). This is well known; see
P. J. Burton and A. S. Kechris, *Weak containment of measure preserving group actions*,
arXiv:1611.07921, Section 2.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

open MeasureTheory

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] [MeasurableSpace X]
  [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- The action on `(X, μ)` is weakly contained in the action on `(Y, ν)`. -/
def WeakIn (G : Type*) [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i)) → ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ B : Fin n → Set Y, (∀ i, MeasurableSet (B i)) ∧ ∀ g ∈ F, ∀ i j,
      |μ.real ((fun x : X => g • x) '' A i ∩ A j)
        - ν.real ((fun y : Y => g • y) '' B i ∩ B j)| < ε

omit [MeasurableSpace X] in
theorem image_smul_eq (g : G) (S : Set X) : (fun x : X => g • x) '' S = {x | g⁻¹ • x ∈ S} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g⁻¹ • g • y ∈ S
    rwa [inv_smul_smul]
  · intro hx
    exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩

/-- Weak containment for a finite family of sets with any index type. -/
theorem WeakIn.exists_sets (hw : WeakIn G μ ν) {γ : Type*} (C : Finset γ) (P : γ → Set X)
    (hP : ∀ c, MeasurableSet (P c)) (U : Finset G) {η : ℝ} (hη : 0 < η) :
    ∃ Q : γ → Set Y, (∀ c, MeasurableSet (Q c)) ∧ ∀ u ∈ U, ∀ c ∈ C, ∀ d ∈ C,
      |μ.real {x | u • x ∈ P c ∧ x ∈ P d} - ν.real {y | u • y ∈ Q c ∧ y ∈ Q d}| < η := by
  classical
  obtain ⟨B, hB, h⟩ := hw C.card (fun i => P (C.equivFin.symm i)) (fun i => hP _)
    (U.image fun u => u⁻¹) η hη
  let Q : γ → Set Y := fun c => if hc : c ∈ C then B (C.equivFin ⟨c, hc⟩) else ∅
  have hQ : ∀ c (hc : c ∈ C), Q c = B (C.equivFin ⟨c, hc⟩) := fun c hc => dite_eq_left hc
  have hQ' : ∀ c, c ∉ C → Q c = ∅ := fun c hc => dite_eq_right hc
  refine ⟨Q, fun c => ?_, fun u hu c hc d hd => ?_⟩
  · by_cases hc : c ∈ C
    · rw [hQ c hc]
      exact hB _
    · rw [hQ' c hc]
      exact MeasurableSet.empty
  · have h1 : |μ.real ((fun x : X => u⁻¹ • x) '' P (C.equivFin.symm (C.equivFin ⟨c, hc⟩))
          ∩ P (C.equivFin.symm (C.equivFin ⟨d, hd⟩)))
        - ν.real ((fun y : Y => u⁻¹ • y) '' B (C.equivFin ⟨c, hc⟩) ∩ B (C.equivFin ⟨d, hd⟩))|
        < η := h u⁻¹ (Finset.mem_image_of_mem _ hu) (C.equivFin ⟨c, hc⟩) (C.equivFin ⟨d, hd⟩)
    rw [image_smul_eq, image_smul_eq, inv_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    rw [hQ c hc, hQ d hd]
    exact h1

/-- **Weak containment gives families with nearly the same statistics in a finite window.** -/
theorem exists_statClose_of_weakIn [Countable G] {ι : Type*} [Countable ι] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Invariant G μ) (hν : Invariant G ν) (hw : WeakIn G μ ν)
    {D : X → ι → Prop} (hD : ∀ i, Meas fun x => D x i) (W : Finset (G × ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Y → ι → Prop, (∀ i, Meas fun y => E y i) ∧ StatClose W ε ν E μ D := by
  classical
  -- the window, the translates, and the partition by patterns
  let W₁ : Finset (G × ι) := W ∪ W.image fun p => (1, p.2)
  let U : Finset G := insert 1 (W.image Prod.fst)
  let C : Finset (Finset (G × ι)) := W₁.powerset
  let P : Finset (G × ι) → Set X := fun A => {x | IsAtom W₁ A (pattern D x)}
  have hPm : ∀ A, MeasurableSet (P A) := fun A =>
    (meas_pattern_event hμ.measurable hD (dependsOn_isAtom W₁ A)).measurableSet
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = C.card := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = U.card := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hm0 : 0 ≤ m := hm ▸ Nat.cast_nonneg _
  have hK : 0 < m * (n * ((n + 1)) + n * (n * 1)) + n * (n + 1) + 1 := by positivity
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧
      (m * (n * ((n + 1)) + n * (n * 1)) + n * (n + 1) + 1) * η = ε :=
    ⟨ε / _, div_pos hε hK, by rw [mul_comm]; exact div_mul_cancel₀ _ hK.ne'⟩
  obtain ⟨Q, hQm, hQ⟩ := hw.exists_sets C P hPm U hη
  have h1U : (1 : G) ∈ U := Finset.mem_insert_self _ _
  -- the sets `Q A`, made disjoint
  let Q' : Finset (G × ι) → Set Y := fun A => Q A \ ⋃ B ∈ C.erase A, Q B
  have hQ'm : ∀ A, MeasurableSet (Q' A) := fun A =>
    (hQm A).inter (Finset.measurableSet_biUnion _ fun B _ => hQm B).compl
  have hdisj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint (Q' A) (Q' B) := by
    intro A hA B hB hAB
    refine Set.disjoint_left.2 fun y hy hy' => hy'.2 ?_
    exact Set.mem_iUnion₂.2 ⟨A, Finset.mem_erase.2 ⟨hAB, hA⟩, hy.1⟩
  have hinter : ∀ A ∈ C, ∀ B ∈ C.erase A, ν.real (Q B ∩ Q A) ≤ η := by
    intro A hA B hB
    obtain ⟨hBA, hB'⟩ := Finset.mem_erase.1 hB
    have h1 := (abs_lt.1 (hQ 1 h1U B hB' A hA)).1
    have h2 : {x : X | (1 : G) • x ∈ P B ∧ x ∈ P A} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨hx, hx'⟩
      rw [one_smul] at hx
      exact hBA (IsAtom.unique (Finset.mem_powerset.1 hB') (Finset.mem_powerset.1 hA) hx hx')
    have h3 : {y : Y | (1 : G) • y ∈ Q B ∧ y ∈ Q A} = Q B ∩ Q A := by
      ext y
      simp only [one_smul, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [h2, h3, measureReal_empty] at h1
    linarith
  have hsingle : ∀ A ∈ C, |μ.real (P A) - ν.real (Q A)| < η := by
    intro A hA
    have h1 := hQ 1 h1U A hA A hA
    simpa only [one_smul, and_self, Set.ofPred_mem_eq] using h1
  have hQ' : ∀ A ∈ C, |ν.real (Q' A) - μ.real (P A)| ≤ (n + 1) * η := by
    intro A hA
    have h1 := abs_lt.1 (hsingle A hA)
    have h2 : ν.real (Q' A) ≤ ν.real (Q A) := measureReal_mono (fun y hy => hy.1) (measure_ne_top ν _)
    have h3 : ν.real (Q A) ≤ ν.real (Q' A) + n * η := by
      have h4 : Q A ⊆ Q' A ∪ ⋃ B ∈ C.erase A, (Q B ∩ Q A) := by
        intro y hy
        by_cases h5 : y ∈ ⋃ B ∈ C.erase A, Q B
        · obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.1 h5
          exact Or.inr (Set.mem_iUnion₂.2 ⟨B, hB, hyB, hy⟩)
        · exact Or.inl ⟨hy, h5⟩
      refine (measureReal_mono h4 (measure_ne_top ν _)).trans ((measureReal_union_le _ _).trans ?_)
      have h5 : ν.real (⋃ B ∈ C.erase A, (Q B ∩ Q A)) ≤ (C.erase A).card * η :=
        real_biUnion_le (C.erase A) (fun B => Q B ∩ Q A) (hinter A hA)
      have h6 : ((C.erase A).card : ℝ) * η ≤ n * η := by
        rw [hn]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_erase_le)) hη.le
      linarith
    have h4 : 0 ≤ n * η := mul_nonneg hn0 hη.le
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  -- the points outside all `Q' A`
  let N : Set Y := (⋃ A ∈ C, Q' A)ᶜ
  have hNm : MeasurableSet N := (Finset.measurableSet_biUnion _ fun A _ => hQ'm A).compl
  have hsum : ∑ A ∈ C, μ.real (P A) = 1 := by
    have h1 := real_event_eq (μ := μ) (W := W₁) (P := pattern D)
      (fun p _ => meas_pattern hμ.measurable hD p) (q := fun _ => True)
      (fun _ _ _ => rfl)
    rw [Finset.filter_true] at h1
    have h2 : μ.real (Set.univ : Set X) = 1 := probReal_univ
    exact h1.symm.trans h2
  have hNle : ν.real N ≤ n * ((n + 1) * η) := by
    have h1 : ν.real (⋃ A ∈ C, Q' A) = ∑ A ∈ C, ν.real (Q' A) :=
      measureReal_biUnion_finset (fun A hA B hB hAB => hdisj A hA B hB hAB) fun A _ => hQ'm A
    have h2 : ν.real N = 1 - ν.real (⋃ A ∈ C, Q' A) := by
      have h3 : ν.real (⋃ A ∈ C, Q' A) + ν.real N = ν.real Set.univ :=
        measureReal_add_measureReal_compl (Finset.measurableSet_biUnion C fun A _ => hQ'm A)
      rw [probReal_univ] at h3
      linarith
    have h3 : ∑ A ∈ C, (μ.real (P A) - (n + 1) * η) ≤ ∑ A ∈ C, ν.real (Q' A) := by
      refine Finset.sum_le_sum fun A hA => ?_
      have h4 := (abs_le.1 (hQ' A hA)).1
      linarith
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, ← hn] at h3
    linarith
  -- the new family
  let E : Y → ι → Prop := fun y i => ∃ A, (A ∈ C ∧ (1, i) ∈ A) ∧ y ∈ Q A
  have hEm : ∀ i, Meas fun y => E y i := fun i => Meas.exists fun A =>
    (meas_const _).and (meas_iff_measurableSet.2 (hQm A))
  -- the exceptional points
  let I : G → Finset (G × ι) → Finset (G × ι) → Set Y := fun u A B =>
    if ∃ i, (u, i) ∈ W₁ ∧ (1, i) ∈ W₁ ∧ ¬ ((u, i) ∈ A ↔ (1, i) ∈ B) then
      {y | u • y ∈ Q B ∧ y ∈ Q A} else ∅
  have hIle : ∀ u ∈ U, ∀ A ∈ C, ∀ B ∈ C, ν.real (I u A B) ≤ η := by
    intro u hu A hA B hB
    by_cases h : ∃ i, (u, i) ∈ W₁ ∧ (1, i) ∈ W₁ ∧ ¬ ((u, i) ∈ A ↔ (1, i) ∈ B)
    · have h1 := (abs_lt.1 (hQ u hu B hB A hA)).1
      have h2 : {x : X | u • x ∈ P B ∧ x ∈ P A} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro x ⟨hx, hx'⟩
        obtain ⟨i, h3, h4, h5⟩ := h
        refine h5 ((hx' _ h3).symm.trans ?_)
        have h6 := hx _ h4
        have h7 : pattern D (u • x) ((1 : G), i) ↔ pattern D x (u, i) := by
          change D ((1 : G) • u • x) i ↔ D (u • x) i
          rw [one_smul]
        exact h7.symm.trans h6
      have h3 : I u A B = {y | u • y ∈ Q B ∧ y ∈ Q A} := ite_eq_left h
      rw [h2, measureReal_empty] at h1
      rw [h3]
      linarith
    · have h3 : I u A B = ∅ := ite_eq_right h
      rw [h3, measureReal_empty]
      exact hη.le
  let Z : Set Y := ⋃ u ∈ U, ({y | u • y ∈ N} ∪ ⋃ A ∈ C, ⋃ B ∈ C, I u A B)
  have hZle : ν.real Z ≤ m * (n * ((n + 1) * η) + n * (n * η)) := by
    rw [hm]
    refine real_biUnion_le U _ fun u hu => (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact (hν.real_smul (q := fun y => y ∈ N) (meas_iff_measurableSet.2 hNm) u).le.trans hNle
    · rw [hn]
      exact real_biUnion_le C _ fun A hA => real_biUnion_le C _ fun B hB => hIle u hu A hA B hB
  -- outside `Z`, the pattern of the new family is the index of the set
  have hmem : ∀ u : G, ∀ y ∉ Z, u ∈ U → ∃ A ∈ C, u • y ∈ Q A ∧
      (∀ B ∈ C, u • y ∈ Q B → B = A) ∧ u • y ∈ Q' A := by
    intro u y hy hu
    have h1 : u • y ∉ N := fun h2 => hy (Set.mem_iUnion₂.2 ⟨u, hu, Or.inl h2⟩)
    have h2 : u • y ∈ ⋃ A ∈ C, Q' A := by_contra fun h => h1 h
    obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.1 h2
    refine ⟨A, hA, hyA.1, fun B hB hyB => ?_, hyA⟩
    by_contra h3
    exact hyA.2 (Set.mem_iUnion₂.2 ⟨B, Finset.mem_erase.2 ⟨h3, hB⟩, hyB⟩)
  have hpat : ∀ y ∉ Z, ∀ A ∈ C, y ∈ Q A → ∀ p ∈ W, (pattern E y p ↔ p ∈ A) := by
    rintro y hy A hA hyA ⟨u, i⟩ hp
    have hu : u ∈ U := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp)
    have h1 : (u, i) ∈ W₁ := Finset.mem_union_left _ hp
    have h2 : ((1 : G), i) ∈ W₁ :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun p : G × ι => ((1 : G), p.2)) hp)
    obtain ⟨B, hB, hyB, hB', -⟩ := hmem u y hy hu
    have h3 : (u, i) ∈ A ↔ (1, i) ∈ B := by
      by_contra h4
      have h5 : I u A B = {y | u • y ∈ Q B ∧ y ∈ Q A} := ite_eq_left ⟨i, h1, h2, h4⟩
      refine hy (Set.mem_iUnion₂.2 ⟨u, hu, Or.inr ?_⟩)
      refine Set.mem_iUnion₂.2 ⟨A, hA, Set.mem_iUnion₂.2 ⟨B, hB, ?_⟩⟩
      rw [h5]
      exact ⟨hyB, hyA⟩
    rw [h3]
    constructor
    · rintro ⟨B', ⟨h4, h5⟩, h6⟩
      rwa [hB' B' h4 h6] at h5
    · exact fun h4 => ⟨B, ⟨hB, h4⟩, hyB⟩
  -- comparison of the probabilities
  refine ⟨E, hEm, fun q hq => ?_⟩
  have hq₁ : DependsOn q (W₁ : Set (G × ι)) :=
    hq.mono (Finset.coe_subset.2 Finset.subset_union_left)
  let S : Set Y := ⋃ A ∈ C.filter (fun A => q fun p => p ∈ A), Q' A
  have hSm : MeasurableSet S := Finset.measurableSet_biUnion _ fun A _ => hQ'm A
  have h1 : symmDiff {y | q (pattern E y)} S ⊆ Z := by
    intro y hy
    by_contra h2
    obtain ⟨A, hA, hyA, hA', hyA'⟩ := hmem 1 y h2 h1U
    rw [one_smul] at hyA hyA'
    have h3 : q (pattern E y) = q fun p => p ∈ A :=
      hq fun p hp => propext (hpat y h2 A hA hyA p (Finset.mem_coe.1 hp))
    have h4 : y ∈ S ↔ q fun p => p ∈ A := by
      constructor
      · intro h5
        obtain ⟨B, hB, hyB⟩ := Set.mem_iUnion₂.1 h5
        obtain ⟨hB1, hB2⟩ := Finset.mem_filter.1 hB
        have h6 : B = A := hA' B hB1 (by rw [one_smul]; exact hyB.1)
        rwa [h6] at hB2
      · exact fun h5 => Set.mem_iUnion₂.2 ⟨A, Finset.mem_filter.2 ⟨hA, h5⟩, hyA'⟩
    rcases Set.mem_symmDiff.1 hy with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact h6 (h4.2 (h3.mp h5))
    · exact h6 (h3.mpr (h4.1 h5))
  have h2 : |ν.real {y | q (pattern E y)} - ν.real S| ≤ ν.real Z :=
    (abs_measureReal_sub_le_measureReal_symmDiff
      (meas_pattern_event hν.measurable hEm hq).measurableSet.nullMeasurableSet
      hSm.nullMeasurableSet).trans (measureReal_mono h1 (measure_ne_top ν _))
  have h3 : ν.real S = ∑ A ∈ C.filter (fun A => q fun p => p ∈ A), ν.real (Q' A) :=
    measureReal_biUnion_finset (fun A hA B hB hAB =>
      hdisj A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1 hAB) fun A _ => hQ'm A
  have h4 : μ.real {x | q (pattern D x)}
      = ∑ A ∈ C.filter (fun A => q fun p => p ∈ A), μ.real (P A) :=
    real_event_eq (fun p _ => meas_pattern hμ.measurable hD p) hq₁
  have h5 : |ν.real S - μ.real {x | q (pattern D x)}| ≤ n * ((n + 1) * η) := by
    rw [h3, h4, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * η)
      fun A hA => hQ' A (Finset.mem_filter.1 hA).1).trans ?_
    rw [nsmul_eq_mul, hn]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) ?_
    positivity
  have h6 := abs_sub_le (ν.real {y | q (pattern E y)}) (ν.real S) (μ.real {x | q (pattern D x)})
  have h7 : (m * (n * ((n + 1)) + n * (n * 1)) + n * (n + 1) + 1) * η
      = m * (n * ((n + 1) * η) + n * (n * η)) + n * ((n + 1) * η) + η := by ring
  linarith

end BurtonKechris329
