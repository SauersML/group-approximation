/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Semi
public import FiniteRangeExclusion.Growth.Analytic.Blend

/-!
# Several times

The rings up to time `d₁ + d₂` are those up to time `d₁` followed by those of the next `d₂`. So a
product of functions of the state at several times has the mean given by composing the semigroups
(`lintegral_walk`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace FiniteRangeExclusion.Bridge

open Growth (Rings)

variable {n : ℕ} {X : Type*} [Countable X] (a : Fin (n + 1) → ℝ) (move : Fin (n + 1) → X → X)

/-! ## Measurability -/

theorem measurableSet_runW_mem (d : ℝ) (x : X) (l : List (Fin (n + 1))) (S : Set X) :
    MeasurableSet {ω : Waits n | runW a move l (marks l ω) x ∈ S} := by
  classical
  have h : Measurable fun ω : Waits n => S.indicator (1 : X → ℝ≥0∞) (runW a move l (marks l ω) x) :=
    measurable_marks l (measurable_runW a move l x (S.indicator 1))
  have e : {ω : Waits n | runW a move l (marks l ω) x ∈ S} =
      (fun ω => S.indicator (1 : X → ℝ≥0∞) (runW a move l (marks l ω) x)) ⁻¹' {1} := by
    ext ω
    by_cases hc : runW a move l (marks l ω) x ∈ S <;> simp [hc]
  rw [e]
  exact h (measurableSet_singleton 1)

theorem measurable_stateAt [MeasurableSpace X] [MeasurableSingletonClass X] (d : ℝ) (x : X) :
    Measurable fun ω : Waits n => stateAt a move d x ω := by
  classical
  intro S _
  have e : (fun ω : Waits n => stateAt a move d x ω) ⁻¹' S =
      (⋃ l : List (Fin (n + 1)), {ω | Hist d l ω} ∩ {ω | runW a move l (marks l ω) x ∈ S}) ∪
        ((⋃ l : List (Fin (n + 1)), {ω : Waits n | Hist d l ω})ᶜ ∩ {_ω : Waits n | x ∈ S}) := by
    ext ω
    by_cases h : ∃ l : List (Fin (n + 1)), Hist d l ω
    · obtain ⟨l, hl⟩ := h
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
        stateAt_eq a move hl]
      constructor
      · exact fun hS => Or.inl ⟨l, hl, hS⟩
      · rintro (⟨l', hl', hS⟩ | ⟨hn, _⟩)
        · rwa [hist_unique hl hl']
        · exact absurd ⟨l, hl⟩ hn
    · have : stateAt a move d x ω = x := dif_neg h
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
        this, h, not_false_iff, true_and]
      constructor
      · exact fun hS => Or.inr hS
      · rintro (⟨l, hl, _⟩ | hS)
        · exact absurd ⟨l, hl⟩ h
        · exact hS
  rw [e]
  refine (MeasurableSet.iUnion fun l => (measurableSet_histAt d l).inter
    (measurableSet_runW_mem a move d x l S)).union
    ((MeasurableSet.iUnion fun l => measurableSet_histAt d l).compl.inter
      (MeasurableSet.const _))

theorem measurable_restAt (d : ℝ) : Measurable fun ω : Waits n => restAt d ω := by
  classical
  intro S hS
  have hr : ∀ l : List (Fin (n + 1)), Measurable fun ω : Waits n => rest d l ω := fun l =>
    (measurable_rest l).comp (measurable_const.prodMk measurable_id (a := d))
  have e : (fun ω : Waits n => restAt d ω) ⁻¹' S =
      (⋃ l : List (Fin (n + 1)), {ω | Hist d l ω} ∩ (fun ω => rest d l ω) ⁻¹' S) ∪
        ((⋃ l : List (Fin (n + 1)), {ω : Waits n | Hist d l ω})ᶜ ∩ S) := by
    ext ω
    by_cases h : ∃ l : List (Fin (n + 1)), Hist d l ω
    · obtain ⟨l, hl⟩ := h
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
        restAt_eq hl]
      constructor
      · exact fun h => Or.inl ⟨l, hl, h⟩
      · rintro (⟨l', hl', h'⟩ | ⟨hn, _⟩)
        · rwa [hist_unique hl hl']
        · exact absurd ⟨l, hl⟩ hn
    · have : restAt d ω = ω := dif_neg h
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff,
        this, h, not_false_iff, true_and]
      constructor
      · exact fun h => Or.inr h
      · rintro (⟨l, hl, _⟩ | h')
        · exact absurd ⟨l, hl⟩ h
        · exact h'
  rw [e]
  exact (MeasurableSet.iUnion fun l => (measurableSet_histAt d l).inter (hr l hS)).union
    ((MeasurableSet.iUnion fun l => measurableSet_histAt d l).compl.inter hS)

/-! ## Rings of two intervals -/

omit [Countable X] in
theorem hist_append {d₁ d₂ : ℝ} (hd : 0 ≤ d₂) {l₁ l₂ : List (Fin (n + 1))} {ω : Waits n}
    (h₁ : Hist d₁ l₁ ω) (h₂ : Hist d₂ l₂ (rest d₁ l₁ ω)) :
    Hist (d₁ + d₂) (l₁ ++ l₂) ω ∧
      (∀ x : X, runW a move (l₁ ++ l₂) (marks (l₁ ++ l₂) ω) x =
        runW a move l₂ (marks l₂ (rest d₁ l₁ ω)) (runW a move l₁ (marks l₁ ω) x)) ∧
      rest (d₁ + d₂) (l₁ ++ l₂) ω = rest d₂ l₂ (rest d₁ l₁ ω) := by
  induction l₁ generalizing d₁ ω with
  | nil =>
    set ω' := rest d₁ [] ω with hω'
    have head : ∀ k, (ω' k 0).1 = (ω k 0).1 - d₁ := fun k => rfl
    have hmark : ∀ k, (ω' k 0).2 = (ω k 0).2 := fun k => rfl
    have hafter : ∀ k, after k ω' = after k ω := by
      intro k
      unfold after
      congr 1
      funext j
      have : lower (ω' k 0).1 (ω' (k.succAbove j) 0) = lower (ω k 0).1 (ω (k.succAbove j) 0) := by
        unfold lower
        rw [head, head, hmark, sub_sub_sub_cancel_right]
      rw [this]
      rfl
    simp only [List.nil_append]
    cases l₂ with
    | nil =>
      have h : Hist (d₁ + d₂) [] ω := by
        intro k
        have := h₂ k
        rw [head] at this
        linarith
      refine ⟨h, fun x => rfl, ?_⟩
      funext k
      change cons (lower (d₁ + d₂) (ω k 0)) _ = cons (lower d₂ (ω' k 0)) _
      have : lower (d₁ + d₂) (ω k 0) = lower d₂ (ω' k 0) := by
        unfold lower
        rw [head, hmark, sub_add_eq_sub_sub]
      rw [this]
      rfl
    | cons k t =>
      obtain ⟨f, le, h⟩ := h₂
      rw [head] at le h
      rw [hafter, show d₂ - ((ω k 0).1 - d₁) = d₁ + d₂ - (ω k 0).1 by ring] at h
      have first : FirstIs k ω := by
        intro j
        have := f j
        rw [head, head] at this
        linarith
      refine ⟨⟨first, by linarith, h⟩, fun x => ?_, ?_⟩
      · simp only [marks, runW, hafter, hmark]
      · simp only [rest, hafter, head]
        congr 1
        ring
  | cons k t ih =>
    obtain ⟨first, le, h⟩ := h₁
    obtain ⟨i1, i2, i3⟩ := ih h h₂
    have e : d₁ - (ω k 0).1 + d₂ = d₁ + d₂ - (ω k 0).1 := by ring
    rw [e] at i1 i3
    refine ⟨⟨first, by linarith, i1⟩, fun x => ?_, i3⟩
    simp only [List.cons_append, marks, runW]
    exact i2 _

/-! ## The product along the times -/

/-- The product of the functions at the successive times. -/
noncomputable def walk (β : ℝ) (g : X → ℝ) : List (ℝ × (X → ℝ)) → X → Waits n → ℝ≥0∞
  | [], x, _ => ENNReal.ofReal (g x)
  | (d, f) :: l, x, ω =>
    ENNReal.ofReal (f (stateAt a move (β * d) x ω)) *
      walk β g l (stateAt a move (β * d) x ω) (restAt (β * d) ω)

theorem measurable_walk (β : ℝ) (g : X → ℝ) (l : List (ℝ × (X → ℝ))) (x : X) :
    Measurable fun ω : Waits n => walk a move β g l x ω := by
  letI : MeasurableSpace X := ⊤
  have key : ∀ l : List (ℝ × (X → ℝ)),
      Measurable fun p : X × Waits n => walk a move β g l p.1 p.2 := by
    intro l
    induction l with
    | nil =>
      exact (measurable_from_top (f := fun x => ENNReal.ofReal (g x))).comp measurable_fst
    | cons p l ih =>
      obtain ⟨d, f⟩ := p
      have hs : Measurable fun p : X × Waits n => stateAt a move (β * d) p.1 p.2 :=
        measurable_from_prod_countable_right fun y => measurable_stateAt a move (β * d) y
      have hf : Measurable fun p : X × Waits n =>
          ENNReal.ofReal (f (stateAt a move (β * d) p.1 p.2)) :=
        (measurable_from_top (f := fun x => ENNReal.ofReal (f x))).comp hs
      exact hf.mul (ih.comp (hs.prodMk ((measurable_restAt (β * d)).comp measurable_snd)))
  exact (key l).comp measurable_prodMk_left

/-- The state after time `d` has the law of the semigroup. -/
theorem semi_eq_tsum (ha : ∀ k, 0 ≤ a k) {β d : ℝ} (hβ : 0 ≤ β) (hd : 0 ≤ d) {h : X → ℝ} {M : ℝ}
    (h0 : ∀ y, 0 ≤ h y) (hM : ∀ y, h y ≤ M) (x : X) :
    ∑' y : X, ENNReal.ofReal ((rulesOf a move β).semi d (({y} : Set X).indicator 1) x) *
        ENNReal.ofReal (h y) = ENNReal.ofReal ((rulesOf a move β).semi d h x) := by
  set R := rulesOf a move β with hR
  have hw : ∀ l, 0 ≤ R.weight d l := by
    intro l
    have : 0 ≤ (l.map R.rate).prod := by
      refine List.prod_nonneg fun r hr => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
      exact mul_nonneg hβ (ha k)
    unfold Growth.Rings.weight
    positivity
  have key : ∀ (u : X → ℝ) (C : ℝ), (∀ y, 0 ≤ u y) → (∀ y, u y ≤ C) →
      ENNReal.ofReal (R.semi d u x) =
        ∑' l, ENNReal.ofReal (R.weight d l) * ENNReal.ofReal (u (R.run x l)) := by
    intro u C u0 uC
    have tame : R.Tame u := Growth.Rings.tame_of_bounded (M := C) fun y =>
      abs_le.2 ⟨by linarith [u0 y, uC y], uC y⟩
    unfold Growth.Rings.semi
    rw [ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (hw l) (u0 _)) (tame.summable R d x)]
    exact tsum_congr fun l => ENNReal.ofReal_mul (hw l)
  have hi : ∀ y z : X, 0 ≤ ({y} : Set X).indicator (1 : X → ℝ) z ∧
      ({y} : Set X).indicator (1 : X → ℝ) z ≤ 1 := fun y z =>
    ⟨indicator_nonneg (fun _ _ => zero_le_one) z,
      indicator_le_self' (fun _ _ => zero_le_one) z⟩
  rw [key h M h0 hM]
  simp only [key _ 1 (fun z => (hi _ z).1) (fun z => (hi _ z).2), ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun l => ?_
  rw [tsum_eq_single (R.run x l)]
  · rw [indicator_of_mem (mem_singleton _), Pi.one_apply, ENNReal.ofReal_one, mul_one]
  · intro y hy
    rw [indicator_of_notMem (by simpa using Ne.symm hy), ENNReal.ofReal_zero, mul_zero, zero_mul]

theorem later_bounds (ha : ∀ k, 0 ≤ a k) {β : ℝ} (hβ : 0 ≤ β) {g : X → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hg : ∀ y, 0 ≤ g y ∧ g y ≤ M) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ ∀ y, 0 ≤ p.2 y ∧ p.2 y ≤ M) (x : X) :
    0 ≤ (rulesOf a move β).later l g x ∧ (rulesOf a move β).later l g x ≤ M ^ (l.length + 1) := by
  set R := rulesOf a move β with hR
  have hw : ∀ d, 0 ≤ d → ∀ l, 0 ≤ R.weight d l := by
    intro d hd l
    have : 0 ≤ (l.map R.rate).prod := by
      refine List.prod_nonneg fun r hr => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 hr
      exact mul_nonneg hβ (ha k)
    unfold Growth.Rings.weight
    positivity
  have mono : ∀ (d : ℝ), 0 ≤ d → ∀ (u : X → ℝ) (C : ℝ), (∀ y, 0 ≤ u y) → (∀ y, u y ≤ C) →
      ∀ x, 0 ≤ R.semi d u x ∧ R.semi d u x ≤ C := by
    intro d hd u C u0 uC x
    have tame : ∀ (v : X → ℝ) (D : ℝ), (∀ y, |v y| ≤ D) → R.Tame v := fun v D h =>
      Growth.Rings.tame_of_bounded h
    have su : Summable fun l => R.weight d l * u (R.run x l) :=
      (tame u C fun y => abs_le.2 ⟨by linarith [u0 y, uC y], uC y⟩).summable R d x
    have C0 : 0 ≤ C := (u0 x).trans (uC x)
    have sC : Summable fun l => R.weight d l * C :=
      (tame (fun _ => C) C fun _ => (abs_of_nonneg C0).le).summable R d x
    refine ⟨tsum_nonneg fun l => mul_nonneg (hw d hd l) (u0 _), ?_⟩
    have h1 : R.semi d u x ≤ ∑' l, R.weight d l * C :=
      su.tsum_le_tsum (fun l => mul_le_mul_of_nonneg_left (uC _) (hw d hd l)) sC
    have h2 : ∑' l, R.weight d l * C = C := by
      have e := Growth.Rings.hasSum_semi_once (R := R) (f := fun _ => C)
        (tame (fun _ => C) C fun _ => (abs_of_nonneg C0).le) d x
      have hp : ∀ m : ℕ, (R.once ^ m) (fun _ => C) = fun _ => R.total ^ m * C := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih]
          funext y
          rw [R.once_apply]
          simp only [← Finset.sum_mul]
          change R.total * (R.total ^ m * C) = R.total ^ (m + 1) * C
          ring
      have hs : HasSum (fun m : ℕ => Real.exp (-(d * R.total)) *
          (d ^ m / (m.factorial : ℝ) * (R.once ^ m) (fun _ => C) x)) C := by
        have h := ((NormedSpace.expSeries_div_hasSum_exp (d * R.total : ℝ)).mul_left
          (Real.exp (-(d * R.total)))).mul_right C
        rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
        refine h.congr_fun fun m => ?_
        rw [hp, mul_pow]
        ring
      exact e.unique hs
    exact h1.trans h2.le
  induction l generalizing x with
  | nil => simpa [Growth.Rings.later] using hg x
  | cons p l ih =>
    have hp := hl p (List.mem_cons_self ..)
    have ih' := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have M0 : 0 ≤ M := zero_le_one.trans hM
    have h := mono p.1 hp.1 (fun y => p.2 y * R.later l g y) (M * M ^ (l.length + 1))
      (fun y => mul_nonneg (hp.2 y).1 (ih' y).1)
      (fun y => mul_le_mul (hp.2 y).2 (ih' y).2 (ih' y).1 M0) x
    simp only [Growth.Rings.later, List.length_cons]
    rw [pow_succ' M (l.length + 1)]
    exact h

/-- **Several times**: the mean of the product is the composition of the semigroups. -/
theorem lintegral_walk (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {g : X → ℝ} {M : ℝ}
    (hM : 1 ≤ M) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ M) (l : List (ℝ × (X → ℝ)))
    (hl : ∀ p ∈ l, 0 ≤ p.1 ∧ ∀ y, 0 ≤ p.2 y ∧ p.2 y ≤ M) (x : X) :
    ∫⁻ ω, walk a move β g l x ω ∂(waitLaw n) =
      ENNReal.ofReal ((rulesOf a move β).later l g x) := by
  induction l generalizing x with
  | nil => simp [walk, Growth.Rings.later]
  | cons p l ih =>
    obtain ⟨d, f⟩ := p
    have hp := hl (d, f) (List.mem_cons_self ..)
    have hl' := fun q hq => hl q (List.mem_cons_of_mem (d, f) hq)
    have b := fun y => later_bounds a move (fun k => (ha k).1) hβ hM hg l hl' y
    set Φ : X → Waits n → ℝ≥0∞ := fun y ω => ENNReal.ofReal (f y) * walk a move β g l y ω
    have hΦ : ∀ y, Measurable (Φ y) := fun y => (measurable_walk a move β g l y).const_mul _
    change ∫⁻ ω, Φ (stateAt a move (β * d) x ω) (restAt (β * d) ω) ∂(waitLaw n) = _
    rw [lintegral_stateAt a move ha hβ hp.1 x hΦ]
    have e : ∀ y, ∫⁻ ω, Φ y ω ∂(waitLaw n) =
        ENNReal.ofReal (f y * (rulesOf a move β).later l g y) := by
      intro y
      rw [lintegral_const_mul _ (measurable_walk a move β g l y), ih hl' y,
        ← ENNReal.ofReal_mul (hp.2 y).1]
    simp only [e]
    exact semi_eq_tsum a move (fun k => (ha k).1) hβ hp.1
      (h := fun y => f y * (rulesOf a move β).later l g y) (M := M * M ^ (l.length + 1))
      (fun y => mul_nonneg (hp.2 y).1 (b y).1)
      (fun y => mul_le_mul (hp.2 y).2 (b y).2 (b y).1 (zero_le_one.trans hM)) x

end FiniteRangeExclusion.Bridge
