/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BurtonKechris329.Repair

/-!
# Graphs that look like a treeing are close to a treeing

`G` acts on a probability space and preserves the measure. A *word treeing* is a measurable oriented
graph on the orbits that is a forest and connects almost every point with its whole orbit, in the
sense of `Words.lean`.

`pattern D x` is the behaviour of the family of sets `D` at all points `u • x`. Two families are
`StatClose W ε` if every event that looks only at the finitely many places in `W` has nearly the same
probability for both.

`stability`: for a word treeing `T` of an infinite group, a finite set `F` of labels and `c > 0`
there are a window `W` and `ε > 0` such that every graph `K` that is `StatClose W ε` to `T` differs on
the labels in `F` from some word treeing by less than `c`. Nothing is assumed about the position of
`K` relative to `T`.
-/

@[expose] public section

set_option autoImplicit false

namespace BurtonKechris329

open MeasureTheory Filter
open scoped Topology

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-! ### Patterns -/

/-- The behaviour of the family `D` at all points `u • x`. -/
def pattern {ι : Type*} (D : X → ι → Prop) (x : X) : G × ι → Prop := fun p => D (p.1 • x) p.2

/-- The word `w` is a path in the pattern `ω`. -/
def InPattern (ω : G × G → Prop) (w : List (G × Bool)) : Prop := ∀ p ∈ edgeList w, ω p

theorem allowed_iff_inPattern (D : X → G → Prop) (w : List (G × Bool)) (x : X) :
    Allowed D w x ↔ InPattern (pattern D x) w := allowed_iff D w x

open Classical in
/-- The edges that the words in `V` use. -/
noncomputable def edgesOf (V : Finset (List (G × Bool))) : Finset (G × G) :=
  V.biUnion fun w => (edgeList w).toFinset

theorem mem_edgesOf {V : Finset (List (G × Bool))} {w : List (G × Bool)} (hw : w ∈ V) {p : G × G}
    (hp : p ∈ edgeList w) : p ∈ edgesOf V := by
  classical
  exact Finset.mem_biUnion.2 ⟨w, hw, List.mem_toFinset.2 hp⟩

theorem inPattern_congr {V : Finset (List (G × Bool))} {W : Set (G × G)}
    (hW : ∀ p ∈ edgesOf V, p ∈ W) {ω ω' : G × G → Prop} (h : ∀ p ∈ W, ω p = ω' p)
    {w : List (G × Bool)} (hw : w ∈ V) : InPattern ω w ↔ InPattern ω' w :=
  forall₂_congr fun p hp => by rw [h p (hW p (mem_edgesOf hw hp))]

/-- An event that asks for one of finitely many words looks at finitely many places. -/
theorem dependsOn_exists_word {V : Finset (List (G × Bool))} {W : Set (G × G)}
    (hW : ∀ p ∈ edgesOf V, p ∈ W) (r : List (G × Bool) → Prop) :
    DependsOn (fun ω : G × G → Prop => ∃ w, w ∈ V ∧ InPattern ω w ∧ r w) W := by
  intro ω ω' h
  refine propext (exists_congr fun w => and_congr_right fun hw => ?_)
  rw [inPattern_congr hW h hw]

theorem dependsOn_not {β : Type*} {W : Set β} {q : (β → Prop) → Prop} (hq : DependsOn q W) :
    DependsOn (fun ω => ¬ q ω) W := by
  intro ω ω' h
  change (¬ q ω) = ¬ q ω'
  rw [hq h]

/-! ### Measures -/

variable [MeasurableSpace X] {μ : Measure X}

/-- The action of `G` preserves the measure. -/
def Invariant (G : Type*) [Group G] {X : Type*} [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) : Prop := ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ

theorem Invariant.measurable (hμ : Invariant G μ) (g : G) : Measurable fun x : X => g • x :=
  (hμ g).measurable

theorem Invariant.real_smul (hμ : Invariant G μ) {q : X → Prop} (hq : Meas q) (g : G) :
    μ.real {x | q (g • x)} = μ.real {x | q x} :=
  congrArg ENNReal.toReal ((hμ g).measure_preimage hq.measurableSet.nullMeasurableSet)

/-- Every event that looks only at the places in `W` has nearly the same probability for the pattern
of `D` and for the pattern of `E`. -/
def StatClose {Y : Type*} [MulAction G Y] [MeasurableSpace Y] {ι : Type*} (W : Finset (G × ι))
    (ε : ℝ) (μ : Measure X) (D : X → ι → Prop) (ν : Measure Y) (E : Y → ι → Prop) : Prop :=
  ∀ q : (G × ι → Prop) → Prop, DependsOn q W →
    |μ.real {x | q (pattern D x)} - ν.real {y | q (pattern E y)}| ≤ ε

/-- A measurable oriented graph on the orbits that is a forest and connects almost every point with
its orbit, in the sense of words. -/
structure IsWordTreeing (μ : Measure X) (T : X → G → Prop) : Prop where
  meas : ∀ g, Meas fun x => T x g
  forest : IsForest T
  conn : ∀ᵐ x ∂μ, ∀ g, Gen T x g

theorem real_biUnion_le {β : Type*} (s : Finset β) (f : β → Set X) {b : ℝ}
    (h : ∀ i ∈ s, μ.real (f i) ≤ b) : μ.real (⋃ i ∈ s, f i) ≤ s.card * b := by
  refine (measureReal_biUnion_finset_le s f).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul s _ b h

/-- In a word treeing, finitely many words suffice to reach finitely many places, up to a small
probability. -/
theorem exists_words [Countable G] [IsProbabilityMeasure μ] (hμ : Invariant G μ) {T : X → G → Prop}
    (hT : IsWordTreeing μ T) (A : Finset G) {η : ℝ} (hη : 0 < η) :
    ∃ V : Finset (List (G × Bool)), ∀ g ∈ A, μ.real {x | ¬ Reached T (V : Set _) x g} < η := by
  let S : ℕ → Set (List (G × Bool)) := fun n => {w | place w < n}
  have hS : ∀ n, (S n).Finite := fun n =>
    (Set.finite_lt_nat n).preimage (place_injective.injOn)
  have h1 : ∀ g ∈ A, ∀ᶠ n in atTop, μ.real {x | ¬ Reached T (S n) x g} < η := by
    intro g _
    have hm : ∀ n, NullMeasurableSet {x | ¬ Reached T (S n) x g} μ := fun n =>
      (meas_reached hμ.measurable hT.meas g).not.measurableSet.nullMeasurableSet
    have ha : Antitone fun n => {x | ¬ Reached T (S n) x g} := by
      intro m n hmn x hx hx'
      obtain ⟨w, hw, h⟩ := hx'
      exact hx ⟨w, lt_of_lt_of_le hw hmn, h⟩
    have h0 : μ (⋂ n, {x | ¬ Reached T (S n) x g}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hT.conn)
      intro x hx hx'
      obtain ⟨w, hw, hg⟩ := gen_iff.1 (hx' g)
      exact Set.mem_iInter.1 hx (place w + 1) ⟨w, Nat.lt_succ_self _, hw, hg⟩
    have h2 := tendsto_measure_iInter_atTop hm ha ⟨0, measure_ne_top μ _⟩
    rw [h0] at h2
    have h3 : ∀ᶠ n in atTop, μ {x | ¬ Reached T (S n) x g} < ENNReal.ofReal η :=
      h2.eventually_lt_const (ENNReal.ofReal_pos.2 hη)
    exact h3.mono fun n hn => ENNReal.toReal_lt_of_lt_ofReal hn
  obtain ⟨n, hn⟩ := ((eventually_all_finset A).2 h1).exists
  refine ⟨(hS n).toFinset, fun g hg => ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact hn g hg

theorem stability_arith {c c₁ c₂ c₃ ε N q₀ q₁ : ℝ} (hc : 0 < c) (hN : 0 ≤ N) (hq₀ : 0 ≤ q₀)
    (hq₁ : 0 ≤ q₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (e₁ : (N + 1) * c₁ = c / 16)
    (e₂ : (q₀ + 1) * c₂ = c / 16) (e₃ : (q₁ + 1) * c₃ = c₂) (hε₁ : ε ≤ c₁) (hε₃ : ε ≤ c₃) :
    (N + 1) * (c₁ + ε) + q₀ * (c₂ + q₁ * (c₃ + ε) + ε) + (c₃ + ε) + (c₂ + q₁ * (c₃ + ε) + ε)
      < c := by
  have h1 : c₃ ≤ c₂ := by
    have := mul_nonneg hq₁ h₃
    linarith
  have h2 : c₂ ≤ c / 16 := by
    have := mul_nonneg hq₀ h₂
    linarith
  have h3 : q₁ * (c₃ + ε) ≤ 2 * c₂ := by
    have := mul_le_mul_of_nonneg_left (show c₃ + ε ≤ c₃ + c₃ by linarith) hq₁
    linarith
  have h4 : c₂ + q₁ * (c₃ + ε) + ε ≤ 4 * c₂ := by linarith
  have h5 : (q₀ + 1) * (c₂ + q₁ * (c₃ + ε) + ε) ≤ (q₀ + 1) * (4 * c₂) :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h6 : (N + 1) * (c₁ + ε) ≤ (N + 1) * (c₁ + c₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ### The stability theorem -/

section Stability

variable [Countable G] {T K : X → G → Prop}

omit [MeasurableSpace X] in
/-- An edge of `K` is kept unless a path of the treeing is not short, or an edge of this path is not
bridged by `K`, or `K` has a short closed path. -/
theorem not_kept_subset (hT : IsForest T) {V₁ V₂ : Finset (List (G × Bool))}
    {V₃ : Set (List (G × Bool))} {g : G}
    (hV₃ : ∀ w ∈ V₁, ∀ v ∈ expand (V₂ : Set (List (G × Bool))) w, (g, false) :: v ∈ V₃) :
    {x | K x g ∧ ¬ kept T K (V₂ : Set _) x g} ⊆
      ({x | ¬ Reached T (V₁ : Set _) x g} ∪
        ⋃ p ∈ edgesOf V₁, {x | ¬ Reached K (V₂ : Set _) (p.1 • x) p.2}) ∪
      {x | ∃ v, v ∈ V₃ ∧ Allowed K v x ∧ wordVal v = 1 ∧ FreeGroup.mk v ≠ 1} := by
  rintro x ⟨hx, hx'⟩
  by_contra h
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h0 : Reached T (V₁ : Set _) x g := by_contra fun h => h1 h
  obtain ⟨w, hw, hw', hg⟩ := h0
  have h4 : ∀ p ∈ edgesOf V₁, Reached K (V₂ : Set _) (p.1 • x) p.2 := by
    intro p hp
    by_contra h5
    exact h2 (Set.mem_iUnion₂.2 ⟨p, hp, h5⟩)
  have h5 : Allowed (good T K (V₂ : Set _)) w x := by
    rw [allowed_iff] at hw' ⊢
    exact fun p hp => ⟨hw' p hp, h4 p (mem_edgesOf hw hp)⟩
  refine hx' (kept_of_word hT hx h5 hg fun v hv h6 h7 => ?_)
  by_contra h8
  exact h3 ⟨_, hV₃ w hw v hv, h6, h7, h8⟩

omit [MeasurableSpace X] in
/-- The component of kept edges at `x` is big unless `K` itself does not reach many points, or some
edge of `K` on the way is not kept. -/
theorem not_big_subset {V₀ : Finset (List (G × Bool))} {V : Set (List (G × Bool))} {A : Finset G}
    {N : ℕ} (hA : N < A.card) :
    {x | ¬ Big (kept T K V) N x} ⊆ (⋃ a ∈ A, {x | ¬ Reached K (V₀ : Set _) x a}) ∪
      ⋃ p ∈ edgesOf V₀, {x | K (p.1 • x) p.2 ∧ ¬ kept T K V (p.1 • x) p.2} := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨h1, h2⟩ := h
  refine hx ⟨A, hA, fun a ha => ?_⟩
  have h3 : Reached K (V₀ : Set _) x a := by
    by_contra h4
    exact h1 (Set.mem_iUnion₂.2 ⟨a, ha, h4⟩)
  obtain ⟨w, hw, hw', hg⟩ := h3
  refine gen_iff.2 ⟨w, ?_, hg⟩
  rw [allowed_iff] at hw' ⊢
  intro p hp
  by_contra h4
  exact h2 (Set.mem_iUnion₂.2 ⟨p, mem_edgesOf hw hp, hw' p hp, h4⟩)

variable [Infinite G] [IsProbabilityMeasure μ]

/-- **Graphs that look like a treeing are close to a treeing.** -/
theorem stability (hμ : Invariant G μ) (hT : IsWordTreeing μ T) (F : Finset G) {c : ℝ}
    (hc : 0 < c) :
    ∃ (W : Finset (G × G)) (ε : ℝ), 0 < ε ∧ ∀ K : X → G → Prop, (∀ g, Meas fun x => K x g) →
      StatClose W ε μ K μ T →
      ∃ T' : X → G → Prop, IsWordTreeing μ T' ∧ ∀ g ∈ F, μ.real {x | ¬ (T' x g ↔ K x g)} < c := by
  classical
  -- the choices, in this order
  obtain ⟨A, -, hA⟩ := (Set.infinite_univ (α := G)).exists_subset_card_eq (F.card + 1)
  have hN : (F.card : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨c₁, hc₁, e₁⟩ : ∃ c₁ : ℝ, 0 < c₁ ∧ ((F.card : ℝ) + 1) * c₁ = c / 16 :=
    ⟨c / 16 / ((F.card : ℝ) + 1), by positivity, by rw [mul_comm]; exact div_mul_cancel₀ _ hN⟩
  obtain ⟨V₀, hV₀⟩ := exists_words hμ hT A hc₁
  let F₁ : Finset G := F ∪ (edgesOf V₀).image Prod.snd
  have hq₀ : ((edgesOf V₀).card : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨c₂, hc₂, e₂⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ (((edgesOf V₀).card : ℝ) + 1) * c₂ = c / 16 :=
    ⟨c / 16 / (((edgesOf V₀).card : ℝ) + 1), by positivity, by rw [mul_comm]; exact div_mul_cancel₀ _ hq₀⟩
  obtain ⟨V₁, hV₁⟩ := exists_words hμ hT F₁ hc₂
  let H : Finset G := F ∪ (edgesOf V₁).image Prod.snd
  have hq₁ : ((edgesOf V₁).card : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨c₃, hc₃, e₃⟩ : ∃ c₃ : ℝ, 0 < c₃ ∧ (((edgesOf V₁).card : ℝ) + 1) * c₃ = c₂ :=
    ⟨c₂ / (((edgesOf V₁).card : ℝ) + 1), by positivity, by rw [mul_comm]; exact div_mul_cancel₀ _ hq₁⟩
  obtain ⟨V₂, hV₂⟩ := exists_words hμ hT H hc₃
  let S₃ : Set (List (G × Bool)) := ⋃ g ∈ (F₁ : Set G), ⋃ w ∈ (V₁ : Set (List (G × Bool))),
    (fun v => (g, false) :: v) '' expand (V₂ : Set (List (G × Bool))) w
  have hS₃ : S₃.Finite := F₁.finite_toSet.biUnion fun g _ => V₁.finite_toSet.biUnion fun w _ =>
    (finite_expand V₂.finite_toSet w).image _
  let V₃ : Finset (List (G × Bool)) := hS₃.toFinset
  have hV₃ : ∀ g ∈ F₁, ∀ w ∈ V₁, ∀ v ∈ expand (V₂ : Set (List (G × Bool))) w,
      (g, false) :: v ∈ V₃ := by
    intro g hg w hw v hv
    refine hS₃.mem_toFinset.2 ?_
    exact Set.mem_iUnion₂.2 ⟨g, Finset.mem_coe.2 hg,
      Set.mem_iUnion₂.2 ⟨w, Finset.mem_coe.2 hw, Set.mem_image_of_mem _ hv⟩⟩
  refine ⟨edgesOf V₀ ∪ edgesOf V₂ ∪ edgesOf V₃, min c₁ c₃, lt_min hc₁ hc₃, fun K hK hcl => ?_⟩
  have hW₀ : ∀ p ∈ edgesOf V₀, p ∈ ((edgesOf V₀ ∪ edgesOf V₂ ∪ edgesOf V₃ : Finset (G × G)) :
      Set (G × G)) := fun p hp => Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hW₂ : ∀ p ∈ edgesOf V₂, p ∈ ((edgesOf V₀ ∪ edgesOf V₂ ∪ edgesOf V₃ : Finset (G × G)) :
      Set (G × G)) := fun p hp => Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hW₃ : ∀ p ∈ edgesOf V₃, p ∈ ((edgesOf V₀ ∪ edgesOf V₂ ∪ edgesOf V₃ : Finset (G × G)) :
      Set (G × G)) := fun p hp => Finset.mem_coe.2 (Finset.mem_union_right _ hp)
  have hact := hμ.measurable
  -- what the statistics of `K` give
  have reach : ∀ (V : Finset (List (G × Bool))) (h : G) (b : ℝ),
      (∀ p ∈ edgesOf V, p ∈ ((edgesOf V₀ ∪ edgesOf V₂ ∪ edgesOf V₃ : Finset (G × G)) :
        Set (G × G))) → μ.real {x | ¬ Reached T (V : Set _) x h} < b →
      μ.real {x | ¬ Reached K (V : Set _) x h} ≤ b + min c₁ c₃ := by
    intro V h b hV hb
    have h1 : |μ.real {x | ¬ ∃ w, w ∈ V ∧ InPattern (pattern K x) w ∧ wordVal w = h}
        - μ.real {x | ¬ ∃ w, w ∈ V ∧ InPattern (pattern T x) w ∧ wordVal w = h}| ≤ min c₁ c₃ :=
      hcl _ (dependsOn_not (dependsOn_exists_word hV fun w => wordVal w = h))
    have h2 : ∀ D : X → G → Prop, {x | ¬ Reached D (V : Set _) x h}
        = {x | ¬ ∃ w, w ∈ V ∧ InPattern (pattern D x) w ∧ wordVal w = h} := by
      intro D
      ext x
      simp only [Set.mem_ofPred_eq, Reached, allowed_iff_inPattern, Finset.mem_coe]
    rw [h2 T] at hb
    rw [h2 K]
    have h3 := (abs_le.1 h1).2
    linarith
  have hA' : ∀ a ∈ A, μ.real {x | ¬ Reached K (V₀ : Set _) x a} ≤ c₁ + min c₁ c₃ :=
    fun a ha => reach V₀ a c₁ hW₀ (hV₀ a ha)
  have hH' : ∀ h ∈ H, μ.real {x | ¬ Reached K (V₂ : Set _) x h} ≤ c₃ + min c₁ c₃ :=
    fun h hh => reach V₂ h c₃ hW₂ (hV₂ h hh)
  have hclosed : μ.real {x | ∃ v, v ∈ (V₃ : Set (List (G × Bool))) ∧ Allowed K v x ∧
      wordVal v = 1 ∧ FreeGroup.mk v ≠ 1} ≤ min c₁ c₃ := by
    have h1 : |μ.real {x | ∃ w, w ∈ V₃ ∧ InPattern (pattern K x) w ∧ wordVal w = 1 ∧
          FreeGroup.mk w ≠ 1}
        - μ.real {x | ∃ w, w ∈ V₃ ∧ InPattern (pattern T x) w ∧ wordVal w = 1 ∧
          FreeGroup.mk w ≠ 1}| ≤ min c₁ c₃ :=
      hcl _ (dependsOn_exists_word hW₃ fun w => wordVal w = 1 ∧ FreeGroup.mk w ≠ 1)
    have h2 : {x | ∃ v, v ∈ (V₃ : Set (List (G × Bool))) ∧ Allowed K v x ∧
        wordVal v = 1 ∧ FreeGroup.mk v ≠ 1}
        = {x | ∃ w, w ∈ V₃ ∧ InPattern (pattern K x) w ∧ wordVal w = 1 ∧ FreeGroup.mk w ≠ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, allowed_iff_inPattern, Finset.mem_coe]
    have h3 : {x | ∃ w, w ∈ V₃ ∧ InPattern (pattern T x) w ∧ wordVal w = 1 ∧
        FreeGroup.mk w ≠ 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨w, -, hw, hw1, hw2⟩
      refine hw2 (hT.forest x _ ⟨w, (allowed_iff_inPattern T w x).2 hw, rfl⟩ ?_)
      rw [prod_mk_eq, hw1]
    rw [h2]
    rw [h3, measureReal_empty, sub_zero] at h1
    exact (abs_le.1 h1).2
  -- edges of `K` that are not kept
  have hkept : ∀ g ∈ F₁, μ.real {x | K x g ∧ ¬ kept T K (V₂ : Set _) x g} ≤
      c₂ + (edgesOf V₁).card * (c₃ + min c₁ c₃) + min c₁ c₃ := by
    intro g hg
    refine (measureReal_mono (μ := μ) (not_kept_subset (K := K) (g := g) hT.forest (V₁ := V₁) (V₂ := V₂)
      (V₃ := (V₃ : Set _))
      fun w hw v hv => Finset.mem_coe.2 (hV₃ g hg w hw v hv))).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ hclosed)
    refine (measureReal_union_le _ _).trans (add_le_add (hV₁ g hg).le ?_)
    refine real_biUnion_le _ _ fun p hp => ?_
    refine (hμ.real_smul (q := fun x => ¬ Reached K (V₂ : Set _) x p.2)
      (meas_reached hact hK _).not p.1).le.trans ?_
    exact hH' p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  -- points with a small component of kept edges
  have hbig : μ.real {x | ¬ Big (kept T K (V₂ : Set _)) F.card x} ≤
      ((F.card : ℝ) + 1) * (c₁ + min c₁ c₃) +
        (edgesOf V₀).card * (c₂ + (edgesOf V₁).card * (c₃ + min c₁ c₃) + min c₁ c₃) := by
    have hcard : F.card < A.card := by
      rw [hA]
      exact Nat.lt_succ_self _
    have hsub := not_big_subset (T := T) (K := K) (V := (V₂ : Set _)) (V₀ := V₀) (A := A) hcard
    refine (measureReal_mono (μ := μ) hsub).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · have h1 := real_biUnion_le A (fun a => {x | ¬ Reached K (V₀ : Set _) x a}) hA'
      have h2 : (A.card : ℝ) = (F.card : ℝ) + 1 := by
        rw [hA]
        exact Nat.cast_succ _
      rw [h2] at h1
      exact h1
    · refine real_biUnion_le _ _ fun p hp => ?_
      refine (hμ.real_smul (q := fun x => K x p.2 ∧ ¬ kept T K (V₂ : Set _) x p.2)
        ((hK _).and (meas_kept hact hT.forest hT.meas hK _).not) p.1).le.trans ?_
      exact hkept p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  -- the repaired graph
  refine ⟨repaired T K (V₂ : Set _) F, ⟨meas_repaired hact hT.forest hT.meas hK F,
    isForest_repaired hT.forest F, ?_⟩, fun g hg => ?_⟩
  · filter_upwards [hT.conn] with x hx g
    exact (gen_repaired hT.forest F x g).2 (hx g)
  · have h1 : {x | ¬ (repaired T K (V₂ : Set _) F x g ↔ K x g)} ⊆
        ({x | ¬ Big (kept T K (V₂ : Set _)) F.card x} ∪ {x | ¬ Reached K (V₂ : Set _) x g}) ∪
          {x | K x g ∧ ¬ kept T K (V₂ : Set _) x g} := by
      intro x hx
      rcases repaired_diff hg hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    refine lt_of_le_of_lt ((measureReal_mono (μ := μ) h1).trans ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add hbig (hH' g (Finset.mem_union_left _ hg))))
        (hkept g (Finset.mem_union_left _ hg))))) ?_
    exact stability_arith hc (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc₂.le
      hc₃.le e₁ e₂ e₃ (min_le_left _ _) (min_le_right _ _)

end Stability

end BurtonKechris329
