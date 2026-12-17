/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SoficSectionConjecture.Defs

/-!
# A relation with separating finite models is sofic

Let `(S, ν)` be a topological space with a finite measure, and let `τ₀, τ₁, …` be homeomorphisms of
`S` which preserve `ν`. A *finite model* (`FiniteModel`) is a finite set `V` with a map `p : S → V`
all of whose fibres have the same measure, and with injective maps `σₙ : V → V` such that
`p (τₙ x) = σₙ (p x)`.

`isSoficRelation_of_finiteModels`: let `R` be a transitive relation on `S` such that `R x y` implies
`τₙ x = y` for some `n`. If a filter of finite models finally separates the points of every compact
subset of `S × S` which misses the diagonal, then the relation `(S, ν, R)` is sofic.

The proof is short because of the following choice. An element `φ` of the full pseudogroup agrees on
countably many disjoint Borel sets with one of the `τₙ`. Inside finitely many of them choose compact
sets which together with a compact set outside the domain of `φ` fill almost all of `S`; let `A` be
their union. In a model which separates these compact sets and their images, the points `p x ↦ p (φ x)`,
for `x ∈ A`, form a bijection `θ` between subsets of `V`, and `θ (p x) = p (φ x)` for *all* `x ∈ A`,
where both sides may be undefined. So `θ` is multiplicative, and has the right fixed points, at every
point of `V` which is the image of one good point of `S`.
-/

@[expose] public noncomputable section

namespace SoficSectionConjecture

open MeasureTheory Set Topology Filter
open scoped ENNReal

/-! ### Finite models -/

section Model

variable {S : Type*} [MeasurableSpace S]

/-- A finite model of a space `(S, ν)` with maps `τ₀, τ₁, …`. -/
structure FiniteModel (ν : Measure S) (τ : ℕ → S → S) where
  /-- The points of the model. -/
  V : Type
  [fintype : Fintype V]
  /-- The map to the model. -/
  p : S → V
  /-- The maps of the model. -/
  σ : ℕ → V → V
  measurable : ∀ v, MeasurableSet (p ⁻¹' {v})
  measure : ∀ v, ν (p ⁻¹' {v}) * Fintype.card V = ν univ
  semiconj : ∀ n x, p (τ n x) = σ n (p x)
  injective : ∀ n, Function.Injective (σ n)

attribute [instance] FiniteModel.fintype

namespace FiniteModel

variable {ν : Measure S} {τ : ℕ → S → S} (m : FiniteModel ν τ)

theorem preimage_eq (A : Set m.V) : m.p ⁻¹' A = ⋃ v ∈ A, m.p ⁻¹' {v} := by
  ext x
  simp

theorem measure_preimage (A : Set m.V) :
    ν (m.p ⁻¹' A) * Fintype.card m.V = A.ncard * ν univ := by
  classical
  have h : m.p ⁻¹' A = ⋃ v ∈ A.toFinset, m.p ⁻¹' {v} := by
    ext x
    simp
  have hdisj : (A.toFinset : Set m.V).PairwiseDisjoint fun v ↦ m.p ⁻¹' {v} := by
    intro v _ w _ hvw
    refine Set.disjoint_left.mpr fun x hx hy ↦ hvw ?_
    have h1 : m.p x = v := hx
    have h2 : m.p x = w := hy
    exact h1.symm.trans h2
  rw [h, measure_biUnion_finset hdisj fun v _ ↦ m.measurable v, Finset.sum_mul,
    Finset.sum_congr rfl fun v _ ↦ m.measure v, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card']

theorem nonempty (hν : ν univ ≠ 0) : Nonempty m.V := by
  by_contra h
  haveI : IsEmpty m.V := not_nonempty_iff.mp h
  haveI : IsEmpty S := Function.isEmpty m.p
  exact hν (by rw [univ_eq_empty_iff.mpr inferInstance, measure_empty])

/-- The proportion of a set of points of the model is the proportion of its preimage. -/
theorem ncard_div_card [IsFiniteMeasure ν] (hν : ν univ ≠ 0) (A : Set m.V) :
    (A.ncard : ℝ) / Nat.card m.V = ν.real (m.p ⁻¹' A) / ν.real univ := by
  haveI := m.nonempty hν
  have h := congrArg ENNReal.toReal (m.measure_preimage A)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
  have h1 : 0 < ν.real univ := ENNReal.toReal_pos hν (measure_ne_top ν univ)
  have h2 : (0 : ℝ) < Fintype.card m.V := by exact_mod_cast Fintype.card_pos
  rw [Nat.card_eq_fintype_card, div_eq_div_iff h2.ne' h1.ne']
  exact h.symm

end FiniteModel

end Model

/-- A relation which is a partial bijection comes from an element of `V ≃. V`. -/
theorem exists_pequiv {V : Type*} (r : V → V → Prop) (h1 : ∀ v w w', r v w → r v w' → w = w')
    (h2 : ∀ v v' w, r v w → r v' w → v = v') : ∃ θ : V ≃. V, ∀ v w, θ v = some w ↔ r v w := by
  classical
  have key : ∀ q : V → V → Prop, (∀ v w w', q v w → q v w' → w = w') →
      ∀ v w, (if h : ∃ w, q v w then some h.choose else none) = some w ↔ q v w := by
    intro q hq v w
    by_cases h : ∃ w, q v w
    · rw [dif_pos h, Option.some_inj]
      exact ⟨fun h3 ↦ h3 ▸ h.choose_spec, fun h3 ↦ hq v _ _ h.choose_spec h3⟩
    · rw [dif_neg h]
      exact ⟨fun h3 ↦ absurd h3 (by simp), fun h3 ↦ absurd ⟨w, h3⟩ h⟩
  exact ⟨⟨fun v ↦ if h : ∃ w, r v w then some h.choose else none,
    fun w ↦ if h : ∃ v, r v w then some h.choose else none, fun v w ↦
      (key (fun w v ↦ r v w) (fun w v v' ↦ h2 v v' w) w v).trans (key r h1 v w).symm⟩,
    fun v w ↦ key r h1 v w⟩

theorem abs_measureReal_sub_le {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {s t u : Set S} (h1 : s ⊆ t ∪ u) (h2 : t ⊆ s ∪ u) : |ν.real s - ν.real t| ≤ ν.real u := by
  have h3 := (measureReal_mono (μ := ν) h1).trans (measureReal_union_le t u)
  have h4 := (measureReal_mono (μ := ν) h2).trans (measureReal_union_le s u)
  rw [abs_le]
  constructor <;> linarith

/-! ### The pieces of an element of the full pseudogroup -/

section Pieces

variable {S : Type*} [TopologicalSpace S] (τ : ℕ → S ≃ₜ S)

/-- The homeomorphisms `1, 1, τ₀, τ₁, …`. -/
def shifted : ℕ → S ≃ₜ S
  | 0 => Homeomorph.refl S
  | 1 => Homeomorph.refl S
  | n + 2 => τ n

/-- The set of the points outside the domain of `φ`, then the set of the fixed points of `φ`, then
the sets where `φ` is `τ₀`, `τ₁`, …. -/
def piece (φ : S ≃. S) : ℕ → Set S
  | 0 => {x | φ x = none}
  | n + 1 => {x | φ x = some (shifted τ (n + 1) x)}

/-- The points which belong to the piece `n` and to no earlier piece. -/
def firstPiece (φ : S ≃. S) (n : ℕ) : Set S :=
  {x | x ∈ piece τ φ n ∧ ∀ k < n, x ∉ piece τ φ k}

variable {τ} {φ : S ≃. S}

theorem eq_of_mem_firstPiece {n k : ℕ} {x : S} (hn : x ∈ firstPiece τ φ n)
    (hk : x ∈ firstPiece τ φ k) : n = k := by
  rcases lt_trichotomy n k with h | h | h
  · exact absurd hn.1 (hk.2 n h)
  · exact h
  · exact absurd hk.1 (hn.2 k h)

theorem eq_none_of_mem_firstPiece {x : S} (h : x ∈ firstPiece τ φ 0) : φ x = none := h.1

theorem eq_some_of_mem_firstPiece {n : ℕ} (hn : n ≠ 0) {x : S} (h : x ∈ firstPiece τ φ n) :
    φ x = some (shifted τ n x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact h.1

theorem ne_zero_of_mem_firstPiece {n : ℕ} {x y : S} (h : x ∈ firstPiece τ φ n)
    (hy : φ x = some y) : n ≠ 0 := by
  rintro rfl
  rw [eq_none_of_mem_firstPiece h] at hy
  exact absurd hy (by simp)

theorem shifted_ne_of_mem_firstPiece {n : ℕ} (hn : 2 ≤ n) {x : S} (h : x ∈ firstPiece τ φ n) :
    shifted τ n x ≠ x := by
  intro h1
  refine h.2 1 (by omega) ?_
  change φ x = some x
  rw [eq_some_of_mem_firstPiece (by omega) h, h1]

theorem exists_mem_firstPiece {R : S → S → Prop} (hR : ∀ x y, R x y → ∃ n, τ n x = y)
    (hφ : ∀ x y, φ x = some y → R x y) (x : S) : ∃ n, x ∈ firstPiece τ φ n := by
  classical
  have h : ∃ n, x ∈ piece τ φ n := by
    cases hy : φ x with
    | none => exact ⟨0, hy⟩
    | some y =>
      obtain ⟨n, hn⟩ := hR x y (hφ x y hy)
      refine ⟨n + 2, ?_⟩
      change φ x = some (τ n x)
      rw [hn]
      exact hy
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk ↦ Nat.find_min h hk⟩

variable [T2Space S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {R : S → S → Prop}

theorem measurableSet_piece (hφ : IsPartialIsomorphism R φ) (n : ℕ) :
    MeasurableSet (piece τ φ n) := by
  have h0 : MeasurableSet {x | φ x = none} := by
    have h1 : {x | φ x = none} = {x | ∃ y ∈ (univ : Set S), φ x = some y}ᶜ := by
      ext x
      cases h : φ x <;> simp [h]
    rw [h1]
    exact (hφ.measurable_preimage univ MeasurableSet.univ).compl
  cases n with
  | zero => exact h0
  | succ n =>
    have hf : Measurable fun x ↦ (φ x).getD x := by
      intro B hB
      have h1 : (fun x ↦ (φ x).getD x) ⁻¹' B =
          {x | ∃ y ∈ B, φ x = some y} ∪ ({x | φ x = none} ∩ B) := by
        ext x
        cases h : φ x <;> simp [h]
      rw [h1]
      exact (hφ.measurable_preimage B hB).union (h0.inter hB)
    have h1 : piece τ φ (n + 1) =
        {x | φ x = none}ᶜ ∩ {x | (φ x).getD x = shifted τ (n + 1) x} := by
      ext x
      change φ x = some (shifted τ (n + 1) x) ↔ _
      cases h : φ x <;> simp [h]
    rw [h1]
    exact h0.compl.inter (measurableSet_eq_fun hf (shifted τ (n + 1)).continuous.measurable)

theorem measurableSet_firstPiece (hφ : IsPartialIsomorphism R φ) (n : ℕ) :
    MeasurableSet (firstPiece τ φ n) := by
  have h : firstPiece τ φ n = piece τ φ n ∩ ⋂ k, ⋂ (_ : k < n), (piece τ φ k)ᶜ := by
    ext x
    simp [firstPiece]
  rw [h]
  exact (measurableSet_piece hφ n).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_piece hφ k).compl)

variable {ν : Measure S}

omit [T2Space S] [SecondCountableTopology S] [BorelSpace S] in
theorem measurePreserving_shifted (hτ : ∀ n, MeasurePreserving (τ n) ν ν) (n : ℕ) :
    MeasurePreserving (shifted τ n) ν ν := by
  match n with
  | 0 => exact MeasurePreserving.id ν
  | 1 => exact MeasurePreserving.id ν
  | n + 2 => exact hτ n

/-- The elements of the full pseudogroup do not increase the measure of preimages. -/
theorem measure_partialPreimage_le (hτ : ∀ n, MeasurePreserving (τ n) ν ν)
    (hR : ∀ x y, R x y → ∃ n, τ n x = y) (hφ : IsPartialIsomorphism R φ) {B : Set S}
    (hB : MeasurableSet B) : ν {x | ∃ y ∈ B, φ x = some y} ≤ ν B := by
  let E : ℕ → Set S := fun n ↦ firstPiece τ φ n ∩ {x | ∃ y ∈ B, φ x = some y}
  have hE : ∀ n, MeasurableSet (E n) := fun n ↦
    (measurableSet_firstPiece hφ n).inter (hφ.measurable_preimage B hB)
  have hval : ∀ n, ∀ x ∈ E n, n ≠ 0 ∧ φ x = some (shifted τ n x) ∧ shifted τ n x ∈ B := by
    rintro n x ⟨hx, y, hy, hxy⟩
    have hn := ne_zero_of_mem_firstPiece hx hxy
    have h1 := eq_some_of_mem_firstPiece hn hx
    refine ⟨hn, h1, ?_⟩
    rw [h1] at hxy
    rwa [Option.some.inj hxy]
  have himage : ∀ n, MeasurableSet (shifted τ n '' E n) := fun n ↦
    (shifted τ n).measurableEmbedding.measurableSet_image' (hE n)
  have hmeas : ∀ n, ν (E n) = ν (shifted τ n '' E n) := by
    intro n
    have h1 := (measurePreserving_shifted hτ n).measure_preimage (himage n).nullMeasurableSet
    rwa [(shifted τ n).injective.preimage_image] at h1
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ shifted τ n '' E n) := by
    intro n k hnk
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx⟩
    refine hnk ?_
    obtain ⟨-, h1, -⟩ := hval n x hx
    obtain ⟨-, h2, -⟩ := hval k x' hx'
    rw [hxx] at h2
    have h3 : x = x' := φ.inj h1 h2
    rw [← h3] at hx'
    exact eq_of_mem_firstPiece hx.1 hx'.1
  calc ν {x | ∃ y ∈ B, φ x = some y} ≤ ν (⋃ n, E n) := by
        refine measure_mono fun x hx ↦ ?_
        obtain ⟨n, hn⟩ := exists_mem_firstPiece hR hφ.rel x
        exact mem_iUnion.mpr ⟨n, hn, hx⟩
    _ ≤ ∑' n, ν (E n) := measure_iUnion_le _
    _ = ∑' n, ν (shifted τ n '' E n) := tsum_congr hmeas
    _ = ν (⋃ n, shifted τ n '' E n) := (measure_iUnion hdisj himage).symm
    _ ≤ ν B := by
        refine measure_mono (iUnion_subset fun n ↦ ?_)
        rintro _ ⟨x, hx, rfl⟩
        exact (hval n x hx).2.2

/-- **The good set of an element of the full pseudogroup.** -/
theorem exists_good_set [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]
    (hR : ∀ x y, R x y → ∃ n, τ n x = y) (hφ : IsPartialIsomorphism R φ) {𝒩 : Type*} {l : Filter 𝒩}
    (m : 𝒩 → FiniteModel ν fun n ↦ τ n)
    (hsep : ∀ L : Set (S × S), IsCompact L → (∀ z ∈ L, z.1 ≠ z.2) →
      ∀ᶠ N in l, ∀ z ∈ L, (m N).p z.1 ≠ (m N).p z.2) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ A : Set S, MeasurableSet A ∧ ν Aᶜ ≤ δ ∧ ∀ᶠ N in l, ∃ θ : (m N).V ≃. (m N).V,
      (∀ x ∈ A, θ ((m N).p x) = (φ x).map (m N).p) ∧
      ∀ x ∈ A, ∀ y, φ x = some y → (m N).p y = (m N).p x → y = x := by
  -- compact sets inside the pieces
  obtain ⟨δ', hδ', hsum⟩ := ENNReal.exists_pos_sum_of_countable hδ ℕ
  have hK : ∀ n, ∃ K, K ⊆ firstPiece τ φ n ∧ IsCompact K ∧ ν (firstPiece τ φ n \ K) < δ' n :=
    fun n ↦ (measurableSet_firstPiece hφ n).exists_isCompact_sdiff_lt (measure_ne_top ν _)
      (by exact_mod_cast (hδ' n).ne')
  choose K hKsub hKc hKlt using hK
  have h1 : ν univ < ν (⋃ n, K n) + δ := by
    have h2 : (univ : Set S) ⊆ (⋃ n, K n) ∪ ⋃ n, firstPiece τ φ n \ K n := by
      intro x _
      obtain ⟨n, hn⟩ := exists_mem_firstPiece hR hφ.rel x
      by_cases h3 : x ∈ K n
      · exact Or.inl (mem_iUnion.mpr ⟨n, h3⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨n, hn, h3⟩)
    calc ν univ ≤ ν (⋃ n, K n) + ν (⋃ n, firstPiece τ φ n \ K n) :=
          (measure_mono h2).trans (measure_union_le _ _)
      _ ≤ ν (⋃ n, K n) + ∑' n, (δ' n : ℝ≥0∞) := by
          gcongr
          exact (measure_iUnion_le _).trans (_root_.tsum_le_tsum fun n ↦ (hKlt n).le)
      _ < ν (⋃ n, K n) + δ := ENNReal.add_lt_add_left (measure_ne_top ν _) hsum
  have h2 : Tendsto (fun n ↦ ν (accumulate K n) + δ) atTop (𝓝 (ν (⋃ n, K n) + δ)) :=
    (tendsto_measure_iUnion_accumulate (μ := ν) (f := K)).add_const δ
  obtain ⟨n₀, hn₀⟩ := (h2.eventually (lt_mem_nhds h1)).exists
  have hAm : MeasurableSet (accumulate K n₀) := (isCompact_accumulate hKc n₀).measurableSet
  have hAmem : ∀ x ∈ accumulate K n₀, ∃ n, n ≤ n₀ ∧ x ∈ K n := fun x hx ↦ mem_accumulate.mp hx
  refine ⟨accumulate K n₀, hAm, ?_, ?_⟩
  · rw [measure_compl hAm (measure_ne_top ν _), tsub_le_iff_left]
    exact hn₀.le
  -- the models which separate the compact sets and their images
  have hs1 : ∀ᶠ N in l, ∀ n ∈ Iic n₀, ∀ k ∈ Iic n₀, n ≠ k → ∀ x ∈ K n, ∀ y ∈ K k,
      (m N).p x ≠ (m N).p y := by
    refine (eventually_all_finite (finite_Iic n₀)).mpr fun n _ ↦
      (eventually_all_finite (finite_Iic n₀)).mpr fun k _ ↦ ?_
    by_cases hnk : n = k
    · exact Eventually.of_forall fun N h ↦ absurd hnk h
    · have h3 : ∀ z ∈ K n ×ˢ K k, z.1 ≠ z.2 := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩ (rfl : x = y)
        exact hnk (eq_of_mem_firstPiece (hKsub n hx) (hKsub k hy))
      filter_upwards [hsep _ ((hKc n).prod (hKc k)) h3] with N hN _ x hx y hy
      exact hN (x, y) ⟨hx, hy⟩
  have hs2 : ∀ᶠ N in l, ∀ n ∈ Iic n₀, ∀ k ∈ Iic n₀, n ≠ 0 → k ≠ 0 → n ≠ k → ∀ x ∈ K n, ∀ y ∈ K k,
      (m N).p (shifted τ n x) ≠ (m N).p (shifted τ k y) := by
    refine (eventually_all_finite (finite_Iic n₀)).mpr fun n _ ↦
      (eventually_all_finite (finite_Iic n₀)).mpr fun k _ ↦ ?_
    by_cases hnk : n = k
    · exact Eventually.of_forall fun N _ _ h ↦ absurd hnk h
    by_cases hn : n = 0
    · exact Eventually.of_forall fun N h ↦ absurd hn h
    by_cases hk : k = 0
    · exact Eventually.of_forall fun N _ h ↦ absurd hk h
    have h3 : ∀ z ∈ (shifted τ n '' K n) ×ˢ (shifted τ k '' K k), z.1 ≠ z.2 := by
      rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ h4
      have h5 := eq_some_of_mem_firstPiece hn (hKsub n hx)
      have h6 := eq_some_of_mem_firstPiece hk (hKsub k hy)
      change shifted τ n x = shifted τ k y at h4
      rw [← h4] at h6
      have h7 : x = y := φ.inj h5 h6
      rw [← h7] at hy
      exact hnk (eq_of_mem_firstPiece (hKsub n hx) (hKsub k hy))
    filter_upwards [hsep _ (((hKc n).image (shifted τ n).continuous).prod
      ((hKc k).image (shifted τ k).continuous)) h3] with N hN _ _ _ x hx y hy
    exact hN (shifted τ n x, shifted τ k y) ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  have hs3 : ∀ᶠ N in l, ∀ n ∈ Iic n₀, 2 ≤ n → ∀ x ∈ K n, (m N).p (shifted τ n x) ≠ (m N).p x := by
    refine (eventually_all_finite (finite_Iic n₀)).mpr fun n _ ↦ ?_
    by_cases hn : 2 ≤ n
    · have h3 : ∀ z ∈ (fun x ↦ (shifted τ n x, x)) '' K n, z.1 ≠ z.2 := by
        rintro _ ⟨x, hx, rfl⟩
        exact shifted_ne_of_mem_firstPiece hn (hKsub n hx)
      filter_upwards [hsep _ ((hKc n).image ((shifted τ n).continuous.prodMk continuous_id)) h3]
        with N hN _ x hx
      exact hN (shifted τ n x, x) ⟨x, hx, rfl⟩
    · exact Eventually.of_forall fun N h ↦ absurd h hn
  filter_upwards [hs1, hs2, hs3] with N hN1 hN2 hN3
  have hσ : ∀ n, ∃ s : (m N).V → (m N).V, Function.Injective s ∧
      ∀ x, (m N).p (shifted τ n x) = s ((m N).p x) := by
    intro n
    match n with
    | 0 => exact ⟨id, Function.injective_id, fun _ ↦ rfl⟩
    | 1 => exact ⟨id, Function.injective_id, fun _ ↦ rfl⟩
    | n + 2 => exact ⟨(m N).σ n, (m N).injective n, (m N).semiconj n⟩
  -- the value of `φ` at a good point
  have hgood : ∀ x ∈ accumulate K n₀, ∀ y, φ x = some y →
      ∃ n, n ≤ n₀ ∧ x ∈ K n ∧ n ≠ 0 ∧ y = shifted τ n x := by
    intro x hx y hy
    obtain ⟨n, hn, hxn⟩ := hAmem x hx
    have hn0 := ne_zero_of_mem_firstPiece (hKsub n hxn) hy
    refine ⟨n, hn, hxn, hn0, ?_⟩
    rw [eq_some_of_mem_firstPiece hn0 (hKsub n hxn)] at hy
    exact (Option.some.inj hy).symm
  obtain ⟨θ, hθ⟩ := exists_pequiv
    (fun v w ↦ ∃ x ∈ accumulate K n₀, ∃ y, φ x = some y ∧ (m N).p x = v ∧ (m N).p y = w)
    (by
      rintro v w w' ⟨x, hx, y, hy, hxv, hyw⟩ ⟨x', hx', y', hy', hxv', hyw'⟩
      obtain ⟨n, hn, hxn, -, rfl⟩ := hgood x hx y hy
      obtain ⟨k, hk, hxk, -, rfl⟩ := hgood x' hx' y' hy'
      have hnk : n = k := by
        by_contra h
        exact hN1 n hn k hk h x hxn x' hxk (hxv.trans hxv'.symm)
      subst hnk
      obtain ⟨s, -, hs⟩ := hσ n
      rw [← hyw, ← hyw', hs, hs, hxv, hxv'])
    (by
      rintro v v' w ⟨x, hx, y, hy, hxv, hyw⟩ ⟨x', hx', y', hy', hxv', hyw'⟩
      obtain ⟨n, hn, hxn, hn0, rfl⟩ := hgood x hx y hy
      obtain ⟨k, hk, hxk, hk0, rfl⟩ := hgood x' hx' y' hy'
      have hnk : n = k := by
        by_contra h
        exact hN2 n hn k hk hn0 hk0 h x hxn x' hxk (hyw.trans hyw'.symm)
      subst hnk
      obtain ⟨s, hsinj, hs⟩ := hσ n
      rw [hs] at hyw hyw'
      rw [← hxv, ← hxv']
      exact hsinj (hyw.trans hyw'.symm))
  refine ⟨θ, fun x hx ↦ ?_, fun x hx y hy hpy ↦ ?_⟩
  · cases hy : φ x with
    | some y => exact (hθ _ _).mpr ⟨x, hx, y, hy, rfl, rfl⟩
    | none =>
      rw [Option.map_none]
      by_contra h
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp h
      obtain ⟨x', hx', y', hy', hxx, -⟩ := (hθ _ _).mp hw
      obtain ⟨k, hk, hxk, hk0, -⟩ := hgood x' hx' y' hy'
      obtain ⟨n, hn, hxn⟩ := hAmem x hx
      have hn0 : n = 0 := by
        by_contra h1
        rw [eq_some_of_mem_firstPiece h1 (hKsub n hxn)] at hy
        exact absurd hy (by simp)
      exact hN1 k hk n hn (by omega) x' hxk x hxn hxx
  · obtain ⟨n, hn, hxn, hn0, rfl⟩ := hgood x hx y hy
    by_cases h2 : 2 ≤ n
    · exact absurd hpy (hN3 n hn h2 x hxn)
    · have h3 : n = 1 := by omega
      subst h3
      rfl

end Pieces

/-! ### The theorem -/

/-- **A relation with separating finite models is sofic.** -/
theorem isSoficRelation_of_finiteModels {S : Type*} [TopologicalSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {ν : Measure S}
    [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop] (hν : ν univ ≠ 0) (τ : ℕ → S ≃ₜ S)
    (hτ : ∀ n, MeasurePreserving (τ n) ν ν) {R : S → S → Prop}
    (htrans : ∀ x y z, R x y → R y z → R x z) (hR : ∀ x y, R x y → ∃ n, τ n x = y)
    {𝒩 : Type*} {l : Filter 𝒩} [l.NeBot] (m : 𝒩 → FiniteModel ν fun n ↦ τ n)
    (hsep : ∀ L : Set (S × S), IsCompact L → (∀ z ∈ L, z.1 ≠ z.2) →
      ∀ᶠ N in l, ∀ z ∈ L, (m N).p z.1 ≠ (m N).p z.2) : IsSoficRelation ν R := by
  classical
  intro F hF ε hε
  have hc : 0 < ν.real univ := ENNReal.toReal_pos hν (measure_ne_top ν univ)
  -- the elements of `F` and their products
  let F' : Finset (S ≃. S) := F ∪ Finset.image₂ PEquiv.trans F F
  have hF' : ∀ φ ∈ F', IsPartialIsomorphism R φ := by
    intro φ hφ
    rcases Finset.mem_union.mp hφ with h | h
    · exact hF φ h
    · obtain ⟨φ₁, h1, φ₂, h2, rfl⟩ := Finset.mem_image₂.mp h
      refine ⟨fun B hB ↦ ?_, fun A hA ↦ ?_, fun x z hxz ↦ ?_⟩
      · have h3 : {x | ∃ z ∈ B, (φ₁.trans φ₂) x = some z} =
            {x | ∃ y ∈ {y | ∃ z ∈ B, φ₂ y = some z}, φ₁ x = some y} := by
          ext x
          constructor
          · rintro ⟨z, hz, hxz⟩
            obtain ⟨y, hy, hyz⟩ := (PEquiv.trans_eq_some _ _ _ _).mp hxz
            exact ⟨y, ⟨z, hz, hyz⟩, hy⟩
          · rintro ⟨y, ⟨z, hz, hyz⟩, hy⟩
            exact ⟨z, hz, (PEquiv.trans_eq_some _ _ _ _).mpr ⟨y, hy, hyz⟩⟩
        rw [h3]
        exact (hF φ₁ h1).measurable_preimage _ ((hF φ₂ h2).measurable_preimage B hB)
      · have h3 : {z | ∃ x ∈ A, (φ₁.trans φ₂) x = some z} =
            {z | ∃ y ∈ {y | ∃ x ∈ A, φ₁ x = some y}, φ₂ y = some z} := by
          ext z
          constructor
          · rintro ⟨x, hx, hxz⟩
            obtain ⟨y, hy, hyz⟩ := (PEquiv.trans_eq_some _ _ _ _).mp hxz
            exact ⟨y, ⟨x, hx, hy⟩, hyz⟩
          · rintro ⟨y, ⟨x, hx, hy⟩, hyz⟩
            exact ⟨x, hx, (PEquiv.trans_eq_some _ _ _ _).mpr ⟨y, hy, hyz⟩⟩
        rw [h3]
        exact (hF φ₂ h2).measurable_image _ ((hF φ₁ h1).measurable_image A hA)
      · obtain ⟨y, hy, hyz⟩ := (PEquiv.trans_eq_some _ _ _ _).mp hxz
        exact htrans x y z ((hF φ₁ h1).rel x y hy) ((hF φ₂ h2).rel y z hyz)
  -- one model which is good for all of them
  have hδ : ENNReal.ofReal (ε / 3 * ν.real univ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hgood := fun φ : F' ↦ exists_good_set hR (hF' φ.1 φ.2) m hsep hδ
  choose A hAm hAν hAθ using hgood
  obtain ⟨N, hN⟩ := (eventually_all.mpr hAθ).exists
  choose θ hθ1 hθ2 using hN
  haveI := (m N).nonempty hν
  let Θ : (S ≃. S) → ((m N).V ≃. (m N).V) := fun φ ↦
    if h : φ ∈ F' then θ ⟨φ, h⟩ else PEquiv.refl _
  have hΘ : ∀ (φ : S ≃. S) (h : φ ∈ F'), ∀ x ∈ A ⟨φ, h⟩, Θ φ ((m N).p x) = (φ x).map (m N).p := by
    intro φ h x hx
    have h1 : Θ φ = θ ⟨φ, h⟩ := dif_pos h
    rw [h1]
    exact hθ1 ⟨φ, h⟩ x hx
  have hA : ∀ φ, ν.real (A φ)ᶜ ≤ ε / 3 * ν.real univ := fun φ ↦
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hAν φ)
  refine ⟨(m N).V, inferInstance, inferInstance, Θ, fun φ hφ ψ hψ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hφ' : φ ∈ F' := Finset.mem_union_left _ hφ
    have hψ' : ψ ∈ F' := Finset.mem_union_left _ hψ
    have hφψ' : φ.trans ψ ∈ F' := Finset.mem_union_right _ (Finset.mem_image₂_of_mem hφ hψ)
    have hsub : (m N).p ⁻¹' {v | Θ (φ.trans ψ) v ≠ ((Θ φ).trans (Θ ψ)) v} ⊆
        ((A ⟨φ, hφ'⟩)ᶜ ∪ (A ⟨φ.trans ψ, hφψ'⟩)ᶜ) ∪
          {x | ∃ y ∈ (A ⟨ψ, hψ'⟩)ᶜ, φ x = some y} := by
      intro x hx
      by_contra h
      have h1 : x ∈ A ⟨φ, hφ'⟩ := by
        by_contra h'
        exact h (Or.inl (Or.inl h'))
      have h2 : x ∈ A ⟨φ.trans ψ, hφψ'⟩ := by
        by_contra h'
        exact h (Or.inl (Or.inr h'))
      have h3 : ∀ y, φ x = some y → y ∈ A ⟨ψ, hψ'⟩ := by
        intro y hy
        by_contra h'
        exact h (Or.inr ⟨y, h', hy⟩)
      have hx' : Θ (φ.trans ψ) ((m N).p x) ≠ ((Θ φ).trans (Θ ψ)) ((m N).p x) := hx
      refine hx' ?_
      rw [hΘ _ hφψ' x h2]
      change ((φ x).bind ψ).map (m N).p = (Θ φ ((m N).p x)).bind (Θ ψ)
      rw [hΘ _ hφ' x h1]
      cases hy : φ x with
      | none => rfl
      | some y => exact (hΘ _ hψ' y (h3 y hy)).symm
    have h1 : ν.real {x | ∃ y ∈ (A ⟨ψ, hψ'⟩)ᶜ, φ x = some y} ≤ ν.real (A ⟨ψ, hψ'⟩)ᶜ :=
      ENNReal.toReal_mono (measure_ne_top ν _)
        (measure_partialPreimage_le hτ hR (hF φ hφ) (hAm _).compl)
    have h2 := (measureReal_mono (μ := ν) hsub).trans (measureReal_union_le _ _)
    have h3 := measureReal_union_le (μ := ν) (A ⟨φ, hφ'⟩)ᶜ (A ⟨φ.trans ψ, hφψ'⟩)ᶜ
    have h4 := hA ⟨φ, hφ'⟩
    have h5 := hA ⟨ψ, hψ'⟩
    have h6 := hA ⟨φ.trans ψ, hφψ'⟩
    have h7 := (m N).ncard_div_card hν {v | Θ (φ.trans ψ) v ≠ ((Θ φ).trans (Θ ψ)) v}
    have h8 : (0 : ℝ) < Nat.card (m N).V := by exact_mod_cast Nat.card_pos
    have h9 : ({v | Θ (φ.trans ψ) v ≠ ((Θ φ).trans (Θ ψ)) v}.ncard : ℝ) / Nat.card (m N).V ≤ ε := by
      rw [h7, div_le_iff₀ hc]
      linarith
    exact (div_le_iff₀ h8).mp h9
  · have hφ' : φ ∈ F' := Finset.mem_union_left _ hφ
    rw [(m N).ncard_div_card hν]
    change |ν.real ((m N).p ⁻¹' {v | Θ φ v = some v}) / ν.real univ -
      ν.real {x | φ x = some x} / ν.real univ| ≤ ε
    rw [← sub_div, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    refine (abs_measureReal_sub_le (u := (A ⟨φ, hφ'⟩)ᶜ) ?_ ?_).trans ((hA _).trans ?_)
    · intro x hx
      by_cases h1 : x ∈ A ⟨φ, hφ'⟩
      · have h2 : Θ φ ((m N).p x) = some ((m N).p x) := hx
        rw [hΘ _ hφ' x h1] at h2
        obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.mp h2
        have h3 := hθ2 ⟨φ, hφ'⟩ x h1 y hy hyx
        rw [h3] at hy
        exact Or.inl hy
      · exact Or.inr h1
    · intro x hx
      by_cases h1 : x ∈ A ⟨φ, hφ'⟩
      · refine Or.inl ?_
        have h2 : φ x = some x := hx
        change Θ φ ((m N).p x) = some ((m N).p x)
        rw [hΘ _ hφ' x h1, h2, Option.map_some]
      · exact Or.inr h1
    · nlinarith [mul_pos hε hc]

end SoficSectionConjecture
