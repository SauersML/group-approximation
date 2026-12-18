module

public import MixingOfAllOrders.Core

/-!
# Piece 6. From a locally compact group to a countable one

* `tendsto_of_central_countable`: for a countable group, mixing along a filter gives mixing of all
  orders along asymptotically central tuples. The sets are coded in `Γ → I → Bool`, where they
  become open and closed, and `no_witness` is applied there. Induction on the number of times.
* `openSubgroupsReach_comap`: open subgroups of a dense subgroup leave every compact set.
* `tendsto_of_central`: the same for a locally compact group. The times are moved into a countable
  dense subgroup by factors on the left that tend to 1.
-/

@[expose] public section

namespace MixingOfAllOrders

open MeasureTheory Filter
open scoped Topology
universe u

/-- The tuples of `k` times whose quotients `a i * (a j)⁻¹` are all far away. -/
def farApart (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) : Filter (Fin k → G) :=
  ⨅ (i : Fin k) (j : Fin k) (_ : i ≠ j), comap (fun a => a i * (a j)⁻¹) (cocompact G)

section Measure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Convergence to a product of measures may be tested with real numbers. -/
lemma tendsto_prod_iff_real {ι I : Type*} [Fintype I] {l : Filter ι} {s : ι → Set Ω}
    {A : I → Set Ω} :
    Tendsto (fun b => μ (s b)) l (𝓝 (∏ i, μ (A i))) ↔
      Tendsto (fun b => μ.real (s b)) l (𝓝 (∏ i, μ.real (A i))) := by
  have h := ENNReal.tendsto_toReal_iff (fi := l) (f := fun b => μ (s b))
    (fun b => measure_ne_top μ (s b)) (x := ∏ i, μ (A i))
    (ENNReal.prod_ne_top fun i _ => measure_ne_top μ (A i))
  rw [ENNReal.toReal_prod] at h
  simpa only [measureReal_def] using h.symm

/-- For at most one time, invariance is enough. -/
lemma measure_iInter_of_subsingleton {I : Type*} [Fintype I] [Subsingleton I]
    {s : I → Ω → Ω} (hs : ∀ i, MeasurePreserving (s i) μ μ) {A : I → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : μ (⋂ i, s i ⁻¹' A i) = ∏ i, μ (A i) := by
  rcases isEmpty_or_nonempty I with h | hI
  · simp
  · obtain ⟨i⟩ := hI
    have h1 : (⋂ j, s j ⁻¹' A j) = s i ⁻¹' A i := by
      ext x
      rw [Set.mem_iInter]
      refine ⟨fun h => h i, fun h j => ?_⟩
      rw [Subsingleton.elim j i]
      exact h
    rw [h1, (hs i).measure_preimage (hA i).nullMeasurableSet, Fintype.prod_subsingleton _ i]

lemma measureReal_iInter_le {I : Type*} [Fintype I] (S S' : I → Set Ω) :
    μ.real (⋂ i, S i) ≤ μ.real (⋂ i, S' i) + ∑ i, μ.real (S i \ S' i) := by
  have h : (⋂ i, S i) ⊆ (⋂ i, S' i) ∪ ⋃ i, (S i \ S' i) := by
    intro x hx
    by_cases hx' : x ∈ ⋂ i, S' i
    · exact Set.mem_union_left _ hx'
    · rw [Set.mem_iInter, not_forall] at hx'
      obtain ⟨i, hi⟩ := hx'
      exact Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, Set.mem_iInter.1 hx i, hi⟩)
  calc μ.real (⋂ i, S i)
      ≤ μ.real ((⋂ i, S' i) ∪ ⋃ i, (S i \ S' i)) := measureReal_mono h
    _ ≤ μ.real (⋂ i, S' i) + μ.real (⋃ i, (S i \ S' i)) := measureReal_union_le _ _
    _ ≤ μ.real (⋂ i, S' i) + ∑ i, μ.real (S i \ S' i) :=
        add_le_add le_rfl (measureReal_iUnion_fintype_le _)

lemma abs_measureReal_iInter_sub_le {I : Type*} [Fintype I] (S S' : I → Set Ω) :
    |μ.real (⋂ i, S i) - μ.real (⋂ i, S' i)| ≤
      ∑ i, (μ.real (S i \ S' i) + μ.real (S' i \ S i)) := by
  have h1 := measureReal_iInter_le (μ := μ) S S'
  have h2 := measureReal_iInter_le (μ := μ) S' S
  have h3 : 0 ≤ ∑ i, μ.real (S i \ S' i) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h4 : 0 ≤ ∑ i, μ.real (S' i \ S i) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  rw [Finset.sum_add_distrib, abs_le]
  constructor <;> linarith

end Measure

/-! ### Two times -/

section Countable
variable {Γ : Type u} [Group Γ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {t : Γ → Ω → Ω}

lemma tendsto_of_card_eq_two (hmul : ∀ g h, t (g * h) = t g ∘ t h)
    (ht : ∀ g, MeasurePreserving (t g) μ μ) {F : Filter Γ} (hmix : MixingAlong t μ F)
    {I : Type*} [Fintype I] (hI : Fintype.card I = 2) (d : ℕ → I → Γ)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop F)
    {A : I → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, t (d b i) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  classical
  obtain ⟨i, j, hij, huniv⟩ :=
    Finset.card_eq_two.1 (show (Finset.univ : Finset I).card = 2 by rw [Finset.card_univ, hI])
  have hset : ∀ b, (⋂ l, t (d b l) ⁻¹' A l) =
      t (d b i) ⁻¹' (A i ∩ t (d b j * (d b i)⁻¹) ⁻¹' A j) := by
    intro b
    ext x
    have hx : t (d b j * (d b i)⁻¹) (t (d b i) x) = t (d b j) x := by
      have h := congrFun (hmul (d b j * (d b i)⁻¹) (d b i)) x
      rw [inv_mul_cancel_right] at h
      exact h.symm
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, hx]
    refine ⟨fun h => ⟨h i, h j⟩, fun h l => ?_⟩
    have hl := Finset.mem_univ l
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with hl | hl
    · rw [hl]
      exact h.1
    · rw [hl]
      exact h.2
  rw [huniv, Finset.prod_pair hij]
  refine ((hmix _ _ (hA i) (hA j)).comp (hfar j i hij.symm)).congr fun b => ?_
  change μ (A i ∩ t (d b j * (d b i)⁻¹) ⁻¹' A j) = μ (⋂ l, t (d b l) ⁻¹' A l)
  rw [hset b, (ht (d b i)).measure_preimage
    ((hA i).inter ((ht _).measurable (hA j))).nullMeasurableSet]

/-! ### Coding in `Γ → I → Bool` -/

variable {I : Type u}

open Classical in
/-- The code of a point: which of the sets `A i` it visits, and when. -/
noncomputable def code (t : Γ → Ω → Ω) (A : I → Set Ω) (x : Ω) : Γ → I → Bool :=
  fun h i => decide (t h x ∈ A i)

/-- Time on codes: `(g c)(h) = c (h * g)`. -/
def shift (g : Γ) : (Γ → I → Bool) ≃ₜ (Γ → I → Bool) where
  toFun c h := c (h * g)
  invFun c h := c (h * g⁻¹)
  left_inv c := by
    funext h
    exact congrArg c (inv_mul_cancel_right h g)
  right_inv c := by
    funext h
    exact congrArg c (mul_inv_cancel_right h g)
  continuous_toFun := continuous_pi fun h => continuous_apply (h * g)
  continuous_invFun := continuous_pi fun h => continuous_apply (h * g⁻¹)

lemma shift_apply (g : Γ) (c : Γ → I → Bool) (h : Γ) : shift g c h = c (h * g) := rfl

lemma shift_mul (g h : Γ) : ⇑(shift (I := I) (g * h)) = shift g ∘ shift h := by
  funext c l
  rw [Function.comp_apply, shift_apply, shift_apply, shift_apply, mul_assoc]

lemma shift_code (hmul : ∀ g h, t (g * h) = t g ∘ t h) (A : I → Set Ω) (g : Γ) (x : Ω) :
    shift g (code t A x) = code t A (t g x) := by
  funext h i
  have h1 : t (h * g) x = t h (t g x) := congrFun (hmul h g) x
  simp only [shift_apply, code]
  rw [decide_eq_decide, h1]

lemma measurable_code (ht : ∀ g, Measurable (t g)) {A : I → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (code t A) := by
  refine measurable_pi_iff.2 fun h => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  have h1 : (fun x => code t A x h i) ⁻¹' {true} = t h ⁻¹' A i := by
    ext x
    simp [code]
  rw [h1]
  exact ht h (hA i)

lemma code_preimage (hmul : ∀ g h, t (g * h) = t g ∘ t h) (A : I → Set Ω) (g : Γ)
    (B : Set (Γ → I → Bool)) :
    code t A ⁻¹' (shift g ⁻¹' B) = t g ⁻¹' (code t A ⁻¹' B) := by
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, shift_code hmul, Set.mem_preimage, Set.mem_preimage]

/-! ### Three times and more -/

/-- `no_witness` for a space that isn't bundled. -/
lemma no_witness_unbundled [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Countable Γ]
    [Fintype I] [DecidableEq I] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [Nonempty X] (hk : 3 ≤ Fintype.card I)
    (T : Γ → X ≃ₜ X) (hmul : ∀ g h, ⇑(T (g * h)) = T g ∘ T h)
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : ∀ g, MeasurePreserving (T g) ν ν)
    (hcont : ContinuousTime (fun g => ⇑(T g)) ν)
    {F : Filter Γ} (hmix : MixingAlong (fun g => ⇑(T g)) ν F) (hreach : OpenSubgroupsReach F)
    (d : ℕ → I → Γ) (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => ν (⋂ j : J, T (d b j) ⁻¹' s j)) atTop (𝓝 (∏ j : J, ν (s j))))
    (i : I) (f : I → C(X, ℝ)) (hb : ∀ j x, |f j x| ≤ 1) (hcenter : ∫ x, f i x ∂ν = 0)
    (δ : ℝ) (hδ : 0 < δ) (hc : ∀ b, δ ≤ ∫ x, ∏ j, f j (T (d b j) x) ∂ν) : False := by
  let S : OAI.Rokhlin.ArrayObjects.StandardSpace.{u} :=
    ⟨X, inferInstance, inferInstance, inferInstance⟩
  letI : TopologicalSpace S := ‹TopologicalSpace X›
  haveI : CompactSpace S := ‹CompactSpace X›
  haveI : T2Space S := ‹T2Space X›
  haveI : SecondCountableTopology S := ‹SecondCountableTopology X›
  haveI : TopologicalSpace.MetrizableSpace S := ‹TopologicalSpace.MetrizableSpace X›
  haveI : BorelSpace S := ‹BorelSpace X›
  exact OAI.Rokhlin.ArrayObjects.no_witness (X := S) hk T hmul ⟨ν, inferInstance⟩ hν hcont hmix
    hreach d hcentral hrect i f hb hcenter δ hδ hc

variable [IsProbabilityMeasure μ]

/-- From all smaller numbers of times to `I`. If the limit were wrong, one indicator function,
centred, would give a witness along a subsequence. -/
lemma tendsto_of_three_le_card [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Countable Γ]
    [Fintype I] (hmul : ∀ g h, t (g * h) = t g ∘ t h) (ht : ∀ g, MeasurePreserving (t g) μ μ)
    (hcont : ContinuousTime t μ) {F : Filter Γ} (hmix : MixingAlong t μ F)
    (hreach : OpenSubgroupsReach F) (hk : 3 ≤ Fintype.card I) (d : ℕ → I → Γ)
    (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i)
    {A : I → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => μ (⋂ j : J, t (d b j) ⁻¹' s j)) atTop (𝓝 (∏ j : J, μ (s j)))) :
    Tendsto (fun b => μ (⋂ i, t (d b i) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  classical
  obtain ⟨i₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (by omega)
  -- the system of codes
  have htm : ∀ g, Measurable (t g) := fun g => (ht g).measurable
  have hcode : Measurable (code t A) := measurable_code htm hA
  have hshift : ∀ g : Γ, Measurable (shift (I := I) g) := fun g => (shift g).continuous.measurable
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ.map (code t A) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff hcode.aemeasurable).2 inferInstance
  have hνapp : ∀ B, MeasurableSet B → ν B = μ (code t A ⁻¹' B) := by
    intro B hB
    rw [hν, Measure.map_apply hcode hB]
  have hνinv : ∀ g : Γ, MeasurePreserving (shift (I := I) g) ν ν := by
    intro g
    refine ⟨hshift g, Measure.ext fun B hB => ?_⟩
    rw [Measure.map_apply (hshift g) hB, hνapp _ (hshift g hB), hνapp _ hB, code_preimage hmul,
      (ht g).measure_preimage (hcode hB).nullMeasurableSet]
  have hνcont : ContinuousTime (fun g : Γ => ⇑(shift (I := I) g)) ν := by
    intro B hB
    rw [hνapp B hB]
    refine (hcont _ (hcode hB)).congr fun g => ?_
    rw [hνapp _ (hB.inter (hshift g hB)), Set.preimage_inter, code_preimage hmul]
  have hνmix : MixingAlong (fun g : Γ => ⇑(shift (I := I) g)) ν F := by
    intro B C hB hC
    rw [hνapp B hB, hνapp C hC]
    refine (hmix _ _ (hcode hB) (hcode hC)).congr fun g => ?_
    rw [hνapp _ (hB.inter (hshift g hC)), Set.preimage_inter, code_preimage hmul]
  have hνrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set (Γ → I → Bool),
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => ν (⋂ j : J, shift (d b j) ⁻¹' s j)) atTop (𝓝 (∏ j : J, ν (s j))) := by
    intro J hJ s hs
    have h1 : (∏ j : J, ν (s j)) = ∏ j : J, μ (code t A ⁻¹' s j) :=
      Finset.prod_congr rfl fun j _ => hνapp _ (hs j)
    rw [h1]
    refine (hrect J hJ (fun j => code t A ⁻¹' s j) fun j => hcode (hs j)).congr fun b => ?_
    rw [hνapp _ (MeasurableSet.iInter fun j : J => hshift (d b j) (hs j)), Set.preimage_iInter]
    simp only [code_preimage hmul]
  -- the functions
  have hcφ : ∀ j : I, Continuous fun c : Γ → I → Bool => if c 1 j then (1 : ℝ) else 0 := by
    intro j
    have h1 : Continuous fun c : Γ → I → Bool => c 1 j := continuous_apply_apply 1 j
    exact (continuous_of_discreteTopology (f := fun q : Bool => if q then (1 : ℝ) else 0)).comp h1
  obtain ⟨φ, hφ⟩ : ∃ φ : I → C(Γ → I → Bool, ℝ), ∀ j c, φ j c = if c 1 j then (1 : ℝ) else 0 :=
    ⟨fun j => ⟨_, hcφ j⟩, fun _ _ => rfl⟩
  have hφ01 : ∀ j c, φ j c = 0 ∨ φ j c = 1 := by
    intro j c
    rw [hφ]
    by_cases h : c 1 j = true
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have hφcode : ∀ j y, φ j (code t A y) = (t 1 ⁻¹' A j).indicator (fun _ => (1 : ℝ)) y := by
    intro j y
    rw [hφ]
    by_cases h : t 1 y ∈ A j
    · rw [Set.indicator_of_mem (Set.mem_preimage.2 h)]
      simp [code, h]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_preimage.1 h'))]
      simp [code, h]
  have hone : ∀ g y, t 1 (t g y) = t g y := by
    intro g y
    have h := congrFun (hmul 1 g) y
    rw [one_mul] at h
    exact h.symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = μ.real (A i₀) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact measureReal_nonneg
  have hc1 : c ≤ 1 := by
    rw [hc]
    exact measureReal_le_one
  have hind : ∀ B : Set Ω, MeasurableSet B →
      Integrable (B.indicator fun _ => (1 : ℝ)) μ := fun B hB =>
    (integrable_const (1 : ℝ)).indicator hB
  -- the sets, and the error `D`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → I → Set Ω, ∀ b j, S b j = t (d b j) ⁻¹' A j :=
    ⟨fun b j => t (d b j) ⁻¹' A j, fun _ _ => rfl⟩
  have hSm : ∀ b j, MeasurableSet (S b j) := by
    intro b j
    rw [hS]
    exact htm _ (hA j)
  have hφS : ∀ b j y, φ j (shift (d b j) (code t A y)) = if y ∈ S b j then (1 : ℝ) else 0 := by
    intro b j y
    rw [shift_code hmul, hφcode, hS]
    by_cases h : t (d b j) y ∈ A j
    · rw [ite_eq_left (Set.mem_preimage.2 h), Set.indicator_of_mem]
      rw [Set.mem_preimage, hone]
      exact h
    · rw [ite_eq_right (fun h' => h (Set.mem_preimage.1 h')), Set.indicator_of_notMem]
      rw [Set.mem_preimage, hone]
      exact h
  obtain ⟨J, hJ⟩ : ∃ J : Finset I, J = Finset.univ.erase i₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ b,
      D b = μ.real (⋂ j, S b j) - c * μ.real (⋂ j : J, S b j) := ⟨_, fun _ => rfl⟩
  have key : ∀ σ : ℝ, |σ| = 1 → ∀ δ : ℝ, 0 < δ → ¬ ∃ᶠ b in atTop, δ ≤ σ * D b := by
    intro σ hσ δ hδ hfreq
    obtain ⟨ψ, hψ, hψD⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨f, hf0, hf1⟩ : ∃ f : I → C(Γ → I → Bool, ℝ),
        (∀ x, f i₀ x = σ * (φ i₀ x - c)) ∧ ∀ j, j ≠ i₀ → ∀ x, f j x = φ j x := by
      refine ⟨fun j => if j = i₀ then
        ⟨fun x => σ * (φ i₀ x - c),
          continuous_const.mul ((φ i₀).continuous.sub continuous_const)⟩ else φ j, ?_, ?_⟩
      · intro x
        simp
      · intro j hj x
        simp [hj]
    have hint : ∀ b, ∫ x, ∏ j, f j (shift (d b j) x) ∂ν = σ * D b := by
      intro b
      have hcf : Continuous fun x : Γ → I → Bool => ∏ j, f j (shift (d b j) x) :=
        continuous_finsetProd _ fun j _ => (f j).continuous.comp (shift (d b j)).continuous
      have hm1 : MeasurableSet (⋂ j, S b j) := MeasurableSet.iInter fun j => hSm b j
      have hm2 : MeasurableSet (⋂ j : J, S b j) := MeasurableSet.iInter fun j => hSm b j
      have hlogic : ∀ (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)],
          σ * ((if p then (1 : ℝ) else 0) - c) * (if q then (1 : ℝ) else 0) =
            σ * ((if p ∧ q then (1 : ℝ) else 0) - c * (if q then (1 : ℝ) else 0)) := by
        intro p q _ _ _
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
      have hpt : ∀ y, ∏ j, f j (shift (d b j) (code t A y)) =
          σ * ((⋂ j, S b j).indicator (fun _ => (1 : ℝ)) y -
            c * (⋂ j : J, S b j).indicator (fun _ => (1 : ℝ)) y) := by
        intro y
        have h2 : ∏ j ∈ J, f j (shift (d b j) (code t A y)) =
            if ∀ j ∈ J, y ∈ S b j then (1 : ℝ) else 0 := by
          have h3 : ∀ j ∈ J, f j (shift (d b j) (code t A y)) =
              if y ∈ S b j then (1 : ℝ) else 0 := by
            intro j hj
            rw [hJ] at hj
            rw [hf1 j (Finset.ne_of_mem_erase hj), hφS]
          rw [Finset.prod_congr rfl h3]
          by_cases h : ∀ j ∈ J, y ∈ S b j
          · rw [if_pos h]
            exact Finset.prod_eq_one fun j hj => if_pos (h j hj)
          · rw [if_neg h]
            obtain ⟨j, hj⟩ := not_forall.1 h
            obtain ⟨hj, hn⟩ := Classical.not_imp.1 hj
            exact Finset.prod_eq_zero hj (if_neg hn)
        have m1 : (⋂ j, S b j).indicator (fun _ => (1 : ℝ)) y =
            if y ∈ S b i₀ ∧ ∀ j ∈ J, y ∈ S b j then (1 : ℝ) else 0 := by
          rw [Set.indicator_apply]
          refine if_congr ?_ rfl rfl
          rw [Set.mem_iInter]
          refine ⟨fun h => ⟨h i₀, fun j _ => h j⟩, fun h j => ?_⟩
          by_cases hj : j = i₀
          · rw [hj]
            exact h.1
          · refine h.2 j ?_
            rw [hJ]
            exact Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
        have m2 : (⋂ j : J, S b j).indicator (fun _ => (1 : ℝ)) y =
            if ∀ j ∈ J, y ∈ S b j then (1 : ℝ) else 0 := by
          rw [Set.indicator_apply]
          refine if_congr ?_ rfl rfl
          rw [Set.mem_iInter]
          exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← hJ, h2, hf0, hφS, m1, m2]
        exact hlogic _ _
      rw [hν, integral_map hcode.aemeasurable hcf.aestronglyMeasurable]
      simp only [hpt]
      rw [integral_const_mul, integral_sub (hind _ hm1) ((hind _ hm2).const_mul c),
        integral_const_mul, integral_indicator_const (1 : ℝ) hm1,
        integral_indicator_const (1 : ℝ) hm2, hD, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    refine no_witness_unbundled hk (fun g => shift g) shift_mul ν hνinv hνcont hνmix hreach
      (fun n => d (ψ n)) (fun i g => (hcentral i g).comp hψ.tendsto_atTop)
      (fun J' hJ' s hs => (hνrect J' hJ' s hs).comp hψ.tendsto_atTop) i₀ f ?_ ?_ δ hδ ?_
    · intro j x
      by_cases hj : j = i₀
      · rw [hj, hf0, abs_mul, hσ, one_mul, abs_le]
        rcases hφ01 i₀ x with h | h <;> rw [h] <;> constructor <;> linarith
      · rw [hf1 j hj]
        rcases hφ01 j x with h | h <;> rw [h] <;> norm_num
    · have hm := htm 1 (hA i₀)
      have h1 : μ.real (t 1 ⁻¹' A i₀) = c := by
        rw [hc]
        exact (ht 1).measureReal_preimage (hA i₀).nullMeasurableSet
      rw [hν, integral_map hcode.aemeasurable (f i₀).continuous.aestronglyMeasurable]
      simp only [hf0, hφcode]
      rw [integral_const_mul, integral_sub (hind _ hm) (integrable_const c),
        integral_indicator_const (1 : ℝ) hm, h1]
      simp
    · intro n
      exact (hψD n).trans_eq (hint (ψ n)).symm
  have hD0 : Tendsto D atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · by_contra h
      rw [not_eventually] at h
      exact key (-1) (by norm_num) (-r) (by linarith)
        (h.mono fun b hb => by linarith [not_lt.1 hb])
    · by_contra h
      rw [not_eventually] at h
      exact key 1 (by norm_num) r hr (h.mono fun b hb => by linarith [not_lt.1 hb])
  -- the limit
  have hJne : J ≠ Finset.univ := by
    rw [hJ]
    exact Finset.erase_ne_self.2 (Finset.mem_univ i₀)
  have hR : Tendsto (fun b => μ.real (⋂ j : J, t (d b j) ⁻¹' A j)) atTop
      (𝓝 (∏ j : J, μ.real (A j))) :=
    tendsto_prod_iff_real.1 (hrect J hJne (fun j => A j) fun j => hA j)
  rw [tendsto_prod_iff_real]
  have hprod : 0 + c * ∏ j : J, μ.real (A j) = ∏ i, μ.real (A i) := by
    rw [zero_add, Finset.prod_coe_sort J fun j => μ.real (A j), hJ, hc]
    exact Finset.mul_prod_erase Finset.univ (fun j => μ.real (A j)) (Finset.mem_univ i₀)
  have h := hD0.add (hR.const_mul c)
  rw [hprod] at h
  refine h.congr fun b => ?_
  change D b + c * μ.real (⋂ j : J, t (d b j) ⁻¹' A j) = μ.real (⋂ i, t (d b i) ⁻¹' A i)
  rw [hD]
  simp only [hS]
  exact sub_add_cancel _ _

/-- 6.1 The countable group. Induction on the number of times; `Ω` is coded in `𝒜^Γ` with
`𝒜 = I → Bool`, `(g c)(h) = c (h * g)`, so that the sets `A i` become open and closed. The lower
orders are needed for all measurable sets, on `Ω`, and are carried over by the coding. -/
theorem tendsto_of_central_countable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Countable Γ] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {t : Γ → Ω → Ω}
    (hmul : ∀ g h, t (g * h) = t g ∘ t h) (ht : ∀ g, MeasurePreserving (t g) μ μ)
    (hcont : ContinuousTime t μ) {F : Filter Γ} (hmix : MixingAlong t μ F)
    (hreach : OpenSubgroupsReach F) {k : ℕ} (d : ℕ → Fin k → Γ)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop F)
    (hcentral : ∀ i, AsymptoticallyCentral fun b => d b i)
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, t (d b i) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  have key : ∀ n : ℕ, ∀ (I : Type u) [Fintype I], Fintype.card I = n → ∀ d : ℕ → I → Γ,
      (∀ i j, i ≠ j → Tendsto (fun b => d b i * (d b j)⁻¹) atTop F) →
      (∀ i, AsymptoticallyCentral fun b => d b i) →
      ∀ A : I → Set Ω, (∀ i, MeasurableSet (A i)) →
        Tendsto (fun b => μ (⋂ i, t (d b i) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro I _ hn d hfar hcentral A hA
      rcases Nat.lt_or_ge n 3 with h3 | h3
      · rcases Nat.lt_or_ge n 2 with h2 | h2
        · haveI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.1 (by omega)
          exact tendsto_const_nhds.congr fun b =>
            (measure_iInter_of_subsingleton (fun i => ht (d b i)) hA).symm
        · exact tendsto_of_card_eq_two hmul ht hmix (by omega) d hfar hA
      · refine tendsto_of_three_le_card hmul ht hcont hmix hreach (by omega) d hcentral hA ?_
        intro J hJ s hs
        have hcard : Fintype.card J < n := by
          rw [Fintype.card_coe, ← hn, ← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hJ)
        exact ih _ hcard J rfl (fun b j => d b j)
          (fun i j hij => hfar i j fun h => hij (Subtype.ext h)) (fun j => hcentral j) s hs
  have h := key k (ULift.{u} (Fin k)) (by simp) (fun b i => d b i.down)
    (fun i j hij => hfar _ _ fun h => hij (ULift.down_injective h)) (fun i => hcentral i.down)
    (fun i => A i.down) fun i => hA i.down
  have hprod : (∏ i : ULift.{u} (Fin k), μ (A i.down)) = ∏ i, μ (A i) :=
    Equiv.ulift.prod_comp fun i => μ (A i)
  rw [hprod] at h
  refine h.congr fun b => congrArg μ ?_
  exact Equiv.ulift.surjective.iInter_comp fun i => t (d b i) ⁻¹' A i

end Countable

/-! ### Locally compact groups -/

/-- A separable group has a countable dense subgroup. -/
lemma exists_countable_dense_subgroup (G : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace.SeparableSpace G] :
    ∃ Γ : Subgroup G, Countable Γ ∧ Dense (Γ : Set G) := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense G
  haveI := hs.to_subtype
  refine ⟨Subgroup.closure s, ?_, hd.mono Subgroup.subset_closure⟩
  rw [FreeGroup.closure_eq_range]
  exact (MonoidHom.rangeRestrict_surjective _).countable

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- Factors that tend to 1 don't bring a time back that goes to infinity. -/
lemma tendsto_mul_mul_cocompact {ι : Type*} {l : Filter ι} {v w c : ι → G}
    (hv : Tendsto v l (𝓝 1)) (hw : Tendsto w l (𝓝 1)) (hc : Tendsto c l (cocompact G)) :
    Tendsto (fun b => v b * c b * (w b)⁻¹) l (cocompact G) := by
  obtain ⟨N, hN, hN1⟩ := exists_compact_mem_nhds (1 : G)
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  have hK' : IsCompact ((fun p : (G × G) × G => p.1.1⁻¹ * p.1.2 * p.2) '' ((N ×ˢ K) ×ˢ N)) :=
    ((hN.prod hK).prod hN).image (by fun_prop)
  filter_upwards [hv.eventually_mem hN1, hw.eventually_mem hN1,
    hc.eventually_mem hK'.compl_mem_cocompact] with b hvb hwb hcb
  refine Set.mem_compl fun hmem => hcb ?_
  refine ⟨((v b, v b * c b * (w b)⁻¹), w b), Set.mk_mem_prod (Set.mk_mem_prod hvb hmem) hwb, ?_⟩
  simp [mul_assoc]

section Moving
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MulAction G Ω]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [TopologicalSpace G] in
/-- How much a factor on the left changes a set, whatever stands on its right. -/
lemma measureReal_sdiff_add_sdiff_smul
    (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ) (e g : G) {A : Set Ω}
    (hA : MeasurableSet A) :
    μ.real (((fun x : Ω => g • x) ⁻¹' A) \ ((fun x : Ω => (e * g) • x) ⁻¹' A)) +
      μ.real (((fun x : Ω => (e * g) • x) ⁻¹' A) \ ((fun x : Ω => g • x) ⁻¹' A)) =
      2 * (μ.real A - μ.real (A ∩ (fun x : Ω => e • x) ⁻¹' A)) := by
  have hE : MeasurableSet ((fun x : Ω => e • x) ⁻¹' A) := (hmp e).measurable hA
  have hEA : μ.real ((fun x : Ω => e • x) ⁻¹' A) = μ.real A :=
    (hmp e).measureReal_preimage hA.nullMeasurableSet
  have h1 : ((fun x : Ω => g • x) ⁻¹' A) \ ((fun x : Ω => (e * g) • x) ⁻¹' A) =
      (fun x : Ω => g • x) ⁻¹' (A \ ((fun x : Ω => e • x) ⁻¹' A)) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, mul_smul]
  have h2 : ((fun x : Ω => (e * g) • x) ⁻¹' A) \ ((fun x : Ω => g • x) ⁻¹' A) =
      (fun x : Ω => g • x) ⁻¹' (((fun x : Ω => e • x) ⁻¹' A) \ A) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, mul_smul]
  rw [h1, h2, (hmp g).measureReal_preimage (hA.diff hE).nullMeasurableSet,
    (hmp g).measureReal_preimage (hE.diff hA).nullMeasurableSet]
  have h3 := measureReal_inter_add_sdiff (μ := μ) (s := A) hE
  have h4 := measureReal_inter_add_sdiff (μ := μ) (s := (fun x : Ω => e • x) ⁻¹' A) hA
  rw [Set.inter_comm, hEA] at h4
  linarith

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
/-- Factors on the left that tend to 1 don't change the limit. -/
lemma tendsto_sub_of_tendsto_one (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ) {I : Type*} [Fintype I]
    {a e : ℕ → I → G} (he : ∀ i, Tendsto (fun b => e b i) atTop (𝓝 1))
    {A : I → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ.real (⋂ i, (fun x : Ω => a b i • x) ⁻¹' A i) -
      μ.real (⋂ i, (fun x : Ω => (e b i * a b i) • x) ⁻¹' A i)) atTop (𝓝 0) := by
  have h0 : ∀ i, Tendsto (fun b => 2 * (μ.real (A i) -
      μ.real (A i ∩ (fun x : Ω => e b i • x) ⁻¹' A i))) atTop (𝓝 0) := by
    intro i
    have h1 : Tendsto (fun b => μ.real (A i ∩ (fun x : Ω => e b i • x) ⁻¹' A i)) atTop
        (𝓝 (μ.real (A i))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ (A i))).comp ((hcont (A i) (hA i)).comp (he i))
    have h2 := (h1.const_sub (μ.real (A i))).const_mul 2
    rwa [sub_self, mul_zero] at h2
  have h3 : Tendsto (fun b => ∑ i, 2 * (μ.real (A i) -
      μ.real (A i ∩ (fun x : Ω => e b i • x) ⁻¹' A i))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => h0 i
    rwa [Finset.sum_const_zero] at h
  refine squeeze_zero_norm (fun b => ?_) h3
  rw [Real.norm_eq_abs]
  refine (abs_measureReal_iInter_sub_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (measureReal_sdiff_add_sdiff_smul hmp (e b i) (a b i) (hA i)).le

end Moving

variable [SecondCountableTopology G] [T2Space G]

/-- 6.2 Open subgroups of a dense subgroup are dense in open subgroups of `G`. -/
theorem openSubgroupsReach_comap
    (hopen : ∀ H : Subgroup G, IsOpen (H : Set G) → ¬ IsCompact (H : Set G))
    (Γ : Subgroup G) (hΓ : Dense (Γ : Set G)) :
    OpenSubgroupsReach (comap ((↑) : Γ → G) (cocompact G)) := by
  intro H hH
  obtain ⟨W, hW, hWH⟩ := isOpen_induced_iff.1 hH
  have hmem : ∀ γ : Γ, (γ : G) ∈ W ↔ γ ∈ H := by
    intro γ
    have h : γ ∈ ((↑) ⁻¹' W : Set Γ) ↔ γ ∈ (H : Set Γ) := by rw [hWH]
    exact h
  obtain ⟨V, hV⟩ : ∃ V : Subgroup G, V = H.map Γ.subtype := ⟨_, rfl⟩
  have hsub : W ⊆ (V.topologicalClosure : Set G) := by
    intro x hx
    rw [Subgroup.topologicalClosure_coe, mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hy, hyΓ⟩ := hΓ.inter_open_nonempty (O ∩ W) (hO.inter hW) ⟨x, hxO, hx⟩
    refine ⟨y, hy.1, ?_⟩
    rw [hV]
    exact SetLike.mem_coe.2 (Subgroup.mem_map.2 ⟨⟨y, hyΓ⟩, (hmem ⟨y, hyΓ⟩).1 hy.2, rfl⟩)
  have hVopen : IsOpen (V.topologicalClosure : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (mem_of_superset (hW.mem_nhds ((hmem 1).2 H.one_mem)) hsub)
  have hleave : ∀ K : Set G, IsCompact K → ∃ h : Γ, h ∈ H ∧ (h : G) ∉ K := by
    intro K hK
    by_contra hcon
    refine hopen _ hVopen (hK.of_isClosed_subset V.isClosed_topologicalClosure ?_)
    rw [Subgroup.topologicalClosure_coe]
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    rw [hV] at hx
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 (SetLike.mem_coe.1 hx)
    exact not_not.1 fun hn => hcon ⟨h, hh, hn⟩
  let K := CompactExhaustion.choice G
  choose h hhH hhK using fun n => hleave (K n) (K.isCompact n)
  refine ⟨h, hhH, tendsto_comap_iff.2 (hasBasis_cocompact.tendsto_right_iff.2 fun C hC => ?_)⟩
  obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hC
  filter_upwards [eventually_ge_atTop n] with m hm
  exact Set.mem_compl fun hmC => hhK m (K.subset hm (hn hmC))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MulAction G Ω]

/-- 6.3 **Theorem A.** A continuous mixing action, by measure preserving maps, of a locally compact,
second countable Hausdorff group without a compact open subgroup is mixing of all orders along every
sequence of tuples that are asymptotically central and far apart. For `k ≥ 2` this says something
only where such tuples exist.

Proof: let `Γ` be a countable dense subgroup with the topology of `G`. The tuples are moved into `Γ`
by factors on the left that tend to 1, and there `tendsto_of_central_countable` applies. -/
theorem tendsto_of_central
    (hopen : ∀ H : Subgroup G, IsOpen (H : Set G) → ¬ IsCompact (H : Set G))
    (hmp : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hcont : ContinuousTime (fun (g : G) (x : Ω) => g • x) μ)
    (hmix : MixingAlong (fun (g : G) (x : Ω) => g • x) μ (cocompact G))
    {k : ℕ} (a : ℕ → Fin k → G)
    (hfar : ∀ i j, i ≠ j → Tendsto (fun b => a b i * (a b j)⁻¹) atTop (cocompact G))
    (hcentral : ∀ i, AsymptoticallyCentral fun b => a b i)
    {A : Fin k → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun b => μ (⋂ i, (fun x => a b i • x) ⁻¹' A i)) atTop (𝓝 (∏ i, μ (A i))) := by
  obtain ⟨Γ, hΓc, hΓd⟩ := exists_countable_dense_subgroup G
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hex : ∀ b i, ∃ γ : Γ, (γ : G) * (a b i)⁻¹ ∈ V b := by
    intro b i
    have hc : Continuous fun y : G => y * (a b i)⁻¹ := by fun_prop
    have hn : (fun y : G => y * (a b i)⁻¹) ⁻¹' V b ∈ 𝓝 (a b i) :=
      hc.tendsto' _ _ (mul_inv_cancel (a b i)) (hV.mem b)
    obtain ⟨y, hy, hyV⟩ := hΓd.inter_nhds_nonempty hn
    exact ⟨⟨y, hy⟩, hyV⟩
  choose γ hγ using hex
  obtain ⟨e, he⟩ : ∃ e : ℕ → Fin k → G, ∀ b i, e b i = (γ b i : G) * (a b i)⁻¹ :=
    ⟨fun b i => (γ b i : G) * (a b i)⁻¹, fun _ _ => rfl⟩
  have he1 : ∀ i, Tendsto (fun b => e b i) atTop (𝓝 1) := fun i =>
    hV.tendsto fun b => by
      rw [he]
      exact hγ b i
  have hea : ∀ b i, e b i * a b i = γ b i := fun b i => by rw [he, inv_mul_cancel_right]
  have hfar' : ∀ i j, i ≠ j →
      Tendsto (fun b => γ b i * (γ b j)⁻¹) atTop (comap ((↑) : Γ → G) (cocompact G)) := by
    intro i j hij
    refine tendsto_comap_iff.2 ?_
    refine (tendsto_mul_mul_cocompact (he1 i) (he1 j) (hfar i j hij)).congr fun b => ?_
    rw [Function.comp_apply, Subgroup.coe_mul, Subgroup.coe_inv, ← hea, ← hea]
    simp [mul_assoc]
  have hcentral' : ∀ i, AsymptoticallyCentral fun b => γ b i := by
    intro i g
    refine tendsto_subtype_rng.2 ?_
    have h : Tendsto (fun b => e b i * (a b i * (g : G) * (a b i)⁻¹) * (e b i)⁻¹) atTop
        (𝓝 (1 * (g : G) * 1⁻¹)) := ((he1 i).mul (hcentral i g)).mul (he1 i).inv
    rw [one_mul, inv_one, mul_one] at h
    refine h.congr fun b => ?_
    change _ = ((γ b i * g * (γ b i)⁻¹ : Γ) : G)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hea]
    simp [mul_assoc]
  have hmain := tendsto_of_central_countable (μ := μ) (t := fun (g : Γ) (x : Ω) => (g : G) • x)
    (F := comap ((↑) : Γ → G) (cocompact G))
    (fun g h => funext fun x => mul_smul (g : G) (h : G) x) (fun g => hmp g)
    (fun B hB => (hcont B hB).comp (continuous_subtypeVal.tendsto' (1 : Γ) 1 rfl))
    (fun B C hB hC => (hmix B C hB hC).comp tendsto_comap)
    (openSubgroupsReach_comap hopen Γ hΓd) γ hfar' hcentral' hA
  rw [tendsto_prod_iff_real] at hmain ⊢
  have hdiff := tendsto_sub_of_tendsto_one hmp hcont (a := a) he1 hA
  simpa only [hea, sub_add_cancel, zero_add] using hdiff.add hmain

end MixingOfAllOrders
