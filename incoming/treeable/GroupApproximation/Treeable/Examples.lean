import GroupApproximation.Treeable.GoesUp
import GroupApproximation.Treeable.Restrict
import GroupApproximation.Treeable.Skew

/-!
# Examples: free groups, finite groups, the trivial group

These examples test the definitions in `Statement.lean`.

* Free groups are strongly treeable (`isStronglyTreeableGroup_freeGroup`): in a free action the edges
  `x — s x`, for the basis elements `s`, form a treeing. The cost of such an action is the number of
  basis elements (`cost_freeGroup`); for one basis element this is a free action of `ℤ`, of cost `1`.
* Finite groups are strongly treeable (`isStronglyTreeableGroup_of_finite`).
* The graph without edges is no graphing of a free action, unless the group is trivial
  (`not_isGraphing_bot`). The actions of the trivial group have cost `0`
  (`cost_eq_zero_of_subsingleton`).

That a treeing attains the cost (`cost_eq_wordCost`), and with it the cost of the free groups, is due to
D. Gaboriau, *Coût des relations d'équivalence et des groupes*, Invent. Math. 139 (2000).
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

open MeasureTheory TuckerDrob
open scoped ENNReal

section Treeing

variable {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {μ : Measure X}

/-- A free action with a treeing in the language of words is treeable. -/
theorem isTreeable_of_wordTreeing (a : PMPAction Γ μ) (ha : IsFree a) {T : X → Γ → Prop}
    (hT : letI := mulActionOf a; IsWordTreeing μ T) : IsTreeable a := by
  letI : MulAction Γ X := mulActionOf a
  have hμ : Invariant Γ μ := a.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨h1, h2, h3⟩ := treeing_graphOf hμ hr.measurable hr.injective ha hT
  exact ⟨graphOf T, ⟨h1, h2⟩, h3⟩

/-- **A treeing attains the cost.** -/
theorem cost_eq_wordCost [IsFiniteMeasure μ] (a : PMPAction Γ μ) (ha : IsFree a) {T : X → Γ → Prop}
    (hT : letI := mulActionOf a; IsWordTreeing μ T) : cost a = wordCost μ T := by
  letI : MulAction Γ X := mulActionOf a
  have hμ : Invariant Γ μ := a.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨h1, h2, -⟩ := treeing_graphOf hμ hr.measurable hr.injective ha hT
  have h3 : IsGraphing a (graphOf T) := ⟨h1, h2⟩
  refine le_antisymm ((iInf₂_le (graphOf T) h3).trans (graphCost_graphOf_le hμ hT.meas)) ?_
  rw [cost]
  refine le_iInf₂ fun K hK => ?_
  have h4 := graphCost_eq_wordCost_orient hμ hr.measurable hr.injective ha hK.measurableSet_adj
    hK.reachable_iff
  rw [h4]
  exact wordCost_le_of_ae hμ hr.measurable hr.injective ha hT.meas
    (fun g => meas_orient hμ.measurable hr.measurable hK.measurableSet_adj g)
    (Filter.Eventually.of_forall fun x φ h h' => hT.forest x φ h h') hT.conn
    (gen_orient hμ hr.injective ha hK.reachable_iff)

end Treeing

/-- Finite groups are strongly treeable. -/
theorem isStronglyTreeableGroup_of_finite (Γ : Type) [Group Γ] [Finite Γ] :
    IsStronglyTreeableGroup Γ := by
  intro X _ _ μ _ a ha
  letI : MulAction Γ X := mulActionOf a
  have hμ : Invariant Γ μ := a.measurePreserving
  have hr := measurableEmbedding_embeddingReal X
  obtain ⟨T, hT⟩ := exists_wordTreeing_of_finite hμ.measurable hr.measurable hr.injective ha
  exact isTreeable_of_wordTreeing a ha hT

section FreeGroup

variable {S : Type*} [Countable S] {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [Countable S] in
/-- The steps along the basis elements form a treeing. -/
theorem isWordTreeing_basis [MulAction (FreeGroup S) X] :
    IsWordTreeing μ fun (_ : X) (g : FreeGroup S) => ∃ s, FreeGroup.of s = g := by
  refine ⟨fun g => meas_const _, ?_, Filter.Eventually.of_forall fun x g => ?_⟩
  · refine isForest_of_cocycleOn (σ := fun _ g => FreeGroup.map FreeGroup.of g)
      (fun _ g h => map_mul _ g h) ?_
    rintro _ _ ⟨s, rfl⟩
    exact FreeGroup.map.of
  · induction g using FreeGroup.induction_on generalizing x with
    | C1 => exact (isSubrel_gen _).one x
    | of s => exact Gen.edge ⟨s, rfl⟩
    | inv_of s ih =>
      have h := (isSubrel_gen _).inv (ih ((FreeGroup.of s)⁻¹ • x))
      rwa [smul_inv_smul] at h
    | mul g h hg hh => exact (isSubrel_gen _).mul (hh x) (hg _)

/-- **The cost of a free action of a free group** is the number of basis elements. -/
theorem cost_freeGroup [Fintype S] [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (a : PMPAction (FreeGroup S) μ) (ha : IsFree a) : cost a = Fintype.card S := by
  letI : MulAction (FreeGroup S) X := mulActionOf a
  have hsupp : Function.support (fun g : FreeGroup S => μ {_x : X | ∃ s, FreeGroup.of s = g}) ⊆
      Set.range FreeGroup.of := by
    intro g hg
    by_contra h
    refine hg ?_
    have e : {_x : X | ∃ s, FreeGroup.of s = g} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun _ hx => h hx
    change μ {_x : X | ∃ s, FreeGroup.of s = g} = 0
    rw [e, measure_empty]
  have h0 := (FreeGroup.of_injective (α := S)).tsum_eq hsupp
  have h1 : ∀ s : S, μ {_x : X | ∃ s', FreeGroup.of s' = FreeGroup.of s} = 1 := by
    intro s
    have e : {_x : X | ∃ s', FreeGroup.of s' = FreeGroup.of s} = Set.univ :=
      Set.eq_univ_of_forall fun _ => ⟨s, rfl⟩
    rw [e, measure_univ]
  refine (cost_eq_wordCost a ha isWordTreeing_basis).trans (h0.symm.trans ((tsum_congr h1).trans ?_))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

end FreeGroup

/-- Free groups are strongly treeable. -/
theorem isStronglyTreeableGroup_freeGroup (S : Type) [Countable S] :
    IsStronglyTreeableGroup (FreeGroup S) := by
  intro X _ _ μ _ a ha
  letI : MulAction (FreeGroup S) X := mulActionOf a
  exact isTreeable_of_wordTreeing a ha isWordTreeing_basis

section Empty

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The graph without edges is no graphing of a free action of a nontrivial group. -/
theorem not_isGraphing_bot [Nontrivial Γ] [IsProbabilityMeasure μ] (a : PMPAction Γ μ)
    (ha : IsFree a) : ¬ IsGraphing a ⊥ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  obtain ⟨x, h1, h2⟩ := (ha.and h.reachable_iff).exists
  have h3 := (h2 (a.act g x)).2 ⟨g, rfl⟩
  rw [SimpleGraph.reachable_bot] at h3
  exact hg (h1 g h3.symm)

/-- The actions of the trivial group have cost `0`. -/
theorem cost_eq_zero_of_subsingleton [Subsingleton Γ] (a : PMPAction Γ μ) : cost a = 0 := by
  have h1 : IsGraphing a ⊥ := by
    refine ⟨?_, Filter.Eventually.of_forall fun x y => ?_⟩
    · have e : {p : X × X | (⊥ : SimpleGraph X).Adj p.1 p.2} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun p hp => hp
      rw [e]
      exact MeasurableSet.empty
    · rw [SimpleGraph.reachable_bot]
      constructor
      · rintro rfl
        exact ⟨1, a.act_one x⟩
      · rintro ⟨g, rfl⟩
        refine (?_ : x = a.act g x)
        rw [Subsingleton.elim g 1]
        exact (a.act_one x).symm
  have h2 : graphCost μ (⊥ : SimpleGraph X) = 0 := by
    have h3 : ∀ x, ((((⊥ : SimpleGraph X).neighborSet x).encard : ℕ∞) : ℝ≥0∞) = 0 := by
      intro x
      have e : (⊥ : SimpleGraph X).neighborSet x = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 fun y hy => hy
      rw [e, Set.encard_empty, ENat.toENNReal_zero]
    rw [graphCost, lintegral_congr h3, lintegral_zero, ENNReal.zero_div]
  exact le_antisymm ((iInf₂_le ⊥ h1).trans h2.le) zero_le

end Empty

end GroupApproximation.Treeable
