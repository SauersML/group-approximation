import GroupApproximation.EffectiveDynamics.Coding

/-!
# Finite groups: the answer is yes

Let `G` be finite. Every nonempty compact metrizable `G`-space `Y` is a topological factor of the
product `G × {0,1}^ℕ`, where `G` acts by multiplication on the first coordinate only: the map is
`(g, z) ↦ g π(z)`, where `π` is a continuous map from the Cantor space onto `Y` (the theorem of
Hausdorff and Alexandroff). This product is an effective dynamical system. The empty space is an
effective dynamical system itself.
-/

namespace EffectiveDynamics

open TopologicalSpace

/-! ### The product `G × {0,1}^ℕ` -/

/-- The product `G × {0,1}^ℕ`. The group acts on the first coordinate. -/
def Sheets (G : Type*) := G × (ℕ → Bool)

section Sheets

variable {G : Type*}

instance [Group G] : MulAction G (Sheets G) where
  smul g x := (g * x.1, x.2)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul a b x := Prod.ext (mul_assoc a b x.1) rfl

instance : TopologicalSpace (Sheets G) :=
  @instTopologicalSpaceProd G (ℕ → Bool) ⊥ inferInstance

theorem smul_fst [Group G] (g : G) (x : Sheets G) : (g • x).1 = g * x.1 := rfl

theorem smul_snd [Group G] (g : G) (x : Sheets G) : (g • x).2 = x.2 := rfl

variable [Finite G]

instance : CompactSpace (Sheets G) := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  exact inferInstanceAs (CompactSpace (G × (ℕ → Bool)))

/-- The numbers of the elements of `G`. -/
noncomputable def idx : G ≃ Fin (Nat.card G) := Finite.equivFin G

/-- A point of the product as a sequence of zeros and ones: first one mark that shows the element
of `G`, then the sequence. -/
noncomputable def sheetCode (x : Sheets G) (n : ℕ) : Bool :=
  if n < Nat.card G then decide (n = (idx x.1).1) else x.2 (n - Nat.card G)

theorem sheetCode_of_lt (x : Sheets G) {n : ℕ} (h : n < Nat.card G) :
    sheetCode x n = decide (n = (idx x.1).1) := if_pos h

theorem sheetCode_of_not_lt (x : Sheets G) {n : ℕ} (h : ¬ n < Nat.card G) :
    sheetCode x n = x.2 (n - Nat.card G) := if_neg h

theorem sheetCode_idx (x : Sheets G) : sheetCode x (idx x.1).1 = true := by
  rw [sheetCode_of_lt x (idx x.1).2]
  exact decide_eq_true rfl

theorem sheetCode_add (x : Sheets G) (n : ℕ) : sheetCode x (Nat.card G + n) = x.2 n := by
  rw [sheetCode_of_not_lt x (by omega), Nat.add_sub_cancel_left]

/-- The patterns that do not occur in the sequence of a point: no mark, or two marks. -/
def SheetBad (G : Type*) (c : List (ℕ × Bool)) : Prop :=
  c = (List.range (Nat.card G)).map (fun i => (i, false)) ∨
    ∃ t : ℕ × ℕ, (t.1 < Nat.card G ∧ t.2 < Nat.card G ∧ t.1 ≠ t.2) ∧ c = [(t.1, true), (t.2, true)]

omit [Finite G] in
theorem re_sheetBad : REPred (SheetBad G) := by
  have h1 : REPred fun c : List (ℕ × Bool) =>
      c = (List.range (Nat.card G)).map (fun i => (i, false)) :=
    re_eq Computable.id (Computable.const _)
  have a1 : PrimrecPred fun t : ℕ × ℕ => t.1 < Nat.card G :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.const _)
  have a2 : PrimrecPred fun t : ℕ × ℕ => t.2 < Nat.card G :=
    Primrec.nat_lt.comp Primrec.snd (Primrec.const _)
  have a3 : PrimrecPred fun t : ℕ × ℕ => t.1 = t.2 := Primrec.eq.comp Primrec.fst Primrec.snd
  have h2 := re_image (re_of_primrec (a1.and (a2.and a3.not)))
    (Primrec.to_comp (primrec_two Primrec.fst Primrec.snd true true))
  exact (re_or h1 h2).of_eq fun _ => Iff.rfl

theorem mem_range_sheetCode_iff (z : ℕ → Bool) :
    z ∈ Set.range (sheetCode : Sheets G → ℕ → Bool) ↔
      ∀ c, SheetBad G c → ∃ q ∈ c, z q.1 ≠ q.2 := by
  constructor
  · rintro ⟨x, rfl⟩ c hc
    rcases hc with hc | ⟨⟨i, j⟩, ⟨hi, hj, hij⟩, hc⟩
    · rw [hc]
      refine ⟨((idx x.1).1, false), List.mem_map.2
        ⟨(idx x.1).1, List.mem_range.2 (idx x.1).2, rfl⟩, fun h => ?_⟩
      exact Bool.false_ne_true (h.symm.trans (sheetCode_idx x))
    · rw [hc]
      by_cases h : i = (idx x.1).1
      · refine ⟨(j, true), List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)), fun h' => ?_⟩
        have h2 := (sheetCode_of_lt x hj).symm.trans h'
        exact hij (h.trans (of_decide_eq_true h2).symm)
      · refine ⟨(i, true), List.mem_cons.2 (Or.inl rfl), fun h' => h ?_⟩
        exact of_decide_eq_true ((sheetCode_of_lt x hi).symm.trans h')
  · intro hz
    obtain ⟨q, hq, h⟩ := hz _ (Or.inl rfl)
    obtain ⟨i, hi, hiq⟩ := List.mem_map.1 hq
    rw [← hiq] at h
    have hi' : i < Nat.card G := List.mem_range.1 hi
    have hzi : z i = true := Bool.eq_true_of_not_eq_false h
    have huniq : ∀ j, j < Nat.card G → z j = true → j = i := by
      intro j hj hzj
      by_contra hne
      obtain ⟨q, hq, h⟩ := hz _ (Or.inr ⟨(j, i), ⟨hj, hi', hne⟩, rfl⟩)
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq] at h
        exact h hzj
      · rw [List.mem_singleton.1 hq] at h
        exact h hzi
    refine ⟨(idx.symm ⟨i, hi'⟩, fun m => z (Nat.card G + m)), funext fun n => ?_⟩
    by_cases hn : n < Nat.card G
    · refine (sheetCode_of_lt _ hn).trans ?_
      have h1 : (idx (idx.symm (⟨i, hi'⟩ : Fin (Nat.card G)) : G)).1 = i := by
        rw [Equiv.apply_symm_apply]
      change decide (n = (idx (idx.symm (⟨i, hi'⟩ : Fin (Nat.card G)) : G)).1) = z n
      rw [h1]
      by_cases hni : n = i
      · rw [hni, hzi]
        exact decide_eq_true rfl
      · rw [Bool.eq_false_of_not_eq_true fun h => hni (huniq n hn h)]
        exact decide_eq_false hni
    · refine (sheetCode_of_not_lt _ hn).trans ?_
      change z (Nat.card G + (n - Nat.card G)) = z n
      rw [Nat.add_sub_of_le (not_lt.1 hn)]

theorem primrec_table {N : ℕ} (f : Fin N → ℕ) :
    Primrec fun n : ℕ => if h : n < N then f ⟨n, h⟩ else n := by
  have h1 : Primrec fun n : ℕ => (((List.ofFn f)[n]? : Option ℕ)).getD n :=
    Primrec.option_getD.comp (Primrec.list_getElem?₁ (List.ofFn f)) Primrec.id
  refine h1.of_eq fun n => ?_
  by_cases h : n < N
  · simp [h]
  · simp [h]

theorem isEDS_sheets [Group G] : IsEDS G (Sheets G) := by
  classical
  haveI := Fintype.ofFinite G
  refine isEDS_of_coding (re_sheetBad (G := G)) sheetCode ?_ ?_ mem_range_sheetCode_iff
    Finset.univ (by rw [Finset.coe_univ, Subgroup.closure_univ]) fun g _ => ?_
  · letI : TopologicalSpace G := ⊥
    haveI : DiscreteTopology G := ⟨rfl⟩
    refine continuous_pi fun n => ?_
    by_cases hn : n < Nat.card G
    · have h : (fun x : Sheets G => sheetCode x n) =
          (fun g : G => decide (n = (idx g).1)) ∘ fun x : G × (ℕ → Bool) => x.1 :=
        funext fun x => sheetCode_of_lt x hn
      rw [h]
      exact continuous_of_discreteTopology.comp continuous_fst
    · have h : (fun x : Sheets G => sheetCode x n) =
          fun x : G × (ℕ → Bool) => x.2 (n - Nat.card G) :=
        funext fun x => sheetCode_of_not_lt x hn
      rw [h]
      exact (continuous_eval (n - Nat.card G)).comp continuous_snd
  · intro x y h
    have h1 : x.1 = y.1 := by
      have h2 := sheetCode_idx x
      rw [h, sheetCode_of_lt y (idx x.1).2] at h2
      exact idx.injective (Fin.ext (of_decide_eq_true h2))
    refine Prod.ext h1 (funext fun n => ?_)
    rw [← sheetCode_add x n, h, sheetCode_add y n]
  · refine ⟨_, primrec_table fun i : Fin (Nat.card G) => (idx (g⁻¹ * idx.symm i)).1,
      fun x n => ?_⟩
    by_cases hn : n < Nat.card G
    · rw [dif_pos hn, sheetCode_of_lt _ hn, sheetCode_of_lt _ (Fin.is_lt _), smul_fst]
      refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : (⟨n, hn⟩ : Fin (Nat.card G)) = idx (g * x.1) := Fin.ext h
        rw [h1, Equiv.symm_apply_apply, inv_mul_cancel_left]
      · have h1 : g⁻¹ * idx.symm (⟨n, hn⟩ : Fin (Nat.card G)) = x.1 := idx.injective (Fin.ext h)
        rw [← h1, mul_inv_cancel_left, Equiv.apply_symm_apply]
    · rw [dif_neg hn, sheetCode_of_not_lt _ hn, sheetCode_of_not_lt _ hn, smul_snd]

end Sheets

/-! ### Compact metrizable systems of a finite group -/

variable {G : Type*} [Group G]

/-- The empty system is effective, if the group is finitely generated. -/
theorem isEDS_of_isEmpty {X : Type*} [TopologicalSpace X] [MulAction G X] [IsEmpty X]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) : IsEDS G X := by
  refine isEDS_of_coding (Bad := fun c => c = []) (re_eq Computable.id (Computable.const []))
    (fun x => isEmptyElim x) (continuous_iff_continuousAt.2 fun x => isEmptyElim x)
    (fun x => isEmptyElim x) (fun z => ?_) S hS
    fun g _ => ⟨fun n => n, Primrec.id, fun x => isEmptyElim x⟩
  constructor
  · rintro ⟨x, -⟩
    exact isEmptyElim x
  · intro h
    obtain ⟨q, hq, -⟩ := h [] rfl
    simp at hq

theorem continuous_smul_carrier {m : ℕ} (Y : Subshift G m) (g : G) :
    Continuous fun y : Y.carrier => g • y := by
  refine Continuous.subtype_mk (f := fun (y : Y.carrier) h => y.1 (g⁻¹ * h)) ?_ _
  exact continuous_pi fun h => (continuous_eval (g⁻¹ * h)).comp continuous_subtype_val

theorem continuous_smul_limit (T : SubshiftTower G) (g : G) :
    Continuous fun x : T.limit => g • x := by
  refine Continuous.subtype_mk (f := fun (x : T.limit) n => g • x.1 n) ?_ _
  exact continuous_pi fun n => (continuous_smul_carrier (T.space n) g).comp
    ((continuous_apply n).comp continuous_subtype_val)

theorem isClosed_limit (T : SubshiftTower G) : IsClosed T.limit := by
  have h : T.limit = ⋂ n, {x | T.map n (x (n + 1)) = x n} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.2 fun n => hx n
    · intro hx n
      exact Set.mem_iInter.1 hx n
  rw [h]
  refine isClosed_iInter fun n => ?_
  have h1 : Continuous fun x : (∀ n, (T.space n).carrier) => x (n + 1) := continuous_apply (n + 1)
  have h2 : Continuous fun x : (∀ n, (T.space n).carrier) => x n := continuous_apply n
  exact isClosed_eq ((T.continuous_map n).comp h1) h2

theorem compactSpace_limit (T : SubshiftTower G) : CompactSpace T.limit := by
  haveI : ∀ n, CompactSpace (T.space n).carrier := fun n =>
    isCompact_iff_compactSpace.1 (T.space n).isClosed.isCompact
  exact isCompact_iff_compactSpace.1 (isClosed_limit T).isCompact

/-- A nonempty inverse limit of subshifts of a countable group is a continuous image of the Cantor
space. -/
theorem exists_cantor_surjection [Countable G] (T : SubshiftTower G) [Nonempty T.limit] :
    ∃ π : (ℕ → Bool) → T.limit, Continuous π ∧ Function.Surjective π := by
  haveI := compactSpace_limit T
  haveI : MetrizableSpace T.limit := inferInstance
  letI : MetricSpace T.limit := metrizableSpaceMetric T.limit
  exact exists_nat_bool_continuous_surjective_of_compact T.limit

/-- **For a finite group every weakly effective system is a factor of an effective system.** -/
theorem everyWEDSIsFactorOfEDS_of_finite (G : Type) [Group G] [Finite G] :
    EveryWEDSIsFactorOfEDS G := by
  classical
  intro X _ _ hX
  obtain ⟨T, -, φ, hφ⟩ := hX
  haveI := Fintype.ofFinite G
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨X, inferInstance, inferInstance, isEDS_of_isEmpty Finset.univ
      (by rw [Finset.coe_univ, Subgroup.closure_univ]), id, continuous_id,
      Function.surjective_id, fun _ _ => rfl⟩
  · haveI : Nonempty T.limit := ⟨φ x₀⟩
    obtain ⟨π, hπ, hπ'⟩ := exists_cantor_surjection T
    refine ⟨Sheets G, inferInstance, inferInstance, isEDS_sheets,
      fun x => φ.symm (x.1 • π x.2), ?_, fun y => ?_, fun g x => ?_⟩
    · letI : TopologicalSpace G := ⊥
      haveI : DiscreteTopology G := ⟨rfl⟩
      refine φ.symm.continuous.comp ?_
      exact (continuous_prod_of_discrete_left (f := fun x : G × (ℕ → Bool) => x.1 • π x.2)).2
        fun g => (continuous_smul_limit T g).comp hπ
    · obtain ⟨z, hz⟩ := hπ' (φ y)
      refine ⟨((1 : G), z), ?_⟩
      change φ.symm ((1 : G) • π z) = y
      rw [one_smul, hz, φ.symm_apply_apply]
    · apply φ.injective
      rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply, smul_fst, smul_snd, mul_smul]

end EffectiveDynamics
