import GroupApproximation.Sofic.AmenableActionSofic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Co-amenable subgroups

A subgroup `H` of `G`, normal or not, is co-amenable when the coset space `G ⧸ H` has Følner
sets: for every finite `T ⊆ G` and `δ > 0` there is a nonempty finite set of cosets that each
`g ∈ T` maps into itself except for a proportion of at most `δ` (`IsCoamenable`).

* Equivalently, `G ⧸ H` carries a `G`-invariant finitely additive probability on all of its
  subsets (`isCoamenable_iff_exists_invariant_probability`).
* A normal subgroup is co-amenable if and only if the quotient is amenable
  (`isCoamenable_iff_isAmenable_quotient`).
* A subgroup of finite index is co-amenable (`isCoamenable_of_finiteIndex`).
-/

namespace GroupApproximation

/-- The points of `A` that `g` moves out of `A`. -/
noncomputable def movedOut {G X : Type*} [SMul G X] (A : Finset X) (g : G) : Finset X :=
  haveI := Classical.decEq X
  A.filter fun x ↦ g • x ∉ A

theorem mem_movedOut {G X : Type*} [SMul G X] {A : Finset X} {g : G} {x : X} :
    x ∈ movedOut A g ↔ x ∈ A ∧ g • x ∉ A := by
  classical
  simp [movedOut]

/-- The points of `A` that lie in `S`. -/
noncomputable def pointsIn {X : Type*} (A : Finset X) (S : Set X) : Finset X :=
  haveI := Classical.decPred fun x ↦ x ∈ S
  A.filter fun x ↦ x ∈ S

theorem mem_pointsIn {X : Type*} {A : Finset X} {S : Set X} {x : X} :
    x ∈ pointsIn A S ↔ x ∈ A ∧ x ∈ S := by
  classical
  simp [pointsIn]

/-- `H` is co-amenable in `G`: the coset space `G ⧸ H` has Følner sets for the action of `G`. -/
def IsCoamenable {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (T : Finset G) (δ : ℝ), 0 < δ → ∃ A : Finset (G ⧸ H), A.Nonempty ∧
    ∀ g ∈ T, ((movedOut A g).card : ℝ) ≤ δ * A.card

/-! ## Følner sets and invariant probabilities -/

/-- A `G`-invariant finitely additive probability on `G ⧸ H` gives Følner sets, by the
Tarski--Hall theorem. -/
theorem isCoamenable_of_invariant_probability {G : Type*} [Group G] {H : Subgroup G}
    (m : FullFinitelyAdditiveProbability (G ⧸ H))
    (hm : ∀ g : G, PreservesFullMeasure m (MulAction.toPerm g : Equiv.Perm (G ⧸ H))) :
    IsCoamenable H := by
  classical
  intro T δ hδ
  obtain ⟨A, hAne, -, hsmall⟩ :=
    TarskiHall.exists_finite_small_boundary_avoiding_null m
      (T.image fun t ↦ (MulAction.toPerm t : Equiv.Perm (G ⧸ H)))
      (by
        intro p hp
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
        exact hm t)
      (N := (∅ : Set (G ⧸ H))) (by simp) hδ
  refine ⟨A, hAne, fun g hg ↦ ?_⟩
  have hs := hsmall (MulAction.toPerm g) (Finset.mem_image_of_mem _ hg)
  refine le_trans (Nat.cast_le.mpr ?_) hs.le
  apply Finset.card_le_card_of_injOn (fun x ↦ g • x)
  · intro x hx
    obtain ⟨hxA, hxg⟩ := mem_movedOut.mp (Finset.mem_coe.mp hx)
    have hmem : g • x ∈ TarskiHall.escape (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) A := by
      simp only [TarskiHall.escape, Finset.mem_sdiff, Finset.mem_image]
      exact ⟨⟨x, hxA, rfl⟩, hxg⟩
    exact Finset.mem_coe.mpr hmem
  · intro a _ b _ hab
    exact MulAction.injective g hab

/-- Følner sets on `G ⧸ H` give a `G`-invariant finitely additive probability: the limit, along an
ultrafilter, of the uniform probabilities on the Følner sets. -/
theorem IsCoamenable.exists_invariant_probability {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsCoamenable H) :
    ∃ m : FullFinitelyAdditiveProbability (G ⧸ H),
      ∀ g : G, PreservesFullMeasure m (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) := by
  classical
  choose A hAne hA using fun i : Finset G × ℕ ↦
    hH i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
  have hι : Nonempty (Finset G × ℕ) := ⟨(∅, 0)⟩
  let u : Ultrafilter (Finset G × ℕ) := Amenability.indexUltrafilter (Finset G × ℕ) hι
  let f : Set (G ⧸ H) → Finset G × ℕ → ℝ := fun S i ↦
    ((pointsIn (A i) S).card : ℝ) / ((A i).card : ℝ)
  have hApos : ∀ i, (0 : ℝ) < ((A i).card : ℝ) := fun i ↦
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hAne i))
  have hbound : ∀ S i, f S i ∈ Set.Icc (0 : ℝ) 1 := fun S i ↦
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one (hApos i)).mpr (Nat.cast_le.mpr
        (Finset.card_le_card fun _ hx ↦ (mem_pointsIn.mp hx).1))⟩
  choose L hLmem hLtend using fun S : Set (G ⧸ H) ↦
    Amenability.exists_ultrafilter_tendsto u (f S) (hbound S)
  have hle : ∀ (g : G) (S : Set (G ⧸ H)),
      L ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S) ≤ L S := by
    intro g S
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine le_of_tendsto_of_tendsto (hLtend _) ((hLtend S).add_const ε) ?_
    refine Filter.mem_of_superset (Amenability.indexUltrafilter_le hι
      (Filter.eventually_ge_atTop (({g⁻¹} : Finset G), k))) ?_
    intro i hi
    have hi' : (({g⁻¹} : Finset G), k) ≤ i := hi
    have h5 : ({g⁻¹} : Finset G) ⊆ i.1 := (Prod.le_def.mp hi').1
    have h6 : k ≤ i.2 := (Prod.le_def.mp hi').2
    have hg : g⁻¹ ∈ i.1 := h5 (Finset.mem_singleton_self _)
    have h1 : 1 / ((i.2 : ℝ) + 1) ≤ ε := by
      have h7 : (k : ℝ) ≤ (i.2 : ℝ) := Nat.cast_le.mpr h6
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le
    have hsub : pointsIn (A i) ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S)
        ⊆ ((pointsIn (A i) S).image fun y ↦ g • y) ∪ movedOut (A i) g⁻¹ := by
      intro x hx
      obtain ⟨hxA, y, hyS, hyx⟩ := mem_pointsIn.mp hx
      have hyx' : g • y = x := hyx
      by_cases hy : y ∈ A i
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y, mem_pointsIn.mpr ⟨hy, hyS⟩, hyx'⟩)
      · refine Finset.mem_union_right _ (mem_movedOut.mpr ⟨hxA, fun h ↦ hy ?_⟩)
        rwa [← hyx', inv_smul_smul] at h
    have h2 := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
    have h3 : ((pointsIn (A i) ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S)).card : ℝ)
        ≤ ((pointsIn (A i) S).card : ℝ) + ((movedOut (A i) g⁻¹).card : ℝ) := by
      exact_mod_cast h2
    have h4 := hA i g⁻¹ hg
    have h8 := mul_le_mul_of_nonneg_right h1 (hApos i).le
    show ((pointsIn (A i) ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S)).card : ℝ) / ((A i).card : ℝ)
      ≤ ((pointsIn (A i) S).card : ℝ) / ((A i).card : ℝ) + ε
    rw [div_le_iff₀ (hApos i), add_mul, div_mul_cancel₀ _ (hApos i).ne']
    linarith
  refine ⟨{
    measure := L
    empty := ?_
    univ := ?_
    nonnegative := fun S ↦ (hLmem S).1
    union_of_disjoint := ?_ }, fun g S ↦ ?_⟩
  · refine tendsto_nhds_unique (hLtend ∅) ?_
    have h : f ∅ = fun _ ↦ (0 : ℝ) := by
      funext i
      have h0 : pointsIn (A i) (∅ : Set (G ⧸ H)) = ∅ := by
        ext x
        simp [mem_pointsIn]
      show ((pointsIn (A i) (∅ : Set (G ⧸ H))).card : ℝ) / ((A i).card : ℝ) = 0
      rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [h]
    exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hLtend Set.univ) ?_
    have h : f Set.univ = fun _ ↦ (1 : ℝ) := by
      funext i
      have h0 : pointsIn (A i) (Set.univ : Set (G ⧸ H)) = A i := by
        ext x
        simp [mem_pointsIn]
      show ((pointsIn (A i) (Set.univ : Set (G ⧸ H))).card : ℝ) / ((A i).card : ℝ) = 1
      rw [h0, div_self (hApos i).ne']
    rw [h]
    exact tendsto_const_nhds
  · intro S S' hSS'
    refine tendsto_nhds_unique (hLtend (S ∪ S')) ?_
    have h : f (S ∪ S') = fun i ↦ f S i + f S' i := by
      funext i
      have hsplit : pointsIn (A i) (S ∪ S') = pointsIn (A i) S ∪ pointsIn (A i) S' := by
        ext x
        simp only [mem_pointsIn, Finset.mem_union, Set.mem_union, and_or_left]
      have hdisj : Disjoint (pointsIn (A i) S) (pointsIn (A i) S') :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          Set.disjoint_left.mp hSS' (mem_pointsIn.mp h1).2 (mem_pointsIn.mp h2).2
      show ((pointsIn (A i) (S ∪ S')).card : ℝ) / ((A i).card : ℝ)
        = ((pointsIn (A i) S).card : ℝ) / ((A i).card : ℝ)
          + ((pointsIn (A i) S').card : ℝ) / ((A i).card : ℝ)
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add, add_div]
    rw [h]
    exact (hLtend S).add (hLtend S')
  · show L ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S) = L S
    refine le_antisymm (hle g S) ?_
    have h := hle g⁻¹ ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S)
    have himg : (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H))
        '' ((MulAction.toPerm g : Equiv.Perm (G ⧸ H)) '' S) = S := by
      have hid : (MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ H))
          ∘ (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) = id :=
        funext fun x ↦ inv_smul_smul g x
      rw [← Set.image_comp, hid, Set.image_id]
    rwa [himg] at h

/-- **Two forms of co-amenability.**  The coset space has Følner sets if and only if it carries a
`G`-invariant finitely additive probability on all of its subsets. -/
theorem isCoamenable_iff_exists_invariant_probability {G : Type*} [Group G] {H : Subgroup G} :
    IsCoamenable H ↔ ∃ m : FullFinitelyAdditiveProbability (G ⧸ H),
      ∀ g : G, PreservesFullMeasure m (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) :=
  ⟨fun h ↦ h.exists_invariant_probability,
    fun ⟨m, hm⟩ ↦ isCoamenable_of_invariant_probability m hm⟩

/-! ## The two standard examples -/

/-- For a normal subgroup, `g` acts on the quotient as multiplication by its image. -/
theorem smul_quotient_eq_mk_mul {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G)
    (x : G ⧸ N) : g • x = (QuotientGroup.mk g : G ⧸ N) * x :=
  QuotientGroup.induction_on x fun _ ↦ rfl

/-- A normal subgroup with amenable quotient is co-amenable. -/
theorem isCoamenable_of_isAmenable_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hQ : Amenability.IsAmenable (G ⧸ N)) : IsCoamenable N := by
  classical
  intro T δ hδ
  obtain ⟨A, hAne, hsmall⟩ := AmenableActionSofic.exists_folner hQ
    (T.image fun g ↦ (QuotientGroup.mk g : G ⧸ N)) hδ
  refine ⟨A, hAne, fun g hg ↦ ?_⟩
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_))
    (hsmall (QuotientGroup.mk g) (Finset.mem_image_of_mem _ hg)).le
  obtain ⟨hxA, hxg⟩ := mem_movedOut.mp hx
  rw [smul_quotient_eq_mk_mul] at hxg
  exact AmenableActionSofic.mem_boundary.mpr ⟨hxA, hxg⟩

/-- A normal subgroup is co-amenable if and only if the quotient group is amenable. -/
theorem isCoamenable_iff_isAmenable_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    IsCoamenable N ↔ Amenability.IsAmenable (G ⧸ N) := by
  refine ⟨fun h ↦ ?_, isCoamenable_of_isAmenable_quotient N⟩
  obtain ⟨m, hm⟩ := h.exists_invariant_probability
  refine ⟨{
    measure := m.measure
    nonneg := m.nonnegative
    measure_univ := m.univ
    additive := m.union_of_disjoint
    invariant := fun q A ↦ ?_ }⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have himg : (MulAction.toPerm g : Equiv.Perm (G ⧸ N)) '' A
      = (fun x ↦ (QuotientGroup.mk g : G ⧸ N) * x) '' A :=
    Set.image_congr fun x _ ↦ smul_quotient_eq_mk_mul N g x
  rw [← himg]
  exact hm g A

/-- A subgroup of finite index is co-amenable: the whole coset space is a Følner set. -/
theorem isCoamenable_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    IsCoamenable H := by
  classical
  haveI : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  intro T δ hδ
  refine ⟨Finset.univ, ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩, fun g _ ↦ ?_⟩
  have h : movedOut (Finset.univ : Finset (G ⧸ H)) g = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (mem_movedOut.mp hx).2 (Finset.mem_univ _)
  rw [h, Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

end GroupApproximation
