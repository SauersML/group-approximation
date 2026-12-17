import GroupApproximation.Treeable.DimensionOne
import GroupApproximation.Treeable.GraphRealization
import GroupApproximation.Treeable.TreeableNotStrong

/-!
# The geometric dimension of an action

D. Gaboriau asks in *Invariants ℓ² de relations d'équivalence et de groupes*, Publ. Math. IHÉS 95
(2002), page 98:

> Question. — Toutes les actions libres d'un groupe produisent-elles des relations de même dimension
> géométrique ?

(Do all free actions of a group produce relations of the same geometric dimension?)

The answer is no (`geometricDimensionDependsOnTheAction`): a finitely presented group has a free
action of dimension `1` and another one, the Bernoulli shift, of larger dimension.  Nothing is
assumed.  The group is the one of `treeableNotStronglyTreeable`; the method of the lower bound for
the cost of its shift is that of OpenAI, *A group without fixed price* (2026).

## How the definition is read

* Definition 2.6 of the paper: a simplicial complex over the relation is a measurable field of
  simplicial complexes `Σ_x`, on which the relation acts.  The action on the vertices is discrete
  (Definition 2.1): some measurable set of vertices meets each of its orbits in exactly one point.
* By Lemma 2.8 such a complex can be embedded in the universal one, whose vertices over `x` are the
  pairs `(y, i)` with `y` in the orbit of `x` and `i ∈ ℕ`.  An invariant subcomplex of the universal
  one is the same for all `x` in one orbit.  So it is a set of finite sets of pairs `(y, i)`, each
  over one orbit; this is `OrbitComplex`.  The lemma is not proved here.  It is needed to read the
  bounds from below ("more than `1`", "not `0`") as statements about all complexes over the
  relation; the bound "at most `1`" does not need it.
* Definition 2.7: it is contractible, or of dimension `n`, if almost all `Σ_x` are.  Here `n` bounds
  all simplices.  The least `n` is the same: larger simplices lie over a null set and can be
  removed.
* Definition 3.18: the geometric dimension is the least dimension of a contractible one.

## What is proved

* `geometricDimensionLE_one_iff`: an action of a countable group has dimension at most `1` exactly
  if it is treeable.  The paper states this on page 119.  A graph is contractible exactly if it is a
  tree (`contractibleSpace_iff`).
* `finite_of_geometricDimensionLE_zero`: if a free action has dimension `0`, then the group is
  finite.
-/

set_option autoImplicit false

namespace GroupApproximation.Treeable

open MeasureTheory TuckerDrob SimpleGraph

/-! ### Definitions and statement -/

section GeometricDimension

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A measurable family of simplicial complexes on the orbits of the action `a`.  A vertex is a pair
`(y, i)` with `y ∈ X` and `i ∈ ℕ`.  The set `faces` has the simplices, as finite sets of vertices.
All vertices of a simplex lie over one orbit.

This is Gaboriau's simplicial complex over the relation (Definition 2.6), embedded in the universal
one by Lemma 2.8.  That lemma is not proved here.  Meant for countable groups on standard Borel
spaces. -/
structure OrbitComplex (a : PMPAction Γ μ) where
  /-- The simplices. -/
  faces : Set (Finset (X × ℕ))
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  mem_of_subset : ∀ s ∈ faces, ∀ t ⊆ s, t.Nonempty → t ∈ faces
  same_orbit : ∀ s ∈ faces, ∀ p ∈ s, ∀ q ∈ s, ∃ g, a.act g p.1 = q.1
  measurableSet_faces : ∀ n : ℕ,
    MeasurableSet {v : Fin (n + 1) → X × ℕ | ∃ s ∈ faces, (s : Set (X × ℕ)) = Set.range v}

/-- A point of the complex over `x`, by its barycentric coordinates: they are not negative, their
sum is `1`, and the vertices with a positive coordinate form a simplex over the orbit of `x`. -/
structure OrbitComplex.Point {a : PMPAction Γ μ} (K : OrbitComplex a) (x : X) where
  /-- The barycentric coordinates. -/
  coord : X × ℕ →₀ ℝ
  nonneg : ∀ p, 0 ≤ coord p
  sum_eq_one : (coord.sum fun _ r => r) = 1
  support_mem : coord.support ∈ K.faces
  mem_orbit : ∀ p ∈ coord.support, ∃ g, a.act g x = p.1

/-- The weak topology of a simplicial complex: a set is open if for every finite set `s` of vertices
its trace on the points supported in `s` is open there. -/
instance OrbitComplex.topologicalSpace {a : PMPAction Γ μ} (K : OrbitComplex a) (x : X) :
    TopologicalSpace (K.Point x) :=
  ⨆ s : Finset (X × ℕ), TopologicalSpace.coinduced
    (Subtype.val : {v : K.Point x // v.coord.support ⊆ s} → K.Point x)
    (TopologicalSpace.induced
      (fun (v : {v : K.Point x // v.coord.support ⊆ s}) (p : X × ℕ) => v.1.coord p) inferInstance)

/-- The action `a` has geometric dimension at most `n`: there is a measurable family of simplicial
complexes on its orbits, of dimension at most `n`, such that the complex over almost every `x` is
contractible. -/
def GeometricDimensionLE (a : PMPAction Γ μ) (n : ℕ) : Prop :=
  ∃ K : OrbitComplex a, (∀ s ∈ K.faces, s.card ≤ n + 1) ∧ ∀ᵐ x ∂μ, ContractibleSpace (K.Point x)

/-- The geometric dimension of the action `a`: the least such `n`, and `⊤` if there is none. -/
noncomputable def geometricDimension (a : PMPAction Γ μ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : GeometricDimensionLE a n), (n : ℕ∞)

end GeometricDimension

/-- **Free actions of one group can have different geometric dimensions.**  The dimension is `1` for
one free action and more than `1` for the Bernoulli shift.  The statement does not say how large it
is for the shift. -/
def GeometricDimensionDependsOnTheAction : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), Group.IsFinitelyPresented Γ ∧
    (∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (a : PMPAction Γ μ), IsFree a ∧ geometricDimension a = 1) ∧
    IsFree (bernoulliShift Γ) ∧ 1 < geometricDimension (bernoulliShift Γ)

/-! ### The complex over one orbit -/

section Over

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : PMPAction Γ μ}

namespace OrbitComplex

variable (K : OrbitComplex a) (x : X)

/-- The simplices over the orbit of `x`. -/
def facesOver : Set (Finset (X × ℕ)) := {s | s ∈ K.faces ∧ ∀ p ∈ s, p.1 ∈ orbit a x}

theorem isComplex_facesOver : IsComplex (K.facesOver x) where
  nonempty_of_mem s hs := K.nonempty_of_mem s hs.1
  mem_of_subset s hs t hts ht := ⟨K.mem_of_subset s hs.1 t hts ht, fun p hp => hs.2 p (hts hp)⟩

/-- The complex over `x` is the realization of the simplices over the orbit of `x`. -/
def pointHomeomorph : K.Point x ≃ₜ Realization (K.facesOver x) where
  toFun v := ⟨v.coord, v.nonneg, v.sum_eq_one, ⟨v.support_mem, v.mem_orbit⟩⟩
  invFun v := ⟨v.coord, v.nonneg, v.sum_eq_one, v.support_mem.1, v.support_mem.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_from_weak (c := fun (v : K.Point x) p => v.coord p) (S := fun v => v.coord.support)
      fun s _ hc => Realization.continuous_of_coord s (fun v => v.2) hc
  continuous_invFun :=
    continuous_from_weak (c := fun (v : Realization (K.facesOver x)) p => v.coord p)
      (S := fun v => v.coord.support) fun s _ hc =>
        continuous_to_weak (c := fun (v : K.Point x) p => v.coord p) (S := fun v => v.coord.support)
          s (fun v => v.2) hc

variable {K x}

theorem fst_mem_orbit {s : Finset (X × ℕ)} (hs : s ∈ K.faces) {p q : X × ℕ} (hp : p ∈ s)
    (hq : q ∈ s) : q.1 ∈ orbit a p.1 := K.same_orbit s hs p hp q hq

theorem isVertex_facesOver {p : X × ℕ} : (∃ s ∈ K.facesOver x, p ∈ s) ↔
    (∃ s ∈ K.faces, p ∈ s) ∧ p.1 ∈ orbit a x := by
  constructor
  · rintro ⟨s, hs, hp⟩
    exact ⟨⟨s, hs.1, hp⟩, hs.2 p hp⟩
  · rintro ⟨⟨s, hs, hp⟩, hpx⟩
    refine ⟨s, ⟨hs, fun q hq => ?_⟩, hp⟩
    rw [← orbit_eq hpx]
    exact fst_mem_orbit hs hp hq

theorem skeleton_orbit (p q : X × ℕ) (h : (skeleton K.faces).Adj p q) : q.1 ∈ orbit a p.1 := by
  obtain ⟨-, s, hs, hp, hq⟩ := skeleton_adj.1 h
  exact fst_mem_orbit hs hp hq

theorem mem_iff_of_skeleton (p q : X × ℕ) (h : (skeleton K.faces).Adj p q) :
    p ∈ {p : X × ℕ | p.1 ∈ orbit a x} ↔ q ∈ {p : X × ℕ | p.1 ∈ orbit a x} := by
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, mem_orbit_iff, mem_orbit_iff,
    orbit_eq (skeleton_orbit p q h)]

theorem skeleton_facesOver :
    skeleton (K.facesOver x) = inside (skeleton K.faces) {p | p.1 ∈ orbit a x} := by
  ext p q
  rw [inside_adj, skeleton_adj, skeleton_adj]
  constructor
  · rintro ⟨h, s, hs, hp, hq⟩
    exact ⟨⟨h, s, hs.1, hp, hq⟩, hs.2 p hp, hs.2 q hq⟩
  · rintro ⟨⟨h, s, hs, hp, hq⟩, hpx, -⟩
    refine ⟨h, s, ⟨hs, fun r hr => ?_⟩, hp, hq⟩
    rw [← orbit_eq (show p.1 ∈ orbit a x from hpx)]
    exact fst_mem_orbit hs hp hr

/-- The complex over `x`, if it has dimension at most `1`, is contractible exactly if its graph is a
tree. -/
theorem contractibleSpace_point_iff (hK : ∀ s ∈ K.faces, s.card ≤ 2) :
    ContractibleSpace (K.Point x) ↔ (∃ p : X × ℕ, (∃ s ∈ K.faces, p ∈ s) ∧ p.1 ∈ orbit a x) ∧
      (∀ p q : X × ℕ, (∃ s ∈ K.faces, p ∈ s) → (∃ s ∈ K.faces, q ∈ s) → p.1 ∈ orbit a x →
        q.1 ∈ orbit a x → (skeleton K.faces).Reachable p q) ∧
          (inside (skeleton K.faces) {p | p.1 ∈ orbit a x}).IsAcyclic := by
  rw [(K.pointHomeomorph x).contractibleSpace_iff,
    contractibleSpace_iff (K.isComplex_facesOver x) fun s hs => hK s hs.1, skeleton_facesOver]
  refine and_congr ⟨?_, ?_⟩ (and_congr_left fun _ => ⟨fun h p q hp hq hpx hqx => ?_,
    fun h p q hp hq => ?_⟩)
  · rintro ⟨s, hs⟩
    obtain ⟨p, hp⟩ := K.nonempty_of_mem s hs.1
    exact ⟨p, isVertex_facesOver.1 ⟨s, hs, hp⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨s, hs, -⟩ := isVertex_facesOver.2 hp
    exact ⟨s, hs⟩
  · exact (h p q (isVertex_facesOver.2 ⟨hp, hpx⟩) (isVertex_facesOver.2 ⟨hq, hqx⟩)).mono
      fun _ _ h1 => (inside_adj.1 h1).1
  · obtain ⟨hp1, hpx⟩ := isVertex_facesOver.1 hp
    obtain ⟨hq1, hqx⟩ := isVertex_facesOver.1 hq
    exact reachable_inside mem_iff_of_skeleton (h p q hp1 hq1 hpx hqx) hpx

/-! ### Vertices and edges are measurable -/

variable (K) in
theorem measurable_isVertex : Measurable fun p : X × ℕ => ∃ s ∈ K.faces, p ∈ s := by
  have h1 : Measurable fun (p : X × ℕ) (_ : Fin (0 + 1)) => p :=
    measurable_pi_iff.2 fun _ => measurable_id
  have h2 : (fun p : X × ℕ => ∃ s ∈ K.faces, p ∈ s) = fun p : X × ℕ =>
      ∃ s ∈ K.faces, (s : Set (X × ℕ)) = Set.range fun _ : Fin (0 + 1) => p := by
    funext p
    refine propext ⟨?_, ?_⟩
    · rintro ⟨s, hs, hp⟩
      refine ⟨{p}, K.mem_of_subset s hs _ (Finset.singleton_subset_iff.2 hp)
        (Finset.singleton_nonempty p), ?_⟩
      rw [Set.range_const, Finset.coe_singleton]
    · rintro ⟨s, hs, h3⟩
      refine ⟨s, hs, Finset.mem_coe.1 ?_⟩
      rw [h3]
      exact ⟨0, rfl⟩
  rw [h2]
  exact (measurableSet_setOf.1 (K.measurableSet_faces 0)).comp h1

variable (K) in
theorem measurableSet_skeleton [StandardBorelSpace X] :
    MeasurableSet {q : (X × ℕ) × (X × ℕ) | (skeleton K.faces).Adj q.1 q.2} := by
  classical
  have h1 : Measurable fun q : (X × ℕ) × (X × ℕ) => ![q.1, q.2] :=
    measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_fst, measurable_snd⟩)
  have h2 : {q : (X × ℕ) × (X × ℕ) | (skeleton K.faces).Adj q.1 q.2} = {q | ¬q.1 = q.2 ∧
      ∃ s ∈ K.faces, (s : Set (X × ℕ)) = Set.range ![q.1, q.2]} := by
    ext ⟨p, q⟩
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq, skeleton_adj]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨s, hs, hp, hq⟩
      refine ⟨{p, q}, K.mem_of_subset s hs _ (Finset.insert_subset_iff.2
        ⟨hp, Finset.singleton_subset_iff.2 hq⟩) (Finset.insert_nonempty _ _), ?_⟩
      change (({p, q} : Finset (X × ℕ)) : Set (X × ℕ)) = Set.range ![p, q]
      rw [Matrix.range_cons_cons_empty, Finset.coe_insert, Finset.coe_singleton]
    · rintro ⟨s, hs, h3⟩
      refine ⟨s, hs, Finset.mem_coe.1 ?_, Finset.mem_coe.1 ?_⟩
      · rw [h3]
        exact ⟨0, rfl⟩
      · rw [h3]
        exact ⟨1, rfl⟩
  rw [h2]
  exact measurableSet_setOf.2 ((measurable_eq measurable_fst measurable_snd).not.and
    ((measurableSet_setOf.1 (K.measurableSet_faces 1)).comp h1))

end OrbitComplex

end Over

/-! ### Dimension at most one -/

section One

variable {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable {μ : Measure X} {a : PMPAction Γ μ}

/-- An action of dimension at most `1` is treeable. -/
theorem isTreeable_of_geometricDimensionLE_one (h : GeometricDimensionLE a 1) : IsTreeable a := by
  obtain ⟨K, hK, h1⟩ := h
  refine isTreeable_of_vertices a K.measurable_isVertex K.measurableSet_skeleton (fun p q h2 => ?_)
    OrbitComplex.skeleton_orbit
    (h1.mono fun x hx => (OrbitComplex.contractibleSpace_point_iff hK).1 hx)
  obtain ⟨-, s, hs, hp, -⟩ := skeleton_adj.1 h2
  exact ⟨s, hs, hp⟩

/-- The complex of a treeing `T`: its vertices are the pairs `(y, 0)`, its edges those of `T` that
stay in one orbit. -/
def treeComplex (a : PMPAction Γ μ) (T : SimpleGraph X)
    (hT : MeasurableSet {q : X × X | T.Adj q.1 q.2}) : OrbitComplex a where
  faces := {s | s.Nonempty ∧ (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p = q ∨ p = r ∨ q = r) ∧
    ∀ p ∈ s, ∀ q ∈ s, p.2 = 0 ∧ (p = q ∨ T.Adj p.1 q.1) ∧ ∃ g, a.act g p.1 = q.1}
  nonempty_of_mem _ hs := hs.1
  mem_of_subset _ hs _ hts ht := ⟨ht, fun p hp q hq r hr => hs.2.1 p (hts hp) q (hts hq) r (hts hr),
    fun p hp q hq => hs.2.2 p (hts hp) q (hts hq)⟩
  same_orbit _ hs p hp q hq := (hs.2.2 p hp q hq).2.2
  measurableSet_faces n := by
    have h1 : {v : Fin (n + 1) → X × ℕ | ∃ s ∈ {s : Finset (X × ℕ) | s.Nonempty ∧
        (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p = q ∨ p = r ∨ q = r) ∧ ∀ p ∈ s, ∀ q ∈ s, p.2 = 0 ∧
          (p = q ∨ T.Adj p.1 q.1) ∧ ∃ g, a.act g p.1 = q.1}, (s : Set (X × ℕ)) = Set.range v} =
        {v | (∀ i j k, v i = v j ∨ v i = v k ∨ v j = v k) ∧ ∀ i j, (v i).2 = 0 ∧
          (v i = v j ∨ T.Adj (v i).1 (v j).1) ∧ ∃ g, a.act g (v i).1 = (v j).1} := by
      ext v
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, ⟨-, h2, h3⟩, h4⟩
        have h5 : ∀ i, v i ∈ s := fun i => Finset.mem_coe.1 (by
          rw [h4]
          exact ⟨i, rfl⟩)
        exact ⟨fun i j k => h2 _ (h5 i) _ (h5 j) _ (h5 k), fun i j => h3 _ (h5 i) _ (h5 j)⟩
      · rintro ⟨h2, h3⟩
        have h4 : ∀ p, p ∈ (Set.finite_range v).toFinset → ∃ i, v i = p := fun p hp =>
          (Set.finite_range v).mem_toFinset.1 hp
        refine ⟨(Set.finite_range v).toFinset, ⟨⟨v 0, (Set.finite_range v).mem_toFinset.2 ⟨0, rfl⟩⟩,
          fun p hp q hq r hr => ?_, fun p hp q hq => ?_⟩, (Set.finite_range v).coe_toFinset⟩
        · obtain ⟨i, rfl⟩ := h4 p hp
          obtain ⟨j, rfl⟩ := h4 q hq
          obtain ⟨k, rfl⟩ := h4 r hr
          exact h2 i j k
        · obtain ⟨i, rfl⟩ := h4 p hp
          obtain ⟨j, rfl⟩ := h4 q hq
          exact h3 i j
    have h2 : ∀ i, Measurable fun v : Fin (n + 1) → X × ℕ => v i := fun i => measurable_pi_apply i
    have h3 : ∀ i, Measurable fun v : Fin (n + 1) → X × ℕ => (v i).1 := fun i =>
      measurable_fst.comp (h2 i)
    have h4 : MeasurableSet {v : Fin (n + 1) → X × ℕ |
        (∀ i j k, v i = v j ∨ v i = v k ∨ v j = v k) ∧ ∀ i j, (v i).2 = 0 ∧
          (v i = v j ∨ T.Adj (v i).1 (v j).1) ∧ ∃ g, a.act g (v i).1 = (v j).1} := by
      refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
      · exact Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun k =>
          (measurable_eq (h2 i) (h2 j)).or
            ((measurable_eq (h2 i) (h2 k)).or (measurable_eq (h2 j) (h2 k)))
      · exact Measurable.forall fun i => Measurable.forall fun j =>
          (measurable_eq (measurable_snd.comp (h2 i)) measurable_const).and
            (((measurable_eq (h2 i) (h2 j)).or
              ((measurableSet_setOf.1 hT).comp ((h3 i).prodMk (h3 j)))).and
                (Measurable.exists fun g => measurable_eq
                  ((a.measurePreserving g).measurable.comp (h3 i)) (h3 j)))
    rw [← h1] at h4
    exact h4

/-- A treeable action has dimension at most `1`. -/
theorem geometricDimensionLE_one_of_isTreeable (h : IsTreeable a) : GeometricDimensionLE a 1 := by
  classical
  obtain ⟨T, hT⟩ := h
  let K : OrbitComplex a := treeComplex a T hT.measurableSet_adj
  have hfaces : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧
      (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, p = q ∨ p = r ∨ q = r) ∧ ∀ p ∈ s, ∀ q ∈ s, p.2 = 0 ∧
        (p = q ∨ T.Adj p.1 q.1) ∧ ∃ g, a.act g p.1 = q.1 := fun _ => Iff.rfl
  have hK : ∀ s ∈ K.faces, s.card ≤ 2 := by
    intro s hs
    by_contra h1
    obtain ⟨p, hp, q, hq, r, hr, h2, h3, h4⟩ := Finset.two_lt_card.1 (not_le.1 h1)
    rcases ((hfaces s).1 hs).2.1 p hp q hq r hr with h5 | h5 | h5
    · exact h2 h5
    · exact h3 h5
    · exact h4 h5
  -- vertices and edges of the complex
  have hv : ∀ p : X × ℕ, (∃ s ∈ K.faces, p ∈ s) → p = (p.1, 0) := by
    rintro p ⟨s, hs, hp⟩
    exact Prod.ext rfl (((hfaces s).1 hs).2.2 p hp p hp).1
  have hv' : ∀ y : X, ∃ s ∈ K.faces, ((y, 0) : X × ℕ) ∈ s := by
    intro y
    refine ⟨{(y, 0)}, (hfaces _).2 ⟨Finset.singleton_nonempty _, fun p hp q hq _ _ => Or.inl ?_,
      fun p hp q hq => ?_⟩, Finset.mem_singleton_self _⟩
    · rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
    · rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hq]
      exact ⟨rfl, Or.inl rfl, 1, a.act_one y⟩
  have he : ∀ p q : X × ℕ, (skeleton K.faces).Adj p q → T.Adj p.1 q.1 := by
    intro p q hpq
    obtain ⟨h1, s, hs, hp, hq⟩ := skeleton_adj.1 hpq
    exact (((hfaces s).1 hs).2.2 p hp q hq).2.1.resolve_left h1
  have he' : ∀ y z : X, T.Adj y z → z ∈ orbit a y →
      (skeleton K.faces).Adj ((y, 0) : X × ℕ) ((z, 0) : X × ℕ) := by
    intro y z hyz hz
    refine skeleton_adj.2 ⟨fun h1 => hyz.ne (congrArg Prod.fst h1), {(y, 0), (z, 0)},
      (hfaces _).2 ⟨Finset.insert_nonempty _ _, fun p hp q hq r hr => ?_, fun p hp q hq => ?_⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · rw [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> simp
    · rw [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact ⟨rfl, Or.inl rfl, 1, a.act_one y⟩
      · exact ⟨rfl, Or.inr hyz, hz⟩
      · exact ⟨rfl, Or.inr hyz.symm, mem_orbit_comm.1 hz⟩
      · exact ⟨rfl, Or.inl rfl, 1, a.act_one z⟩
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_orbit (a := a) (hT.reachable_iff.and hT.no_cycle)] with x hx
  refine (OrbitComplex.contractibleSpace_point_iff hK).2 ⟨⟨(x, 0), hv' x, mem_orbit_self x⟩, ?_, ?_⟩
  · -- a way in the treeing is a way in the complex
    have h1 : ∀ y z : X, T.Reachable y z → y ∈ orbit a x →
        (skeleton K.faces).Reachable ((y, 0) : X × ℕ) ((z, 0) : X × ℕ) := by
      rintro y z ⟨w⟩ hy
      induction w with
      | nil => exact Reachable.refl _
      | @cons y y' z hadj _ ih =>
        have h2 : y' ∈ orbit a y := ((hx y hy).1 y').1 hadj.reachable
        refine (he' y y' hadj h2).reachable.trans (ih ?_)
        rw [← orbit_eq hy]
        exact h2
    intro p q hp hq hpx hqx
    rw [hv p hp, hv q hq]
    refine h1 _ _ (((hx p.1 hpx).1 q.1).2 ?_) hpx
    rw [orbit_eq hpx]
    exact hqx
  · -- a cut of the treeing is a cut of the complex
    have h1 : (inside T (orbit a x)).IsAcyclic := isAcyclic_inside fun y hy => (hx y hy).2
    refine isAcyclic_of_isCut fun p q hpq => ?_
    obtain ⟨h2, h3, h4⟩ := inside_adj.1 hpq
    obtain ⟨S, hS⟩ := exists_isCut h1 (inside_adj.2 ⟨he p q h2, h3, h4⟩)
    refine ⟨{r | r.1 ∈ S}, hS.left, hS.right, fun p' q' h5 h6 h7 => ?_⟩
    obtain ⟨h8, h9, h10⟩ := inside_adj.1 h5
    obtain ⟨h11, h12⟩ := hS.eq_of_cross p'.1 q'.1 (inside_adj.2 ⟨he p' q' h8, h9, h10⟩) h6 h7
    obtain ⟨-, s, hs, hp, hq⟩ := skeleton_adj.1 h2
    obtain ⟨-, s', hs', hp', hq'⟩ := skeleton_adj.1 h8
    rw [hv p ⟨s, hs, hp⟩, hv q ⟨s, hs, hq⟩, hv p' ⟨s', hs', hp'⟩, hv q' ⟨s', hs', hq'⟩, h11, h12]
    exact ⟨rfl, rfl⟩

/-- **An action has geometric dimension at most one exactly if it is treeable.** -/
theorem geometricDimensionLE_one_iff : GeometricDimensionLE a 1 ↔ IsTreeable a :=
  ⟨isTreeable_of_geometricDimensionLE_one, geometricDimensionLE_one_of_isTreeable⟩

/-! ### Dimension zero -/

omit [StandardBorelSpace X] in
/-- In dimension `0` there is one vertex over almost every orbit, so a measurable set meets almost
every orbit in one point.  Its translates have the same measure and fill the space, and they are
disjoint, because the action is free. -/
theorem finite_of_geometricDimensionLE_zero [IsProbabilityMeasure μ] (hfree : IsFree a)
    (h : GeometricDimensionLE a 0) : Finite Γ := by
  have hfree' : ∀ᵐ x ∂μ, ∀ g, a.act g x = x → g = 1 := hfree
  obtain ⟨K, hK, h1⟩ := h
  have h2 : ∀ᵐ x ∂μ, (∃ p : X × ℕ, (∃ s ∈ K.faces, p ∈ s) ∧ p.1 ∈ orbit a x) ∧
      ∀ p q : X × ℕ, (∃ s ∈ K.faces, p ∈ s) → (∃ s ∈ K.faces, q ∈ s) → p.1 ∈ orbit a x →
        q.1 ∈ orbit a x → p = q := by
    filter_upwards [h1] with x hx
    obtain ⟨h3, h4, -⟩ := (OrbitComplex.contractibleSpace_point_iff
      fun s hs => (hK s hs).trans one_le_two).1 hx
    refine ⟨h3, fun p q hp hq hpx hqx => eq_of_reachable (f := id) (fun p' q' h5 => ?_)
      (h4 p q hp hq hpx hqx)⟩
    obtain ⟨-, s, hs, hp', hq'⟩ := skeleton_adj.1 h5
    exact Finset.card_le_one.1 (hK s hs) p' hp' q' hq'
  let D : Set X := {y | ∃ i : ℕ, ∃ s ∈ K.faces, ((y, i) : X × ℕ) ∈ s}
  have hDi : ∀ (y : X) (i : ℕ), (∃ s ∈ K.faces, ((y, i) : X × ℕ) ∈ s) → y ∈ D :=
    fun _ i h3 => ⟨i, h3⟩
  have hD : MeasurableSet D := measurableSet_setOf.2 (Measurable.exists fun i =>
    K.measurable_isVertex.comp (measurable_id.prodMk measurable_const))
  let E : Γ → Set X := fun g => a.act g ⁻¹' D
  have hE : ∀ g, μ (E g) = μ D := fun g =>
    (a.measurePreserving g).measure_preimage hD.nullMeasurableSet
  have hEm : ∀ g, NullMeasurableSet (E g) μ := fun g =>
    (hD.preimage (a.measurePreserving g).measurable).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) E) := by
    intro g h hgh
    change μ (E g ∩ E h) = 0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h2, hfree'] with x hx hx1 h3
    obtain ⟨⟨i, h4⟩, ⟨j, h5⟩⟩ := h3
    have h6 : a.act g x = a.act h x :=
      congrArg Prod.fst (hx.2 (a.act g x, i) (a.act h x, j) h4 h5 ⟨g, rfl⟩ ⟨h, rfl⟩)
    have h7 : a.act (h⁻¹ * g) x = x := by
      rw [a.act_mul, h6, act_inv_act]
    exact hgh (inv_mul_eq_one.1 (hx1 _ h7)).symm
  have hsum : μ (⋃ g, E g) = ∑' _ : Γ, μ D := by
    rw [measure_iUnion₀ hdisj hEm]
    exact tsum_congr hE
  have hD0 : μ D ≠ 0 := by
    intro h3
    rw [h3, tsum_zero, measure_eq_zero_iff_ae_notMem] at hsum
    obtain ⟨x, ⟨⟨p, hp, g, hg⟩, -⟩, h4⟩ := (h2.and hsum).exists
    have h5 : ((a.act g x, p.2) : X × ℕ) = p := Prod.ext hg rfl
    have h6 : a.act g x ∈ D := hDi _ p.2 (by
      rw [h5]
      exact hp)
    exact h4 (Set.mem_iUnion.2 ⟨g, h6⟩)
  by_contra h3
  haveI : Infinite Γ := not_finite_iff_infinite.1 h3
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hD0] at hsum
  exact measure_ne_top μ _ hsum

end One

/-! ### The corollary -/

section Corollary

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : PMPAction Γ μ}

theorem GeometricDimensionLE.mono {m n : ℕ} (hmn : m ≤ n) (h : GeometricDimensionLE a m) :
    GeometricDimensionLE a n := by
  obtain ⟨K, hK, h1⟩ := h
  exact ⟨K, fun s hs => (hK s hs).trans (Nat.succ_le_succ hmn), h1⟩

theorem le_geometricDimension {n : ℕ} (h : ¬GeometricDimensionLE a n) :
    ((n + 1 : ℕ) : ℕ∞) ≤ geometricDimension a :=
  le_iInf₂ fun _ hm => Nat.cast_le.2 (Nat.succ_le_of_lt (not_le.1 fun hmn => h (hm.mono hmn)))

/-- If a treeable group is not strongly treeable, and the Bernoulli shift shows it, then the
geometric dimension depends on the free action. -/
theorem geometricDimensionDependsOnTheAction_of (h : TreeableNotStronglyTreeable) :
    GeometricDimensionDependsOnTheAction := by
  obtain ⟨Γ, iΓ, _, hfp, ⟨X, iX, iB, μ, iμ, a, hfree, htree, -⟩, hshift, -, hnot⟩ := h
  have hinf : ¬Finite Γ := fun _ => hnot (isTreeable_of_finite _)
  refine ⟨Γ, iΓ, hfp, ⟨X, iX, iB, μ, iμ, a, hfree, le_antisymm ?_ ?_⟩, hshift, ?_⟩
  · have h1 : geometricDimension a ≤ ((1 : ℕ) : ℕ∞) :=
      iInf₂_le 1 (geometricDimensionLE_one_of_isTreeable htree)
    rwa [Nat.cast_one] at h1
  · have h1 := le_geometricDimension (a := a) (n := 0) fun h2 =>
      hinf (finite_of_geometricDimensionLE_zero hfree h2)
    rwa [zero_add, Nat.cast_one] at h1
  · have h1 := le_geometricDimension (a := bernoulliShift Γ) (n := 1) fun h2 =>
      hnot (isTreeable_of_geometricDimensionLE_one h2)
    refine lt_of_lt_of_le ?_ h1
    exact_mod_cast Nat.lt_succ_self 1

/-- **The geometric dimension of a free action depends on the action, not only on the group.** -/
theorem geometricDimensionDependsOnTheAction : GeometricDimensionDependsOnTheAction :=
  geometricDimensionDependsOnTheAction_of treeableNotStronglyTreeable

end Corollary

end GroupApproximation.Treeable
