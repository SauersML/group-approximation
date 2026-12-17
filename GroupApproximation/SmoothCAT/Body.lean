import GroupApproximation.SmoothCAT.Parts
import GroupApproximation.SmoothCAT.PiecewiseAffine

/-!
# Parts 8a and 8b: the space `body K X`

`body K X` is a set of pairs `(x, h)` with `x` in `|K|` and `h` in the cube `[0,2]^W`.

* It is compact: it is a finite union of closed subsets of a compact set.
* It is connected: move `h` to a corner of the cube, and then change one coordinate at a time over a
  suitable vertex of `K`.
* If the cones over the links are piecewise linearly homeomorphic to `ℝ⁴`, it is a piecewise linear
  manifold of dimension 4. The points near the vertex `(v, c)`, where `c` is the set of coordinates
  with the value 2, are mapped to the cone over the link of `v` by `toCone v c`: this leaves out the
  coordinate `x v`, which is determined by the others, and replaces `h i` by the distance from the
  corner. This map is affine and has an affine inverse.
-/

open scoped Topology

namespace SmoothCAT

namespace Body

noncomputable section

/-! ### Compactness -/

section Compact

variable {V W : Type} [Fintype V] [Fintype W] (K : Cx V) (X : V → Cx W)

/-- The part of the body that belongs to the cells inside `q.1` with free coordinates in `q.2`. -/
def cell (q : Finset V × Finset W) : Set ((V → ℝ) × (W → ℝ)) :=
  {p | (∀ v, 0 ≤ p.1 v) ∧ ∑ v, p.1 v = 1 ∧ (∀ v, v ∉ q.1 → p.1 v = 0) ∧
    (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2) ∧ ∀ i, i ∉ q.2 → p.2 i = 0 ∨ p.2 i = 2}

omit [Fintype W] in
theorem isClosed_cell (q : Finset V × Finset W) : IsClosed (cell q) := by
  have c1 : ∀ v : V, Continuous fun p : (V → ℝ) × (W → ℝ) => p.1 v := fun v =>
    (continuous_apply v).comp continuous_fst
  have c2 : ∀ i : W, Continuous fun p : (V → ℝ) × (W → ℝ) => p.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have h1 : IsClosed {p : (V → ℝ) × (W → ℝ) | ∀ v, 0 ≤ p.1 v} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (c1 v)
  have h2 : IsClosed {p : (V → ℝ) × (W → ℝ) | ∑ v, p.1 v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun v _ => c1 v) continuous_const
  have h3 : IsClosed {p : (V → ℝ) × (W → ℝ) | ∀ v, v ∉ q.1 → p.1 v = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (c1 v) continuous_const
  have h4 : IsClosed {p : (V → ℝ) × (W → ℝ) | ∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 2} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (c2 i)).inter
      (isClosed_le (c2 i) continuous_const)
  have h5 : IsClosed {p : (V → ℝ) × (W → ℝ) | ∀ i, i ∉ q.2 → p.2 i = 0 ∨ p.2 i = 2} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      (isClosed_eq (c2 i) continuous_const).union (isClosed_eq (c2 i) continuous_const)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem body_eq_iUnion : body K X = ⋃ q ∈ {q : Finset V × Finset W | q.1 ∈ K.faces ∧
    (q.2.Nonempty → ∀ v ∈ q.1, q.2 ∈ (X v).faces)}, cell q := by
  classical
  ext p
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨⟨h0, h1, s, hs, hsup⟩, hh, ht⟩
    refine ⟨(Finset.univ.filter fun v => p.1 v ≠ 0,
      Finset.univ.filter fun i => 0 < p.2 i ∧ p.2 i < 2), ⟨?_, ?_⟩, h0, h1, ?_, hh, ?_⟩
    · refine (K.isRelLowerSet_faces hs).2 (fun v hv => hsup v (Finset.mem_filter.1 hv).2) ?_
      by_contra hne
      have hz : ∀ v, p.1 v = 0 := fun v => by
        by_contra hv
        exact hne ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
      simp only [hz, Finset.sum_const_zero] at h1
      exact zero_ne_one h1
    · intro hn v hv
      exact ht _ hn (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) v
        (Finset.mem_filter.1 hv).2
    · intro v hv
      by_contra h
      exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
    · intro i hi
      by_contra h
      rw [not_or] at h
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, lt_of_le_of_ne (hh i).1 (Ne.symm h.1),
        lt_of_le_of_ne (hh i).2 h.2⟩)
  · rintro ⟨q, ⟨hq1, hq2⟩, h0, h1, h2, h3, h4⟩
    have hq : ∀ v, p.1 v ≠ 0 → v ∈ q.1 := fun v hv => by
      by_contra h
      exact hv (h2 v h)
    refine ⟨⟨h0, h1, q.1, hq1, hq⟩, h3, fun t hn ht v hv => ?_⟩
    have sub : t ⊆ q.2 := by
      intro i hi
      by_contra h
      have k := (ht i).1 hi
      rcases h4 i h with e | e
      · exact absurd k.1 (by rw [e]; exact lt_irrefl _)
      · exact absurd k.2 (by rw [e]; exact lt_irrefl _)
    exact ((X v).isRelLowerSet_faces (hq2 (hn.mono sub) v (hq v hv))).2 sub hn

theorem isCompact_body : IsCompact (body K X) := by
  have hc : IsClosed (body K X) := by
    rw [body_eq_iUnion]
    exact (Set.toFinite _).isClosed_biUnion fun q _ => isClosed_cell q
  refine ((isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : W → ℝ)) (b := 2))).of_isClosed_subset hc ?_
  rintro p ⟨⟨h0, h1, -⟩, hh, -⟩
  refine ⟨⟨fun v => h0 v, fun v => ?_⟩, fun i => (hh i).1, fun i => (hh i).2⟩
  have k := Finset.single_le_sum (fun w _ => h0 w) (Finset.mem_univ v)
  rw [h1] at k
  exact k

end Compact

/-! ### Connectedness -/

section Connected

/-- Two points of a set that lie in a preconnected subset. -/
def Linked {α : Type*} [TopologicalSpace α] (S : Set α) (x y : α) : Prop :=
  ∃ t, t ⊆ S ∧ x ∈ t ∧ y ∈ t ∧ IsPreconnected t

theorem Linked.symm {α : Type*} [TopologicalSpace α] {S : Set α} {x y : α} (h : Linked S x y) :
    Linked S y x := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  exact ⟨t, h1, h3, h2, h4⟩

theorem Linked.trans {α : Type*} [TopologicalSpace α] {S : Set α} {x y z : α} (h : Linked S x y)
    (h' : Linked S y z) : Linked S x z := by
  obtain ⟨t, h1, h2, h3, h4⟩ := h
  obtain ⟨t', h1', h2', h3', h4'⟩ := h'
  exact ⟨t ∪ t', Set.union_subset h1 h1', Or.inl h2, Or.inr h3', h4.union y h3 h2' h4'⟩

/-- The image of a path. -/
theorem linked_of_path {α : Type*} [TopologicalSpace α] {S : Set α} (γ : ℝ → α)
    (hγ : Continuous γ) (h : ∀ r ∈ Set.Icc (0 : ℝ) 1, γ r ∈ S) : Linked S (γ 0) (γ 1) :=
  ⟨γ '' Set.Icc 0 1, Set.image_subset_iff.2 h, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, isPreconnected_Icc.image γ hγ.continuousOn⟩

variable {V W : Type} [Fintype V] [DecidableEq W] {K : Cx V} {X : V → Cx W}

/-- The corner of the cube with the coordinate 2 on `S` and 0 elsewhere. -/
def corner (S : Finset W) (i : W) : ℝ := if i ∈ S then 2 else 0

theorem corner_not_free (S : Finset W) (i : W) : ¬(0 < corner S i ∧ corner S i < 2) := by
  unfold corner
  split_ifs
  · exact fun h => lt_irrefl _ h.2
  · exact fun h => lt_irrefl _ h.1

theorem corner_mem_Icc (S : Finset W) (i : W) : 0 ≤ corner S i ∧ corner S i ≤ 2 := by
  unfold corner
  split_ifs
  · exact ⟨zero_le_two, le_rfl⟩
  · exact ⟨le_rfl, zero_le_two⟩

theorem corner_mem {x : V → ℝ} (hx : x ∈ K.space) (S : Finset W) : (x, corner S) ∈ body K X := by
  refine ⟨hx, corner_mem_Icc S, fun t hn ht => ?_⟩
  obtain ⟨i, hi⟩ := hn
  exact absurd ((ht i).1 hi) (corner_not_free S i)

theorem linked_space (hK : IsConnected K.space) {x y : V → ℝ} (hx : x ∈ K.space)
    (hy : y ∈ K.space) (S : Finset W) : Linked (body K X) (x, corner S) (y, corner S) := by
  refine ⟨K.space ×ˢ {corner S}, ?_, ⟨hx, rfl⟩, ⟨hy, rfl⟩,
    hK.isPreconnected.prod isPreconnected_singleton⟩
  rintro ⟨z, h⟩ ⟨hz, e⟩
  have e' : h = corner S := e
  rw [e']
  exact corner_mem hz S

theorem single_mem_space [DecidableEq V] {v : V} (hv : {v} ∈ K.faces) :
    (Pi.single v 1 : V → ℝ) ∈ K.space := by
  refine ⟨fun w => ?_, ?_, {v}, hv, fun w hw => ?_⟩
  · by_cases h : w = v
    · rw [h, Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne h]
  · rw [Finset.sum_pi_single' v (1 : ℝ) Finset.univ, if_pos (Finset.mem_univ v)]
  · by_contra h
    exact hw (Pi.single_eq_of_ne (fun e => h (Finset.mem_singleton.2 e)) _)

/-- Changing the coordinate `a` over the vertex `v`. -/
theorem linked_insert [DecidableEq V] {v : V} (hv : {v} ∈ K.faces) {a : W}
    (ha : {a} ∈ (X v).faces)
    {S : Finset W} (haS : a ∉ S) :
    Linked (body K X) (Pi.single v 1, corner S) (Pi.single v 1, corner (insert a S)) := by
  have hc : Continuous fun r : ℝ => ((Pi.single v 1 : V → ℝ),
      fun i : W => if i = a then 2 * r else corner S i) := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    by_cases h : i = a
    · simp only [if_pos h]
      exact continuous_const.mul continuous_id
    · simp only [if_neg h]
      exact continuous_const
  have k : Linked (body K X) (Pi.single v 1, fun i : W => if i = a then 2 * (0 : ℝ) else corner S i)
      (Pi.single v 1, fun i : W => if i = a then 2 * (1 : ℝ) else corner S i) :=
    linked_of_path (fun r : ℝ => ((Pi.single v 1 : V → ℝ),
      fun i : W => if i = a then 2 * r else corner S i)) hc fun r hr => ?_
  · have e0 : (fun i : W => if i = a then 2 * (0 : ℝ) else corner S i) = corner S := by
      funext i
      by_cases h : i = a
      · rw [if_pos h, h, mul_zero, corner, if_neg haS]
      · rw [if_neg h]
    have e1 : (fun i : W => if i = a then 2 * (1 : ℝ) else corner S i) = corner (insert a S) := by
      funext i
      by_cases h : i = a
      · rw [if_pos h, h, mul_one, corner, if_pos (Finset.mem_insert_self a S)]
      · rw [if_neg h, corner, corner]
        simp only [Finset.mem_insert, h, false_or]
    rw [e0, e1] at k
    exact k
  · refine ⟨single_mem_space hv, fun i => ?_, fun t hn ht w hw => ?_⟩
    · show 0 ≤ (if i = a then 2 * r else corner S i) ∧ (if i = a then 2 * r else corner S i) ≤ 2
      split_ifs
      · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · exact corner_mem_Icc S i
    · have sub : t ⊆ {a} := by
        intro i hi
        by_contra h
        have h' : i ≠ a := fun e => h (Finset.mem_singleton.2 e)
        have k : 0 < (if i = a then 2 * r else corner S i) ∧
          (if i = a then 2 * r else corner S i) < 2 := (ht i).1 hi
        rw [if_neg h'] at k
        exact corner_not_free S i k
      have ew : w = v := by
        by_contra h
        exact hw (Pi.single_eq_of_ne h _)
      rw [ew]
      exact ((X v).isRelLowerSet_faces ha).2 sub hn

/-- Moving all free coordinates to 0. -/
theorem exists_linked_corner [Fintype W] {p : (V → ℝ) × (W → ℝ)} (hp : p ∈ body K X) :
    ∃ S : Finset W, Linked (body K X) (p.1, corner S) p := by
  classical
  obtain ⟨hx, hh, ht⟩ := hp
  refine ⟨Finset.univ.filter fun i => p.2 i = 2, ?_⟩
  have hc : Continuous fun r : ℝ => (p.1, fun i : W => if p.2 i = 2 then 2 else r * p.2 i) := by
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    by_cases h : p.2 i = 2
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact continuous_id.mul continuous_const
  have k : Linked (body K X) (p.1, fun i : W => if p.2 i = 2 then 2 else (0 : ℝ) * p.2 i)
      (p.1, fun i : W => if p.2 i = 2 then 2 else (1 : ℝ) * p.2 i) :=
    linked_of_path (fun r : ℝ => (p.1, fun i : W => if p.2 i = 2 then 2 else r * p.2 i)) hc
      fun r hr => ?_
  · have e0 : (fun i : W => if p.2 i = 2 then 2 else (0 : ℝ) * p.2 i) =
        corner (Finset.univ.filter fun i => p.2 i = 2) := by
      funext i
      simp only [corner, Finset.mem_filter, Finset.mem_univ, true_and, zero_mul]
    have e1 : (fun i : W => if p.2 i = 2 then 2 else (1 : ℝ) * p.2 i) = p.2 := by
      funext i
      by_cases h : p.2 i = 2
      · rw [if_pos h, h]
      · rw [if_neg h, one_mul]
    rw [e0, e1] at k
    exact k
  · refine ⟨hx, fun i => ?_, fun t hn ht' v hv => ?_⟩
    · show 0 ≤ (if p.2 i = 2 then 2 else r * p.2 i) ∧ (if p.2 i = 2 then 2 else r * p.2 i) ≤ 2
      split_ifs
      · exact ⟨zero_le_two, le_rfl⟩
      · refine ⟨mul_nonneg hr.1 (hh i).1, ?_⟩
        exact (mul_le_of_le_one_left (hh i).1 hr.2).trans (hh i).2
    · have sub : t ⊆ Finset.univ.filter fun i => 0 < p.2 i ∧ p.2 i < 2 := by
        intro i hi
        have k : 0 < (if p.2 i = 2 then 2 else r * p.2 i) ∧
          (if p.2 i = 2 then 2 else r * p.2 i) < 2 := (ht' i).1 hi
        by_cases h : p.2 i = 2
        · rw [if_pos h] at k
          exact absurd k.2 (lt_irrefl _)
        · rw [if_neg h] at k
          refine Finset.mem_filter.2 ⟨Finset.mem_univ i, lt_of_le_of_ne (hh i).1 fun e => ?_,
            lt_of_le_of_ne (hh i).2 h⟩
          rw [← e, mul_zero] at k
          exact lt_irrefl _ k.1
      refine ((X v).isRelLowerSet_faces (ht _ (hn.mono sub) (fun i => ?_) v hv)).2 sub hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem isConnected_body [DecidableEq V] [Fintype W] (hK : IsConnected K.space)
    (hv : ∀ v, {v} ∈ K.faces) (hW : ∀ i, ∃ v, {i} ∈ (X v).faces) : IsConnected (body K X) := by
  obtain ⟨x, hx⟩ := hK.nonempty
  have key : ∀ S : Finset W, Linked (body K X) (x, corner ∅) (x, corner S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact linked_space hK hx hx ∅
    | insert a S ha ih =>
      obtain ⟨v, hav⟩ := hW a
      exact ((ih.trans (linked_space hK hx (single_mem_space (hv v)) S)).trans
        (linked_insert (hv v) hav ha)).trans (linked_space hK (single_mem_space (hv v)) hx _)
  refine ⟨⟨_, corner_mem hx ∅⟩, isPreconnected_of_forall (x, corner ∅) fun p hp => ?_⟩
  obtain ⟨S, hS⟩ := exists_linked_corner hp
  exact ((key S).trans (linked_space hK hx hp.1 S)).trans hS

end Connected

/-! ### Charts -/

section Charts

variable {V W : Type} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- The coordinates near the vertex `(v, c)`: all coordinates `x w` with `w ≠ v`, and the distances
from the corner `c`. -/
def toCone (v : V) (c : Finset W) (p : (V → ℝ) × (W → ℝ)) : V ⊕ W → ℝ :=
  Sum.elim (fun w => if w = v then 0 else p.1 w) fun i => if i ∈ c then 2 - p.2 i else p.2 i

/-- The inverse of `toCone v c`. -/
def fromCone (v : V) (c : Finset W) (y : V ⊕ W → ℝ) : (V → ℝ) × (W → ℝ) :=
  (fun w => if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w),
    fun i => if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i))

/-- The points near the vertex `(v, c)`. -/
def near (v : V) (c : Finset W) : Set ((V → ℝ) × (W → ℝ)) :=
  {p | 0 < p.1 v ∧ ∀ i, toCone v c p (Sum.inr i) < 2}

/-- The image of `near v c` in the cone. -/
def coneNear (W : Type) (v : V) : Set (V ⊕ W → ℝ) :=
  {y | ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) < 1 ∧ ∀ i, y (Sum.inr i) < 2}

variable {K : Cx V} {X : V → Cx W} {v : V} {c : Finset W}

theorem piecewiseAffine_toCone [Fintype W] (v : V) (c : Finset W) (s : Set ((V → ℝ) × (W → ℝ))) :
    IsPiecewiseAffineOn (toCone v c) s := by
  refine IsPiecewiseAffineOn.of_add_smul (fun p q => funext fun k => ?_)
    (fun r p => funext fun k => ?_) s
  · rcases k with w | i
    · show (if w = v then (0 : ℝ) else p.1 w + q.1 w) = (if w = v then 0 else p.1 w) +
        (if w = v then 0 else q.1 w) - (if w = v then 0 else 0)
      split_ifs <;> ring
    · show (if i ∈ c then 2 - (p.2 i + q.2 i) else p.2 i + q.2 i) =
        (if i ∈ c then 2 - p.2 i else p.2 i) + (if i ∈ c then 2 - q.2 i else q.2 i) -
          (if i ∈ c then 2 - 0 else 0)
      split_ifs <;> ring
  · rcases k with w | i
    · show (if w = v then (0 : ℝ) else r * p.1 w) = r * (if w = v then 0 else p.1 w) +
        (1 - r) * (if w = v then 0 else 0)
      split_ifs <;> ring
    · show (if i ∈ c then 2 - r * p.2 i else r * p.2 i) =
        r * (if i ∈ c then 2 - p.2 i else p.2 i) + (1 - r) * (if i ∈ c then 2 - 0 else 0)
      split_ifs <;> ring

theorem piecewiseAffine_fromCone [Fintype W] (v : V) (c : Finset W) (s : Set (V ⊕ W → ℝ)) :
    IsPiecewiseAffineOn (fromCone v c) s := by
  refine IsPiecewiseAffineOn.of_add_smul (fun y z => Prod.ext (funext fun w => ?_)
    (funext fun i => ?_)) (fun r y => Prod.ext (funext fun w => ?_) (funext fun i => ?_)) s
  · show (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, (y (Sum.inl u) + z (Sum.inl u))
        else y (Sum.inl w) + z (Sum.inl w)) =
      (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)) +
        (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, z (Sum.inl u) else z (Sum.inl w)) -
        (if w = v then 1 - ∑ _u ∈ Finset.univ.erase v, (0 : ℝ) else 0)
    rw [Finset.sum_add_distrib, Finset.sum_const_zero]
    split_ifs <;> ring
  · show (if i ∈ c then 2 - (y (Sum.inr i) + z (Sum.inr i)) else y (Sum.inr i) + z (Sum.inr i)) =
      (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) +
        (if i ∈ c then 2 - z (Sum.inr i) else z (Sum.inr i)) - (if i ∈ c then 2 - 0 else 0)
    split_ifs <;> ring
  · show (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, r * y (Sum.inl u) else r * y (Sum.inl w)) =
      r * (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)) +
        (1 - r) * (if w = v then 1 - ∑ _u ∈ Finset.univ.erase v, (0 : ℝ) else 0)
    rw [← Finset.mul_sum, Finset.sum_const_zero]
    split_ifs <;> ring
  · show (if i ∈ c then 2 - r * y (Sum.inr i) else r * y (Sum.inr i)) =
      r * (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) +
        (1 - r) * (if i ∈ c then 2 - 0 else 0)
    split_ifs <;> ring

theorem continuous_toCone [Fintype W] (v : V) (c : Finset W) :
    Continuous (toCone v c : (V → ℝ) × (W → ℝ) → V ⊕ W → ℝ) :=
  continuousOn_univ.1 (piecewiseAffine_toCone v c Set.univ).1

theorem continuous_fromCone [Fintype W] (v : V) (c : Finset W) :
    Continuous (fromCone v c : (V ⊕ W → ℝ) → (V → ℝ) × (W → ℝ)) :=
  continuousOn_univ.1 (piecewiseAffine_fromCone v c Set.univ).1

theorem isOpen_near [Fintype W] (v : V) (c : Finset W) : IsOpen (near v c) := by
  have h1 : IsOpen {p : (V → ℝ) × (W → ℝ) | 0 < p.1 v} :=
    isOpen_lt continuous_const ((continuous_apply v).comp continuous_fst)
  have h2 : IsOpen {p : (V → ℝ) × (W → ℝ) | ∀ i, toCone v c p (Sum.inr i) < 2} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply (Sum.inr i)).comp (continuous_toCone v c)) continuous_const
  exact h1.inter h2

omit [DecidableEq W] in
theorem isOpen_coneNear [Fintype W] (v : V) : IsOpen (coneNear W v) := by
  have h1 : IsOpen {y : V ⊕ W → ℝ | ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) < 1} :=
    isOpen_lt (continuous_finsetSum _ fun u _ => continuous_apply _) continuous_const
  have h2 : IsOpen {y : V ⊕ W → ℝ | ∀ i, y (Sum.inr i) < 2} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply _) continuous_const
  exact h1.inter h2

omit [Fintype V] [DecidableEq W] in
theorem cone_apply_self {y : V ⊕ W → ℝ} (hy : y ∈ (vertexLink K X v).cone) :
    y (Sum.inl v) = 0 := by
  rcases hy.2 with h | ⟨s, hs, h⟩
  · rw [h]
    rfl
  · by_contra hne
    exact hs.2.1 (Finset.mem_toLeft.2 (h _ hne))

theorem toCone_mem [Fintype W] {p : (V → ℝ) × (W → ℝ)} (hp : p ∈ body K X) (hn : p ∈ near v c) :
    toCone v c p ∈ (vertexLink K X v).cone := by
  classical
  obtain ⟨⟨h0, -, s0, hs0, hsup⟩, hh, ht⟩ := hp
  refine ⟨?_, ?_⟩
  · rintro (w | i)
    · show 0 ≤ if w = v then 0 else p.1 w
      split_ifs
      · exact le_rfl
      · exact h0 w
    · show 0 ≤ if i ∈ c then 2 - p.2 i else p.2 i
      split_ifs
      · linarith [(hh i).2]
      · exact (hh i).1
  · by_cases hz : toCone v c p = 0
    · exact Or.inl hz
    obtain ⟨s, hs⟩ : ∃ s : Finset (V ⊕ W), ∀ k, k ∈ s ↔ toCone v c p k ≠ 0 :=
      ⟨Finset.univ.filter fun k => toCone v c p k ≠ 0, fun k => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
    have key : ∀ w ∈ insert v s.toLeft, p.1 w ≠ 0 := by
      intro w hw
      rcases Finset.mem_insert.1 hw with e | hw
      · rw [e]
        exact hn.1.ne'
      · have k : (if w = v then 0 else p.1 w) ≠ 0 := (hs _).1 (Finset.mem_toLeft.1 hw)
        intro e
        rw [e, ite_self] at k
        exact k rfl
    refine Or.inr ⟨s, ⟨?_, ?_, ?_, ?_⟩, fun k hk => (hs k).2 hk⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
      exact ⟨k, (hs k).2 hk⟩
    · intro h
      exact (hs _).1 (Finset.mem_toLeft.1 h) (if_pos rfl)
    · exact (K.isRelLowerSet_faces hs0).2 (fun w hw => hsup w (key w hw))
        (Finset.insert_nonempty _ _)
    · intro hr w hw
      refine ht s.toRight hr (fun i => ?_) w (key w hw)
      have a : (if i ∈ c then 2 - p.2 i else p.2 i) < 2 := hn.2 i
      have b := hh i
      have d : i ∈ s.toRight ↔ (if i ∈ c then 2 - p.2 i else p.2 i) ≠ 0 :=
        Finset.mem_toRight.trans (hs _)
      rw [d]
      by_cases hc : i ∈ c
      · rw [if_pos hc] at a ⊢
        refine ⟨fun h => ⟨by linarith, lt_of_le_of_ne b.2 fun e => h (by rw [e, sub_self])⟩,
          fun h e => ?_⟩
        linarith [h.2]
      · rw [if_neg hc] at a ⊢
        exact ⟨fun h => ⟨lt_of_le_of_ne b.1 (Ne.symm h), a⟩, fun h => h.1.ne'⟩

theorem fromCone_mem (hv : {v} ∈ K.faces) {y : V ⊕ W → ℝ}
    (hy : y ∈ (vertexLink K X v).cone) (hn : y ∈ coneNear W v) (c : Finset W) :
    fromCone v c y ∈ body K X := by
  obtain ⟨s, h2, h3, h5⟩ : ∃ s : Finset (V ⊕ W), insert v s.toLeft ∈ K.faces ∧
      (s.toRight.Nonempty → ∀ w ∈ insert v s.toLeft, s.toRight ∈ (X w).faces) ∧
      ∀ k, y k ≠ 0 → k ∈ s := by
    rcases hy.2 with h | ⟨s, hs, h⟩
    · refine ⟨∅, ?_, ?_, fun k hk => absurd (congrFun h k) hk⟩
      · have e : insert v (∅ : Finset (V ⊕ W)).toLeft = {v} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_toLeft, Finset.notMem_empty, or_false,
            Finset.mem_singleton]
        rw [e]
        exact hv
      · rintro ⟨i, hi⟩
        exact absurd (Finset.mem_toRight.1 hi) (Finset.notMem_empty _)
    · exact ⟨s, hs.2.2.1, hs.2.2.2, h⟩
  have kx : ∀ w, (fromCone v c y).1 w ≠ 0 → w ∈ insert v s.toLeft := by
    intro w hw
    by_cases e : w = v
    · rw [e]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_toLeft.2 (h5 _ fun h => hw ?_))
      show (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)) = 0
      rw [if_neg e]
      exact h
  refine ⟨⟨fun w => ?_, ?_, _, h2, kx⟩, fun i => ?_, fun t hne ht w hw => ?_⟩
  · show 0 ≤ if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)
    split_ifs
    · linarith [hn.1]
    · exact hy.1 _
  · show ∑ w, (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)) = 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_pos rfl]
    have e : ∑ w ∈ Finset.univ.erase v,
        (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w)) =
        ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) :=
      Finset.sum_congr rfl fun w hw => if_neg (Finset.ne_of_mem_erase hw)
    rw [e]
    ring
  · show 0 ≤ (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) ∧
      (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) ≤ 2
    have a := hy.1 (Sum.inr i)
    have b := hn.2 i
    split_ifs <;> constructor <;> linarith
  · have sub : t ⊆ s.toRight := by
      intro i hi
      refine Finset.mem_toRight.2 (h5 _ fun e => ?_)
      have h : 0 < (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) ∧
        (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i)) < 2 := (ht i).1 hi
      rw [e] at h
      split_ifs at h <;> linarith [h.1, h.2]
    exact ((X w).isRelLowerSet_faces (h3 (hne.mono sub) w (kx w hw))).2 sub hne

theorem fromCone_near {y : V ⊕ W → ℝ} (hn : y ∈ coneNear W v) (c : Finset W) :
    fromCone v c y ∈ near v c := by
  refine ⟨?_, fun i => ?_⟩
  · show 0 < if v = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl v)
    rw [if_pos rfl]
    linarith [hn.1]
  · show (if i ∈ c then 2 - (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i))
      else (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i))) < 2
    have b := hn.2 i
    split_ifs <;> linarith

theorem sum_erase_toCone (v : V) (c : Finset W) (p : (V → ℝ) × (W → ℝ)) :
    ∑ u ∈ Finset.univ.erase v, toCone v c p (Sum.inl u) = ∑ u, p.1 u - p.1 v := by
  have e : ∑ u ∈ Finset.univ.erase v, toCone v c p (Sum.inl u) =
      ∑ u ∈ Finset.univ.erase v, p.1 u :=
    Finset.sum_congr rfl fun u hu => if_neg (Finset.ne_of_mem_erase hu)
  rw [e, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  ring

theorem toCone_near {p : (V → ℝ) × (W → ℝ)} (hp : ∑ u, p.1 u = 1) (hn : p ∈ near v c) :
    toCone v c p ∈ coneNear W v := by
  refine ⟨?_, hn.2⟩
  rw [sum_erase_toCone, hp]
  linarith [hn.1]

theorem fromCone_toCone {p : (V → ℝ) × (W → ℝ)} (hp : ∑ u, p.1 u = 1) (v : V) (c : Finset W) :
    fromCone v c (toCone v c p) = p := by
  refine Prod.ext (funext fun w => ?_) (funext fun i => ?_)
  · show (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, toCone v c p (Sum.inl u)
      else (if w = v then 0 else p.1 w)) = p.1 w
    rw [sum_erase_toCone, hp]
    by_cases e : w = v
    · rw [if_pos e, e]
      ring
    · rw [if_neg e, if_neg e]
  · show (if i ∈ c then 2 - (if i ∈ c then 2 - p.2 i else p.2 i)
      else (if i ∈ c then 2 - p.2 i else p.2 i)) = p.2 i
    split_ifs <;> ring

theorem toCone_fromCone {y : V ⊕ W → ℝ} (hy : y (Sum.inl v) = 0) (c : Finset W) :
    toCone v c (fromCone v c y) = y := by
  funext k
  rcases k with w | i
  · show (if w = v then 0
      else (if w = v then 1 - ∑ u ∈ Finset.univ.erase v, y (Sum.inl u) else y (Sum.inl w))) =
        y (Sum.inl w)
    by_cases e : w = v
    · rw [if_pos e, e, hy]
    · rw [if_neg e, if_neg e]
  · show (if i ∈ c then 2 - (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i))
      else (if i ∈ c then 2 - y (Sum.inr i) else y (Sum.inr i))) = y (Sum.inr i)
    split_ifs <;> ring

omit [DecidableEq W] in
/-- If the cone over the link of `v` is homeomorphic to `ℝ⁴`, then `v` is a vertex of `K`. -/
theorem singleton_mem [Fintype W] {f : (V ⊕ W → ℝ) → Fin 4 → ℝ} {g : (Fin 4 → ℝ) → V ⊕ W → ℝ}
    (h : IsPLHomeo f g (vertexLink K X v).cone Set.univ) : {v} ∈ K.faces := by
  by_contra hv
  have hz : ∀ y ∈ (vertexLink K X v).cone, y = 0 := by
    intro y hy
    rcases hy.2 with e | ⟨s, hs, -⟩
    · exact e
    · exact absurd ((K.isRelLowerSet_faces hs.2.2.1).2
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty v)) hv
  have e : ∀ z : Fin 4 → ℝ, z = f 0 := fun z => by
    have k := h.right_inv z (Set.mem_univ z)
    rw [hz _ (h.mapsTo_inv (Set.mem_univ z))] at k
    exact k.symm
  have k : (0 : ℝ) = 1 := congrFun ((e 0).trans (e 1).symm) 0
  exact zero_ne_one k

/-- The coordinates of a Euclidean space. -/
abbrev coord : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) :=
  EuclideanSpace.equiv (Fin 4) ℝ

open scoped Classical in
/-- The inverse of a chart; `p₀` is only used outside of the target. -/
def back (v : V) (c : Finset W) (g : (Fin 4 → ℝ) → V ⊕ W → ℝ) (p₀ : body K X)
    (e : EuclideanSpace ℝ (Fin 4)) : body K X :=
  if he : fromCone v c (g (coord e)) ∈ body K X then ⟨_, he⟩ else p₀

theorem back_val {g : (Fin 4 → ℝ) → V ⊕ W → ℝ} (p₀ : body K X) {e : EuclideanSpace ℝ (Fin 4)}
    (hb : fromCone v c (g (coord e)) ∈ body K X) :
    (back v c g p₀ e).1 = fromCone v c (g (coord e)) := by
  rw [back, dif_pos hb]

/-- The chart around the vertex `(v, c)`. -/
def chart [Fintype W] (v : V) (c : Finset W) {f : (V ⊕ W → ℝ) → Fin 4 → ℝ}
    {g : (Fin 4 → ℝ) → V ⊕ W → ℝ} (h : IsPLHomeo f g (vertexLink K X v).cone Set.univ)
    (p₀ : body K X) : OpenPartialHomeomorph (body K X) (EuclideanSpace ℝ (Fin 4)) where
  toFun p := coord.symm (f (toCone v c p.1))
  invFun := back v c g p₀
  source := {p | p.1 ∈ near v c}
  target := {e | g (coord e) ∈ coneNear W v}
  map_source' p hp := by
    show g (coord (coord.symm (f (toCone v c p.1)))) ∈ coneNear W v
    rw [ContinuousLinearEquiv.apply_symm_apply, h.left_inv _ (toCone_mem p.2 hp)]
    exact toCone_near p.2.1.2.1 hp
  map_target' e he := by
    show (back v c g p₀ e).1 ∈ near v c
    rw [back_val p₀ (fromCone_mem (singleton_mem h) (h.mapsTo_inv (Set.mem_univ (coord e))) he c)]
    exact fromCone_near he c
  left_inv' p hp := by
    have e : fromCone v c (g (coord (coord.symm (f (toCone v c p.1))))) = p.1 := by
      rw [ContinuousLinearEquiv.apply_symm_apply, h.left_inv _ (toCone_mem p.2 hp),
        fromCone_toCone p.2.1.2.1]
    have hb : fromCone v c (g (coord (coord.symm (f (toCone v c p.1))))) ∈ body K X := by
      rw [e]
      exact p.2
    exact Subtype.ext ((back_val p₀ hb).trans e)
  right_inv' e he := by
    have hc := h.mapsTo_inv (Set.mem_univ (coord e))
    show coord.symm (f (toCone v c (back v c g p₀ e).1)) = e
    rw [back_val p₀ (fromCone_mem (singleton_mem h) hc he c), toCone_fromCone (cone_apply_self hc),
      h.right_inv _ (Set.mem_univ _), ContinuousLinearEquiv.symm_apply_apply]
  open_source := (isOpen_near v c).preimage continuous_subtype_val
  open_target := (isOpen_coneNear v).preimage
    ((continuousOn_univ.1 h.affine_inv.1).comp coord.continuous)
  continuousOn_toFun := coord.symm.continuous.comp_continuousOn
    (h.affine.1.comp ((continuous_toCone v c).comp continuous_subtype_val).continuousOn
      fun p hp => toCone_mem p.2 hp)
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      (f := fun e => fromCone v c (g (coord e))) ?_ fun e he => ?_)
    · exact ((continuous_fromCone v c).comp
        ((continuousOn_univ.1 h.affine_inv.1).comp coord.continuous)).continuousOn
    · exact back_val p₀
        (fromCone_mem (singleton_mem h) (h.mapsTo_inv (Set.mem_univ (coord e))) he c)

/-- The changes of charts are piecewise affine. -/
theorem chart_change [Fintype W] {v v' : V} {c c' : Finset W} {f f' : (V ⊕ W → ℝ) → Fin 4 → ℝ}
    {g g' : (Fin 4 → ℝ) → V ⊕ W → ℝ} (h : IsPLHomeo f g (vertexLink K X v).cone Set.univ)
    (h' : IsPLHomeo f' g' (vertexLink K X v').cone Set.univ) (p q : body K X) :
    IsPiecewiseAffineOn ((chart v c h p).symm.trans (chart v' c' h' q))
      ((chart v c h p).symm.trans (chart v' c' h' q)).source := by
  have inv : ∀ e, e ∈ (chart v c h p).target →
      ((chart v c h p).symm e).1 = fromCone v c (g (coord e)) := fun e he =>
    back_val p (fromCone_mem (singleton_mem h) (h.mapsTo_inv (Set.mem_univ (coord e))) he c)
  have hs : ∀ e, e ∈ ((chart v c h p).symm.trans (chart v' c' h' q)).source →
      e ∈ (chart v c h p).target ∧ (chart v c h p).symm e ∈ (chart v' c' h' q).source := by
    intro e he
    rw [OpenPartialHomeomorph.trans_source] at he
    exact he
  have a1 : IsPiecewiseAffineOn (fun e => toCone v' c' (fromCone v c (g (coord e))))
      ((chart v c h p).symm.trans (chart v' c' h' q)).source :=
    (piecewiseAffine_toCone v' c' Set.univ).comp ((piecewiseAffine_fromCone v c Set.univ).comp
      (h.affine_inv.comp (IsPiecewiseAffineOn.of_linear
        (coord : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ)) _) fun _ _ => Set.mem_univ _)
      fun _ _ => Set.mem_univ _) fun _ _ => Set.mem_univ _
  have a2 := (IsPiecewiseAffineOn.of_linear
    (coord.symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)) Set.univ).comp
      (h'.affine.comp a1 fun e he => ?_) fun _ _ => Set.mem_univ _
  · refine a2.congr fun e he => ?_
    show coord.symm (f' (toCone v' c' ((chart v c h p).symm e).1)) = _
    rw [inv e (hs e he).1]
    rfl
  · show toCone v' c' (fromCone v c (g (coord e))) ∈ (vertexLink K X v').cone
    have k := toCone_mem ((chart v c h p).symm e).2 (hs e he).2
    rw [inv e (hs e he).1] at k
    exact k

end Charts

end

end Body

/-- **Part 8a.** -/
theorem bodyTopology : BodyTopology := by
  intro V W _ _ _ _ K X hK hv hW
  exact ⟨isCompact_iff_compactSpace.1 (Body.isCompact_body K X),
    isConnected_iff_connectedSpace.1 (Body.isConnected_body hK hv hW)⟩

/-- **Part 8b.** -/
theorem bodyIsManifold : BodyIsManifold := by
  classical
  intro V W _ _ _ _ K X hL
  choose f g h using hL
  have hp : ∀ p : body K X, ∃ v, 0 < p.1.1 v := by
    intro p
    by_contra hne
    have k := Finset.sum_nonpos fun v (_ : v ∈ Finset.univ) => not_lt.1 fun h' => hne ⟨v, h'⟩
    rw [p.2.1.2.1] at k
    exact absurd k (not_le.2 zero_lt_one)
  choose v₀ hv₀ using hp
  let c₀ : body K X → Finset W := fun p => Finset.univ.filter fun i => p.1.2 i = 2
  let e : body K X → OpenPartialHomeomorph (body K X) (EuclideanSpace ℝ (Fin 4)) := fun p =>
    Body.chart (v₀ p) (c₀ p) (h (v₀ p)) p
  refine ⟨{ atlas := Set.range e
            chartAt := e
            mem_chart_source := fun p => ?_
            chart_mem_atlas := fun p => ⟨p, rfl⟩ }, ?_⟩
  · refine ⟨hv₀ p, fun i => ?_⟩
    show (if i ∈ c₀ p then 2 - p.1.2 i else p.1.2 i) < 2
    have b := p.2.2.1 i
    split_ifs with hi
    · have k : p.1.2 i = 2 := (Finset.mem_filter.1 hi).2
      rw [k]
      norm_num
    · exact lt_of_le_of_ne b.2 fun k => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, k⟩)
  · intro a ha b hb
    obtain ⟨p, rfl⟩ : ∃ p, e p = a := ha
    obtain ⟨q, rfl⟩ : ∃ q, e q = b := hb
    exact Body.chart_change (h (v₀ p)) (h (v₀ q)) p q

end SmoothCAT
