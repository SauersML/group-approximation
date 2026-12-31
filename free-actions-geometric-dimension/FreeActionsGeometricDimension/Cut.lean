/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cuts in forests

An edge of a graph is a bridge exactly if some set `S` of vertices is left by this edge only
(`IsCut`).  A graph is a forest exactly if every edge has such a set (`exists_isCut`,
`isAcyclic_of_isCut`).  With cuts it is short to see that a forest stays a forest when connected
pieces of it are shrunk to points and leaves are added (`isAcyclic_of_retract`).
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open SimpleGraph

variable {V X : Type*}

theorem eq_of_reachable {Y : Type*} {A : SimpleGraph V} {f : V → Y}
    (h : ∀ a b, A.Adj a b → f a = f b) {a b : V} (hab : A.Reachable a b) : f a = f b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- The set `S` contains `v` and not `w`, and no edge of `A` leaves it, except possibly the one from
`v` to `w`. -/
structure IsCut (A : SimpleGraph V) (v w : V) (S : Set V) : Prop where
  left : v ∈ S
  right : w ∉ S
  eq_of_cross : ∀ a b, A.Adj a b → a ∈ S → b ∉ S → a = v ∧ b = w

namespace IsCut

variable {A : SimpleGraph V} {v w : V} {S : Set V}

theorem symm (hS : IsCut A v w S) : IsCut A w v Sᶜ := by
  refine ⟨hS.right, fun h => h hS.left, fun a b hab ha hb => ?_⟩
  obtain ⟨h1, h2⟩ := hS.eq_of_cross b a hab.symm (Classical.byContradiction fun h => hb h) ha
  exact ⟨h2, h1⟩

/-- The two ends of any other edge lie on the same side. -/
theorem mem_iff (hS : IsCut A v w S) {a b : V} (h : A.Adj a b) (h1 : ¬(a = v ∧ b = w))
    (h2 : ¬(b = v ∧ a = w)) : a ∈ S ↔ b ∈ S := by
  constructor
  · intro ha
    by_contra hb
    exact h1 (hS.eq_of_cross a b h ha hb)
  · intro hb
    by_contra ha
    exact h2 (hS.eq_of_cross b a h.symm hb ha)

theorem isBridge (hS : IsCut A v w S) : A.IsBridge s(v, w) := by
  rw [isBridge_iff]
  intro hr
  have h1 : ∀ a b, (A.deleteEdges {s(v, w)}).Adj a b → (a ∈ S) = (b ∈ S) := by
    intro a b hab
    rw [deleteEdges_adj] at hab
    refine propext (hS.mem_iff hab.1 ?_ ?_)
    · rintro ⟨rfl, rfl⟩
      exact hab.2 (Set.mem_singleton _)
    · rintro ⟨rfl, rfl⟩
      exact hab.2 Sym2.eq_swap
  exact hS.right ((eq_of_reachable (f := fun a => a ∈ S) h1 hr).mp hS.left)

end IsCut

theorem exists_isCut {A : SimpleGraph V} (hA : A.IsAcyclic) {v w : V} (h : A.Adj v w) :
    ∃ S, IsCut A v w S := by
  have h1 := isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hA h)
  refine ⟨{a | (A.deleteEdges {s(v, w)}).Reachable v a}, Reachable.refl _, h1,
    fun a b hab ha hb => ?_⟩
  by_cases h2 : s(a, b) = s(v, w)
  · rcases Sym2.eq_iff.1 h2 with h3 | ⟨rfl, rfl⟩
    · exact h3
    · exact (h1 ha).elim
  · have h3 : (A.deleteEdges {s(v, w)}).Reachable v a := ha
    exact (hb (h3.trans (Adj.reachable (deleteEdges_adj.2 ⟨hab, h2⟩)))).elim

theorem isAcyclic_of_isCut {A : SimpleGraph V} (h : ∀ v w, A.Adj v w → ∃ S, IsCut A v w S) :
    A.IsAcyclic :=
  isAcyclic_iff_forall_adj_isBridge.2 fun v w hvw => (h v w hvw).elim fun _ hS => hS.isBridge

/-! ### The part of a graph inside a set -/

section Inside

variable {A : SimpleGraph V} {S : Set V}

/-- The edges of `A` between points of `S`. -/
def inside (A : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj a b := A.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem inside_adj {a b : V} : (inside A S).Adj a b ↔ A.Adj a b ∧ a ∈ S ∧ b ∈ S := Iff.rfl

theorem mem_iff_of_reachable (hS : ∀ a b, A.Adj a b → (a ∈ S ↔ b ∈ S)) {a b : V}
    (h : A.Reachable a b) : a ∈ S ↔ b ∈ S :=
  iff_of_eq (eq_of_reachable (f := fun c => c ∈ S) (fun a b hab => propext (hS a b hab)) h)

theorem reachable_inside (hS : ∀ a b, A.Adj a b → (a ∈ S ↔ b ∈ S)) {a b : V} (h : A.Reachable a b)
    (ha : a ∈ S) : (inside A S).Reachable a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    have h1 := (hS _ _ hadj).1 ha
    exact (Adj.reachable (inside_adj.2 ⟨hadj, ha, h1⟩)).trans (ih h1)

/-- If `S` is a union of components and has no cycles inside, then no cycle passes through `S`. -/
theorem not_isCycle_of_inside (hS : ∀ a b, A.Adj a b → (a ∈ S ↔ b ∈ S))
    (h : (inside A S).IsAcyclic) {x : V} (hx : x ∈ S) (p : A.Walk x x) : ¬p.IsCycle := by
  classical
  intro hp
  have h1 : ∀ e ∈ p.edges, e ∈ (inside A S).edgeSet := by
    intro e
    refine Sym2.ind (fun a b he => ?_) e
    have h2 : A.Adj a b := p.adj_of_mem_edges he
    have h3 : a ∈ S := (mem_iff_of_reachable hS
      (p.takeUntil a (p.fst_mem_support_of_mem_edges he)).reachable).1 hx
    change (inside A S).Adj a b
    exact inside_adj.2 ⟨h2, h3, (hS a b h2).1 h3⟩
  exact h (p.transfer _ h1) (hp.transfer h1)

theorem isAcyclic_inside (h : ∀ x ∈ S, ∀ p : A.Walk x x, ¬p.IsCycle) : (inside A S).IsAcyclic := by
  intro x p hp
  have hx : x ∈ S := by
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | cons h1 _ => exact (inside_adj.1 h1).2.1
  have h1 : ∀ e ∈ p.edges, e ∈ A.edgeSet := by
    intro e
    refine Sym2.ind (fun a b he => ?_) e
    change A.Adj a b
    exact (inside_adj.1 (p.adj_of_mem_edges he)).1
  exact h x hx (p.transfer _ h1) (hp.transfer h1)

end Inside

/-! ### From a tree on `V` to a tree on `X`

The points of `X` hang on the vertices of `V` by a map `c`, and every vertex `v` is given to a point
`f v`.  Suppose that each `v` can be joined to `c (f v)` inside the set of the vertices given to
`f v`.  Then `x` is joined to `f (c x)`, and `f v` is joined to `f w` for the edges from `v` to
`w`. -/

section Retract

variable (A : SimpleGraph V) (f : V → X) (c : X → V)

/-- The graph on `X` made from the graph `A` on `V`. -/
def retract : SimpleGraph X :=
  fromRel fun x y => y = f (c x) ∨ ∃ v w, A.Adj v w ∧ f v = x ∧ f w = y

variable {A f c}

theorem retract_adj {x y : X} : (retract A f c).Adj x y ↔ x ≠ y ∧
    (y = f (c x) ∨ x = f (c y) ∨ ∃ v w, A.Adj v w ∧ f v = x ∧ f w = y) := by
  rw [retract, fromRel_adj]
  constructor
  · rintro ⟨h, (h1 | h1) | (h1 | ⟨v, w, h1, h2, h3⟩)⟩
    · exact ⟨h, Or.inl h1⟩
    · exact ⟨h, Or.inr (Or.inr h1)⟩
    · exact ⟨h, Or.inr (Or.inl h1)⟩
    · exact ⟨h, Or.inr (Or.inr ⟨w, v, h1.symm, h3, h2⟩)⟩
  · rintro ⟨h, h1 | h1 | h1⟩
    · exact ⟨h, Or.inl (Or.inl h1)⟩
    · exact ⟨h, Or.inr (Or.inl h1)⟩
    · exact ⟨h, Or.inl (Or.inr h1)⟩

/-- The vertices `v` and `w` are joined inside a set of vertices with the same value of `f`. -/
def Joined (A : SimpleGraph V) (f : V → X) : V → V → Prop :=
  Relation.ReflTransGen fun v w => A.Adj v w ∧ f v = f w

theorem Joined.apply_eq {v w : V} (h : Joined A f v w) : f v = f w := by
  induction h with
  | refl => rfl
  | tail _ h1 ih => exact ih.trans h1.2

/-- If `S` is a union of components, the way from `v` to `w` stays inside `S`. -/
theorem Joined.stays {v w : V} {S : Set V} (hS : ∀ a b, A.Adj a b → (a ∈ S ↔ b ∈ S))
    (h : Joined A f v w) (hv : v ∈ S) : Joined (inside A S) f v w ∧ w ∈ S := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hv⟩
  | tail _ h1 ih =>
    have h2 := (hS _ _ h1.1).1 ih.2
    exact ⟨Relation.ReflTransGen.tail ih.1 ⟨inside_adj.2 ⟨h1.1, ih.2, h2⟩, h1.2⟩, h2⟩

theorem Joined.mem_iff {v w a b : V} {S : Set V} (h : Joined A f v w) (hS : IsCut A a b S)
    (hab : f a ≠ f b) : v ∈ S ↔ w ∈ S := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h1 ih =>
    refine ih.trans (hS.mem_iff h1.1 ?_ ?_)
    · rintro ⟨rfl, rfl⟩
      exact hab h1.2
    · rintro ⟨rfl, rfl⟩
      exact hab h1.2.symm

/-- A point `x` that is not a value of `f` is a leaf. -/
theorem isCut_leaf (h1 : ∀ v w, A.Adj v w → Joined A f v (c (f v)))
    {B : SimpleGraph X} (h2 : ∀ x y, B.Adj x y → Joined A f (c x) (c (f (c x))))
    (hB : B ≤ retract A f c) {x y : X} (h : y = f (c x)) (hne : x ≠ y) : IsCut B x y {x} := by
  have h3 : ∀ v, Joined A f v (c (f v)) → f v ≠ x := by
    intro v hv hx
    have h4 := hv.apply_eq
    rw [hx, ← h] at h4
    exact hne h4
  refine ⟨Set.mem_singleton x, fun h4 => hne (Set.mem_singleton_iff.1 h4).symm,
    fun x' y' h4 hx' _ => ?_⟩
  obtain rfl : x' = x := Set.mem_singleton_iff.1 hx'
  obtain ⟨-, h5 | h5 | ⟨v, w, h5, h6, -⟩⟩ := retract_adj.1 (hB h4)
  · exact ⟨rfl, h5.trans h.symm⟩
  · exact (h3 _ (h2 y' x' h4.symm) h5.symm).elim
  · exact (h3 v (h1 v w h5) h6).elim

/-- The new graph has no cycles if `A` has none. -/
theorem isAcyclic_of_retract (hA : A.IsAcyclic) (h1 : ∀ v w, A.Adj v w → Joined A f v (c (f v)))
    {B : SimpleGraph X} (h2 : ∀ x y, B.Adj x y → Joined A f (c x) (c (f (c x))))
    (hB : B ≤ retract A f c) : B.IsAcyclic := by
  refine isAcyclic_of_isCut fun x y hxy => ?_
  obtain ⟨hne, h | h | ⟨v, w, hvw, rfl, rfl⟩⟩ := retract_adj.1 (hB hxy)
  · exact ⟨{x}, isCut_leaf h1 h2 hB h hne⟩
  · exact ⟨_, (isCut_leaf h1 h2 hB h hne.symm).symm⟩
  · obtain ⟨S, hS⟩ := exists_isCut hA hvw
    refine ⟨{z | c z ∈ S}, ((h1 v w hvw).mem_iff hS hne).1 hS.left,
      fun h => hS.right (((h1 w v hvw.symm).mem_iff hS hne).2 h), fun x' y' h hx hy => ?_⟩
    obtain ⟨-, rfl | rfl | ⟨v', w', h3, rfl, rfl⟩⟩ := retract_adj.1 (hB h)
    · exact (hy (((h2 x' _ h).mem_iff hS hne).1 hx)).elim
    · exact (hy (((h2 y' _ h.symm).mem_iff hS hne).2 hx)).elim
    · obtain ⟨rfl, rfl⟩ := hS.eq_of_cross v' w' h3 (((h1 v' w' h3).mem_iff hS hne).2 hx)
        fun h4 => hy (((h1 w' v' h3.symm).mem_iff hS hne).1 h4)
      exact ⟨rfl, rfl⟩

/-- Points that hang on joined vertices are joined. -/
theorem reachable_retract {x y : X} (h : A.Reachable (c x) (c y)) :
    (retract A f c).Reachable x y := by
  have h1 : ∀ z, (retract A f c).Reachable z (f (c z)) := by
    intro z
    by_cases hz : z = f (c z)
    · exact (congrArg ((retract A f c).Reachable z) hz).mp (Reachable.refl z)
    · exact Adj.reachable (retract_adj.2 ⟨hz, Or.inl rfl⟩)
  have h2 : ∀ v w, A.Reachable v w → (retract A f c).Reachable (f v) (f w) := by
    rintro v w ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons v v' w hadj _ ih =>
      by_cases hv : f v = f v'
      · rw [hv]
        exact ih
      · exact (Adj.reachable (retract_adj.2 ⟨hv, Or.inr (Or.inr ⟨v, v', hadj, rfl, rfl⟩)⟩)).trans ih
  exact ((h1 x).trans (h2 _ _ h)).trans (h1 y).symm

end Retract

end FreeActionsGeometricDimension
