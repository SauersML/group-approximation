/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import FreeActionsGeometricDimension.Action
public import FreeActionsGeometricDimension.Cut
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# A tree on some vertices gives a tree on every orbit

A countable group acts on a standard Borel space `X`.  Suppose that over almost every orbit there
is a tree whose vertices are some of the pairs `(y, i)`, with `y` in the orbit and `i ∈ ℕ`, and that
the set of these vertices and the set of the edges are measurable.  Then the action is treeable
(`isTreeable_of_vertices`).

* Every point `x` hangs on a vertex: the first one in an enumeration (`hang`).
* Every vertex is given to a point of the orbit.  A vertex that carries points is given to the first
  of them; the others look at the vertices next to them that have been given away before and follow
  the first of these (`give`).  So the vertices given to one point are connected in the tree.
* Shrink each of these connected pieces to its point (`retract`).

This is the lemma that treeability passes to complete sections and back (Gaboriau; Jackson, Kechris
and Louveau), in the form needed for complexes of dimension one.

`isTreeable_of_finite`: all actions of finite groups are treeable.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

open MeasureTheory SimpleGraph

/-! ### First choices -/

section Select

variable {Z Y : Type*} {Q : Z → ℕ → Prop} {z : Z} {j k : ℕ}

/-- The number `k` is the first one with `Q z k`. -/
def FoundAt (Q : Z → ℕ → Prop) (z : Z) (k : ℕ) : Prop := Q z k ∧ ∀ i < k, ¬Q z i

open Classical in
/-- The value `φ k z` for the first `k` with `Q z k`, and `d z` if there is none. -/
noncomputable def select (Q : Z → ℕ → Prop) (φ : ℕ → Z → Y) (d : Z → Y) (z : Z) : Y :=
  if h : ∃ k, FoundAt Q z k then φ h.choose z else d z

theorem exists_foundAt (h : ∃ k, Q z k) : ∃ k, FoundAt Q z k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hi => Nat.find_min h hi⟩

theorem FoundAt.eq (h : FoundAt Q z j) (h' : FoundAt Q z k) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact (h'.2 j h1 h.1).elim
  · exact h1
  · exact (h.2 k h1 h'.1).elim

theorem select_of_foundAt (φ : ℕ → Z → Y) (d : Z → Y) (h : FoundAt Q z k) :
    select Q φ d z = φ k z := by
  have h1 : ∃ k, FoundAt Q z k := ⟨k, h⟩
  rw [select, dif_pos h1, h1.choose_spec.eq h]

theorem select_of_not (φ : ℕ → Z → Y) (d : Z → Y) (h : ∀ k, ¬Q z k) : select Q φ d z = d z := by
  have h1 : ¬∃ k, FoundAt Q z k := fun ⟨k, hk⟩ => h k hk.1
  rw [select, dif_neg h1]

theorem select_spec (φ : ℕ → Z → Y) (d : Z → Y) (h : ∃ k, Q z k) :
    ∃ k, Q z k ∧ select Q φ d z = φ k z :=
  (exists_foundAt h).imp fun _ h1 => ⟨h1.1, select_of_foundAt φ d h1⟩

theorem select_mem {φ : ℕ → Z → Y} {d : Z → Y} {R : Set Y} (h1 : ∀ k, φ k z ∈ R) (h2 : d z ∈ R) :
    select Q φ d z ∈ R := by
  by_cases h : ∃ k, Q z k
  · obtain ⟨k, -, h3⟩ := select_spec φ d h
    rw [h3]
    exact h1 k
  · rw [select_of_not φ d (not_exists.1 h)]
    exact h2

theorem measurable_select [MeasurableSpace Z] [MeasurableSpace Y] {φ : ℕ → Z → Y} {d : Z → Y}
    (hQ : ∀ k, Measurable fun z => Q z k) (hφ : ∀ k, Measurable (φ k)) (hd : Measurable d) :
    Measurable (select Q φ d) := by
  intro t ht
  have h1 : select Q φ d ⁻¹' t =
      {z | (∃ k, FoundAt Q z k ∧ φ k z ∈ t) ∨ ((∀ k, ¬Q z k) ∧ d z ∈ t)} := by
    ext z
    rw [Set.mem_preimage, Set.mem_setOf_eq]
    by_cases h : ∃ k, Q z k
    · obtain ⟨k, hk⟩ := exists_foundAt h
      rw [select_of_foundAt φ d hk]
      constructor
      · exact fun h2 => Or.inl ⟨k, hk, h2⟩
      · rintro (⟨i, hi, h2⟩ | ⟨h2, -⟩)
        · rwa [hi.eq hk] at h2
        · exact (h2 k hk.1).elim
    · rw [select_of_not φ d (not_exists.1 h)]
      constructor
      · exact fun h2 => Or.inr ⟨not_exists.1 h, h2⟩
      · rintro (⟨i, hi, -⟩ | ⟨-, h2⟩)
        · exact (h ⟨i, hi.1⟩).elim
        · exact h2
  rw [h1]
  refine measurableSet_setOf.2 (Measurable.or (Measurable.exists fun k => ?_) ?_)
  · exact ((hQ k).and (Measurable.forall fun i => measurable_const.imp (hQ i).not)).and
      (measurableSet_setOf.1 (hφ k ht))
  · exact (Measurable.forall fun k => (hQ k).not).and (measurableSet_setOf.1 (hd ht))

/-- Equality of two measurable maps to a standard Borel space is a measurable condition. -/
theorem measurable_eq [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y] {f g : Z → Y}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun z => f z = g z := by
  obtain ⟨r, hr⟩ := exists_measurableEmbedding_real Y
  have h : (fun z => f z = g z) = fun z => r (f z) = r (g z) :=
    funext fun z => propext hr.injective.eq_iff.symm
  rw [h]
  exact measurableSet_setOf.1
    (measurableSet_eq_fun (hr.measurable.comp hf) (hr.measurable.comp hg))

end Select

/-! ### Orbits -/

section Orbits

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : PMPAction Γ μ}

theorem act_inv_act (g : Γ) (x : X) : a.act g⁻¹ (a.act g x) = x := by
  rw [← a.act_mul, inv_mul_cancel, a.act_one]

theorem mem_orbit_self (x : X) : x ∈ orbit a x := ⟨1, a.act_one x⟩

theorem orbit_eq {x y : X} (h : y ∈ orbit a x) : orbit a y = orbit a x := by
  obtain ⟨g, hg⟩ := h
  have h1 : a.act g x = y := hg
  ext z
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h * g, ?_⟩
    change a.act (h * g) x = a.act h y
    rw [a.act_mul, h1]
  · rintro ⟨h, rfl⟩
    refine ⟨h * g⁻¹, ?_⟩
    change a.act (h * g⁻¹) y = a.act h x
    rw [a.act_mul, ← h1, act_inv_act]

theorem mem_orbit_iff {x y : X} : y ∈ orbit a x ↔ orbit a y = orbit a x :=
  ⟨orbit_eq, fun h => h ▸ mem_orbit_self y⟩

theorem mem_orbit_comm {x y : X} : y ∈ orbit a x ↔ x ∈ orbit a y := by
  rw [mem_orbit_iff, mem_orbit_iff]
  exact eq_comm

theorem ae_orbit [Countable Γ] {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂μ, ∀ y ∈ orbit a x, p y := by
  have h1 : ∀ᵐ x ∂μ, ∀ g, p (a.act g x) :=
    ae_all_iff.2 fun g => (a.measurePreserving g).quasiMeasurePreserving.ae h
  filter_upwards [h1] with x hx
  rintro y ⟨g, rfl⟩
  exact hx g

end Orbits

/-! ### Every vertex is given to a point -/

section Give

variable {Γ : Type*} [Group Γ] {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable (a : PMPAction Γ μ) (e : ℕ → Γ × ℕ) (P : X × ℕ → Prop) (A : SimpleGraph (X × ℕ))

/-- The pairs `(y, i)` with `y` in the orbit of `x`, in the order given by the enumeration `e`. -/
def spot (k : ℕ) (x : X) : X × ℕ := (a.act (e k).1 x, (e k).2)

/-- The first vertex over the orbit of `x`.  The vertices are the pairs with the property `P`. -/
noncomputable def hang : X → X × ℕ :=
  select (fun x k => P (spot a e k x)) (spot a e) fun x => (x, 0)

/-- The first of the points that hang on the vertex `p`. -/
noncomputable def firstGuest : X × ℕ → X :=
  select (fun p k => hang a e P (spot a e k p.1).1 = p) (fun k p => (spot a e k p.1).1) Prod.fst

/-- The vertices that have been given away after `j` steps: at first those that carry points, then
in each step those next to them. -/
def level : ℕ → X × ℕ → Prop
  | 0, p => ∃ k, hang a e P (spot a e k p.1).1 = p
  | j + 1, p => level j p ∨ ∃ k, A.Adj p (spot a e k p.1) ∧ level j (spot a e k p.1)

/-- The first vertex next to `p` that has been given away after `j` steps. -/
noncomputable def follow (j : ℕ) : X × ℕ → X × ℕ :=
  select (fun p k => A.Adj p (spot a e k p.1) ∧ level a e P A j (spot a e k p.1))
    (fun k p => spot a e k p.1) id

open Classical in
/-- The point to which `p` is given in the first `j` steps. -/
noncomputable def value : ℕ → X × ℕ → X
  | 0, p => firstGuest a e P p
  | j + 1, p => if level a e P A j p then value j p else value j (follow a e P A j p)

/-- The point to which the vertex `p` is given. -/
noncomputable def give : X × ℕ → X :=
  select (fun p j => level a e P A j p) (value a e P A) Prod.fst

variable {a e P A}

theorem spot_mem (k : ℕ) (x : X) : (spot a e k x).1 ∈ orbit a x := ⟨(e k).1, rfl⟩

theorem exists_spot (he : Function.Surjective e) {x : X} {p : X × ℕ} (hp : p.1 ∈ orbit a x) :
    ∃ k, spot a e k x = p := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨k, hk⟩ := he (g, p.2)
  refine ⟨k, ?_⟩
  rw [spot, hk]
  exact Prod.ext hg rfl

theorem hang_mem (x : X) : (hang a e P x).1 ∈ orbit a x :=
  select_mem (R := {p : X × ℕ | p.1 ∈ orbit a x}) (fun k => spot_mem k x) (mem_orbit_self x)

theorem hang_spec (he : Function.Surjective e) {x : X} {p : X × ℕ} (hp : P p)
    (hx : p.1 ∈ orbit a x) : P (hang a e P x) := by
  obtain ⟨k, hk⟩ := exists_spot he hx
  have h1 : ∃ k, P (spot a e k x) := ⟨k, by rw [hk]; exact hp⟩
  obtain ⟨i, hi, h2⟩ := select_spec (Q := fun x k => P (spot a e k x)) (spot a e)
    (fun x : X => (x, 0)) h1
  rw [hang, h2]
  exact hi

theorem firstGuest_mem (p : X × ℕ) : firstGuest a e P p ∈ orbit a p.1 :=
  select_mem (R := orbit a p.1) (fun k => spot_mem k p.1) (mem_orbit_self p.1)

theorem hang_firstGuest {p : X × ℕ} (h : level a e P A 0 p) :
    hang a e P (firstGuest a e P p) = p := by
  obtain ⟨i, hi, h2⟩ := select_spec (Q := fun p k => hang a e P (spot a e k p.1).1 = p)
    (z := p) (fun k p => (spot a e k p.1).1) Prod.fst h
  rw [firstGuest, h2]
  exact hi

/-- The vertex on which a point hangs is given away at once. -/
theorem level_hang (he : Function.Surjective e) (x : X) : level a e P A 0 (hang a e P x) := by
  obtain ⟨k, hk⟩ := exists_spot (p := (x, 0)) he (mem_orbit_comm.1 (hang_mem (P := P) (e := e) x))
  exact ⟨k, congrArg (fun q : X × ℕ => hang a e P q.1) hk⟩

theorem level_mono {i j : ℕ} (hij : i ≤ j) {p : X × ℕ} (h : level a e P A i p) :
    level a e P A j p := by
  induction hij with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem value_eq {i j : ℕ} (hij : i ≤ j) {p : X × ℕ} (h : level a e P A i p) :
    value a e P A j p = value a e P A i p := by
  induction hij with
  | refl => rfl
  | step h1 ih =>
    rw [value, if_pos (level_mono h1 h)]
    exact ih

theorem give_eq {j : ℕ} {p : X × ℕ} (h : level a e P A j p) :
    give a e P A p = value a e P A j p := by
  obtain ⟨k, hk⟩ := exists_foundAt (Q := fun p j => level a e P A j p) (z := p) ⟨j, h⟩
  have h1 : k ≤ j := not_lt.1 fun h2 => hk.2 j h2 h
  rw [give, select_of_foundAt _ _ hk, value_eq h1 hk.1]

theorem follow_mem (j : ℕ) (p : X × ℕ) : (follow a e P A j p).1 ∈ orbit a p.1 :=
  select_mem (R := {q : X × ℕ | q.1 ∈ orbit a p.1}) (fun k => spot_mem k p.1) (mem_orbit_self p.1)

theorem value_mem (j : ℕ) : ∀ p : X × ℕ, value a e P A j p ∈ orbit a p.1 := by
  induction j with
  | zero => exact firstGuest_mem
  | succ j ih =>
    intro p
    rw [value]
    split_ifs
    · exact ih p
    · rw [← orbit_eq (follow_mem (P := P) (A := A) (e := e) j p)]
      exact ih _

theorem give_mem (p : X × ℕ) : give a e P A p ∈ orbit a p.1 :=
  select_mem (R := orbit a p.1) (fun k => value_mem k p) (mem_orbit_self p.1)

/-- The vertices given to one point are connected with each other. -/
theorem joined_give (j : ℕ) : ∀ p : X × ℕ, level a e P A j p →
    Joined A (give a e P A) p (hang a e P (give a e P A p)) := by
  induction j with
  | zero =>
    intro p hp
    have h1 : give a e P A p = firstGuest a e P p := give_eq hp
    rw [h1, hang_firstGuest hp]
    exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro p hp
    by_cases h : level a e P A j p
    · exact ih p h
    · have h1 : ∃ k, A.Adj p (spot a e k p.1) ∧ level a e P A j (spot a e k p.1) :=
        Or.resolve_left (show level a e P A j p ∨ _ from hp) h
      obtain ⟨k, ⟨hk, hk'⟩, h2⟩ := select_spec
        (Q := fun p k => A.Adj p (spot a e k p.1) ∧ level a e P A j (spot a e k p.1))
        (z := p) (fun k p => spot a e k p.1) id h1
      have h3 : follow a e P A j p = spot a e k p.1 := h2
      have h4 : give a e P A p = give a e P A (spot a e k p.1) := by
        rw [give_eq hp, give_eq hk', value, if_neg h, h3]
      rw [h4]
      exact Relation.ReflTransGen.head ⟨hk, h4⟩ (ih _ hk')

/-- A vertex that is connected with one that is given away is itself given away. -/
theorem exists_level (he : Function.Surjective e) (hA : ∀ p q, A.Adj p q → q.1 ∈ orbit a p.1)
    {p q : X × ℕ} (h : A.Reachable p q) {i : ℕ} (hq : level a e P A i q) :
    ∃ j, level a e P A j p := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨i, hq⟩
  | cons hadj _ ih =>
    obtain ⟨j, hj⟩ := ih hq
    obtain ⟨k, hk⟩ := exists_spot he (hA _ _ hadj)
    refine ⟨j + 1, Or.inr ⟨k, ?_⟩⟩
    rw [hk]
    exact ⟨hadj, hj⟩

/-! ### Everything is measurable -/

theorem measurable_spot (k : ℕ) : Measurable (spot a e k) :=
  (a.measurePreserving (e k).1).measurable.prodMk measurable_const

theorem measurable_adj_spot (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) (k : ℕ) :
    Measurable fun p : X × ℕ => A.Adj p (spot a e k p.1) :=
  (measurableSet_setOf.1 hA).comp
    (measurable_id.prodMk ((measurable_spot k).comp measurable_fst))

variable [StandardBorelSpace X]

omit [StandardBorelSpace X] in
theorem measurable_hang (hP : Measurable P) : Measurable (hang a e P) :=
  measurable_select (fun k => hP.comp (measurable_spot k)) measurable_spot
    (measurable_id.prodMk measurable_const)

theorem measurable_level_zero (hP : Measurable P) (k : ℕ) :
    Measurable fun p : X × ℕ => hang a e P (spot a e k p.1).1 = p :=
  measurable_eq ((measurable_hang hP).comp
    (measurable_fst.comp ((measurable_spot k).comp measurable_fst))) measurable_id

theorem measurable_firstGuest (hP : Measurable P) : Measurable (firstGuest a e P) :=
  measurable_select (measurable_level_zero hP)
    (fun k => measurable_fst.comp ((measurable_spot k).comp measurable_fst)) measurable_fst

theorem measurable_level (hP : Measurable P)
    (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) (j : ℕ) :
    Measurable (level a e P A j) := by
  induction j with
  | zero =>
    change Measurable fun p : X × ℕ => ∃ k, hang a e P (spot a e k p.1).1 = p
    exact Measurable.exists (measurable_level_zero hP)
  | succ j ih =>
    change Measurable fun p : X × ℕ => level a e P A j p ∨
      ∃ k, A.Adj p (spot a e k p.1) ∧ level a e P A j (spot a e k p.1)
    exact ih.or (Measurable.exists fun k => (measurable_adj_spot hA k).and
      (ih.comp ((measurable_spot k).comp measurable_fst)))

theorem measurable_follow (hP : Measurable P)
    (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) (j : ℕ) :
    Measurable (follow a e P A j) :=
  measurable_select (fun k => (measurable_adj_spot hA k).and
    ((measurable_level hP hA j).comp ((measurable_spot k).comp measurable_fst)))
    (fun k => (measurable_spot k).comp measurable_fst) measurable_id

theorem measurable_value (hP : Measurable P)
    (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) (j : ℕ) :
    Measurable (value a e P A j) := by
  classical
  induction j with
  | zero => exact measurable_firstGuest hP
  | succ j ih =>
    have h : value a e P A (j + 1) = fun p => if level a e P A j p then value a e P A j p else
        value a e P A j (follow a e P A j p) := funext fun p => by rw [value]
    rw [h]
    exact Measurable.ite (measurableSet_setOf.2 (measurable_level hP hA j)) ih
      (ih.comp (measurable_follow hP hA j))

theorem measurable_give (hP : Measurable P)
    (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) : Measurable (give a e P A) :=
  measurable_select (measurable_level hP hA) (measurable_value hP hA) measurable_fst

end Give

/-! ### The tree on the orbits -/

section Main

variable {Γ : Type*} [Group Γ] [Countable Γ] {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable {μ : Measure X} (a : PMPAction Γ μ)

/-- **Trees on vertices over the orbits give a treeing.**  The vertices are the pairs `(y, i)` with
the property `P`, and `A` is the graph on them.  Its edges stay over one orbit, and over almost
every orbit it is a tree. -/
theorem isTreeable_of_vertices {P : X × ℕ → Prop} {A : SimpleGraph (X × ℕ)} (hP : Measurable P)
    (hA : MeasurableSet {q : (X × ℕ) × (X × ℕ) | A.Adj q.1 q.2}) (hAP : ∀ p q, A.Adj p q → P p)
    (hAo : ∀ p q, A.Adj p q → q.1 ∈ orbit a p.1)
    (h : ∀ᵐ x ∂μ, (∃ p, P p ∧ p.1 ∈ orbit a x) ∧
      (∀ p q, P p → P q → p.1 ∈ orbit a x → q.1 ∈ orbit a x → A.Reachable p q) ∧
        (inside A {p | p.1 ∈ orbit a x}).IsAcyclic) : IsTreeable a.act μ := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Γ × ℕ)
  let c : X → X × ℕ := hang a e P
  let f : X × ℕ → X := give a e P A
  have hcm : Measurable c := measurable_hang hP
  have hfm : Measurable f := measurable_give hP hA
  have hc : ∀ x, orbit a (c x).1 = orbit a x := fun x => orbit_eq (hang_mem x)
  have hf : ∀ p, orbit a (f p) = orbit a p.1 := fun p => orbit_eq (give_mem p)
  have hAo' : ∀ p q, A.Adj p q → orbit a p.1 = orbit a q.1 := fun p q hpq =>
    (orbit_eq (hAo p q hpq)).symm
  -- the edges of the new graph stay in the orbits
  have hB : ∀ x y, (retract A f c).Adj x y → orbit a x = orbit a y := by
    intro x y hxy
    obtain ⟨-, h1 | h1 | ⟨v, w, h1, h2, h3⟩⟩ := retract_adj.1 hxy
    · rw [h1, hf, hc]
    · rw [h1, hf, hc]
    · rw [← h2, ← h3, hf, hf, hAo' v w h1]
  refine ⟨retract A f c, ⟨?_, ?_⟩, ?_⟩
  · -- the new graph is measurable
    have h1 : {q : X × X | (retract A f c).Adj q.1 q.2} = {q : X × X | ¬q.1 = q.2 ∧
        (q.2 = f (c q.1) ∨ q.1 = f (c q.2) ∨ ∃ k l, A.Adj (spot a e k q.1) (spot a e l q.1) ∧
          f (spot a e k q.1) = q.1 ∧ f (spot a e l q.1) = q.2)} := by
      ext ⟨x, y⟩
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, retract_adj]
      refine and_congr_right fun _ => or_congr_right (or_congr_right ⟨?_, ?_⟩)
      · rintro ⟨v, w, h2, h3, h4⟩
        have h3' : f v = x := h3
        have h5 : v.1 ∈ orbit a x := by
          rw [mem_orbit_iff, ← h3', hf]
        have h6 : w.1 ∈ orbit a x := by
          rw [mem_orbit_iff, ← hAo' v w h2, ← h3', hf]
        obtain ⟨k, hk⟩ := exists_spot he h5
        obtain ⟨l, hl⟩ := exists_spot he h6
        refine ⟨k, l, ?_⟩
        change A.Adj (spot a e k x) (spot a e l x) ∧ f (spot a e k x) = x ∧ f (spot a e l x) = y
        rw [hk, hl]
        exact ⟨h2, h3, h4⟩
      · rintro ⟨k, l, h2, h3, h4⟩
        exact ⟨_, _, h2, h3, h4⟩
    rw [h1]
    have h2 : ∀ k, Measurable fun q : X × X => spot a e k q.1 := fun k =>
      (measurable_spot k).comp measurable_fst
    refine measurableSet_setOf.2 ((measurable_eq measurable_fst measurable_snd).not.and
      ((measurable_eq measurable_snd (hfm.comp (hcm.comp measurable_fst))).or
        ((measurable_eq measurable_fst (hfm.comp (hcm.comp measurable_snd))).or
          (Measurable.exists fun k => Measurable.exists fun l => ?_))))
    exact ((measurableSet_setOf.1 hA).comp ((h2 k).prodMk (h2 l))).and
      ((measurable_eq (hfm.comp (h2 k)) measurable_fst).and
        (measurable_eq (hfm.comp (h2 l)) measurable_snd))
  · -- its components are the orbits
    filter_upwards [h] with x hx y
    obtain ⟨⟨p, hp, hpx⟩, hr, -⟩ := hx
    change (retract A f c).Reachable x y ↔ y ∈ orbit a x
    constructor
    · intro h1
      rw [mem_orbit_iff]
      exact (eq_of_reachable (f := orbit a) hB h1).symm
    · intro hy
      have h1 : p.1 ∈ orbit a y := by
        rw [orbit_eq hy]
        exact hpx
      refine reachable_retract (hr _ _ (hang_spec he hp hpx) (hang_spec he hp h1) (hang_mem x) ?_)
      rw [mem_orbit_iff, hc, orbit_eq hy]
  · -- and it has no cycles
    filter_upwards [h] with x hx w
    obtain ⟨⟨p, hp, hpx⟩, hr, hac⟩ := hx
    have hS : ∀ y z, (retract A f c).Adj y z → (y ∈ orbit a x ↔ z ∈ orbit a x) := by
      intro y z hyz
      rw [mem_orbit_iff, mem_orbit_iff, hB y z hyz]
    have hU : ∀ p q, A.Adj p q →
        (p ∈ {p : X × ℕ | p.1 ∈ orbit a x} ↔ q ∈ {p : X × ℕ | p.1 ∈ orbit a x}) := by
      intro p q hpq
      change p.1 ∈ orbit a x ↔ q.1 ∈ orbit a x
      rw [mem_orbit_iff, mem_orbit_iff, hAo' p q hpq]
    refine not_isCycle_of_inside hS (isAcyclic_of_retract (f := f) (c := c) hac ?_ ?_ ?_)
      (mem_orbit_self x) w
    · intro v v' hv
      obtain ⟨h1, h2, -⟩ := inside_adj.1 hv
      have h3 : A.Reachable v (c x) :=
        hr _ _ (hAP _ _ h1) (hang_spec he hp hpx) h2 (hang_mem x)
      obtain ⟨j, hj⟩ := exists_level he hAo h3 (level_hang (A := A) he x)
      exact ((joined_give j v hj).stays hU h2).1
    · intro y z hy
      have h1 : (c y).1 ∈ orbit a x := by
        rw [mem_orbit_iff, hc]
        exact orbit_eq (inside_adj.1 hy).2.1
      exact ((joined_give 0 (c y) (level_hang he y)).stays hU h1).1
    · intro y z hy
      obtain ⟨h1, h2, h3⟩ := inside_adj.1 hy
      obtain ⟨h4, h5⟩ := retract_adj.1 h1
      refine retract_adj.2 ⟨h4, h5.imp_right (Or.imp_right ?_)⟩
      rintro ⟨v, v', h6, rfl, rfl⟩
      refine ⟨v, v', inside_adj.2 ⟨h6, ?_, ?_⟩, rfl, rfl⟩
      · change v.1 ∈ orbit a x
        rw [mem_orbit_iff, ← hf v]
        exact orbit_eq h2
      · change v'.1 ∈ orbit a x
        rw [mem_orbit_iff, ← hf v']
        exact orbit_eq h3

omit [Countable Γ] in
/-- All actions of finite groups are treeable: take in each orbit one point as the only vertex. -/
theorem isTreeable_of_finite [Finite Γ] : IsTreeable a.act μ := by
  obtain ⟨r, hr⟩ := exists_measurableEmbedding_real X
  have hP : Measurable fun p : X × ℕ => p.2 = 0 ∧ ∀ g, r p.1 ≤ r (a.act g p.1) := by
    refine (measurable_eq measurable_snd measurable_const).and (Measurable.forall fun g => ?_)
    exact measurableSet_setOf.1 (measurableSet_le (hr.measurable.comp measurable_fst)
      (hr.measurable.comp ((a.measurePreserving g).measurable.comp measurable_fst)))
  refine isTreeable_of_vertices a (A := ⊥) hP ?_ (fun _ _ h => ?_) (fun _ _ h => ?_)
    (ae_of_all _ fun x => ⟨?_, ?_, ?_⟩)
  · simp only [bot_adj, Set.setOf_false, MeasurableSet.empty]
  · simp only [bot_adj] at h
  · simp only [bot_adj] at h
  · obtain ⟨g, hg⟩ := Finite.exists_min fun g : Γ => r (a.act g x)
    refine ⟨(a.act g x, 0), ⟨rfl, fun h => ?_⟩, ⟨g, rfl⟩⟩
    have h1 : r (a.act g x) ≤ r (a.act (h * g) x) := hg (h * g)
    rw [a.act_mul] at h1
    exact h1
  · rintro ⟨y, i⟩ ⟨z, j⟩ ⟨hi, h1⟩ ⟨hj, h2⟩ hy hz
    have h3 : z ∈ orbit a y := by
      rw [orbit_eq hy]
      exact hz
    obtain ⟨g, hg⟩ := h3
    obtain ⟨g', hg'⟩ := mem_orbit_comm.1 (⟨g, hg⟩ : z ∈ orbit a y)
    have h4 : r y ≤ r z := by
      have h5 : r y ≤ r (a.act g y) := h1 g
      rw [show a.act g y = z from hg] at h5
      exact h5
    have h5 : r z ≤ r y := by
      have h6 : r z ≤ r (a.act g' z) := h2 g'
      rw [show a.act g' z = y from hg'] at h6
      exact h6
    have h6 : y = z := hr.injective (le_antisymm h4 h5)
    have h7 : i = j := (show i = 0 from hi).trans (show j = 0 from hj).symm
    have h8 : ((y, i) : X × ℕ) = (z, j) := Prod.ext h6 h7
    exact (congrArg ((⊥ : SimpleGraph (X × ℕ)).Reachable (y, i)) h8).mp (Reachable.refl _)
  · exact isAcyclic_bot.anti fun _ _ h => (inside_adj.1 h).1

end Main

end FreeActionsGeometricDimension
