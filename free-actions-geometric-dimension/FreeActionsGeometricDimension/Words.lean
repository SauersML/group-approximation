/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.ProductMeasure
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Tactic

/-!
# Oriented graphs on the orbits of an action, paths, and two exchange lemmas

A group `G` acts on a set `X`. An *oriented graph on the orbits* is a family `D : X → G → Prop`:
`D x g` means that there is an edge from `x` to `g • x` with the label `g`. No measure and no
freeness of the action is used in this file.

A path is a word in the labels and their inverses. A word is read from the right to the left, like a
product of group elements that acts on `x`. The class of the word in the free group on `G` is kept
(`Path D x φ`), and its value in `G` tells where the path ends.

* `Gen D x g`: some path of `D` leads from `x` to `g • x`, and the product of its labels is `g`.
* `IsForest D`: only the trivial element of the free group is a path with value `1`.

A graph is a forest exactly if every labelling of its edges by elements of a group extends to a
cocycle (`isCocycle_coc`, `IsForest.of_cocycle`). In this form the usual exchange lemmas for trees
are short computations:

* `IsForest.replace`: a part of a forest may be replaced by another forest with the same components.
* `IsForest.move`: the ends of the edges outside a part `K` of a forest may be moved inside the
  components of `K`.
-/

@[expose] public section

set_option autoImplicit false

namespace FreeActionsGeometricDimension

/-! ### Potentials on the free group

The Cayley graph of the free group is a tree. So every labelling of its edges has a potential. -/

section Potential

variable {G : Type*}

theorem mk_cons_true (g : G) (w : List (G × Bool)) :
    FreeGroup.mk ((g, true) :: w) = FreeGroup.of g * FreeGroup.mk w := rfl

theorem mk_cons_false (g : G) (w : List (G × Bool)) :
    FreeGroup.mk ((g, false) :: w) = (FreeGroup.of g)⁻¹ * FreeGroup.mk w := rfl

/-- A function on the free group that does not change along the edges is constant. -/
theorem eq_of_invariant {α : Type*} (h : FreeGroup G → α)
    (hh : ∀ φ g, h (FreeGroup.of g * φ) = h φ) (ψ φ : FreeGroup G) : h (ψ * φ) = h φ := by
  induction ψ using FreeGroup.induction_on generalizing φ with
  | one => rw [one_mul]
  | of g => exact hh φ g
  | inv_of g _ =>
    have h1 := hh ((FreeGroup.of g)⁻¹ * φ) g
    rw [mul_inv_cancel_left] at h1
    exact h1.symm
  | mul a b ha hb => rw [mul_assoc, ha, hb]

variable {Λ : Type*} [Group Λ]

/-- Generators act on pairs: they move the point and collect the label of the edge. -/
def twist (c : FreeGroup G → G → Λ) (g : G) : Equiv.Perm (FreeGroup G × Λ) where
  toFun q := (FreeGroup.of g * q.1, c q.1 g * q.2)
  invFun q := ((FreeGroup.of g)⁻¹ * q.1, (c ((FreeGroup.of g)⁻¹ * q.1) g)⁻¹ * q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- The potential of the labelling `c` of the Cayley graph of the free group. -/
def pot (c : FreeGroup G → G → Λ) (φ : FreeGroup G) : Λ :=
  (FreeGroup.lift (twist c) φ (1, 1)).2

theorem lift_twist_fst (c : FreeGroup G → G → Λ) (φ : FreeGroup G) (q : FreeGroup G × Λ) :
    (FreeGroup.lift (twist c) φ q).1 = φ * q.1 := by
  induction φ using FreeGroup.induction_on generalizing q with
  | one => simp
  | of g =>
    rw [FreeGroup.lift_apply_of]
    rfl
  | inv_of g _ =>
    rw [map_inv, FreeGroup.lift_apply_of]
    rfl
  | mul φ ψ hφ hψ => rw [map_mul, Equiv.Perm.mul_apply, hφ, hψ, mul_assoc]

@[simp] theorem pot_one (c : FreeGroup G → G → Λ) : pot c 1 = 1 := by
  simp [pot]

theorem pot_of_mul (c : FreeGroup G → G → Λ) (φ : FreeGroup G) (g : G) :
    pot c (FreeGroup.of g * φ) = c φ g * pot c φ := by
  have h : (FreeGroup.lift (twist c) φ (1, 1)).1 = φ := by
    rw [lift_twist_fst]
    exact mul_one φ
  rw [pot, map_mul, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of]
  exact congrArg (fun y => c y g * pot c φ) h

/-- Two potentials of the same labelling differ by a constant. -/
theorem potential_unique {c : FreeGroup G → G → Λ} {F F' : FreeGroup G → Λ}
    (hF : ∀ φ g, F (FreeGroup.of g * φ) = c φ g * F φ)
    (hF' : ∀ φ g, F' (FreeGroup.of g * φ) = c φ g * F' φ) (φ : FreeGroup G) :
    F φ * (F 1)⁻¹ = F' φ * (F' 1)⁻¹ := by
  have h := eq_of_invariant (fun φ => (F' φ)⁻¹ * F φ)
    (fun φ g => by
      rw [hF, hF', mul_inv_rev, mul_assoc, inv_mul_cancel_left]) φ 1
  have h1 : (F' φ)⁻¹ * F φ = (F' 1)⁻¹ * F 1 := by
    simpa only [mul_one] using h
  rw [inv_mul_eq_iff_eq_mul.1 h1, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]

end Potential

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-! ### Words and paths -/

/-- The group element that a letter stands for. -/
def letterVal (a : G × Bool) : G := cond a.2 a.1 a.1⁻¹

/-- The value of a word: the product of its letters. -/
def wordVal (w : List (G × Bool)) : G := (w.map letterVal).prod

@[simp] theorem wordVal_nil : wordVal ([] : List (G × Bool)) = 1 := by
  simp [wordVal]

@[simp] theorem wordVal_cons (a : G × Bool) (w : List (G × Bool)) :
    wordVal (a :: w) = letterVal a * wordVal w := by
  simp [wordVal]

@[simp] theorem wordVal_append (v w : List (G × Bool)) :
    wordVal (v ++ w) = wordVal v * wordVal w := by
  simp [wordVal]

theorem prod_mk_eq (w : List (G × Bool)) : FreeGroup.prod (FreeGroup.mk w) = wordVal w :=
  FreeGroup.prod_mk

/-- The letter `a` may be used at the point `x`: along an edge of `D`, or against it. -/
def StepOK (D : X → G → Prop) : G × Bool → X → Prop
  | (g, true), x => D x g
  | (g, false), x => D (g⁻¹ • x) g

/-- The word `w` is a path of `D` that starts in `x`. Its last letter is the first step. -/
def Allowed (D : X → G → Prop) : List (G × Bool) → X → Prop
  | [], _ => True
  | a :: w, x => Allowed D w x ∧ StepOK D a (wordVal w • x)

theorem allowed_append (D : X → G → Prop) (v w : List (G × Bool)) (x : X) :
    Allowed D (v ++ w) x ↔ Allowed D w x ∧ Allowed D v (wordVal w • x) := by
  induction v with
  | nil => simp [Allowed]
  | cons a v ih =>
    simp only [List.cons_append, Allowed, ih, wordVal_append, mul_smul, and_assoc]

theorem allowed_singleton (D : X → G → Prop) (a : G × Bool) (x : X) :
    Allowed D [a] x ↔ StepOK D a x := by
  simp [Allowed]

theorem stepOK_inv {D : X → G → Prop} {a : G × Bool} {x : X} (h : StepOK D a x) :
    StepOK D (a.1, !a.2) (letterVal a • x) := by
  obtain ⟨g, b⟩ := a
  cases b with
  | true =>
    change D (g⁻¹ • g • x) g
    rw [inv_smul_smul]
    exact h
  | false => exact h

theorem Allowed.invRev {D : X → G → Prop} {w : List (G × Bool)} {x : X} (h : Allowed D w x) :
    Allowed D (FreeGroup.invRev w) (wordVal w • x) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨hw, ha⟩ := h
    have e : FreeGroup.invRev (a :: w) = FreeGroup.invRev w ++ [(a.1, !a.2)] := by
      rw [FreeGroup.invRev_cons]
      rfl
    have e' : wordVal [(a.1, !a.2)] * letterVal a = 1 := by
      obtain ⟨g, b⟩ := a
      cases b <;> simp [letterVal]
    rw [e, allowed_append, allowed_singleton, wordVal_cons, mul_smul]
    refine ⟨stepOK_inv ha, ?_⟩
    rw [smul_smul, e', one_smul]
    exact ih hw

theorem Allowed.mono {D E : X → G → Prop} (hDE : ∀ x g, D x g → E x g) {w : List (G × Bool)} {x : X}
    (h : Allowed D w x) : Allowed E w x := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨ih h.1, ?_⟩
    obtain ⟨g, b⟩ := a
    cases b with
    | true => exact hDE _ _ h.2
    | false => exact hDE _ _ h.2

/-- `Path D x φ`: the element `φ` of the free group on the labels is the class of a path of `D` that
starts in `x`. -/
def Path (D : X → G → Prop) (x : X) (φ : FreeGroup G) : Prop :=
  ∃ w, Allowed D w x ∧ FreeGroup.mk w = φ

theorem Path.one (D : X → G → Prop) (x : X) : Path D x 1 := ⟨[], trivial, rfl⟩

theorem Path.edge {D : X → G → Prop} {x : X} {g : G} (h : D x g) : Path D x (FreeGroup.of g) :=
  ⟨[(g, true)], (allowed_singleton D _ x).2 h, rfl⟩

theorem Path.mul {D : X → G → Prop} {x : X} {φ ψ : FreeGroup G} (h : Path D x φ)
    (h' : Path D (FreeGroup.prod φ • x) ψ) : Path D x (ψ * φ) := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  rw [prod_mk_eq] at hv
  exact ⟨v ++ w, (allowed_append D v w x).2 ⟨hw, hv⟩, rfl⟩

theorem Path.inv {D : X → G → Prop} {x : X} {φ : FreeGroup G} (h : Path D x φ) :
    Path D (FreeGroup.prod φ • x) φ⁻¹ := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [prod_mk_eq]
  exact ⟨FreeGroup.invRev w, hw.invRev, rfl⟩

theorem Path.mono {D E : X → G → Prop} (hDE : ∀ x g, D x g → E x g) {x : X} {φ : FreeGroup G}
    (h : Path D x φ) : Path E x φ := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw.mono hDE, rfl⟩

/-- Induction along a path. -/
theorem Path.induct {D : X → G → Prop} {x : X} {C : FreeGroup G → Prop} (one : C 1)
    (fwd : ∀ φ g, Path D x φ → D (FreeGroup.prod φ • x) g → C φ → C (FreeGroup.of g * φ))
    (bwd : ∀ φ g, Path D x φ → D (g⁻¹ • FreeGroup.prod φ • x) g → C φ → C ((FreeGroup.of g)⁻¹ * φ))
    {φ : FreeGroup G} (h : Path D x φ) : C φ := by
  obtain ⟨w, hw, rfl⟩ := h
  induction w with
  | nil => exact one
  | cons a w ih =>
    obtain ⟨hw', ha⟩ := hw
    obtain ⟨g, b⟩ := a
    cases b with
    | true =>
      rw [mk_cons_true]
      refine fwd _ g ⟨w, hw', rfl⟩ ?_ (ih hw')
      rw [prod_mk_eq]
      exact ha
    | false =>
      rw [mk_cons_false]
      refine bwd _ g ⟨w, hw', rfl⟩ ?_ (ih hw')
      rw [prod_mk_eq]
      exact ha

/-! ### The edges that a word uses -/

/-- The edge that the letter `a` uses at the point `u • x`: it leads from `p.1 • x` to
`p.2 • p.1 • x`. -/
def edgeAt : G × Bool → G → G × G
  | (g, true), u => (u, g)
  | (g, false), u => (g⁻¹ * u, g)

/-- The edges that the word `w` uses. -/
def edgeList : List (G × Bool) → List (G × G)
  | [] => []
  | a :: w => edgeAt a (wordVal w) :: edgeList w

theorem stepOK_iff (D : X → G → Prop) (a : G × Bool) (u : G) (x : X) :
    StepOK D a (u • x) ↔ D ((edgeAt a u).1 • x) (edgeAt a u).2 := by
  obtain ⟨g, b⟩ := a
  cases b with
  | true => exact Iff.rfl
  | false =>
    change D (g⁻¹ • u • x) g ↔ D ((g⁻¹ * u) • x) g
    rw [mul_smul]

/-- A word is a path of `D` if all edges that it uses are edges of `D`. -/
theorem allowed_iff (D : X → G → Prop) (w : List (G × Bool)) (x : X) :
    Allowed D w x ↔ ∀ p ∈ edgeList w, D (p.1 • x) p.2 := by
  induction w with
  | nil => simp [Allowed, edgeList]
  | cons a w ih =>
    rw [edgeList, List.forall_mem_cons, ← stepOK_iff D a (wordVal w) x, ← ih]
    exact and_comm

/-! ### The relation that a graph generates -/

/-- `Gen D x g`: a path of `D` leads from `x` to `g • x` such that the product of its labels is
`g`. -/
def Gen (D : X → G → Prop) (x : X) (g : G) : Prop := ∃ φ, Path D x φ ∧ FreeGroup.prod φ = g

theorem gen_iff {D : X → G → Prop} {x : X} {g : G} :
    Gen D x g ↔ ∃ w, Allowed D w x ∧ wordVal w = g := by
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, hw, (prod_mk_eq w).symm.trans h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, (prod_mk_eq w).trans h⟩

/-- A family `P x g` that is closed under composition and inverses and contains the units. If the
action is free, this is an equivalence relation inside the orbits. -/
structure IsSubrel (P : X → G → Prop) : Prop where
  one : ∀ x, P x 1
  mul : ∀ {x g h}, P x h → P (h • x) g → P x (g * h)
  inv : ∀ {x h}, P x h → P (h • x) h⁻¹

theorem isSubrel_gen (D : X → G → Prop) : IsSubrel (Gen D) where
  one x := ⟨1, Path.one D x, map_one _⟩
  mul := by
    rintro x _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ * φ, hφ.mul hψ, map_mul _ _ _⟩
  inv := by
    rintro x _ ⟨φ, hφ, rfl⟩
    exact ⟨φ⁻¹, hφ.inv, map_inv _ _⟩

theorem Gen.edge {D : X → G → Prop} {x : X} {g : G} (h : D x g) : Gen D x g :=
  ⟨FreeGroup.of g, Path.edge h, FreeGroup.prod.of⟩

theorem Gen.mono {D E : X → G → Prop} (hDE : ∀ x g, D x g → E x g) {x : X} {g : G}
    (h : Gen D x g) : Gen E x g := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨φ, hφ.mono hDE, rfl⟩

/-- `Gen D` is the smallest relation that contains `D`. -/
theorem Gen.le {D Q : X → G → Prop} (hQ : IsSubrel Q) (hD : ∀ x g, D x g → Q x g) {x : X} {g : G}
    (h : Gen D x g) : Q x g := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine Path.induct (C := fun φ => Q x (FreeGroup.prod φ)) ?_ ?_ ?_ hφ
  · rw [map_one]
    exact hQ.one x
  · intro φ g _ hg ih
    rw [map_mul, FreeGroup.prod.of]
    exact hQ.mul ih (hD _ _ hg)
  · intro φ g _ hg ih
    have h1 := hQ.inv (hD _ _ hg)
    rw [smul_inv_smul] at h1
    rw [map_mul, map_inv, FreeGroup.prod.of]
    exact hQ.mul ih h1

/-! ### Forests -/

/-- The graph `D` is a *forest*: a path that comes back to its start with value `1` is trivial in
the free group on the labels. -/
def IsForest (D : X → G → Prop) : Prop :=
  ∀ x φ, Path D x φ → FreeGroup.prod φ = 1 → φ = 1

theorem IsForest.mono {D E : X → G → Prop} (hE : IsForest E) (hDE : ∀ x g, D x g → E x g) :
    IsForest D :=
  fun x φ h h1 => hE x φ (h.mono hDE) h1

theorem IsForest.unique {D : X → G → Prop} (hD : IsForest D) {x : X} {φ ψ : FreeGroup G}
    (hφ : Path D x φ) (hψ : Path D x ψ) (h : FreeGroup.prod φ = FreeGroup.prod ψ) : φ = ψ := by
  have h1 : Path D (FreeGroup.prod ψ • x) φ⁻¹ := by
    rw [← h]
    exact hφ.inv
  have h2 : φ⁻¹ * ψ = 1 := hD x _ (hψ.mul h1) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  exact inv_mul_eq_one.1 h2

/-! ### Labellings of the edges and cocycles -/

section Cocycle

variable {Λ : Type*} [Group Λ]

/-- The product of the labels `c` along the path `φ` that starts in `x`. -/
def val (c : X → G → Λ) (x : X) : FreeGroup G → Λ := pot fun φ g => c (FreeGroup.prod φ • x) g

@[simp] theorem val_one (c : X → G → Λ) (x : X) : val c x 1 = 1 := pot_one _

theorem val_of_mul (c : X → G → Λ) (x : X) (φ : FreeGroup G) (g : G) :
    val c x (FreeGroup.of g * φ) = c (FreeGroup.prod φ • x) g * val c x φ := pot_of_mul _ _ _

theorem val_of (c : X → G → Λ) (x : X) (g : G) : val c x (FreeGroup.of g) = c x g := by
  have h := val_of_mul c x 1 g
  rwa [mul_one, map_one, one_smul, val_one, mul_one] at h

theorem val_inv_of_mul (c : X → G → Λ) (x : X) (φ : FreeGroup G) (g : G) :
    val c x ((FreeGroup.of g)⁻¹ * φ) = (c (g⁻¹ • FreeGroup.prod φ • x) g)⁻¹ * val c x φ := by
  have h := val_of_mul c x ((FreeGroup.of g)⁻¹ * φ) g
  rw [mul_inv_cancel_left, map_mul, map_inv, FreeGroup.prod.of, mul_smul] at h
  rw [h, inv_mul_cancel_left]

theorem val_mul (c : X → G → Λ) (x : X) (φ ψ : FreeGroup G) :
    val c x (ψ * φ) = val c (FreeGroup.prod φ • x) ψ * val c x φ := by
  have h := potential_unique (c := fun ψ g => c (FreeGroup.prod ψ • FreeGroup.prod φ • x) g)
    (F := fun ψ => val c x (ψ * φ)) (F' := val c (FreeGroup.prod φ • x))
    (fun ψ g => by
      rw [mul_assoc, val_of_mul, map_mul, mul_smul])
    (fun ψ g => val_of_mul c _ ψ g) ψ
  have h1 : val c x (ψ * φ) * (val c x φ)⁻¹ = val c (FreeGroup.prod φ • x) ψ := by
    simpa only [one_mul, val_one, inv_one, mul_one] using h
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- `σ` is multiplicative on the relation `P`. -/
structure IsCocycle (P : X → G → Prop) (σ : X → G → Λ) : Prop where
  mul : ∀ {x g h}, P x h → P (h • x) g → σ x (g * h) = σ (h • x) g * σ x h

namespace IsCocycle

variable {P Q : X → G → Prop} {σ τ : X → G → Λ}

theorem mono (hσ : IsCocycle P σ) (h : ∀ x g, Q x g → P x g) : IsCocycle Q σ where
  mul h1 h2 := hσ.mul (h _ _ h1) (h _ _ h2)

theorem one (hσ : IsCocycle P σ) (hP : IsSubrel P) (x : X) : σ x 1 = 1 := by
  have h1 : P ((1 : G) • x) 1 := hP.one _
  have h := hσ.mul (hP.one x) h1
  rw [one_smul, mul_one] at h
  exact mul_left_cancel (a := σ x 1) (by rw [mul_one]; exact h.symm)

theorem inv (hσ : IsCocycle P σ) (hP : IsSubrel P) {x : X} {g : G} (h : P x g) :
    σ (g • x) g⁻¹ = (σ x g)⁻¹ := by
  have h1 := hσ.mul h (hP.inv h)
  rw [inv_mul_cancel, hσ.one hP] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Two cocycles that agree on a graph agree on the relation that it generates. -/
theorem eq_on_gen (hP : IsSubrel P) (hσ : IsCocycle P σ) (hτ : IsCocycle P τ) {D : X → G → Prop}
    (hD : ∀ x g, D x g → P x g ∧ σ x g = τ x g) {x : X} {g : G} (h : Gen D x g) :
    P x g ∧ σ x g = τ x g := by
  have hQ : IsSubrel fun x g => P x g ∧ σ x g = τ x g := by
    refine ⟨fun x => ⟨hP.one x, by rw [hσ.one hP, hτ.one hP]⟩, ?_, ?_⟩
    · intro x g h h1 h2
      exact ⟨hP.mul h1.1 h2.1, by rw [hσ.mul h1.1 h2.1, hτ.mul h1.1 h2.1, h1.2, h2.2]⟩
    · intro x h h1
      exact ⟨hP.inv h1.1, by rw [hσ.inv hP h1.1, hτ.inv hP h1.1, h1.2]⟩
  exact Gen.le hQ hD h

end IsCocycle

open Classical in
/-- The cocycle of a forest `D` whose values on the edges are given by `c`. -/
noncomputable def coc (D : X → G → Prop) (c : X → G → Λ) (x : X) (g : G) : Λ :=
  if h : Gen D x g then val c x h.choose else 1

theorem coc_prod {D : X → G → Prop} (hD : IsForest D) (c : X → G → Λ) {x : X} {φ : FreeGroup G}
    (h : Path D x φ) : coc D c x (FreeGroup.prod φ) = val c x φ := by
  have hg : Gen D x (FreeGroup.prod φ) := ⟨φ, h, rfl⟩
  rw [coc, dite_eq_left hg, hD.unique hg.choose_spec.1 h hg.choose_spec.2]

/-- Every labelling of the edges of a forest extends to a cocycle. -/
theorem isCocycle_coc {D : X → G → Prop} (hD : IsForest D) (c : X → G → Λ) :
    IsCocycle (Gen D) (coc D c) where
  mul := by
    rintro x _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    rw [← map_mul, coc_prod hD c (hφ.mul hψ), coc_prod hD c hφ, coc_prod hD c hψ, val_mul]

theorem coc_edge {D : X → G → Prop} (hD : IsForest D) (c : X → G → Λ) {x : X} {g : G}
    (h : D x g) : coc D c x g = c x g := by
  have h1 := coc_prod hD c (Path.edge h)
  rwa [FreeGroup.prod.of, val_of] at h1

end Cocycle

/-- A graph is a forest if some cocycle, on a relation that contains it, gives back the label of each
of its edges. -/
theorem IsForest.of_cocycle {P : X → G → Prop} (hP : IsSubrel P) {σ : X → G → FreeGroup G}
    (hσ : IsCocycle P σ) {D : X → G → Prop}
    (hD : ∀ x g, D x g → P x g ∧ σ x g = FreeGroup.of g) : IsForest D := by
  have key : ∀ x φ, Path D x φ → P x (FreeGroup.prod φ) ∧ σ x (FreeGroup.prod φ) = φ := by
    intro x φ h
    refine Path.induct
      (C := fun φ => P x (FreeGroup.prod φ) ∧ σ x (FreeGroup.prod φ) = φ) ?_ ?_ ?_ h
    · rw [map_one]
      exact ⟨hP.one x, hσ.one hP x⟩
    · intro φ g _ hg ih
      obtain ⟨h1, h2⟩ := hD _ _ hg
      rw [map_mul, FreeGroup.prod.of]
      exact ⟨hP.mul ih.1 h1, by rw [hσ.mul ih.1 h1, h2, ih.2]⟩
    · intro φ g _ hg ih
      obtain ⟨h1, h2⟩ := hD _ _ hg
      have h3 := hP.inv h1
      have h4 := hσ.inv hP h1
      rw [smul_inv_smul] at h3 h4
      rw [h2] at h4
      rw [map_mul, map_inv, FreeGroup.prod.of]
      exact ⟨hP.mul ih.1 h3, by rw [hσ.mul ih.1 h3, h4, ih.2]⟩
  intro x φ h h1
  have h2 := (key x φ h).2
  rw [h1] at h2
  exact h2.symm.trans (hσ.one hP x)

/-! ### Replacing a part of a forest -/

section Replace

variable {T T₁ R : X → G → Prop}

theorem IsForest.replace (hT : IsForest T) (h₁ : ∀ x g, T₁ x g → T x g) (hR : IsForest R)
    (hg : ∀ x g, Gen R x g ↔ Gen T₁ x g) :
    IsForest fun x g => R x g ∨ (T x g ∧ ¬ T₁ x g) := by
  classical
  have hτ : IsCocycle (Gen R) (coc R fun _ g => FreeGroup.of g) := isCocycle_coc hR _
  let c : X → G → FreeGroup G := fun x g =>
    if T₁ x g then coc R (fun _ g => FreeGroup.of g) x g else FreeGroup.of g
  have hσ : IsCocycle (Gen T) (coc T c) := isCocycle_coc hT c
  have hle : ∀ x g, Gen T₁ x g → Gen T x g := fun x g h => h.mono h₁
  have agree : ∀ x g, Gen T₁ x g → coc T c x g = coc R (fun _ g => FreeGroup.of g) x g :=
    fun x g h => (IsCocycle.eq_on_gen (isSubrel_gen T₁) (hσ.mono hle)
      (hτ.mono fun x g h => (hg x g).2 h)
      (fun x g h => ⟨Gen.edge h, (coc_edge hT c (h₁ x g h)).trans (ite_eq_left h)⟩) h).2
  refine IsForest.of_cocycle (isSubrel_gen T) hσ ?_
  rintro x g (h | ⟨h, h'⟩)
  · have h2 := (hg x g).1 (Gen.edge h)
    exact ⟨hle x g h2, (agree x g h2).trans (coc_edge hR _ h)⟩
  · exact ⟨Gen.edge h, (coc_edge hT c h).trans (ite_eq_right h')⟩

theorem gen_replace (h₁ : ∀ x g, T₁ x g → T x g) (hg : ∀ x g, Gen R x g ↔ Gen T₁ x g) (x : X)
    (g : G) : Gen (fun x g => R x g ∨ (T x g ∧ ¬ T₁ x g)) x g ↔ Gen T x g := by
  constructor
  · refine fun h => Gen.le (isSubrel_gen T) ?_ h
    rintro x g (h | h)
    · exact ((hg x g).1 (Gen.edge h)).mono h₁
    · exact Gen.edge h.1
  · refine fun h => Gen.le (isSubrel_gen _) ?_ h
    intro x g h
    by_cases h' : T₁ x g
    · exact ((hg x g).2 (Gen.edge h')).mono fun _ _ h => Or.inl h
    · exact Gen.edge (Or.inr ⟨h, h'⟩)

end Replace

/-! ### Moving the ends of edges -/

section Move

/-- The edges of `K`, and for each edge `x → g • x` of `T` outside `K` the edge
`m x g • x → n x g • g • x`. -/
def moved (T K : X → G → Prop) (m n : X → G → G) (y : X) (k : G) : Prop :=
  K y k ∨ ∃ u g, T (u • y) g ∧ ¬ K (u • y) g ∧ m (u • y) g * u = 1 ∧ k = n (u • y) g * g * u

variable {T K : X → G → Prop} {m n : X → G → G}

theorem moved_edge {x : X} {g : G} (h : T x g) (h' : ¬ K x g) :
    moved T K m n (m x g • x) (n x g * g * (m x g)⁻¹) := by
  refine Or.inr ⟨(m x g)⁻¹, g, ?_⟩
  rw [inv_smul_smul]
  exact ⟨h, h', mul_inv_cancel _, rfl⟩

theorem moved_cases {C : X → G → Prop} (hK : ∀ x g, K x g → C x g)
    (hT : ∀ x g, T x g → ¬ K x g → C (m x g • x) (n x g * g * (m x g)⁻¹)) {y : X} {k : G}
    (h : moved T K m n y k) : C y k := by
  rcases h with h | ⟨u, g, h1, h2, h3, rfl⟩
  · exact hK y k h
  · have h4 := hT _ _ h1 h2
    have hu : (m (u • y) g)⁻¹ = u := (eq_inv_of_mul_eq_one_right h3).symm
    rw [hu, smul_smul, h3, one_smul] at h4
    exact h4

theorem IsForest.move (hT : IsForest T) (hK : ∀ x g, K x g → T x g)
    (hm : ∀ x g, T x g → ¬ K x g → Gen K x (m x g))
    (hn : ∀ x g, T x g → ¬ K x g → Gen K (g • x) (n x g)) : IsForest (moved T K m n) := by
  classical
  have hKf : IsForest K := hT.mono hK
  let τ : X → G → FreeGroup G := coc K fun _ g => FreeGroup.of g
  have hτ : IsCocycle (Gen K) τ := isCocycle_coc hKf _
  let c : X → G → FreeGroup G := fun x g =>
    if K x g then FreeGroup.of g else
      (τ (g • x) (n x g))⁻¹ * FreeGroup.of (n x g * g * (m x g)⁻¹) * τ x (m x g)
  have hσ : IsCocycle (Gen T) (coc T c) := isCocycle_coc hT c
  have hle : ∀ x g, Gen K x g → Gen T x g := fun x g h => h.mono hK
  have agree : ∀ x g, Gen K x g → coc T c x g = τ x g :=
    fun x g h => (IsCocycle.eq_on_gen (isSubrel_gen K) (hσ.mono hle) hτ
      (fun x g h => ⟨Gen.edge h,
        ((coc_edge hT c (hK x g h)).trans (ite_eq_left h)).trans
          (coc_edge hKf (fun _ g => FreeGroup.of g) h).symm⟩) h).2
  have hP := isSubrel_gen T
  refine IsForest.of_cocycle hP hσ fun y k h => ?_
  refine moved_cases (C := fun y k => Gen T y k ∧ coc T c y k = FreeGroup.of k) ?_ ?_ h
  · intro x g h
    exact ⟨Gen.edge (hK x g h), (coc_edge hT c (hK x g h)).trans (ite_eq_left h)⟩
  · intro x g h h'
    have h1 := hle _ _ (hm x g h h')
    have h2 := hle _ _ (hn x g h h')
    have h3 := hP.mul (Gen.edge h) h2
    have h4 := hP.inv h1
    have h5 : Gen T ((m x g)⁻¹ • m x g • x) (n x g * g) := by
      rw [inv_smul_smul]
      exact h3
    refine ⟨hP.mul h4 h5, ?_⟩
    rw [hσ.mul h4 h5, inv_smul_smul, hσ.inv hP h1, hσ.mul (Gen.edge h) h2,
      agree _ _ (hm x g h h'), agree _ _ (hn x g h h'), (coc_edge hT c h).trans (ite_eq_right h')]
    group

theorem gen_move (hK : ∀ x g, K x g → T x g)
    (hm : ∀ x g, T x g → ¬ K x g → Gen K x (m x g))
    (hn : ∀ x g, T x g → ¬ K x g → Gen K (g • x) (n x g)) (x : X) (g : G) :
    Gen (moved T K m n) x g ↔ Gen T x g := by
  constructor
  · refine fun h => Gen.le (isSubrel_gen T) (fun y k h => ?_) h
    refine moved_cases (fun x g h => Gen.edge (hK x g h)) ?_ h
    intro x g h h'
    have hP := isSubrel_gen T
    have h1 := (hm x g h h').mono hK
    have h5 : Gen T ((m x g)⁻¹ • m x g • x) (n x g * g) := by
      rw [inv_smul_smul]
      exact hP.mul (Gen.edge h) ((hn x g h h').mono hK)
    exact hP.mul (hP.inv h1) h5
  · refine fun h => Gen.le (isSubrel_gen _) (fun x g h => ?_) h
    have hP := isSubrel_gen (moved T K m n)
    by_cases h' : K x g
    · exact Gen.edge (Or.inl h')
    · have hKm : ∀ x g, K x g → moved T K m n x g := fun _ _ h => Or.inl h
      have h1 := (hm x g h h').mono hKm
      have h2 := hP.inv ((hn x g h h').mono hKm)
      have h3 := hP.mul h1 (Gen.edge (moved_edge h h'))
      have e1 : (n x g * g * (m x g)⁻¹ * m x g) • x = n x g • g • x := by
        rw [inv_mul_cancel_right, mul_smul]
      rw [← e1] at h2
      have h4 := hP.mul h3 h2
      have e2 : (n x g)⁻¹ * (n x g * g * (m x g)⁻¹ * m x g) = g := by group
      rwa [e2] at h4

end Move

end FreeActionsGeometricDimension
