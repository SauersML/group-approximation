/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# CAT(0) groups and complexes of groups: the definitions

Definitions for the last question of Haglund's Problem 20 in Farb, Hruska and Thomas, *Problems on
automorphism groups of nonpositively curved polyhedral complexes and their lattices*,
arXiv:0803.2484v2 (2008), page 24. Complexes of groups are as in section 2.3 there; the fundamental
group, small categories without loops, CAT(0) spaces and proper actions are after Bridson and
Haefliger, *Metric Spaces of Non-Positive Curvature*, written from memory.

`HasCAT0Development` stands for "nonpositively curved". Every nonpositively curved complex of groups
with a complete development has this property; that step is quoted and not proved in Lean. The same
definitions are in the stand-alone package `haglund-cat0-group` on the branch `palomar-packages`,
with all remarks on their scope in its file `HaglundCat0Group/Challenge.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace HaglundCat0Group

universe u v w

/-! ### CAT(0) spaces and CAT(0) groups -/

/-- A metric space is **CAT(0)** if any two points are joined by a geodesic and every geodesic
triangle is at most as thick as its comparison triangle in the Euclidean plane.

A point `x` lies on a geodesic from `p` to `q` exactly if `d(p, x) + d(x, q) = d(p, q)`. In
`comparison`, `x` is a point of the side `[p, q]` and `y` a point of the side `[p, r]`; two different
sides of a triangle always share a vertex, here called `p`. The points with a prime are the
comparison triangle and the comparison points. -/
structure IsCAT0 (X : Type*) [MetricSpace X] : Prop where
  /-- Any two points are joined by a geodesic, a path parametrized by distance. -/
  geodesic : ∀ p q : X, ∃ c : ℝ → X, c 0 = p ∧ c (dist p q) = q ∧
    ∀ s ∈ Set.Icc 0 (dist p q), ∀ t ∈ Set.Icc 0 (dist p q), dist (c s) (c t) = |s - t|
  /-- Distances in a triangle are at most the distances in the comparison triangle. -/
  comparison : ∀ (p q r x y : X) (p' q' r' x' y' : EuclideanSpace ℝ (Fin 2)),
    dist p' q' = dist p q → dist p' r' = dist p r → dist q' r' = dist q r →
    dist p x + dist x q = dist p q → dist p' x' = dist p x → dist x' q' = dist x q →
    dist p y + dist y r = dist p r → dist p' y' = dist p y → dist y' r' = dist y r →
    dist x y ≤ dist x' y'

/-- `Γ` is a **CAT(0) group**: it acts by isometries on a nonempty CAT(0) space `X`, properly (each
point has a ball that meets only finitely many of its translates, counted by group elements) and
cocompactly (the translates of some compact set cover `X`). The action is the homomorphism `ρ`. -/
def IsCAT0Group (Γ : Type*) [Group Γ] : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (ρ : Γ →* (X ≃ᵢ X)), Nonempty X ∧ IsCAT0 X ∧
    (∀ x : X, ∃ r > 0, {γ : Γ | (ρ γ '' Metric.ball x r ∩ Metric.ball x r).Nonempty}.Finite) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ γ : Γ, ∃ y ∈ K, ρ γ y = x

/-! ### Complexes of groups -/

/-- A small category without loops, the combinatorial form of a polyhedral complex. The objects `V`
are the cells. An arrow in `E σ τ` leads from `i(a) = σ` to `t(a) = τ`; for a polyhedral complex it
says that `τ` is a proper face of `σ`. Only arrows that are not identities are listed. -/
structure Scwol where
  /-- The objects, that is, the cells. -/
  V : Type u
  /-- The arrows from one object to another. -/
  E : V → V → Type u
  /-- The composition `a b` of an arrow `b` from `ρ` to `σ` and an arrow `a` from `σ` to `τ`. -/
  comp : ∀ {ρ σ τ : V}, E σ τ → E ρ σ → E ρ τ
  /-- Composition is associative. -/
  assoc : ∀ {π ρ σ τ : V} (a : E σ τ) (b : E ρ σ) (c : E π ρ),
    comp (comp a b) c = comp a (comp b c)
  /-- There are no loops. -/
  noLoops : ∀ σ : V, IsEmpty (E σ σ)

/-- A **complex of groups** `G(Y) = (G_σ, ψ_a, g_{a,b})` over `Y`. -/
structure ComplexOfGroups (Y : Scwol.{u}) where
  /-- The local group `G_σ`. -/
  grp : Y.V → Type v
  /-- The local groups are groups. -/
  [isGroup : ∀ σ, Group (grp σ)]
  /-- The homomorphism `ψ_a : G_{i(a)} → G_{t(a)}`. -/
  ψ : ∀ {σ τ : Y.V}, Y.E σ τ → (grp σ →* grp τ)
  /-- Each `ψ_a` is injective. -/
  ψ_injective : ∀ {σ τ : Y.V} (a : Y.E σ τ), Function.Injective (ψ a)
  /-- The twisting element `g_{a,b}` in `G_{t(a)}`. -/
  twist : ∀ {ρ σ τ : Y.V}, Y.E σ τ → Y.E ρ σ → grp τ
  /-- `Ad(g_{a,b}) ∘ ψ_{ab} = ψ_a ∘ ψ_b`. -/
  conj : ∀ {ρ σ τ : Y.V} (a : Y.E σ τ) (b : Y.E ρ σ) (x : grp ρ),
    twist a b * ψ (Y.comp a b) x * (twist a b)⁻¹ = ψ a (ψ b x)
  /-- The cocycle condition `ψ_a(g_{b,c}) g_{a,bc} = g_{a,b} g_{ab,c}`. -/
  cocycle : ∀ {π ρ σ τ : Y.V} (a : Y.E σ τ) (b : Y.E ρ σ) (c : Y.E π ρ),
    ψ a (twist b c) * twist a (Y.comp b c) = twist a b * twist (Y.comp a b) c

namespace ComplexOfGroups

attribute [instance] ComplexOfGroups.isGroup

variable {Y : Scwol.{u}} (G : ComplexOfGroups.{u, v} Y)

/-- A complex of groups is **simple** if all its twisting elements are trivial. -/
def IsSimple : Prop :=
  ∀ {ρ σ τ : Y.V} (a : Y.E σ τ) (b : Y.E ρ σ), G.twist a b = 1

/-- The generators of the group `FG(Y)`: the elements of all local groups and one letter `a⁺` for
each arrow `a`. -/
abbrev Gen : Type (max u v) := (Σ σ : Y.V, G.grp σ) ⊕ (Σ σ τ : Y.V, Y.E σ τ)

/-- The element `x` of the local group `G_σ` as a generator. -/
def genGrp (σ : Y.V) (x : G.grp σ) : FreeGroup G.Gen := FreeGroup.of (Sum.inl ⟨σ, x⟩)

/-- The generator `a⁺`. -/
def genEdge {σ τ : Y.V} (a : Y.E σ τ) : FreeGroup G.Gen := FreeGroup.of (Sum.inr ⟨σ, τ, a⟩)

/-- The relations of `FG(Y)`: those of the local groups, `ψ_a(x) = a⁺ x a⁻` and
`a⁺ b⁺ = g_{a,b} (ab)⁺`. Here `a⁻` is the inverse of `a⁺`. -/
inductive Rel : FreeGroup G.Gen → Prop
  | mul (σ : Y.V) (x y : G.grp σ) :
      Rel (G.genGrp σ x * G.genGrp σ y * (G.genGrp σ (x * y))⁻¹)
  | edge {σ τ : Y.V} (a : Y.E σ τ) (x : G.grp σ) :
      Rel (G.genEdge a * G.genGrp σ x * (G.genEdge a)⁻¹ * (G.genGrp τ (G.ψ a x))⁻¹)
  | comp {ρ σ τ : Y.V} (a : Y.E σ τ) (b : Y.E ρ σ) :
      Rel (G.genEdge a * G.genEdge b *
        (G.genGrp τ (G.twist a b) * G.genEdge (Y.comp a b))⁻¹)

/-- The group `FG(Y)` of [BH], III.C.3.1. -/
abbrev PathGroup : Type (max u v) := PresentedGroup {r : FreeGroup G.Gen | G.Rel r}

/-- An element of the local group `G_σ`, seen in `FG(Y)`. -/
def ofGrp (σ : Y.V) (x : G.grp σ) : G.PathGroup := PresentedGroup.mk _ (G.genGrp σ x)

/-- The element `a⁺` of `FG(Y)`. -/
def ofEdge {σ τ : Y.V} (a : Y.E σ τ) : G.PathGroup := PresentedGroup.mk _ (G.genEdge a)

/-- `G.IsPath ρ σ c` says that `c` is the class of a path from `ρ` to `σ`. A path is a word that
begins at `ρ`, may use elements of the local group of the object where it is, may cross an arrow `a`
from `t(a)` to `i(a)` by `a⁺` and from `i(a)` to `t(a)` by `a⁻`, and ends at `σ`. -/
inductive IsPath (ρ : Y.V) : Y.V → G.PathGroup → Prop
  | nil : IsPath ρ ρ 1
  | grp {σ : Y.V} {c : G.PathGroup} (h : IsPath ρ σ c) (x : G.grp σ) :
      IsPath ρ σ (c * G.ofGrp σ x)
  | plus {σ τ : Y.V} {c : G.PathGroup} (h : IsPath ρ τ c) (a : Y.E σ τ) :
      IsPath ρ σ (c * G.ofEdge a)
  | minus {σ τ : Y.V} {c : G.PathGroup} (h : IsPath ρ σ c) (a : Y.E σ τ) :
      IsPath ρ τ (c * (G.ofEdge a)⁻¹)

theorem ofGrp_mul (σ : Y.V) (x y : G.grp σ) :
    G.ofGrp σ (x * y) = G.ofGrp σ x * G.ofGrp σ y := by
  have h : PresentedGroup.mk {r : FreeGroup G.Gen | G.Rel r}
      (G.genGrp σ x * G.genGrp σ y * (G.genGrp σ (x * y))⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Rel.mul σ x y)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

theorem ofGrp_inv (σ : Y.V) (x : G.grp σ) : G.ofGrp σ x⁻¹ = (G.ofGrp σ x)⁻¹ := by
  have h1 : G.ofGrp σ 1 = 1 := by
    have h := G.ofGrp_mul σ 1 1
    rw [mul_one] at h
    exact left_eq_mul.mp h
  rw [eq_inv_iff_mul_eq_one, ← ofGrp_mul, inv_mul_cancel, h1]

variable {G}

theorem IsPath.trans {ρ σ τ : Y.V} {c d : G.PathGroup} (hc : G.IsPath ρ σ c)
    (hd : G.IsPath σ τ d) : G.IsPath ρ τ (c * d) := by
  induction hd with
  | nil => rw [mul_one]; exact hc
  | grp _ x ih => rw [← mul_assoc]; exact ih.grp x
  | plus _ a ih => rw [← mul_assoc]; exact ih.plus a
  | minus _ a ih => rw [← mul_assoc]; exact ih.minus a

theorem IsPath.symm {σ τ : Y.V} {c : G.PathGroup} (hc : G.IsPath σ τ c) :
    G.IsPath τ σ c⁻¹ := by
  induction hc with
  | nil => rw [inv_one]; exact .nil
  | grp _ x ih =>
    rw [mul_inv_rev, ← ofGrp_inv, ← one_mul (G.ofGrp _ _)]
    exact (IsPath.nil.grp _).trans ih
  | plus _ a ih =>
    rw [mul_inv_rev, ← one_mul (G.ofEdge a)⁻¹]
    exact (IsPath.nil.minus a).trans ih
  | minus _ a ih =>
    rw [mul_inv_rev, inv_inv, ← one_mul (G.ofEdge a)]
    exact (IsPath.nil.plus a).trans ih

variable (G)

/-- The **fundamental group** `π₁(G(Y), σ₀)`: the classes of closed paths at the object `σ₀`. -/
def fundamentalGroup (σ₀ : Y.V) : Subgroup G.PathGroup where
  carrier := {c | G.IsPath σ₀ σ₀ c}
  mul_mem' := fun hc hd => IsPath.trans hc hd
  one_mem' := .nil
  inv_mem' := fun hc => IsPath.symm hc

/-- `G(Y)` **has a CAT(0) development**: its fundamental group acts by isometries on a nonempty
complete CAT(0) space `X`, and every point `x` of `X` lies in a cell. The cells of the development
are given by a path `c` from `σ₀` to an object `σ`; the stabilizer of such a cell is `c G_σ c⁻¹`. So
the condition says that whoever fixes `x` lies in `c G_σ c⁻¹`.

Every nonpositively curved complex of groups with a complete development has this property; see the
remarks at the top of the Challenge file. -/
def HasCAT0Development (σ₀ : Y.V) : Prop :=
  ∃ (X : Type w) (_ : MetricSpace X) (ρ : G.fundamentalGroup σ₀ →* (X ≃ᵢ X)),
    Nonempty X ∧ CompleteSpace X ∧ IsCAT0 X ∧
    ∀ x : X, ∃ (σ : Y.V) (c : G.PathGroup), G.IsPath σ₀ σ c ∧
      ∀ γ : G.fundamentalGroup σ₀, ρ γ x = x →
        ∃ g : G.grp σ, (γ : G.PathGroup) = c * G.ofGrp σ g * c⁻¹

end ComplexOfGroups

end HaglundCat0Group
