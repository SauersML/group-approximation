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
# A CAT(0) group that is not virtually the group of a nonpositively curved simple complex of finite
groups

Benson Farb, Chris Hruska, Anne Thomas, *Problems on automorphism groups of nonpositively curved
polyhedral complexes and their lattices*, arXiv:0803.2484v2 (2008), Problem 20 (Haglund), page 24,
verbatim:

> Find a nonpositively curved complex of groups G(Y) which is not finitely covered by a simple
> complex of groups. Do this in the negatively curved setting as well. Is there a CAT(0) group Γ
> which is not virtually the fundamental group of *any* (nonpositively curved) simple complex of
> groups?

The theorem below answers the last sentence, and only that one, for complexes of finite groups with
complete developments: yes, there is such a group.

## Vocabulary

[FHT] is the paper above, [BH] is Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*.
Groups, presentations, subgroups of finite index, metric spaces and the group `X ≃ᵢ X` of all
isometries of `X` onto itself are Mathlib's. Defined here:

* `IsCAT0`: CAT(0) spaces, by comparison triangles in the Euclidean plane ([BH], II.1.1).
* `IsCAT0Group`: a proper and cocompact action by isometries on a CAT(0) space; proper and cocompact
  as in [BH], I.8.2.
* `Scwol`, `ComplexOfGroups`, `IsSimple`: complexes of groups ([FHT], section 2.3; [BH],
  III.C.1.1 and III.C.2.1).
* `PathGroup`, `IsPath`, `fundamentalGroup`: the fundamental group ([BH], III.C.3.1 to III.C.3.5).
* `HasCAT0Development`: see the first remark below.

## Scope, mismatches and limitations

* **Nonpositive curvature.** In [FHT], page 7, a complex of groups `G(Y)` over a polyhedral complex `Y`
  is nonpositively curved if its local developments are CAT(0) (compare [BH], III.C.4.16). By a theorem
  of Stallings and Haefliger ([FHT], Theorem 4, page 7; compare [BH], III.C.4.17) it is then
  developable. If its development is a complete
  geodesic space, as [FHT], section 2.2, assume, then the development is a CAT(0) space, by the
  theorem of Cartan and Hadamard quoted there. It is a polyhedral complex on
  which the fundamental group acts by isometries, and the stabilizer of a point in the interior of
  a cell is the stabilizer of that cell, which is a conjugate of a local group. `HasCAT0Development`
  asks for no more than such a space: complete, CAT(0), with every stabilizer of a point inside a
  conjugate of a local group. So it holds for every nonpositively curved complex of groups whose
  development is complete, in particular if `Y` has finitely many isometry types of cells, and
  perhaps for others. The theorem excludes all of them. The step from the printed condition to
  `HasCAT0Development` is quoted here and not proved in Lean.
* **Complete developments.** The theorem says nothing about nonpositively curved complexes of groups
  whose development is not complete. This makes it weaker than a literal "yes". But if nonpositive
  curvature is only asked near each point, then without completeness the question has a trivial answer:
  every finitely presented group is the fundamental group of an open subset of `ℝ⁵`, which is flat and
  can be triangulated by infinitely many straight simplices. [FHT] asks that whole stars are CAT(0). We
  do not know whether these subsets have triangulations of that kind.
* **Polyhedral complexes.** `Y` enters only through its cells and their inclusions. So `Y` is any
  small category without loops, as in [BH]. For a polyhedral complex it has one object for each
  cell and one arrow for each proper face of the cell, counted before gluing. `Y` need not be finite
  or connected.
* **Finite local groups: our reading.** The printed question does not say this, so it makes the theorem
  weaker than a literal "yes". We assume it because otherwise the question has a trivial answer: every
  CAT(0) group is the fundamental group of the complex of groups over one point with that local group.
  The local groups are finite for proper actions, and the sentence just before the problem in [FHT] is
  true only for finite local groups: "if the fundamental group Γ of a complex of groups G(Y) is
  virtually torsion-free, then G(Y) has a finite cover G(Y′) → G(Y) where all local groups of G(Y′)
  are trivial". It fails for one point with local group `ℤ`.
  The words in brackets are needed for a similar reason: every finitely presented group, and so
  every CAT(0) group, is the fundamental group of a finite complex, which is a simple complex of
  trivial groups.
* "Virtually" means: some subgroup of finite index is isomorphic to the fundamental group.
* The theorem holds for each choice of the universes `u`, `v` and `w`.
* The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* No human expert has reviewed this work; see `README.md` and `formalization.yaml` for how it was
  made.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `HaglundCat0Group/Challenge.lean` and `HaglundCat0Group/Defs.lean`)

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

-- END SHARED BLOCK

/-- **Haglund's question, last sentence.** There is a CAT(0) group `Γ` such that no subgroup `H` of
finite index in `Γ` is isomorphic to the fundamental group of a simple complex `G(Y)` of finite groups
with a CAT(0) development, in particular of a nonpositively curved one with a complete development. -/
theorem main_result : ∃ (Γ : Type) (_ : Group Γ), IsCAT0Group Γ ∧
    ∀ H : Subgroup Γ, H.FiniteIndex →
      ∀ (Y : Scwol.{u}) (G : ComplexOfGroups.{u, v} Y) (σ₀ : Y.V),
        G.IsSimple → (∀ σ, Finite (G.grp σ)) → G.HasCAT0Development.{u, v, w} σ₀ →
          IsEmpty (H ≃* G.fundamentalGroup σ₀) := by
  sorry

end HaglundCat0Group
