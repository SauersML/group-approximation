import Mathlib.Tactic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation

/-!
# Filled hulls of finite blocked sets in `ℤ^d`: definitions and statements

Let `Z` be a finite set of *blocked* sites of `ℤ^d`, `d ≥ 2`, and let `r ≥ 2` (the application has
`r = 4`).  The *blocks* of `Z` are its components for steps of sup norm at most `2 r`.  Each block
`C` is thickened by `r` in the sup norm, and the finite pockets of the complement are filled in.  The
result is the *filled hull* `filled r C`.

* `HullFacts r Z`: the hulls are finite, connected and nested or disjoint; the sites on both sides
  of their boundary are not blocked; the sites just outside a hull are connected by steps of sup norm
  at most one, and also by nearest-neighbour paths through sites that are not blocked, close to the
  hull.
* `Rerouting r Z ρ`: the map `ρ` moves each site in a hull to a site just outside a maximal hull and
  fixes all others; the images of two neighbours are joined by a path through sites that are not
  blocked, close to the hulls that contain one of the two neighbours.

This file contains no proofs.  The statements are Lemma 6.1 and the construction after it in OpenAI,
*Spontaneous magnetization in the quantum Heisenberg ferromagnet* (2026), there with `r = 4`.
That the outer boundary is connected is the case of the lattice in a theorem of Á. Timár, *Boundary-
connectivity via graph theory*, Proc. Amer. Math. Soc. 141 (2013).
-/

set_option autoImplicit false

namespace Stirring.Hull

variable {d : ℕ}

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/-- The distance of `x` and `y` in the sup norm is at most `r`. -/
def Near (r : ℤ) (x y : Site d) : Prop := ∀ i, |x i - y i| ≤ r

/-- Nearest neighbours: one of the two sites is the other one plus a unit vector. -/
def Adj (x y : Site d) : Prop := ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1

/-- There is a finite chain of steps `R` from `x` to `y`, and both ends of each step are in `S`.
The chain without steps is allowed: `x` is linked to `x` even if `x` is not in `S`. -/
def Linked (R : Site d → Site d → Prop) (S : Set (Site d)) : Site d → Site d → Prop :=
  Relation.ReflTransGen fun x y ↦ x ∈ S ∧ y ∈ S ∧ R x y

/-- Any two sites of `S` are joined by a chain of steps `R` in `S`. -/
def IsConn (R : Site d → Site d → Prop) (S : Set (Site d)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Linked R S x y

/-- `C` is a component of `Z` for steps of sup norm at most `2 r`. -/
def IsBlock (r : ℤ) (Z C : Set (Site d)) : Prop :=
  ∃ c ∈ Z, C = {z | z ∈ Z ∧ Linked (Near (2 * r)) Z c z}

/-- The sites at sup distance at most `r` from `C`. -/
def thick (r : ℤ) (C : Set (Site d)) : Set (Site d) := {z | ∃ c ∈ C, Near r z c}

/-- The sites in infinite nearest-neighbour components of the complement of `A`. -/
def outside (A : Set (Site d)) : Set (Site d) := {v | v ∉ A ∧ {w | Linked Adj Aᶜ v w}.Infinite}

/-- `A` with the finite components of its complement filled in. -/
def hull (A : Set (Site d)) : Set (Site d) := (outside A)ᶜ

/-- The filled hull of the block `C`. -/
def filled (r : ℤ) (C : Set (Site d)) : Set (Site d) := hull (thick r C)

/-- The sites just outside `H`. -/
def rim (H : Set (Site d)) : Set (Site d) := {v | v ∉ H ∧ ∃ u ∈ H, Adj u v}

/-- The coordinate bounding box of `A`, enlarged by `m` on each side. -/
def box (m : ℤ) (A : Set (Site d)) : Set (Site d) :=
  {z | ∀ i, ∃ a ∈ A, ∃ b ∈ A, a i - m ≤ z i ∧ z i ≤ b i + m}

/-- Filled hulls of the blocks of `Z`, their clearance and their outer boundaries. -/
structure HullFacts (r : ℤ) (Z : Set (Site d)) : Prop where
  /-- Each blocked site is in a block. -/
  exists_block : ∀ z ∈ Z, ∃ C, IsBlock r Z C ∧ z ∈ C
  subset_filled : ∀ C, IsBlock r Z C → C ⊆ filled r C
  thick_disjoint : ∀ C C', IsBlock r Z C → IsBlock r Z C' → C ≠ C' →
    Disjoint (thick r C) (thick r C')
  thick_conn : ∀ C, IsBlock r Z C → IsConn Adj (thick r C)
  finite : ∀ C, IsBlock r Z C → (filled r C).Finite
  conn : ∀ C, IsBlock r Z C → IsConn Adj (filled r C)
  compl_conn : ∀ C, IsBlock r Z C → IsConn Adj (filled r C)ᶜ
  subset_box : ∀ C, IsBlock r Z C → filled r C ⊆ box 0 (thick r C)
  /-- Two hulls are disjoint, or one of them contains the other. -/
  laminar : ∀ C C', IsBlock r Z C → IsBlock r Z C' →
    Disjoint (filled r C) (filled r C') ∨ filled r C ⊆ filled r C' ∨ filled r C' ⊆ filled r C
  /-- The inner end of an edge across the boundary has distance exactly `r` from the block. -/
  inner : ∀ C, IsBlock r Z C → ∀ u ∈ filled r C, ∀ v ∉ filled r C, Adj u v →
    (∃ c ∈ C, Near r u c) ∧ ∀ c ∈ C, ¬ Near (r - 1) u c
  /-- The outer end has distance exactly `r + 1`. -/
  outer : ∀ C, IsBlock r Z C → ∀ u ∈ filled r C, ∀ v ∉ filled r C, Adj u v →
    (∃ c ∈ C, Near (r + 1) v c) ∧ ∀ c ∈ C, ¬ Near r v c
  /-- Neither end is blocked. -/
  unblocked : ∀ C, IsBlock r Z C → ∀ u ∈ filled r C, ∀ v ∉ filled r C, Adj u v → u ∉ Z ∧ v ∉ Z
  rim_nonempty : ∀ C, IsBlock r Z C → (rim (filled r C)).Nonempty
  /-- **The outer boundary of a hull is connected** by steps of sup norm at most one. -/
  rim_conn : ∀ C, IsBlock r Z C → IsConn (Near 1) (rim (filled r C))
  /-- Each such step can be replaced by a nearest-neighbour path that avoids the blocked sites. -/
  rim_step : ∀ C, IsBlock r Z C → ∀ a ∈ rim (filled r C), ∀ b ∈ rim (filled r C), Near 1 a b →
    Linked Adj (Zᶜ ∩ box 1 (thick r C)) a b
  /-- So the outer boundary is connected by nearest-neighbour paths that avoid the blocked sites. -/
  rim_linked : ∀ C, IsBlock r Z C → ∀ a ∈ rim (filled r C), ∀ b ∈ rim (filled r C),
    Linked Adj (Zᶜ ∩ box 1 (thick r C)) a b

/-- The sites that a path between the images of the neighbours `u` and `v` may use, apart from
being blocked or not: `u`, `v`, and the boxes around the hulls that contain `u` or `v`. -/
def corridor (r : ℤ) (Z : Set (Site d)) (u v : Site d) : Set (Site d) :=
  {w | w = u ∨ w = v ∨
    ∃ C, IsBlock r Z C ∧ (u ∈ filled r C ∨ v ∈ filled r C) ∧ w ∈ box 1 (thick r C)}

/-- The map `ρ` takes the lattice to the sites that are not blocked, and neighbours to sites that
are joined by a path nearby through sites that are not blocked. -/
structure Rerouting (r : ℤ) (Z : Set (Site d)) (ρ : Site d → Site d) : Prop where
  unblocked : ∀ z, ρ z ∉ Z
  fixed : ∀ z, (∀ C, IsBlock r Z C → z ∉ filled r C) → ρ z = z
  moved : ∀ z, (∃ C, IsBlock r Z C ∧ z ∈ filled r C) →
    ∃ C, IsBlock r Z C ∧ z ∈ filled r C ∧ ρ z ∈ rim (filled r C)
  finite_fibre : ∀ w, {z | ρ z = w}.Finite
  route : ∀ u v, Adj u v → Linked Adj (Zᶜ ∩ corridor r Z u v) (ρ u) (ρ v)

/-- **Lemma 6.1**, in every dimension `d ≥ 2` and for every `r ≥ 2`. -/
def HullLemma : Prop :=
  ∀ (d : ℕ) (r : ℤ) (Z : Set (Site d)), 2 ≤ d → 2 ≤ r → Z.Finite → HullFacts r Z

/-- **The rerouting map exists**, in every dimension `d ≥ 2` and for every `r ≥ 2`. -/
def ReroutingLemma : Prop :=
  ∀ (d : ℕ) (r : ℤ) (Z : Set (Site d)), 2 ≤ d → 2 ≤ r → Z.Finite → ∃ ρ, Rerouting r Z ρ

/-- The size of a box: if the diameter of `C` is at most `D`, two sites of the enlarged box have
distance at most `D + 2 r + 2`.  This bounds how far a route is from its edge. -/
def BoxSize : Prop :=
  ∀ (d : ℕ) (r D : ℤ) (C : Set (Site d)), (∀ c ∈ C, ∀ c' ∈ C, Near D c c') →
    ∀ x ∈ box 1 (thick r C), ∀ y ∈ box 1 (thick r C), Near (D + 2 * r + 2) x y

end Stirring.Hull
