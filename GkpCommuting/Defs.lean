/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Countable.Defs
public import Mathlib.Data.Finite.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The definitions

The block below repeats the definitions of `GkpCommuting/Challenge.lean` byte for byte: the registry
compares the two constant by constant, and the Challenge may import nothing but Mathlib.
-/

@[expose] public section

-- BEGIN SHARED BLOCK (byte-identical in `GkpCommuting/Challenge.lean` and `GkpCommuting/Defs.lean`)

set_option autoImplicit false

namespace GkpCommuting

/-- A finite set `A`, together with the structure needed to count inside it. -/
structure FiniteCarrier where
  /-- The underlying type. -/
  carrier : Type
  /-- The enumeration of its elements. -/
  fintype : Fintype carrier
  /-- Equality of its elements is decidable. -/
  decidableEq : DecidableEq carrier

/-- A finite set is used as a type. -/
instance finiteCarrierCoeSort : CoeSort FiniteCarrier Type := ⟨FiniteCarrier.carrier⟩

/-- The enumeration of the elements of a finite set. -/
@[reducible] instance finiteCarrierFintype (A : FiniteCarrier) : Fintype A := A.fintype

/-- Decidable equality on a finite set. -/
@[reducible] instance finiteCarrierDecidableEq (A : FiniteCarrier) : DecidableEq A := A.decidableEq

/-- The normalized Hamming distance `d` on `Sym(A)`: the share of the points of `A` at which two
permutations differ. -/
noncomputable def hammingDist (A : FiniteCarrier) (p q : Equiv.Perm A) : ℝ :=
  ((Finset.univ.filter fun a : A => p a ≠ q a).card : ℝ) / Fintype.card A

/-- Definition 2.1(1): a map `φ : G → Sym(A)` is *unital* if `φ(1) = 1`. -/
def IsUnital {G : Type} [Group G] {A : FiniteCarrier} (φ : G → Equiv.Perm A) : Prop :=
  φ 1 = 1

/-- Definition 2.1(2): for a finite `F ⊆ G` and `ε > 0`, the map `φ` is *`(F, ε)`-multiplicative* if
`d(φ(gh), φ(g)φ(h)) < ε` for all `g, h ∈ F`. -/
def IsMultiplicative {G : Type} [Group G] {A : FiniteCarrier} (φ : G → Equiv.Perm A)
    (F : Finset G) (ε : ℝ) : Prop :=
  ∀ g ∈ F, ∀ h ∈ F, hammingDist A (φ (g * h)) (φ g * φ h) < ε

/-- Definition 2.1(3): for finite `F ⊆ G`, `E ⊆ X` and `ε > 0`, the map `φ` is an
*`(F, E, ε)`-orbit approximation* of `α` if there are a finite set `B`, a subset `S ⊆ A` with
`|S| > (1 - ε)|A|` and for each `s ∈ S` an injective map `π_s : E → B`, such that
`π_{φ(g)s}(x) = π_s(α(g⁻¹)x)` for all `s ∈ S`, `g ∈ F`, `x ∈ E`, whenever `φ(g)s ∈ S` and
`α(g⁻¹)x ∈ E`. Here `π s` is given for every `s : A`, and nothing is asked of it when `s ∉ S`. -/
def IsOrbitApproximation {G X : Type} [Group G] (α : G →* Equiv.Perm X)
    {A : FiniteCarrier} (φ : G → Equiv.Perm A) (F : Finset G) (E : Finset X) (ε : ℝ) : Prop :=
  ∃ (B : Type) (_ : Finite B) (S : Finset A) (π : A → E → B),
    (1 - ε) * (Fintype.card A : ℝ) < (S.card : ℝ) ∧
    (∀ s ∈ S, Function.Injective (π s)) ∧
    ∀ s ∈ S, ∀ g ∈ F, ∀ (x : X) (hx : x ∈ E), φ g s ∈ S → ∀ (hgx : α g⁻¹ x ∈ E),
      π (φ g s) ⟨x, hx⟩ = π s ⟨α g⁻¹ x, hgx⟩

/-- Definition 2.1(4): the group `G` is *sofic* if for all finite `F ⊆ G` and `ε > 0` there are a
finite set `A` and a unital, `(F, ε)`-multiplicative map `φ : G → Sym(A)` with
`d(1, φ(g)) > 1 - ε` for all `g ∈ F \ {1}`. -/
def IsSoficGroup (G : Type) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (A : FiniteCarrier) (φ : G → Equiv.Perm A),
      IsUnital φ ∧ IsMultiplicative φ F ε ∧ ∀ g ∈ F, g ≠ 1 → 1 - ε < hammingDist A 1 (φ g)

/-- Definition 2.1(5): the action `α : G ↷ X` is *sofic* if for all finite `F ⊆ G`, `E ⊆ X` and
`ε > 0` there are a finite set `A` and a map `φ : G → Sym(A)` which is unital,
`(F, ε)`-multiplicative and an `(F, E, ε)`-orbit approximation of `α`. -/
def IsSoficAction {G X : Type} [Group G] (α : G →* Equiv.Perm X) : Prop :=
  ∀ (F : Finset G) (E : Finset X) (ε : ℝ), 0 < ε →
    ∃ (A : FiniteCarrier) (φ : G → Equiv.Perm A),
      IsUnital φ ∧ IsMultiplicative φ F ε ∧ IsOrbitApproximation α φ F E ε

/-- Question 4.2: the actions `α_i : G_i ↷ X` *commute with each other* if `α_i(g)` and `α_j(h)`
commute for all `i ≠ j`, `g ∈ G_i` and `h ∈ G_j`. -/
def ActionsCommute {ι : Type} {G : ι → Type} [∀ i, Group (G i)] {X : Type}
    (α : ∀ i, G i →* Equiv.Perm X) : Prop :=
  Pairwise fun i j => ∀ (g : G i) (h : G j), Commute (α i g) (α j h)

/-- Question 4.2: the action of the direct sum to which commuting actions `α_i : G_i ↷ X` give rise.
Over a finite index set the direct sum is the product, and `(g_i)_i` acts as the product of the
commuting permutations `α_i(g_i)`. -/
noncomputable def combinedAction {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
    {X : Type} (α : ∀ i, G i →* Equiv.Perm X) (hcomm : ActionsCommute α) :
    (∀ i, G i) →* Equiv.Perm X :=
  MonoidHom.noncommPiCoprod α hcomm

/-- The case of two groups, to which the authors reduce Question 4.2: commuting actions
`α₁ : G₁ ↷ X` and `α₂ : G₂ ↷ X` give the action `(g, h) ↦ α₁(g) α₂(h)` of `G₁ × G₂`. -/
def combinedActionPair {G₁ G₂ X : Type} [Group G₁] [Group G₂]
    (α₁ : G₁ →* Equiv.Perm X) (α₂ : G₂ →* Equiv.Perm X)
    (hcomm : ∀ (g : G₁) (h : G₂), Commute (α₁ g) (α₂ h)) : G₁ × G₂ →* Equiv.Perm X :=
  α₁.noncommCoprod α₂ hcomm

-- END SHARED BLOCK

end GkpCommuting
