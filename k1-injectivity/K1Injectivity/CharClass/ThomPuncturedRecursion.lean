/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.ThomPuncturedCover
public import K1Injectivity.Singular.CohomologyCupProduct

/-! # The punctured-product recursion `H^k(N ∖ z; F₂) = 0` for `k ≥ dim N` -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits TopologicalSpace
open K1Injectivity.Singular

/-- `IsZero` transports along a linear equivalence. -/
theorem thomIsZero_of_linearEquiv {R : Type} [Ring R] {M N : ModuleCat.{0} R}
    (e : M ≃ₗ[R] N) (h : IsZero N) : IsZero M := by
  have : Subsingleton N := ModuleCat.subsingleton_of_isZero h
  have : Subsingleton M := ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩
  exact ModuleCat.isZero_of_subsingleton M

/-- The four facts about mod-2 singular cohomology that the punctured-product
recursion consumes. The Künneth input is *not* here: it is `KunnethFactor`, taken one
factor at a time (see its docstring for why fully general Künneth is unreachable). -/
structure CohomologyToolkit : Prop where
  /-- **Mayer–Vietoris, vanishing form** (need (A1)).  For a two-element open cover of
  `Z`, vanishing of `H^m` on the intersection and of `H^{m+1}` on the two pieces forces
  `H^{m+1}(Z) = 0`. -/
  mv : ∀ (Z : Type) [TopologicalSpace Z] (U V : Opens Z), U ⊔ V = ⊤ → ∀ m : ℕ,
    IsZero (cohomologyZMod2 (TopCat.of ↥(U ⊓ V)) m) →
    IsZero (cohomologyZMod2 (TopCat.of ↥U) (m + 1)) →
    IsZero (cohomologyZMod2 (TopCat.of ↥V) (m + 1)) →
    IsZero (cohomologyZMod2 (TopCat.of Z) (m + 1))
  /-- **Homeomorphism invariance** (need (A3)), in transport form. -/
  homeo : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B], (A ≃ₜ B) → ∀ n : ℕ,
    IsZero (cohomologyZMod2 (TopCat.of B) n) → IsZero (cohomologyZMod2 (TopCat.of A) n)
  /-- **Homotopy-equivalence invariance** (need (A4)), in transport form.  Used for the
  base case `CP(d+1) ∖ pt ≃ CP(d)`. -/
  homotopy : ∀ (A B : Type) [TopologicalSpace A] [TopologicalSpace B],
    ContinuousMap.HomotopyEquiv A B → ∀ n : ℕ,
    IsZero (cohomologyZMod2 (TopCat.of B) n) → IsZero (cohomologyZMod2 (TopCat.of A) n)
  /-- **Contractible spaces have no positive-degree cohomology** (need (A5)).  Used for the
  base case `S^n ∖ pt ≃ pt`. -/
  contractible : ∀ (A : Type) [TopologicalSpace A], ContractibleSpace A → ∀ n : ℕ, 0 < n →
    IsZero (cohomologyZMod2 (TopCat.of A) n)

/-- **Künneth vanishing for one fixed second factor `Y`.**

So the recursion asks for exactly that, one factor at a
time, and never for a product of two general spaces.

Arranging `N` as a **left-nested** product `(((S¹ × S⁵) × CP(d₁)) × CP(d₂)) × ⋯` makes
every second factor either a sphere, a `CP(d)`, a punctured sphere (contractible, and
then `kunnethFactor_of_prodEquiv` applies with no Künneth at all) or a punctured
`CP(d)` (homotopy equivalent to `CP(d−1)`, so again a `CP`). -/
structure KunnethFactor (Y : Type) [TopologicalSpace Y] (q : ℕ) : Prop where
  /-- Cohomology of `A × Y` vanishes above `p + q` whenever that of `A` vanishes above
  `p`. -/
  prod : ∀ (A : Type) [TopologicalSpace A] (p : ℕ),
    (∀ a, p < a → IsZero (cohomologyZMod2 (TopCat.of A) a)) →
    ∀ k, p + q < k → IsZero (cohomologyZMod2 (TopCat.of (A × Y)) k)

/-- A Künneth factor of dimension `q` is one of any larger dimension. -/
theorem KunnethFactor.mono {Y : Type} [TopologicalSpace Y] {q q' : ℕ}
    (h : KunnethFactor Y q) (hq : q ≤ q') : KunnethFactor Y q' :=
  ⟨fun A _ p hA k hk => h.prod A p hA k (by omega)⟩

/-- **A cohomologically invisible factor is a Künneth factor.** This is what covers the punctured
spheres, where no Künneth theorem is needed at all. -/
theorem kunnethFactor_of_prodEquiv (Y : Type) [TopologicalSpace Y]
    (e : ∀ (A : Type) [TopologicalSpace A] (n : ℕ),
      cohomologyZMod2 (TopCat.of A) n ≃ₗ[ZMod 2] cohomologyZMod2 (TopCat.of (A × Y)) n) :
    KunnethFactor Y 0 :=
  ⟨fun A _ p hA k hk => thomIsZero_of_linearEquiv (e A k).symm (hA k (by omega))⟩

/-- **Top-punctured acyclicity.**  `Z` has formal dimension `d ≥ 1`, its mod-2
cohomology vanishes strictly above `d`, and the mod-2 cohomology of the complement of
the distinguished point `z` vanishes from `d` on.

Spheres `S^n` (`n ≥ 1`, `d = n`) and complex projective spaces `CP(d')` (`d' ≥ 1`,
`d = 2d'`) satisfy this; `PuncturedAcyclic.prod` propagates it through products. -/
structure PuncturedAcyclic (Z : Type) [TopologicalSpace Z] (d : ℕ) (z : Z) : Prop where
  /-- The formal dimension is positive.  (A point would break the recursion: `pt ∖ pt`
  is empty, but `H^0(pt) ≠ 0`, and the Künneth bookkeeping below subtracts one.) -/
  pos : 0 < d
  /-- Cohomology vanishes above the formal dimension. -/
  vanish : ∀ k, d < k → IsZero (cohomologyZMod2 (TopCat.of Z) k)
  /-- Cohomology of the punctured space vanishes from the formal dimension on. -/
  puncturedVanish : ∀ k, d ≤ k →
    IsZero (cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set Z)) k)

/-- **Base case, contractible puncture.**  A space of positive formal dimension `d` whose
cohomology vanishes above `d` and whose puncture is contractible is top-punctured acyclic. -/
theorem puncturedAcyclic_of_contractible (T : CohomologyToolkit)
    {Z : Type} [TopologicalSpace Z] {d : ℕ} (hd : 0 < d) {z : Z}
    (hvanish : ∀ k, d < k → IsZero (cohomologyZMod2 (TopCat.of Z) k))
    (hcontr : ContractibleSpace ↥({z}ᶜ : Set Z)) :
    PuncturedAcyclic Z d z :=
  ⟨hd, hvanish, fun _ hk => T.contractible _ hcontr _ (lt_of_lt_of_le hd hk)⟩

/-- **Base case, puncture homotopy equivalent to a smaller space.**  This is the projective
case: `CP(d') ∖ pt ≃ CP(d'−1)`, whose cohomology vanishes above `2d' − 2 < 2d'`.

`hdW : dW < d` is where "puncturing drops the dimension" enters. -/
theorem puncturedAcyclic_of_homotopyEquiv (T : CohomologyToolkit)
    {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {d dW : ℕ} (hd : 0 < d) {z : Z}
    (hvanish : ∀ k, d < k → IsZero (cohomologyZMod2 (TopCat.of Z) k))
    (e : ContinuousMap.HomotopyEquiv ↥({z}ᶜ : Set Z) W)
    (hW : ∀ k, dW < k → IsZero (cohomologyZMod2 (TopCat.of W) k))
    (hdW : dW < d) :
    PuncturedAcyclic Z d z :=
  ⟨hd, hvanish, fun k hk => T.homotopy _ _ e k (hW k (lt_of_lt_of_le hdW hk))⟩

namespace PuncturedAcyclic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The punctured-product recursion.**  If `X` and `Y` are top-punctured acyclic of
dimensions `dX` and `dY`, so is `X × Y`, of dimension `dX + dY`, punctured at
`(x₀, y₀)`.

The `vanish` half is Künneth.

* the intersection is `(X ∖ x₀) × (Y ∖ y₀)`, whose cohomology vanishes above
  `(dX − 1) + (dY − 1) = dX + dY − 2 ≤ m − 1`, in particular in degree `m`;
* the left piece is `(X ∖ x₀) × Y`, whose cohomology vanishes above
  `(dX − 1) + dY = dX + dY − 1 ≤ m`, in particular in degree `m + 1`;
* the right piece is symmetric.

Note where positivity of `dX` and `dY` is used: it is exactly the `−1` in the first
Künneth exponent, i.e. the fact that puncturing drops the top degree. -/
theorem prod [T1Space X] [T1Space Y] (T : CohomologyToolkit)
    {dX dY : ℕ} {x₀ : X} {y₀ : Y}
    (kY : KunnethFactor Y dY) (kY' : KunnethFactor ↥({y₀}ᶜ : Set Y) (dY - 1))
    (hX : PuncturedAcyclic X dX x₀) (hY : PuncturedAcyclic Y dY y₀) :
    PuncturedAcyclic (X × Y) (dX + dY) (x₀, y₀) := by
  have hxpos := hX.pos
  have hypos := hY.pos
  refine ⟨by omega, fun k hk => kY.prod X dX hX.vanish k hk, ?_⟩
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  refine T.mv (puncturedProd x₀ y₀) (leftOpens x₀ y₀) (rightOpens x₀ y₀)
    (leftOpens_sup_rightOpens x₀ y₀) m ?_ ?_ ?_
  · refine T.homeo _ _ (interOpensHomeo x₀ y₀) m ?_
    refine kY'.prod _ (dX - 1) (fun a ha => hX.puncturedVanish a (by omega)) m (by omega)
  · refine T.homeo _ _ (leftOpensHomeo x₀ y₀) (m + 1) ?_
    refine kY.prod _ (dX - 1) (fun a ha => hX.puncturedVanish a (by omega)) (m + 1) (by omega)
  · refine T.homeo _ _ (rightOpensHomeo x₀ y₀) (m + 1) ?_
    refine kY'.prod X dX hX.vanish (m + 1) (by omega)

/-- The conclusion Step C consumes: the punctured space has no cohomology in the top
degree of the unpunctured one. -/
theorem isZero_punctured_top {Z : Type} [TopologicalSpace Z] {d : ℕ} {z : Z}
    (h : PuncturedAcyclic Z d z) :
    IsZero (cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set Z)) d) :=
  h.puncturedVanish d le_rfl

/-- The same, as a `Subsingleton` statement, which is the form in which
`ThomFieldTwo.surjective_of_exact_of_subsingleton` takes it. -/
theorem subsingleton_punctured_top {Z : Type} [TopologicalSpace Z] {d : ℕ} {z : Z}
    (h : PuncturedAcyclic Z d z) :
    Subsingleton (cohomologyZMod2 (TopCat.of ↥({z}ᶜ : Set Z)) d) :=
  ModuleCat.subsingleton_of_isZero h.isZero_punctured_top

end PuncturedAcyclic

end K1Injectivity.CharClass
