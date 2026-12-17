/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import K1Injectivity.CharClass.CohomologyBridge
public import K1Injectivity.CharClass.CohomologySphereZero
public import K1Injectivity.CharClass.ThomPuncturedRecursion
public import K1Injectivity.CharClass.ThomPuncturedSphere

/-! # Spheres and contractible spaces as Künneth factors -/

@[expose] public section

-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

namespace K1Injectivity.CharClass

open CategoryTheory Limits
open K1Injectivity.Singular

/-- **A sphere is a Künneth factor of its own dimension.** -/
theorem kunnethFactor_sphere (n : ℕ) : KunnethFactor (Sphere n) n :=
  ⟨fun A _ p hA k hk => isZero_cohomology_prod_sphere A p n hA k hk⟩

/-- **A contractible factor is a Künneth factor of dimension zero**: it contributes
nothing to the cohomology of a product, so no Künneth theorem is involved. -/
theorem kunnethFactor_of_contractible (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    KunnethFactor Y 0 :=
  kunnethFactor_of_prodEquiv Y (fun A _ n => cohProdContractible A Y n)

/-- **A punctured sphere is a Künneth factor of any dimension.**  This is the second
factor met by the recursion's `puncturedVanish` half when the right-hand factor of the
product is a sphere. -/
theorem kunnethFactor_sphere_compl {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : Metric.sphere (0 : E) 1) (q : ℕ) :
    KunnethFactor ↥({v}ᶜ : Set ↥(Metric.sphere (0 : E) 1)) q :=
  (kunnethFactor_of_contractible _).mono (Nat.zero_le q)

/-- **The sphere base case of the punctured-product recursion.**  Its puncture is
contractible by stereographic projection; the only remaining input is the vanishing of
the cohomology of the sphere above its dimension. -/
theorem puncturedAcyclic_sphere (T : CohomologyToolkit) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : 0 < n) (v : Metric.sphere (0 : E) 1)
    (hvanish : ∀ k, n < k →
      IsZero (cohomologyZMod2 (TopCat.of ↥(Metric.sphere (0 : E) 1)) k)) :
    PuncturedAcyclic ↥(Metric.sphere (0 : E) 1) n v :=
  puncturedAcyclic_of_contractible T hn hvanish (contractibleSpace_sphere_compl v)

end K1Injectivity.CharClass
