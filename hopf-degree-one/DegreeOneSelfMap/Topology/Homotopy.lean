/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.Chains
public import DegreeOneSelfMap.Topology.SubdivisionHomotopy
public import DegreeOneSelfMap.Topology.MayerVietoris

/-!
# Homotopy invariance and subspaces

Homotopy equivalences and homology, and the chains of a subspace.

Adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for 4.37;
shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

universe u

section

noncomputable section

open Metric

namespace DegreeOneSelfMap.Singular

/-- A concrete model of `S^n` as the unit sphere in `R^(n+1)`. -/
abbrev Sphere (n : ℕ) : Type :=
  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ))

/-- The concrete finite-dimensional unit sphere is compact. -/
noncomputable instance sphereCompactSpace (n : ℕ) : CompactSpace (Sphere n) :=
  isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

end DegreeOneSelfMap.Singular

end

end

section

noncomputable section

open CategoryTheory

namespace DegreeOneSelfMap.Singular

/-- `TopCat.sphere n` is homeomorphic to the raw subtype model `Sphere n`.
The homeomorphism is simply the universe-lift equivalence `Homeomorph.ulift`,
witnessing that the two models differ only by a `ULift` wrapper. -/
noncomputable def topCatSphereHomeomorph (n : ℕ) :
    (TopCat.sphere.{u} n : Type u) ≃ₜ Sphere n :=
  Homeomorph.ulift

/-- `TopCat.sphere n` is isomorphic, as an object of `TopCat`, to the raw subtype
model `Sphere n` packaged with `TopCat.of`.  This is the categorical packaging of
`topCatSphereHomeomorph` through `TopCat.isoOfHomeo`; like the homeomorphism it
carries no mathematical content beyond the universe-lifting `ULift` wrapper.

Use this to transport `TopCat`-phrased algebraic-topology constructions (e.g.
categorical (co)homology of `TopCat.sphere n`) onto the model `Sphere n`. -/
noncomputable def topCatSphereIso (n : ℕ) :
    TopCat.sphere.{0} n ≅ TopCat.of (Sphere n) :=
  TopCat.isoOfHomeo (topCatSphereHomeomorph n)

/-! ## Coercion simp lemmas

The homeomorphism `topCatSphereHomeomorph` and the categorical isomorphism
`topCatSphereIso` are both the universe-`ULift` wrapper, so their underlying maps
are `ULift.down` (forward) and `ULift.up` (backward).  These `rfl` lemmas expose
that to `simp`, letting downstream proofs evaluate the bridge maps on points. -/

/-- The forward homeomorphism `TopCat.sphere n → Sphere n` is `ULift.down`. -/
@[simp]
theorem topCatSphereHomeomorph_apply {n : ℕ} (x : (TopCat.sphere.{u} n : Type u)) :
    topCatSphereHomeomorph n x = x.down := rfl

/-- The inverse homeomorphism `Sphere n → TopCat.sphere n` is `ULift.up`. -/
@[simp]
theorem topCatSphereHomeomorph_symm_apply {n : ℕ} (y : Sphere n) :
    (topCatSphereHomeomorph n).symm y = (ULift.up y : (TopCat.sphere.{u} n : Type u)) :=
  rfl

/-- The `hom` component of `topCatSphereIso` acts by `ULift.down`. -/
@[simp]
theorem topCatSphereIso_hom_apply {n : ℕ} (x : (TopCat.sphere.{0} n : Type)) :
    (topCatSphereIso n).hom x = x.down := rfl

/-- The `inv` component of `topCatSphereIso` acts by `ULift.up`. -/
@[simp]
theorem topCatSphereIso_inv_apply {n : ℕ} (y : Sphere n) :
    (topCatSphereIso n).inv y = (ULift.up y : (TopCat.sphere.{0} n : Type)) := rfl

end DegreeOneSelfMap.Singular

end

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

/-- Every topological homotopy supplies a chain homotopy of the induced
integral singular-chain maps. -/
def SingularPrismOperator : Prop :=
  ∀ {X Y : TopCat.{0}} {f g : X ⟶ Y},
    ContinuousMap.Homotopy f.hom g.hom →
      Nonempty (Homotopy (singularChainℤ.map f) (singularChainℤ.map g))

/-- A prism operator implies homotopy invariance of integral singular homology. -/
theorem singularHomologyMap_eq_of_homotopy
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  obtain ⟨ch⟩ := prism H
  exact singularHomologyMap_eq_of_singularChainHomotopy ch n

/-- Homotopic maps induce equal homology maps, given a prism operator. -/
theorem singularHomologyMap_eq_of_homotopic
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (h : ContinuousMap.Homotopic f.hom g.hom) (n : ℕ) :
    (singularHomologyℤ n).map f = (singularHomologyℤ n).map g := by
  obtain ⟨H⟩ := h
  exact singularHomologyMap_eq_of_homotopy prism H n

/-- Continuous-map form of conditional homotopy invariance. -/
theorem singularHomologyMap_eq_of_homotopic_continuousMap
    (prism : SingularPrismOperator)
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f) =
      (singularHomologyℤ n).map (TopCat.ofHom g) :=
  singularHomologyMap_eq_of_homotopic prism h n

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

/-- The singular prism operator, from Mathlib. -/
theorem singularPrismOperator : SingularPrismOperator := by
  intro X Y f g H
  exact ⟨(show TopCat.Homotopy f g from H).singularChainComplexFunctorObjMap
    (ModuleCat.of ℤ ℤ)⟩

/-- Unconditional homotopy invariance for bundled continuous maps. -/
theorem map_singularHomologyℤ_eq_of_homotopic_continuousMap
    {X Y : TopCat.{0}} {f g : C(X, Y)}
    (h : ContinuousMap.Homotopic f g) (n : ℕ) :
    (singularHomologyℤ n).map (TopCat.ofHom f) =
      (singularHomologyℤ n).map (TopCat.ofHom g) :=
  singularHomologyMap_eq_of_homotopic_continuousMap singularPrismOperator h n

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

/-- Any two points of `Sphere 0` (the unit sphere in `ℝ¹`) are equal or
antipodal: the one-dimensional unit sphere is the two-point set `{±e}`. -/
theorem sphere_zero_eq_or_neg (x y : Sphere 0) : x = y ∨ x = -y := by
  have key : ∀ z : Sphere 0, (z : EuclideanSpace ℝ (Fin (0 + 1))) 0
      * (z : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 1 := by
    intro z
    have h : ‖(z : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have h2 := EuclideanSpace.real_norm_sq_eq (z : EuclideanSpace ℝ (Fin (0 + 1)))
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h] at h2
    linarith [h2, sq ((z : EuclideanSpace ℝ (Fin (0 + 1))) 0)]
  have hext : ∀ a b : EuclideanSpace ℝ (Fin (0 + 1)), a 0 = b 0 → a = b := by
    intro a b hab
    apply PiLp.ext
    intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hab
  rcases mul_self_eq_mul_self_iff.mp ((key x).trans (key y).symm) with h | h
  · exact Or.inl (Subtype.ext (hext _ _ h))
  · refine Or.inr (Subtype.ext (hext _ _ ?_))
    rw [coe_neg_sphere]
    exact h

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

noncomputable section

namespace DegreeOneSelfMap.Singular

/-! ## Top-homology abbreviations over `TopCat.sphere n` -/

/-- `Hₖ(Sⁿ; ℤ)`: the `k`-th integral singular homology of Mathlib's categorical
sphere object `TopCat.sphere n`. -/
noncomputable abbrev sphereHomologyℤ (k n : ℕ) : ModuleCat.{0} ℤ :=
  (singularHomologyℤ k).obj (TopCat.sphere.{0} n)

/-- The **top** homology `Hₙ(Sⁿ; ℤ)` — the group that should be `≅ ℤ` and that the
topological degree reads. -/
noncomputable abbrev sphereTopHomologyℤ (n : ℕ) : ModuleCat.{0} ℤ :=
  sphereHomologyℤ n n

/-! ## Model bridge: `TopCat.sphere n` vs. the raw `Sphere n` model -/

/-- **Model bridge on homology.** The integral singular homology of the
categorical sphere `TopCat.sphere n` is isomorphic to that of the raw
subtype model `Sphere n`, by applying the homology functor to the bridge
isomorphism `topCatSphereIso`. -/
noncomputable def sphereModelHomologyIso (k n : ℕ) :
    sphereHomologyℤ k n ≅ (singularHomologyℤ k).obj (TopCat.of (Sphere n)) :=
  (singularHomologyℤ k).mapIso (topCatSphereIso n)

/-! ## Genuine low-dimensional case: `n = 0`

`Sphere 0` is the unit sphere in `ℝ¹`, i.e. the two-point set `{±e}`. It is finite
(at most two points by `sphere_zero_eq_or_neg`), hence discrete and totally
disconnected; the bridge homeomorphism transports this to `TopCat.sphere 0`. -/

/-- `Sphere 0` is finite: every point equals a fixed `p` or its antipode `-p`
(`sphere_zero_eq_or_neg`), so it is the image of `Bool`. -/
instance instFiniteSphereZero : Finite (Sphere 0) := by
  have p : Sphere 0 := ⟨EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr ((PiLp.norm_single 2 (fun _ ↦ ℝ) _ _).trans norm_one)⟩
  apply Finite.of_surjective (fun b : Bool => cond b p (-p))
  intro y
  rcases sphere_zero_eq_or_neg y p with h | h
  · exact ⟨true, h.symm⟩
  · exact ⟨false, h.symm⟩

/-! ## Conditional isomorphism wrappers -/

/-- The **type of top-homology identifications** `Hₙ(Sⁿ; ℤ) ≅ ℤ` (over
`TopCat.sphere n`).  For `n ≥ 1` one is constructed at the end of the next files. -/
abbrev SphereTopHomologyIso (n : ℕ) : Type :=
  sphereTopHomologyℤ n ≅ ModuleCat.of ℤ ℤ

/-- Transport an identification `Hₙ(Sⁿ) ≅ ℤ` from the categorical
`TopCat.sphere n` model to the raw `Sphere n` model, through the homology model
bridge. -/
def modelIso_of_sphereTopHomologyIso {n : ℕ} (e : SphereTopHomologyIso n) :
    (singularHomologyℤ n).obj (TopCat.of (Sphere n)) ≅ ModuleCat.of ℤ ℤ :=
  (sphereModelHomologyIso n n).symm.trans e

end DegreeOneSelfMap.Singular

end

end

section

open CategoryTheory AlgebraicTopology

noncomputable section

namespace DegreeOneSelfMap.Singular

/-! ## A suspension tower -/

/-- A **suspension tower** for the integral top homology of spheres.

It bundles exactly the classical inductive data computing `Hₙ(Sⁿ; ℤ)`:

* `base : H₁(S¹; ℤ) ≅ ℤ`, the degenerate first instance, and
* `step n (h : 1 ≤ n) : Hₙ₊₁(Sⁿ⁺¹; ℤ) ≅ Hₙ(Sⁿ; ℤ)`, the top-degree suspension
  isomorphism.

From a term of this structure the whole family `SphereTopHomologyIso n` (`n ≥ 1`)
follows by induction. -/
structure SphereSuspensionTower where
  /-- The base identification `H₁(S¹; ℤ) ≅ ℤ`. -/
  base : SphereTopHomologyIso 1
  /-- The top-degree suspension isomorphism `Hₙ₊₁(Sⁿ⁺¹; ℤ) ≅ Hₙ(Sⁿ; ℤ)`,
  for every `n ≥ 1`. -/
  step : ∀ n : ℕ, 1 ≤ n → (sphereTopHomologyℤ (n + 1) ≅ sphereTopHomologyℤ n)

namespace SphereSuspensionTower

variable (T : SphereSuspensionTower)

/-- The shifted top-homology identification `Hₖ₊₁(Sᵏ⁺¹; ℤ) ≅ ℤ`, defined by
structural recursion on `k`: the base case `k = 0` is `T.base`, and each successor
composes the suspension isomorphism `T.step` with the identification one dimension
lower.  (`Nat.le_induction` only eliminates into `Prop`, so the data-valued family
is built on the shifted index instead.) -/
def isoSucc (k : ℕ) : SphereTopHomologyIso (k + 1) :=
  Nat.rec T.base (fun j ih => (T.step (j + 1) (by omega)) ≪≫ ih) k

/-- From a suspension tower, the top-homology identification `Hₙ(Sⁿ; ℤ) ≅ ℤ` for
every `n ≥ 1`. -/
def iso : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n
  | (k + 1), _ => T.isoSucc k

end SphereSuspensionTower

/-! ## Orientations in dimensions `n ≥ 1` -/

/-- A **positive sphere orientation**: a choice of top-homology identification
`Hₙ(Sⁿ; ℤ) ≅ ℤ` in every dimension `n ≥ 1`.

The dimension `n = 0` is left out, because `H₀(S⁰; ℤ)` is not isomorphic to `ℤ`. -/
structure SphereOrientationPos where
  /-- The identification `Hₙ(Sⁿ; ℤ) ≅ ℤ` in each dimension `n ≥ 1`. -/
  iso : ∀ n : ℕ, 1 ≤ n → SphereTopHomologyIso n

/-- A suspension tower yields a positive orientation. -/
def SphereSuspensionTower.orientation (T : SphereSuspensionTower) :
    SphereOrientationPos :=
  ⟨T.iso⟩

@[simp]
theorem SphereSuspensionTower.orientation_iso (T : SphereSuspensionTower)
    (n : ℕ) (hn : 1 ≤ n) : T.orientation.iso n hn = T.iso n hn := rfl

end DegreeOneSelfMap.Singular

end

end

section

open CategoryTheory AlgebraicTopology Limits

noncomputable section

namespace DegreeOneSelfMap.Singular

/-! ## Homology isomorphism from a homotopy equivalence of spaces -/

/-- **Homology iso from a homotopy equivalence.** A homotopy equivalence
`e : X ≃ₕ Y` of topological spaces induces an isomorphism on the `k`-th integral
singular homology, by homotopy invariance.  The two
maps are the homologies of `e.toFun` and `e.invFun`; the round-trip identities
hold because `e.invFun ∘ e.toFun` (resp. `e.toFun ∘ e.invFun`) is homotopic to the
identity. -/
noncomputable def singularHomologyℤ_isoOfHomotopyEquivSpace (k : ℕ)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    (singularHomologyℤ k).obj (TopCat.of X) ≅ (singularHomologyℤ k).obj (TopCat.of Y) where
  hom := (singularHomologyℤ k).map (TopCat.ofHom e.toFun)
  inv := (singularHomologyℤ k).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← singularHomologyℤ_map_comp]
    have key := map_singularHomologyℤ_eq_of_homotopic_continuousMap
      (X := TopCat.of X) (Y := TopCat.of X)
      (f := e.invFun.comp e.toFun) (g := ContinuousMap.id X) e.left_inv k
    have h : TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun
        = TopCat.ofHom (e.invFun.comp e.toFun) := rfl
    rw [h, key]
    exact (singularHomologyℤ k).map_id (TopCat.of X)
  inv_hom_id := by
    rw [← singularHomologyℤ_map_comp]
    have key := map_singularHomologyℤ_eq_of_homotopic_continuousMap
      (X := TopCat.of Y) (Y := TopCat.of Y)
      (f := e.toFun.comp e.invFun) (g := ContinuousMap.id Y) e.right_inv k
    have h : TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun
        = TopCat.ofHom (e.toFun.comp e.invFun) := rfl
    rw [h, key]
    exact (singularHomologyℤ k).map_id (TopCat.of Y)

/-! ## Contractible spaces have vanishing positive homology -/

/-- **Vanishing of positive homology for contractible spaces.** If `X` is
contractible and `k ≥ 1`, then `Hₖ(X; ℤ) = 0`.  Indeed `X` is homotopy equivalent
to a point (`ContractibleSpace.hequiv_unit`), and the higher homology of a point
vanishes (it is totally disconnected). -/
theorem isZero_singularHomologyℤ_of_contractibleSpace (k : ℕ) (hk : 1 ≤ k)
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero ((singularHomologyℤ k).obj (TopCat.of X)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  apply IsZero.of_iso _ (singularHomologyℤ_isoOfHomotopyEquivSpace k e)
  exact isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.of Unit) (by omega)

end DegreeOneSelfMap.Singular

end

end

section

open CategoryTheory AlgebraicTopology Limits

noncomputable section
namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The inclusion of a subspace `S ⊆ X` as a morphism of topological spaces. -/
def sInclusion (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

@[simp] theorem sInclusion_hom_apply (S : Set X) (x : S) :
    (ConcreteCategory.hom (sInclusion S)) x = (x : X) := rfl

/-
Pushing a simplex of the subspace forward along the inclusion lands a simplex
subordinate to `S`.
-/
theorem isSubordinate_pushSimplex_sInclusion (S : Set X) (n : ℕ)
    (τ : singularSimplices (TopCat.of S) n) :
    IsSubordinate S (pushSimplex (sInclusion S) n τ) := by
  show Set.range (singularSimplexAsContinuousMap X n (pushSimplex (sInclusion S) n τ)) ⊆ S
  rw [pushSimplex_continuousMap]
  rintro _ ⟨x, rfl⟩
  exact Subtype.property (singularSimplexAsContinuousMap (TopCat.of S) n τ x : S)

/-
The pushforward of simplices along the inclusion is injective.
-/
theorem pushSimplex_sInclusion_injective (S : Set X) (n : ℕ) :
    Function.Injective (pushSimplex (sInclusion S) n) := by
  intro τ₁ τ₂ h
  have h1 := congrArg (singularSimplexAsContinuousMap X n) h
  rw [pushSimplex_continuousMap, pushSimplex_continuousMap] at h1
  apply singularSimplices_ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (congrArg (fun g : C(Delta n, X) ↦ g x) h1)

/-
Every simplex of `X` subordinate to `S` is the pushforward of a (unique)
simplex of the subspace `S`.
-/
theorem exists_pushSimplex_of_subordinate (S : Set X) (n : ℕ)
    {σ : singularSimplices X n} (hσ : IsSubordinate S σ) :
    ∃ τ, pushSimplex (sInclusion S) n τ = σ := by
  have h_range : Set.range (singularSimplexAsContinuousMap X n σ) ⊆ S := hσ
  let g : C(Delta n, S) :=
    ⟨fun x ↦ ⟨singularSimplexAsContinuousMap X n σ x, h_range (Set.mem_range_self x)⟩,
      (singularSimplexAsContinuousMap X n σ).continuous.subtype_mk _⟩
  refine ⟨continuousMapAsSingularSimplex (TopCat.of S) n g, singularSimplices_ext ?_⟩
  rw [pushSimplex_continuousMap, asContinuousMap_asSimplex]
  exact ContinuousMap.ext fun _ ↦ rfl

/-
The chain map induced by the inclusion sends any chain of the subspace into
the subordinate-chain submodule.
-/
theorem singularChainMap_sInclusion_mem (S : Set X) (n : ℕ)
    (c : singularChainGroup R (TopCat.of S) n) :
    (singularChainMap R (sInclusion S) n).hom c ∈ subChainSubmodule R X S n := by
  have hle : Submodule.span R (Set.range (chainGenerator R (TopCat.of S) n))
      ≤ Submodule.comap (singularChainMap R (sInclusion S) n).hom (subChainSubmodule R X S n) := by
    rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, singularChainMap_generator]
    exact chainGenerator_mem_subChainSubmodule (isSubordinate_pushSimplex_sInclusion S n τ)
  rw [chainGenerator_span_top] at hle
  exact hle (Submodule.mem_top : c ∈ (⊤ : Submodule R (singularChainGroup R (TopCat.of S) n)))

/-
The inclusion-induced chain map, corestricted to the subordinate-chain
complex of `S`.
-/
def subChainCorestrict (R : Type) [CommRing R] (X : TopCat.{0}) (S : Set X) :
    ((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj (TopCat.of S) ⟶
      subChainComplex R X S where
  f n := ModuleCat.ofHom
    (LinearMap.codRestrict (subChainSubmodule R X S n)
      (singularChainMap R (sInclusion S) n).hom (singularChainMap_sInclusion_mem S n))
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    subst hij'
    rw [subChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact singularChainMap_boundary_apply R (sInclusion S) j c

/-- A reindexing of simplices `g` induces, via the coproduct universal property, a
linear map on chain groups; it sends a basis generator `[σ]` to `[g σ]`. -/
noncomputable def reindexChainMap (R : Type) [CommRing R] {Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) :
    singularChainGroup R Y n ⟶ singularChainGroup R X n :=
  Limits.Sigma.desc (fun s => Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s))

@[simp] theorem reindexChainMap_generator {Y : TopCat.{0}} (n : ℕ)
    (g : singularSimplices Y n → singularSimplices X n) (σ : singularSimplices Y n) :
    (reindexChainMap R n g).hom (chainGenerator R Y n σ) = chainGenerator R X n (g σ) := by
  have h :
      Limits.Sigma.ι (fun _ : singularSimplices Y n => ModuleCat.of R R) σ ≫
          Limits.Sigma.desc (fun s =>
            Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s)) =
        Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g σ) :=
    Limits.Sigma.ι_comp_desc _ _
  have h1 := congrArg
    (fun f : ModuleCat.of R R ⟶ singularChainGroup R X n => f.hom (1 : R)) h
  change
    (ModuleCat.Hom.hom
      (Limits.Sigma.ι (fun _ : singularSimplices Y n => ModuleCat.of R R) σ ≫
        Limits.Sigma.desc (fun s =>
          Limits.Sigma.ι (fun _ : singularSimplices X n => ModuleCat.of R R) (g s)))) 1 = _
  exact h1

/-
If `g` is a set-level left inverse of `pushSimplex f n`, then `reindexChainMap R n g`
is a left inverse of `singularChainMap R f n` at the level of chain groups.
-/
theorem reindexChainMap_comp_singularChainMap {Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (g : singularSimplices Y n → singularSimplices X n)
    (hg : Function.LeftInverse g (pushSimplex f n)) :
    singularChainMap R f n ≫ reindexChainMap R n g = 𝟙 _ := by
  refine Limits.Sigma.hom_ext (f := fun _ : singularSimplices X n ↦ ModuleCat.of R R) _ _
    fun σ ↦ ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  show (reindexChainMap R n g).hom ((singularChainMap R f n).hom (chainGenerator R X n σ))
    = chainGenerator R X n σ
  rw [singularChainMap_generator, reindexChainMap_generator, hg σ]

/-
The free-module chain map induced by an injective reindexing of simplices is
injective.  A left inverse is built from any set-level retraction of the index
map.
-/
theorem singularChainMap_injective_of_pushSimplex_injective {Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) (hf : Function.Injective (pushSimplex f n)) :
    Function.Injective (singularChainMap R f n).hom := by
  by_cases h : Nonempty (singularSimplices X n)
  · have h1 := reindexChainMap_comp_singularChainMap (R := R) f n
      (Function.invFun (pushSimplex f n)) (Function.leftInverse_invFun hf)
    have h2 : Function.LeftInverse (reindexChainMap R n (Function.invFun (pushSimplex f n))).hom
        (singularChainMap R f n).hom := fun x ↦
      congrArg (fun φ : singularChainGroup R X n ⟶ singularChainGroup R X n ↦ φ.hom x) h1
    exact h2.injective
  · -- Since there are no simplices, the chain group is zero.
    have : IsEmpty (singularSimplices X n) := not_nonempty_iff.mp h
    have h0 : ∀ x : singularChainGroup R X n, x = 0 := by
      intro x
      have hx : x ∈ Submodule.span R (Set.range (chainGenerator R X n)) := by
        rw [chainGenerator_span_top]
        exact Submodule.mem_top
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hx
      exact hx
    intro x y _
    exact (h0 x).trans (h0 y).symm

/-
Each degree of the corestricted chain map is bijective.
-/
theorem subChainCorestrict_bijective (S : Set X) (n : ℕ) :
    Function.Bijective ((subChainCorestrict R X S).f n).hom := by
  constructor
  · intro x y hxy
    apply singularChainMap_injective_of_pushSimplex_injective
      (f := sInclusion S) n (pushSimplex_sInclusion_injective S n)
    exact congrArg (fun z : subChainSubmodule R X S n ↦ (z : singularChainGroup R X n)) hxy
  · have hle : subChainSubmodule R X S n
        ≤ LinearMap.range (singularChainMap R (sInclusion S) n).hom := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨τ, hτ⟩ := exists_pushSimplex_of_subordinate S n hσ
      refine SetLike.mem_coe.mpr (LinearMap.mem_range.mpr ⟨chainGenerator R (TopCat.of S) n τ, ?_⟩)
      rw [singularChainMap_generator, hτ]
    intro (x : subChainSubmodule R X S n)
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle x.2)
    exact ⟨y, Subtype.ext hy⟩

instance subChainCorestrict_component_isIso (S : Set X) (n : ℕ) :
    IsIso ((subChainCorestrict R X S).f n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (subChainCorestrict_bijective S n)

instance subChainCorestrict_isIso (S : Set X) :
    IsIso (subChainCorestrict R X S) :=
  HomologicalComplex.Hom.isIso_of_components _

/-- **The bridge on homology.** The subordinate-chain homology of `S ⊆ X` is
isomorphic to the singular homology of the subspace `S`. -/
def subspaceHomologyIso (S : Set X) (n : ℕ) :
    (subChainComplex R X S).homology n ≅
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj
        (ModuleCat.of R R)).obj (TopCat.of S)).homology n :=
  ((HomologicalComplex.homologyFunctor _ _ n).mapIso (asIso (subChainCorestrict R X S))).symm

/-- **Integral bridge on homology.** The subordinate-chain homology of `S ⊆ X` is
isomorphic to `Hₙ(S; ℤ)`, the integral singular homology of the subspace. -/
def subspaceHomologyIsoℤ (X : TopCat.{0}) (S : Set X) (n : ℕ) :
    (subChainComplex ℤ X S).homology n ≅ (singularHomologyℤ n).obj (TopCat.of S) :=
  subspaceHomologyIso S n

/-- **Vanishing for contractible subspaces.** If `S ⊆ X` is contractible and
`n ≥ 1`, then the subordinate-chain homology vanishes. -/
theorem isZero_subChainComplex_homology_of_contractible
    (X : TopCat.{0}) (S : Set X) [ContractibleSpace S] (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((subChainComplex ℤ X S).homology n) :=
  IsZero.of_iso (isZero_singularHomologyℤ_of_contractibleSpace n hn S)
    (subspaceHomologyIsoℤ X S n)

end DegreeOneSelfMap.Singular

end

end
