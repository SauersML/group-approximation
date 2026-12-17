/-
Adapted from https://github.com/akopjan/HamSandwich (Apache License 2.0). Its files have no
copyright line. Copyright (c) 2026 Sauers for the changes, which are named below.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import DegreeOneSelfMap.Topology.SmallSimplices

/-!
# Small chains have the same homology

The inclusion of the chains that are small for an open cover induces isomorphisms on homology.

Adapted from `akopjan/HamSandwich` (Apache License 2.0, written for Lean 4.28), commit
`76202dbbb6610ffcebbccfbf7a56f833a4c2a376`. Changed first for Lean and Mathlib 4.32 and then for
4.37; shortened to what is used here, renamed and merged.
-/

@[expose] public section

set_option autoImplicit false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false
-- Several terms are compared after unfolding the complexes of chains.
set_option backward.isDefEq.respectTransparency.types false

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The induced map on degree-`n` homology of a chain map, packaged as a
function on the underlying homology modules. -/
noncomputable def homologyMapInDegree {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (n : ℕ) : K.homology n → L.homology n :=
  ⇑(HomologicalComplex.homologyMap f n).hom

theorem homologyMapInDegree_apply {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ L) (n : ℕ) (x : K.homology n) :
    homologyMapInDegree f n x = (HomologicalComplex.homologyMap f n).hom x :=
  rfl

/-- Every degree-`n` homology class of a `ModuleCat`-valued chain complex is the
image of a cycle under the homology projection `homologyπ`. -/
theorem homologyπ_surjective (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Function.Surjective (K.homologyπ n).hom := by
  rw [← ModuleCat.epi_iff_surjective]
  infer_instance

/-- **The inclusion of small chains is surjective on homology** in every degree. -/
theorem smallChainsInclusion_surjective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Surjective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by
  intro y
  -- Lift `y` to a cycle `z` in the full singular complex.
  obtain ⟨z, hz⟩ := homologyπ_surjective (singularChainComplex R X) n y
  -- The underlying singular chain of `z`, and its cycle condition `∂c = 0`.
  set c := ((singularChainComplex R X).iCycles n).hom z with hcdef
  have hcyc : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom c = 0 := by
    have h := HomologicalComplex.iCycles_d (singularChainComplex R X) n
      ((ComplexShape.down ℕ).next n)
    have h2 := congrArg (fun m => m.hom z) h
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h2
    exact h2
  -- Choose `N` such that `sdᴺ c` is a small chain.
  obtain ⟨N, hN⟩ := exists_iteratedSubdivision_chain_mem_smallChains 𝒰 R n c
  -- The small chain `cS = sdᴺ c`, as an element of the small-chain submodule.
  set cS : smallChainSubmodule R X 𝒰 n :=
    ⟨barycentricSubdivisionIterLinearMap R X N n c, hN⟩ with hcS
  -- `cS` is a cycle in the small complex.
  have hcond : (ConcreteCategory.hom ((forget₂ (ModuleCat.{0} R) Ab).map
      ((smallChainComplex R X 𝒰).d n ((ComplexShape.down ℕ).next n)))) cS = 0 := by
    show ((smallChainComplex R X 𝒰).d n ((ComplexShape.down ℕ).next n)).hom cS = 0
    have hinj : Function.Injective
        ((smallChainsInclusion R X 𝒰).f ((ComplexShape.down ℕ).next n)).hom := by
      intro a b hab
      apply Subtype.ext
      rw [smallChainsInclusion_f_apply, smallChainsInclusion_f_apply] at hab
      exact hab
    apply hinj
    rw [map_zero]
    have hcomm := (smallChainsInclusion R X 𝒰).comm n ((ComplexShape.down ℕ).next n)
    have hcomm2 := congrArg (fun m => m.hom cS) hcomm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcomm2
    rw [← hcomm2]
    have hiota : ((smallChainsInclusion R X 𝒰).f n).hom cS
        = barycentricSubdivisionIterLinearMap R X N n c := by
      rw [smallChainsInclusion_f_apply]
    rw [hiota]
    -- `(∂ ∘ sdᴺ) c = (sdᴺ ∘ ∂) c = sdᴺ 0 = 0`.
    have hsdc : barycentricSubdivisionIterLinearMap R X N n c
        = ((barycentricSubdivisionIterChainMap R X N).f n).hom c := rfl
    rw [hsdc]
    have hsd := (barycentricSubdivisionIterChainMap R X N).comm n
      ((ComplexShape.down ℕ).next n)
    have hsd2 := congrArg (fun m => m.hom c) hsd
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hsd2
    rw [hsd2, hcyc, map_zero]
  -- The small cycle.
  set zSmall := (smallChainComplex R X 𝒰).cyclesMk cS ((ComplexShape.down ℕ).next n) rfl hcond
    with hzSmall
  refine ⟨((smallChainComplex R X 𝒰).homologyπ n).hom zSmall, ?_⟩
  rw [homologyMapInDegree_apply]
  -- Naturality of `homologyπ` for the inclusion.
  have hnat := HomologicalComplex.homologyπ_naturality (smallChainsInclusion R X 𝒰) n
  have hnat2 := congrArg (fun m => m.hom zSmall) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat2
  rw [hnat2]
  -- The image cycle `cyclesMap ι zSmall` equals `cyclesMap sdᴺ z` (both have
  -- underlying chain `sdᴺ c`); use that `iCycles` is mono (injective).
  have hcyceq : (HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom zSmall
      = (HomologicalComplex.cyclesMap (barycentricSubdivisionIterChainMap R X N) n).hom z := by
    apply (ModuleCat.mono_iff_injective ((singularChainComplex R X).iCycles n)).mp inferInstance
    have hL := HomologicalComplex.cyclesMap_i (smallChainsInclusion R X 𝒰) n
    have hL2 := congrArg (fun m => m.hom zSmall) hL
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hL2
    have hR := HomologicalComplex.cyclesMap_i (barycentricSubdivisionIterChainMap R X N) n
    have hR2 := congrArg (fun m => m.hom z) hR
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hR2
    rw [hL2, hR2]
    have hik : ((smallChainComplex R X 𝒰).iCycles n).hom zSmall = cS := by
      have := HomologicalComplex.i_cyclesMk (smallChainComplex R X 𝒰) cS
        ((ComplexShape.down ℕ).next n) rfl hcond
      exact this
    rw [hik, smallChainsInclusion_f_apply]
    rfl
  rw [hcyceq]
  -- Naturality of `homologyπ` for `sdᴺ`, then `sdᴺ = id` on homology.
  have hnatsd := HomologicalComplex.homologyπ_naturality
    (barycentricSubdivisionIterChainMap R X N) n
  have hnatsd2 := congrArg (fun m => m.hom z) hnatsd
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnatsd2
  rw [← hnatsd2, hz, barycentricSubdivisionIter_induces_identity_on_homology]
  simp

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-! ## 1. Kernel/cokernel presentation of homology -/

/-- **Cokernel presentation, forward direction.**  In a `ModuleCat`-valued chain
complex, a cycle `W` whose homology class `homologyπ W` vanishes is the boundary
of some chain: there is `b` with `∂ b = iCycles W`. -/
theorem exists_d_eq_iCycles_of_homologyπ_zero
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (W : K.cycles n)
    (h : (K.homologyπ n).hom W = 0) :
    ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = (K.iCycles n).hom W := by
  -- `homologyπ` is the cokernel of `toCycles`, so `W` lies in the image of `toCycles`.
  have hW_im : ∃ b : K.X (n + 1), (K.toCycles (n + 1) n).hom b = W := by
    let S := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
      (K.toCycles_comp_homologyπ (n + 1) n)
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
      (K.homologyIsCokernel (n + 1) n (ChainComplex.prev ℕ n))
    exact (ShortComplex.moduleCat_exact_iff S).1 hS W h
  obtain ⟨b, hb⟩ := hW_im
  have ht := congrArg (fun f => f.hom b) (HomologicalComplex.toCycles_i K (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at ht
  refine ⟨b, ?_⟩
  rw [← hb]
  exact ht.symm

/-- **Cokernel presentation, backward direction.**  In a `ModuleCat`-valued chain
complex, a cycle `W` whose underlying chain is the boundary of some chain `b`
(`iCycles W = ∂ b`) has vanishing homology class. -/
theorem homologyπ_zero_of_iCycles_eq_d
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (W : K.cycles n) (b : K.X (n + 1))
    (h : (K.iCycles n).hom W = (K.d (n + 1) n).hom b) :
    (K.homologyπ n).hom W = 0 := by
  -- Since `iCycles` is injective and `toCycles ≫ iCycles = d`, `W = toCycles b`.
  have hW : W = (K.toCycles (n + 1) n).hom b := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have ht := congr_arg (fun f => f.hom b) (HomologicalComplex.toCycles_i K (n + 1) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at ht
    rw [h, ht]
  rw [hW]
  -- And `toCycles ≫ homologyπ = 0`.
  have hc := congrArg (fun m => m.hom b)
    (HomologicalComplex.toCycles_comp_homologyπ K (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at hc
  exact hc

/-- The `H^(N)(∂ ·)` term of the iterated-subdivision boundary formula vanishes on a
full singular cycle `z`. -/
theorem iterHomotopyBoundaryTerm_eq_zero_of_full_cycle
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (z : singularChainGroup R X n)
    (hz : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom z = 0) :
    barycentricSubdivisionIterHomotopyBoundaryTerm R X N n z = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [barycentricSubdivisionIterHomotopyBoundaryTerm_succ]
    rw [ComplexShape.next_eq' (ComplexShape.down ℕ) (j := n) rfl] at hz
    have hz' : (singularBoundary R X n).hom z = 0 := hz
    rw [hz', map_zero]

/-! ## 2. The small boundary witness -/

/-
Let `b` be an `(n+1)`-chain
whose boundary `z = ∂ b` is small.  Then there is a *small* `(n+1)`-chain `bChain`
with `∂ bChain = ∂ b`.

`bChain = bSmall + hSmall` where `bSmall = sd^N b` and `hSmall = H^N z`, and `N`
is obtained as the `max` of an `N₁` shrinking `b` and an `N₂` controlling the
homotopy term, lifted to `N` by monotonicity.
-/
theorem exists_small_boundary_witness
    (𝒰 : OpenCoverData X) (R : Type) [CommRing R] (n : ℕ)
    (b : singularChainGroup R X (n + 1))
    (hsmall : (singularBoundary R X n).hom b ∈ smallChainSubmodule R X 𝒰 n) :
    ∃ bChain : singularChainGroup R X (n + 1),
      bChain ∈ smallChainSubmodule R X 𝒰 (n + 1) ∧
      (singularBoundary R X n).hom bChain = (singularBoundary R X n).hom b := by
  -- `z = ∂ b` is a cycle (`∂ ∂ b = 0`), so the homotopy boundary term will vanish.
  have hcyc : ((singularChainComplex R X).d n ((ComplexShape.down ℕ).next n)).hom
      ((singularBoundary R X n).hom b) = 0 := by
    have hdd := congrArg (fun m => m.hom b)
      ((singularChainComplex R X).d_comp_d (n + 1) n ((ComplexShape.down ℕ).next n))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hdd
    exact hdd
  -- `N₁`: an iterate after which the subdivision of `b` is small.
  obtain ⟨N₁, hN₁⟩ := exists_iteratedSubdivision_chain_mem_smallChains 𝒰 R (n + 1) b
  -- `N₂`: an iterate after which the homotopy term `H^{N₂} z` is small (every `N₂`
  -- works since `z = ∂ b` is small and `H^(N)` preserves small chains).
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ,
      barycentricSubdivisionIterHomotopyLinearMap R X N₂ n ((singularBoundary R X n).hom b)
        ∈ smallChainSubmodule R X 𝒰 (n + 1) :=
    ⟨0, iteratedSubdivisionHomotopy_preserves_smallChains R 𝒰 0 n _ hsmall⟩
  -- Combine the two thresholds by `max`, lifting each smallness via monotonicity.
  have hbN : barycentricSubdivisionIterLinearMap R X (max N₁ N₂) (n + 1) b
      ∈ smallChainSubmodule R X 𝒰 (n + 1) :=
    sdIter_mem_smallChainSubmodule_mono R 𝒰 (le_max_left N₁ N₂) hN₁
  have hHN : barycentricSubdivisionIterHomotopyLinearMap R X (max N₁ N₂) n
      ((singularBoundary R X n).hom b) ∈ smallChainSubmodule R X 𝒰 (n + 1) :=
    iteratedSubdivisionHomotopy_preserves_smallChains R 𝒰 (max N₁ N₂) n _ hsmall
  -- `bChain = bSmall + hSmall` with `bSmall = sd^N b` and `hSmall = H^N z`.
  refine ⟨barycentricSubdivisionIterLinearMap R X (max N₁ N₂) (n + 1) b
      + barycentricSubdivisionIterHomotopyLinearMap R X (max N₁ N₂) n
          ((singularBoundary R X n).hom b),
      Submodule.add_mem _ hbN hHN, ?_⟩
  -- `∂ bSmall = sd^N z` (subdivision commutes with `∂`).
  have hcomm := barycentricSubdivisionIterLinearMap_commutes_boundary R X (max N₁ N₂) n b
  -- Boundary formula at `z`, with the homotopy boundary term killed by `hcyc`.
  have hbf := barycentricSubdivisionIter_boundary_formula R X (max N₁ N₂) n
    ((singularBoundary R X n).hom b)
  rw [iterHomotopyBoundaryTerm_eq_zero_of_full_cycle R X (max N₁ N₂) n _ hcyc, add_zero] at hbf
  -- `z = ∂(bSmall + hSmall) = sd^N z + (z - sd^N z)`.
  rw [map_add, hcomm, ← hbf]
  abel

/-! ## 3. Injectivity on homology -/

/-
**The inclusion of small chains is injective on homology** in every degree.
-/
theorem smallChainsInclusion_injective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Injective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by
  intro x y hxy
  have hxy' : (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n).hom (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  obtain ⟨w, hw⟩ := homologyπ_surjective (smallChainComplex R X 𝒰) n (x - y)
  -- By naturality, the image of the cycle `w` in the full complex has vanishing class.
  have hWfull : ((singularChainComplex R X).homologyπ n).hom
      ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom w) = 0 := by
    have hnat := congrArg (fun m => m.hom w)
      (HomologicalComplex.homologyπ_naturality (smallChainsInclusion R X 𝒰) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [← hnat, hw, hxy']
  -- So it is the boundary of a full chain `b`.
  obtain ⟨b, hb⟩ := exists_d_eq_iCycles_of_homologyπ_zero (singularChainComplex R X) n _ hWfull
  have hcycles : ((singularChainComplex R X).iCycles n).hom
      ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom w)
        = ((smallChainsInclusion R X 𝒰).f n).hom
            (((smallChainComplex R X 𝒰).iCycles n).hom w) := by
    have h := congrArg (fun m => m.hom w)
      (HomologicalComplex.cyclesMap_i (smallChainsInclusion R X 𝒰) n)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have hb' : (singularBoundary R X n).hom b
      = ((smallChainsInclusion R X 𝒰).f n).hom (((smallChainComplex R X 𝒰).iCycles n).hom w) :=
    hb.trans hcycles
  -- A small chain has the same boundary.
  obtain ⟨bChain, hmem, heq⟩ := exists_small_boundary_witness 𝒰 R n b (by
    rw [hb']
    exact Subtype.property
      (((smallChainComplex R X 𝒰).iCycles n).hom w : smallChainSubmodule R X 𝒰 n))
  have h_eq : ((smallChainComplex R X 𝒰).iCycles n).hom w
      = ((smallChainComplex R X 𝒰).d (n + 1) n).hom
          (⟨bChain, hmem⟩ : smallChainSubmodule R X 𝒰 (n + 1)) := by
    rw [smallChainComplex_d]
    apply Subtype.ext
    exact (heq.trans hb').symm
  -- So the class of `w` in the small complex vanishes.
  have h_zero := homologyπ_zero_of_iCycles_eq_d (smallChainComplex R X 𝒰) n w _ h_eq
  exact sub_eq_zero.mp (hw.symm.trans h_zero)

end DegreeOneSelfMap.Singular

end

section

open CategoryTheory AlgebraicTopology

namespace DegreeOneSelfMap.Singular

open AffineBarycentricSubdivision

variable {R : Type} [CommRing R] {X : TopCat.{0}}

/-- The induced map on degree-`n` homology of the small-chain inclusion is
**bijective** (combine injectivity and surjectivity). -/
theorem smallChainsInclusion_bijective_on_homology
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Bijective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) :=
  ⟨smallChainsInclusion_injective_on_homology R X 𝒰 n,
    smallChainsInclusion_surjective_on_homology R X 𝒰 n⟩

/-- **Degreewise small-simplices theorem.**  The map induced by the small-chain
inclusion on degree-`n` homology is an isomorphism of `ModuleCat`-modules. -/
theorem smallChains_inclusion_homology_iso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (smallChainsInclusion_bijective_on_homology R X 𝒰 n)

/-- The explicit isomorphism of homology modules in degree `n` induced by the
inclusion of small chains. -/
noncomputable def smallChains_homologyIso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    (smallChainComplex R X 𝒰).homology n ≅ (singularChainComplex R X).homology n :=
  have : IsIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n) :=
    smallChains_inclusion_homology_iso R X 𝒰 n
  asIso (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n)

/-- **The small-simplices theorem.**  The inclusion of small chains into singular
chains is a quasi-isomorphism: it induces an isomorphism on homology in every
degree.  This is the main hard input for singular Mayer–Vietoris and excision. -/
instance smallChains_inclusion_quasiIso
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) :
    QuasiIso (smallChainsInclusion R X 𝒰) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact smallChains_inclusion_homology_iso R X 𝒰 i

end DegreeOneSelfMap.Singular

end
