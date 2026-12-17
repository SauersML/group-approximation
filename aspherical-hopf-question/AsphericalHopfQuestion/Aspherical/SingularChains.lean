/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Construction.Degree
public import AsphericalHopfQuestion.Construction.Filling
public import AsphericalHopfQuestion.Construction.Loops
public import AsphericalHopfQuestion.Construction.StepSpace
public import AsphericalHopfQuestion.Construction.Transport
public import AsphericalHopfQuestion.Topology.Paths
public import AsphericalHopfQuestion.Construction.ZeroUnion
public import AsphericalHopfQuestion.Aspherical.ZeroHomology

/-!
# Singular chains as formal sums

The singular chain group of Mathlib is a coproduct of copies of `ℤ`.  Here it is identified with the
formal sums of singular simplices, `Chain n X = C(Δⁿ, X) →₀ ℤ`, with the usual boundary `bdry`.

* `isZero_homology_iff`: the homology in degree `n + 1` vanishes if and only if every cycle of that
  degree is a boundary.
* `exists_bdry_of_total_eq_zero`: in a path connected space a chain of points with sum zero is a
  boundary.
* `pushChain`: the map of chains of a continuous map.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits
open AsphericalHopfQuestion.Construction AsphericalHopfQuestion.ZeroHomology

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-! ## Formal sums -/

/-- Formal sums of singular simplices of dimension `n`. -/
abbrev Chain (n : ℕ) (X : Type) [TopologicalSpace X] : Type := C(Simp n, X) →₀ ℤ

/-- The boundary of one simplex. -/
def bdryOne (w : C(Simp (n + 1), X)) : Chain n X :=
  ∑ i : Fin (n + 2), Finsupp.single (face i w) ((-1 : ℤ) ^ (i : ℕ))

/-- The boundary. -/
def bdry (n : ℕ) : Chain (n + 1) X →ₗ[ℤ] Chain n X := Finsupp.linearCombination ℤ bdryOne

theorem bdry_single (w : C(Simp (n + 1), X)) : bdry n (Finsupp.single w 1) = bdryOne w := by
  rw [bdry, Finsupp.linearCombination_single, one_smul]

/-- An additive map on formal sums is given by its values on the simplices. -/
theorem Chain.addHom_ext {B : Type} [AddCommGroup B] {f g : Chain n X →+ B}
    (h : ∀ σ, f (Finsupp.single σ 1) = g (Finsupp.single σ 1)) : f = g :=
  Finsupp.addHom_ext' fun σ ↦ AddMonoidHom.ext_int (h σ)

/-! ## Comparison with the chain complex of Mathlib -/

/-- One simplex, as an element of the chain group of Mathlib. -/
def chainOf (σ : C(Simp n, X)) : (chains X).X n := (single σ).hom (1 : ℤ)

/-- An additive map on the chain group is given by its values on the simplices. -/
theorem chains_addHom_ext {B : Type} [AddCommGroup B] {f g : (chains X).X n →+ B}
    (h : ∀ σ, f (chainOf σ) = g (chainOf σ)) : f = g := by
  let F : ((chains X).X n →+ B) → ((chains X).X n ⟶ ModuleCat.of ℤ B) := fun f ↦
    ModuleCat.ofHom
      { toFun := f
        map_add' := map_add f
        map_smul' := fun m x ↦
          (congrArg f (int_smul_eq_zsmul _ m x)).trans (map_zsmul f m x) }
  have h1 : F f = F g := by
    refine SSet.chainComplex_hom_ext fun x ↦ ?_
    obtain ⟨σ, rfl⟩ := (sing n).surjective x
    exact ModuleCat.hom_ext (LinearMap.ext_ring (h σ))
  exact AddMonoidHom.ext fun x ↦ LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) x

/-- From the chain group of Mathlib to formal sums. -/
def formal (n : ℕ) : (chains X).X n →+ Chain n X :=
  (cochain fun σ : C(Simp n, X) ↦ (Finsupp.single σ 1 : Chain n X)).hom.toAddMonoidHom

/-- From formal sums to the chain group of Mathlib. -/
def informal (n : ℕ) : Chain n X →+ (chains X).X n :=
  (Finsupp.linearCombination ℤ (chainOf : C(Simp n, X) → (chains X).X n)).toAddMonoidHom

theorem pt_one {A : Type} [AddCommGroup A] (a : A) : (pt A a).hom (1 : ℤ) = a := one_smul ℤ a

theorem formal_chainOf (σ : C(Simp n, X)) : formal n (chainOf σ) = Finsupp.single σ 1 := by
  have h := single_cochain (fun σ : C(Simp n, X) ↦ (Finsupp.single σ 1 : Chain n X)) σ
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : ℤ)).trans (pt_one _)

theorem informal_single (σ : C(Simp n, X)) : informal n (Finsupp.single σ 1) = chainOf σ :=
  (Finsupp.linearCombination_single ℤ (v := (chainOf : C(Simp n, X) → (chains X).X n)) 1 σ).trans
    ((int_smul_eq_zsmul _ 1 (chainOf σ)).trans (one_zsmul _))

theorem informal_formal (x : (chains X).X n) : informal n (formal n x) = x := by
  have h : (informal n).comp (formal n) = AddMonoidHom.id ((chains X).X n) :=
    chains_addHom_ext fun σ ↦ (congrArg (informal n) (formal_chainOf σ)).trans (informal_single σ)
  exact DFunLike.congr_fun h x

theorem formal_informal (c : Chain n X) : formal n (informal n c) = c := by
  have h : (formal n).comp (informal n) = AddMonoidHom.id (Chain n X) :=
    Chain.addHom_ext fun σ ↦ (congrArg (formal n) (informal_single σ)).trans (formal_chainOf σ)
  exact DFunLike.congr_fun h c

theorem zsmul_single (σ : C(Simp n, X)) (k : ℤ) :
    Finsupp.singleAddHom (M := ℤ) σ (k • 1) = Finsupp.single σ k := by
  have h : k • (1 : ℤ) = k := by rw [smul_eq_mul, mul_one]
  rw [h]
  rfl

theorem d_chainOf (w : C(Simp (n + 1), X)) : ((chains X).d (n + 1) n).hom (chainOf w) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • chainOf (face i w) := by
  let ev : (ModuleCat.of ℤ ℤ ⟶ (chains X).X n) →+ (chains X).X n :=
    AddMonoidHom.mk' (fun f ↦ f.hom (1 : ℤ)) fun _ _ ↦ rfl
  have h1 : ((chains X).d (n + 1) n).hom (chainOf w) = ev (single w ≫ (chains X).d (n + 1) n) := rfl
  rw [h1, single_d, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_zsmul ev _ _

theorem formal_d (x : (chains X).X (n + 1)) :
    formal n (((chains X).d (n + 1) n).hom x) = bdry n (formal (n + 1) x) := by
  have h : (formal n).comp ((chains X).d (n + 1) n).hom.toAddMonoidHom =
      (bdry n).toAddMonoidHom.comp (formal (n + 1)) := by
    refine chains_addHom_ext fun w ↦ ?_
    change formal n (((chains X).d (n + 1) n).hom (chainOf w)) = bdry n (formal (n + 1) (chainOf w))
    rw [d_chainOf, formal_chainOf, bdry_single, map_sum, bdryOne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine (map_zsmul (formal n) _ _).trans ?_
    rw [formal_chainOf]
    exact (map_zsmul (Finsupp.singleAddHom (M := ℤ) (face i w)) _ 1).symm.trans (zsmul_single _ _)
  exact DFunLike.congr_fun h x

theorem d_informal (c : Chain (n + 1) X) :
    ((chains X).d (n + 1) n).hom (informal (n + 1) c) = informal n (bdry n c) := by
  rw [← informal_formal (((chains X).d (n + 1) n).hom (informal (n + 1) c)), formal_d,
    formal_informal]

theorem bdry_bdry (c : Chain (n + 2) X) : bdry n (bdry (n + 1) c) = 0 := by
  have h1 : ((chains X).d (n + 1) n).hom
      (((chains X).d (n + 2) (n + 1)).hom (informal (n + 2) c)) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((chains X).d_comp_d (n + 2) (n + 1) n))
      (informal (n + 2) c)
  rw [d_informal, d_informal] at h1
  rw [← formal_informal (bdry n (bdry (n + 1) c)), h1, map_zero]

/-- **Homology in terms of formal sums.** -/
theorem isZero_homology_iff (n : ℕ) : IsZero (Homology (n + 1) X) ↔
    ∀ c : Chain (n + 1) X, bdry n c = 0 → ∃ b, bdry (n + 1) b = c := by
  have h1 : IsZero (Homology (n + 1) X) ↔ ((chains X).sc' (n + 1 + 1) (n + 1) n).Exact :=
    (HomologicalComplex.exactAt_iff_isZero_homology (chains X) (n + 1)).symm.trans
      ((chains X).exactAt_iff' (n + 1 + 1) (n + 1) n (ChainComplex.prev _ _)
        (ChainComplex.next_nat_succ _))
  rw [h1, ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h c hc
    obtain ⟨b, hb⟩ := h (informal (n + 1) c)
      ((d_informal c).trans ((congrArg (informal n) hc).trans (map_zero (informal n))))
    have hb' : ((chains X).d (n + 1 + 1) (n + 1)).hom b = informal (n + 1) c := hb
    exact ⟨formal (n + 2) b, by rw [← formal_d, hb', formal_informal]⟩
  · intro h x hx
    have hx' : ((chains X).d (n + 1) n).hom x = 0 := hx
    obtain ⟨b, hb⟩ := h (formal (n + 1) x) (by rw [← formal_d, hx', map_zero])
    refine ⟨informal (n + 2) b, ?_⟩
    exact (d_informal b).trans (by rw [hb, informal_formal])

/-! ## Degree zero -/

/-- The sum of the coefficients. -/
def total : Chain 0 X →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ ↦ (1 : ℤ)

theorem total_single (σ : C(Simp 0, X)) : total (Finsupp.single σ 1) = 1 := by
  rw [total, Finsupp.linearCombination_single, one_smul]

theorem bdryOne_one (w : C(Simp 1, X)) :
    bdryOne w = Finsupp.single (face 0 w) 1 + Finsupp.single (face 1 w) (-1) := by
  rw [bdryOne, Fin.sum_univ_two]
  rfl

theorem total_bdry (c : Chain 1 X) : total (bdry 0 c) = 0 := by
  have h : (total.comp (bdry 0)).toAddMonoidHom = (0 : Chain 1 X →+ ℤ) := by
    refine Chain.addHom_ext fun w ↦ ?_
    change total (bdry 0 (Finsupp.single w 1)) = 0
    rw [bdry_single, bdryOne_one, map_add, total, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem simp_zero_eq (u v : Simp 0) : u = v := by
  have h : ∀ z : Simp 0, ∀ i, z i = 1 := fun z i ↦ by
    have h1 := stdSimplex.sum_eq_one z
    rw [Fin.sum_univ_one] at h1
    rwa [Fin.fin_one_eq_zero i]
  exact ext_coord fun i ↦ (h u i).trans (h v i).symm

/-- Two points of a path connected space are the ends of a path. -/
theorem exists_bdryOne_eq [PathConnectedSpace X] (σ τ : C(Simp 0, X)) :
    ∃ w : C(Simp 1, X), bdryOne w = Finsupp.single σ 1 + Finsupp.single τ (-1) := by
  obtain ⟨u, hu⟩ : ∃ u : Simp 0, ∀ i, u i = 1 :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp⟩, fun _ ↦ rfl⟩
  let γ : Path (τ u) (σ u) := PathConnectedSpace.somePath _ _
  let w : C(Simp 1, X) :=
    ⟨fun z ↦ γ.extend (z 1), γ.continuous_extend.comp (continuous_coord 1)⟩
  have h0 : face 0 w = σ := ContinuousMap.ext fun v ↦ by
    have h1 : δ 0 v 1 = 1 := by
      have h2 := δ_succAbove 0 v 0
      rw [simp_zero_eq v u, hu 0] at h2
      rw [simp_zero_eq v u]
      exact h2
    change γ.extend (δ 0 v 1) = σ v
    rw [h1, γ.extend_one, simp_zero_eq v u]
  have h1 : face 1 w = τ := ContinuousMap.ext fun v ↦ by
    change γ.extend (δ 1 v 1) = τ v
    rw [δ_self, γ.extend_zero, simp_zero_eq v u]
  exact ⟨w, by rw [bdryOne_one, h0, h1]⟩

/-- **Homology in degree zero**: a chain of points with sum zero is a boundary. -/
theorem exists_bdry_of_total_eq_zero [PathConnectedSpace X] (c : Chain 0 X) (hc : total c = 0) :
    ∃ b, bdry 0 b = c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨τ, -⟩ : ∃ τ : C(Simp 0, X), τ = ContinuousMap.const _ x := ⟨_, rfl⟩
  choose w hw using fun σ : C(Simp 0, X) ↦ exists_bdryOne_eq σ τ
  let B : Chain 0 X →ₗ[ℤ] Chain 1 X :=
    Finsupp.linearCombination ℤ fun σ ↦ (Finsupp.single (w σ) 1 : Chain 1 X)
  have h : ((bdry 0).comp B).toAddMonoidHom =
      AddMonoidHom.id (Chain 0 X) - (Finsupp.singleAddHom τ).comp total.toAddMonoidHom := by
    refine Chain.addHom_ext fun σ ↦ ?_
    change bdry 0 (B (Finsupp.single σ 1)) =
      Finsupp.single σ 1 - Finsupp.single τ (total (Finsupp.single σ 1))
    have h1 : B (Finsupp.single σ 1) = Finsupp.single (w σ) 1 :=
      (Finsupp.linearCombination_single ℤ 1 σ).trans (one_smul ℤ _)
    rw [h1, bdry_single, hw, total_single, Finsupp.single_neg, sub_eq_add_neg]
  refine ⟨B c, ?_⟩
  have h1 : bdry 0 (B c) = c - Finsupp.single τ (total c) := DFunLike.congr_fun h c
  rw [h1, hc, Finsupp.single_zero, sub_zero]

/-! ## Continuous maps -/

/-- The map of chains of a continuous map. -/
def pushChain (n : ℕ) (f : C(X, Y)) : Chain n X →ₗ[ℤ] Chain n Y :=
  Finsupp.lmapDomain ℤ ℤ fun σ ↦ f.comp σ

theorem pushChain_single (f : C(X, Y)) (σ : C(Simp n, X)) (a : ℤ) :
    pushChain n f (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := Finsupp.mapDomain_single

theorem pushChain_bdry (f : C(X, Y)) (c : Chain (n + 1) X) :
    pushChain n f (bdry n c) = bdry n (pushChain (n + 1) f c) := by
  have h : ((pushChain n f).comp (bdry n)).toAddMonoidHom =
      ((bdry n).comp (pushChain (n + 1) f)).toAddMonoidHom := by
    refine Chain.addHom_ext fun w ↦ ?_
    change pushChain n f (bdry n (Finsupp.single w 1)) =
      bdry n (pushChain (n + 1) f (Finsupp.single w 1))
    rw [bdry_single, pushChain_single, bdry_single, bdryOne, bdryOne, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ pushChain_single f (face i w) _
  exact DFunLike.congr_fun h c

end

end AsphericalHopfQuestion.Aspherical
