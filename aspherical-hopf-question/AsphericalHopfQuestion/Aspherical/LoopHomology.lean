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
public import AsphericalHopfQuestion.Aspherical.Glue

/-!
# If all loops contract, the first homology vanishes

`isZero_homology_one`: if every loop in `X` is contractible, then `H_1(X; ℤ) = 0`.  The space need
not be connected.  This is the easy part of the theorem of Hurewicz in degree one.

The proof takes the one-chains up to boundaries as an abelian group and gives every map of the
interval its class there (`edgeClass`).  Cycles in the interval and in the square are boundaries,
because these spaces are contractible.  Pushed into `X`, this says that classes add up along a path
and that the two ways around a square have the same class.  So a loop that contracts has class `0`,
and the class of any path is a difference of values at its ends.  Hence the class of a one-chain
depends on its boundary only, and a cycle has class `0`.

`isZero_homology_of_empty`: the empty space has no homology, in degree zero as well.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open scoped unitInterval
open AsphericalHopfQuestion.Construction (Homology isZero_homology_of_contractible)
open AsphericalHopfQuestion.Singular
open AsphericalHopfQuestion.Singular.AffineBarycentricSubdivision

noncomputable section

/-! ## Homology and chains -/

section Chains

/-- The linear map on chains with given values on the simplices. -/
def onSimplices {Z : TopCat.{0}} {n : ℕ} {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : singularSimplices Z n → M) : singularChainGroup ℤ Z n ⟶ ModuleCat.of ℤ M :=
  Limits.Sigma.desc fun ρ : singularSimplices Z n ↦
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (f ρ))

theorem onSimplices_generator {Z : TopCat.{0}} {n : ℕ} {M : Type} [AddCommGroup M] [Module ℤ M]
    (f : singularSimplices Z n → M) (ρ : singularSimplices Z n) :
    (onSimplices f).hom (chainGenerator ℤ Z n ρ) = f ρ := by
  have h : Limits.Sigma.ι (fun _ : singularSimplices Z n ↦ ModuleCat.of ℤ ℤ) ρ ≫ onSimplices f =
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (f ρ)) := Limits.Sigma.ι_comp_desc _ _
  have h2 := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ M ↦ g.hom (1 : ℤ)) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2.trans (LinearMap.toSpanSingleton_apply_one ℤ M (f ρ))

variable {X : Type} [TopologicalSpace X]

/-- If the homology vanishes, every cycle is a boundary. -/
theorem exists_boundary {n : ℕ} (h : IsZero (Homology (n + 1) X))
    (c : singularChainGroup ℤ (TopCat.of X) (n + 1))
    (hc : (singularBoundary ℤ (TopCat.of X) n).hom c = 0) :
    ∃ d, (singularBoundary ℤ (TopCat.of X) (n + 1)).hom d = c := by
  have h1 : (singularChainComplex ℤ (TopCat.of X)).ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h
  rw [(singularChainComplex ℤ (TopCat.of X)).exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h1
  exact h1 c hc

/-- If every cycle is a boundary, the homology vanishes. -/
theorem isZero_homology_of_exists {n : ℕ}
    (h : ∀ c, (singularBoundary ℤ (TopCat.of X) n).hom c = 0 →
      ∃ d, (singularBoundary ℤ (TopCat.of X) (n + 1)).hom d = c) :
    IsZero (Homology (n + 1) X) := by
  have h1 : (singularChainComplex ℤ (TopCat.of X)).ExactAt (n + 1) := by
    rw [(singularChainComplex ℤ (TopCat.of X)).exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact fun c hc ↦ h c hc
  exact h1.isZero_homology

/-- The empty space has no homology. -/
theorem isZero_homology_of_empty [IsEmpty X] (n : ℕ) : IsZero (Homology n X) := by
  haveI : IsEmpty (singularSimplices (TopCat.of X) n) :=
    ⟨fun ρ ↦ IsEmpty.false
      (show X from singularSimplexAsContinuousMap (TopCat.of X) n ρ (stdSimplex.vertex 0))⟩
  have h := chainGenerator_span_top (X := TopCat.of X) ℤ n
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  haveI : Subsingleton (singularChainGroup ℤ (TopCat.of X) n) :=
    (Submodule.subsingleton_iff ℤ).1 (subsingleton_of_bot_eq_top h)
  have h0 : IsZero ((singularChainComplex ℤ (TopCat.of X)).X n) :=
    ModuleCat.isZero_of_subsingleton _
  exact (HomologicalComplex.ExactAt.of_isZero h0).isZero_homology

end Chains

/-! ## Maps of the interval as one-chains -/

section Edges

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map of the interval as a singular simplex. -/
def edge (γ : C(I, X)) : singularSimplices (TopCat.of X) 1 :=
  continuousMapAsSingularSimplex (TopCat.of X) 1
    (γ.comp (⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ :
      C(Delta 1, I)))

theorem map_edge (γ : C(I, X)) : singularSimplexAsContinuousMap (TopCat.of X) 1 (edge γ) =
    γ.comp (⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ :
      C(Delta 1, I)) :=
  asContinuousMap_asSimplex _ _ _

theorem exists_edge (ρ : singularSimplices (TopCat.of X) 1) : ∃ γ : C(I, X), edge γ = ρ := by
  refine ⟨(singularSimplexAsContinuousMap (TopCat.of X) 1 ρ).comp
    (⟨stdSimplexHomeomorphUnitInterval.symm, stdSimplexHomeomorphUnitInterval.symm.continuous⟩ :
      C(I, Delta 1)), singularSimplices_ext ?_⟩
  rw [map_edge]
  exact ContinuousMap.ext fun x ↦
    congrArg (singularSimplexAsContinuousMap (TopCat.of X) 1 ρ)
      (stdSimplexHomeomorphUnitInterval.symm_apply_apply x)

theorem push_edge (f : C(X, Y)) (γ : C(I, X)) :
    pushSimplex (TopCat.ofHom f) 1 (edge γ) = edge (f.comp γ) := by
  apply singularSimplices_ext
  rw [pushSimplex_continuousMap, map_edge, map_edge]
  rfl

theorem boundary_edge (γ : C(I, X)) :
    (singularBoundary ℤ (TopCat.of X) 0).hom (chainGenerator ℤ (TopCat.of X) 1 (edge γ)) =
      chainGenerator ℤ (TopCat.of X) 0 (pointSimplex (TopCat.of X) (γ 1)) -
        chainGenerator ℤ (TopCat.of X) 0 (pointSimplex (TopCat.of X) (γ 0)) :=
  boundary_pathSimplex (X := TopCat.of X) (asPath γ)

variable (X) in
/-- The boundaries among the one-chains. -/
abbrev Bdry : Submodule ℤ (singularChainGroup ℤ (TopCat.of X) 1) :=
  LinearMap.range (singularBoundary ℤ (TopCat.of X) 1).hom

/-- The class of a map of the interval among the one-chains up to boundaries. -/
def edgeClass (γ : C(I, X)) : singularChainGroup ℤ (TopCat.of X) 1 ⧸ Bdry X :=
  (Bdry X).mkQ (chainGenerator ℤ (TopCat.of X) 1 (edge γ))

/-- A cycle of a contractible space becomes a boundary under every map. -/
theorem mkQ_push_eq_zero {Z : Type} [TopologicalSpace Z] [ContractibleSpace Z] (f : C(Z, X))
    (z : singularChainGroup ℤ (TopCat.of Z) 1)
    (hz : (singularBoundary ℤ (TopCat.of Z) 0).hom z = 0) :
    (Bdry X).mkQ ((singularChainMap ℤ (TopCat.ofHom f) 1).hom z) = 0 := by
  obtain ⟨d, hd⟩ := exists_boundary (n := 0) (X := Z)
    (isZero_homology_of_contractible (i := 0 + 1) (by norm_num)) z hz
  refine (Submodule.Quotient.mk_eq_zero _).2
    ⟨(singularChainMap ℤ (TopCat.ofHom f) 2).hom d, ?_⟩
  rw [← hd]
  exact singularChainMap_boundary_apply ℤ (TopCat.ofHom f) 1 d

theorem mkQ_push_edge {Z : Type} [TopologicalSpace Z] (f : C(Z, X)) (γ : C(I, Z)) :
    (Bdry X).mkQ ((singularChainMap ℤ (TopCat.ofHom f) 1).hom
      (chainGenerator ℤ (TopCat.of Z) 1 (edge γ))) = edgeClass (f.comp γ) := by
  rw [singularChainMap_generator, push_edge]
  rfl

/-- Classes add up along a map of the interval. -/
theorem edgeClass_seg (γ : C(I, X)) (a b c : I) :
    edgeClass (seg γ a b) + edgeClass (seg γ b c) = edgeClass (seg γ a c) := by
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have e0 : ∀ a b : I, seg (ContinuousMap.id I) a b 0 = a := fun a b ↦ Set.Icc.convexComb_zero a b
  have e1 : ∀ a b : I, seg (ContinuousMap.id I) a b 1 = b := fun a b ↦ Set.Icc.convexComb_one a b
  have h := mkQ_push_eq_zero γ
    (chainGenerator ℤ (TopCat.of I) 1 (edge (seg (ContinuousMap.id I) a b)) +
      chainGenerator ℤ (TopCat.of I) 1 (edge (seg (ContinuousMap.id I) b c)) -
      chainGenerator ℤ (TopCat.of I) 1 (edge (seg (ContinuousMap.id I) a c))) (by
    rw [map_sub, map_add, boundary_edge, boundary_edge, boundary_edge]
    simp only [e0, e1]
    abel)
  rw [map_sub, map_add, map_sub, map_add, mkQ_push_edge, mkQ_push_edge, mkQ_push_edge,
    sub_eq_zero] at h
  exact h

/-- The two ways around a square have the same class. -/
theorem edgeClass_square (K : C(I × I, X)) :
    edgeClass (col K 0) + edgeClass (row K 1) = edgeClass (row K 0) + edgeClass (col K 1) := by
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have ec : ∀ s t : I, col (ContinuousMap.id (I × I)) s t = (s, t) := fun _ _ ↦ rfl
  have er : ∀ s t : I, row (ContinuousMap.id (I × I)) t s = (s, t) := fun _ _ ↦ rfl
  have h := mkQ_push_eq_zero K
    (chainGenerator ℤ (TopCat.of (I × I)) 1 (edge (col (ContinuousMap.id (I × I)) 0)) +
      chainGenerator ℤ (TopCat.of (I × I)) 1 (edge (row (ContinuousMap.id (I × I)) 1)) -
      (chainGenerator ℤ (TopCat.of (I × I)) 1 (edge (row (ContinuousMap.id (I × I)) 0)) +
        chainGenerator ℤ (TopCat.of (I × I)) 1 (edge (col (ContinuousMap.id (I × I)) 1)))) (by
    rw [map_sub, map_add, map_add, boundary_edge, boundary_edge, boundary_edge, boundary_edge]
    simp only [ec, er]
    abel)
  rw [map_sub, map_add, map_add, map_sub, map_add, map_add, mkQ_push_edge, mkQ_push_edge,
    mkQ_push_edge, mkQ_push_edge, sub_eq_zero] at h
  exact h

theorem edgeClass_const (x : X) : edgeClass (ContinuousMap.const I x) = 0 := by
  have h : edgeClass (ContinuousMap.const I x) + edgeClass (ContinuousMap.const I x) =
      edgeClass (ContinuousMap.const I x) := edgeClass_seg (ContinuousMap.const I x) 0 0 0
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem edgeClass_trans {x y z : X} (p : Path x y) (q : Path y z) :
    edgeClass (p.trans q).toContinuousMap =
      edgeClass p.toContinuousMap + edgeClass q.toContinuousMap := by
  have h := edgeClass_seg (p.trans q).toContinuousMap 0 half 1
  rw [seg_trans_left, seg_trans_right, seg_zero_one] at h
  exact h.symm

/-- A loop that contracts has class `0`. -/
theorem edgeClass_loop {x : X} {p : Path x x} (h : p.Homotopic (Path.refl x)) :
    edgeClass p.toContinuousMap = 0 := by
  obtain ⟨F⟩ := h
  have e := edgeClass_square (⟨F, map_continuous F⟩ : C(I × I, X))
  have h1 : col (⟨F, map_continuous F⟩ : C(I × I, X)) 0 = p.toContinuousMap :=
    ContinuousMap.ext fun t ↦ F.apply_zero t
  have h2 : col (⟨F, map_continuous F⟩ : C(I × I, X)) 1 = ContinuousMap.const I x :=
    ContinuousMap.ext fun t ↦ F.apply_one t
  have h3 : row (⟨F, map_continuous F⟩ : C(I × I, X)) 0 = ContinuousMap.const I x :=
    ContinuousMap.ext fun s ↦ Path.Homotopy.source F s
  have h4 : row (⟨F, map_continuous F⟩ : C(I × I, X)) 1 = ContinuousMap.const I x :=
    ContinuousMap.ext fun s ↦ Path.Homotopy.target F s
  rw [h1, h2, h3, h4, edgeClass_const, add_zero, add_zero] at e
  exact e

/-- If all loops contract, paths with the same ends have the same class. -/
theorem edgeClass_eq (h : LoopsContract X) {x y : X} (p q : Path x y) :
    edgeClass p.toContinuousMap = edgeClass q.toContinuousMap := by
  have e : ∀ r : Path x y,
      edgeClass r.toContinuousMap + edgeClass q.symm.toContinuousMap = 0 := fun r ↦
    (edgeClass_trans r q.symm).symm.trans (edgeClass_loop (h x (r.trans q.symm)))
  exact add_right_cancel ((e p).trans (e q).symm)

/-- If all loops contract, the class of a path is a difference of values at its ends. -/
theorem exists_edgeClass_eq_sub (h : LoopsContract X) :
    ∃ k : X → singularChainGroup ℤ (TopCat.of X) 1 ⧸ Bdry X,
      ∀ γ : C(I, X), edgeClass γ = k (γ 1) - k (γ 0) := by
  have hb : ∃ b : X → X, (∀ x, Joined (b x) x) ∧ ∀ x y, Joined x y → b x = b y :=
    ⟨fun x ↦ (Quotient.mk (pathSetoid X) x).out,
      fun x ↦ Quotient.exact (s := pathSetoid X) (Quotient.out_eq (Quotient.mk (pathSetoid X) x)),
      fun x y hxy ↦ congrArg Quotient.out (Quotient.sound (s := pathSetoid X) hxy)⟩
  obtain ⟨b, hb, hbb⟩ := hb
  refine ⟨fun x ↦ edgeClass (hb x).somePath.toContinuousMap, fun γ ↦ ?_⟩
  have e : b (γ 0) = b (γ 1) := hbb _ _ ⟨asPath γ⟩
  have h1 : edgeClass ((hb (γ 0)).somePath.trans (asPath γ)).toContinuousMap =
      edgeClass (hb (γ 0)).somePath.toContinuousMap + edgeClass γ := edgeClass_trans _ _
  have h2 : edgeClass ((hb (γ 0)).somePath.trans (asPath γ)).toContinuousMap =
      edgeClass (hb (γ 1)).somePath.toContinuousMap :=
    edgeClass_eq h _ ((hb (γ 1)).somePath.cast e rfl)
  change edgeClass γ = edgeClass (hb (γ 1)).somePath.toContinuousMap -
    edgeClass (hb (γ 0)).somePath.toContinuousMap
  rw [← h2, h1, add_sub_cancel_left]

/-- A linear map on the one-chains that is a difference of values at the ends vanishes on cycles. -/
theorem eq_zero_of_cycle {Q : Type} [AddCommGroup Q] [Module ℤ Q]
    (q : singularChainGroup ℤ (TopCat.of X) 1 →ₗ[ℤ] Q) (k : X → Q)
    (hk : ∀ γ : C(I, X), q (chainGenerator ℤ (TopCat.of X) 1 (edge γ)) = k (γ 1) - k (γ 0))
    (c : singularChainGroup ℤ (TopCat.of X) 1)
    (hc : (singularBoundary ℤ (TopCat.of X) 0).hom c = 0) : q c = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : singularChainGroup ℤ (TopCat.of X) 0 →ₗ[ℤ] Q,
      ∀ y : X, φ (chainGenerator ℤ (TopCat.of X) 0 (pointSimplex (TopCat.of X) y)) = k y := by
    refine ⟨(onSimplices fun ρ : singularSimplices (TopCat.of X) 0 ↦
      k (singularSimplexAsContinuousMap (TopCat.of X) 0 ρ (stdSimplex.vertex 0))).hom,
      fun y ↦ (onSimplices_generator _ _).trans (congrArg k ?_)⟩
    rw [pointSimplex, asContinuousMap_asSimplex]
    rfl
  have key : φ ∘ₗ (singularBoundary ℤ (TopCat.of X) 0).hom = q := by
    refine LinearMap.ext_on_range (v := chainGenerator ℤ (TopCat.of X) 1)
      (chainGenerator_span_top ℤ 1) fun ρ ↦ ?_
    obtain ⟨γ, rfl⟩ := exists_edge ρ
    rw [LinearMap.comp_apply, boundary_edge, map_sub, hφ, hφ]
    exact (hk γ).symm
  rw [← key, LinearMap.comp_apply, hc, map_zero]

/-- **If all loops contract, the first homology vanishes.** -/
theorem isZero_homology_one (h : LoopsContract X) : IsZero (Homology 1 X) := by
  obtain ⟨k, hk⟩ := exists_edgeClass_eq_sub h
  refine isZero_homology_of_exists (n := 0) fun c hc ↦ ?_
  have h0 : (Bdry X).mkQ c = 0 :=
    @eq_zero_of_cycle X _ _ (Submodule.Quotient.addCommGroup (Bdry X))
      (Submodule.Quotient.module (Bdry X)) (Bdry X).mkQ k hk c hc
  exact LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 h0)

end Edges

end

end AsphericalHopfQuestion.Aspherical
