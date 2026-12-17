/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.HomotopyAddition

/-!
# Simply connected spaces without homology have no homotopy

`subsingleton_homotopyGroup`: let `X` be a simply connected space whose singular homology with
integer coefficients vanishes in all positive degrees.  Then all homotopy groups of `X` are trivial.

This is the part of the Hurewicz theorem that is needed to see that a space is aspherical.  The
proof is by induction on the degree `n ≥ 2`.  If the homotopy groups below `n` vanish, one can
deform all singular simplices at once, compatibly with faces, such that all points on at most `n`
vertices go to the base point (`exists_retraction`).  Then every singular simplex of dimension `n`
has a class in the homotopy group, and by the homotopy addition theorem this defines a map on
`n`-chains that vanishes on boundaries.  A simplex that is constant on its boundary differs from the
constant simplex by a cycle.  Without homology this cycle is a boundary, so its class is trivial.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

-- The older description of the standard simplex, as a set of functions, is used on purpose.
set_option linter.deprecated false

namespace AsphericalHopfQuestion.ZeroHomology

open CategoryTheory Limits

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {n m : ℕ}

/-! ## Singular chains -/

/-- The singular simplicial set of `X`. -/
noncomputable abbrev sset (X : Type) [TopologicalSpace X] : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The singular chain complex of `X` with integer coefficients. -/
noncomputable abbrev chains (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (sset X).chainComplex (ModuleCat.of ℤ ℤ)

/-- A point of the simplex, given by its coordinates, as a family of weights. -/
noncomputable def toWeights (x : Simp n) : Convexity.StdSimplex ℝ (Fin (n + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (x : Fin (n + 1) → ℝ)
  nonneg i := stdSimplex.zero_le x i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact stdSimplex.sum_eq_one x

/-- The two descriptions of the simplex in Mathlib, by coordinates and by weights, are homeomorphic.
Singular simplices are defined with weights. -/
noncomputable def bridge (n : ℕ) : Simp n ≃ₜ Convexity.StdSimplex ℝ (Fin (n + 1)) where
  toFun := toWeights
  invFun w := ⟨fun i ↦ w.weights i, fun i ↦ w.weights_nonneg i, w.total_of_fintype⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Convexity.StdSimplex.ext (Finsupp.ext fun _ ↦ rfl)
  continuous_toFun := by
    refine (Convexity.StdSimplex.isEmbedding_toFun_comp_weights (R := ℝ)
      (Fin (n + 1))).continuous_iff.mpr ?_
    exact continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ Convexity.StdSimplex.continuous_weights_apply (R := ℝ) i) _

/-- The two descriptions agree on the affine map given by a map of vertices. -/
theorem bridge_map (g : Fin (n + 1) → Fin (m + 1)) (x : Simp n) :
    bridge m (stdSimplex.map (S := ℝ) g x) = Convexity.StdSimplex.map g (bridge n x) := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro j
  rfl

/-- The elements of the singular simplicial set as maps from the simplex with weights. -/
noncomputable def weighted (X : Type) [TopologicalSpace X] (n : ℕ) :
    (sset X).obj (Opposite.op (SimplexCategory.mk n)) ≃
      C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk n))

/-- Continuous maps from the simplex are the elements of the singular simplicial set. -/
noncomputable def sing (n : ℕ) :
    C(Simp n, X) ≃ (sset X).obj (Opposite.op (SimplexCategory.mk n)) where
  toFun w := (weighted X n).symm (w.comp ⟨(bridge n).symm, (bridge n).symm.continuous⟩)
  invFun σ := (weighted X n σ).comp ⟨bridge n, (bridge n).continuous⟩
  left_inv w := ContinuousMap.ext fun x ↦
    (congrArg (fun q : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ↦ q (bridge n x))
      ((weighted X n).apply_symm_apply
        (w.comp ⟨(bridge n).symm, (bridge n).symm.continuous⟩))).trans
      (congrArg w ((bridge n).symm_apply_apply x))
  right_inv σ := (weighted X n).injective (ContinuousMap.ext fun u ↦
    (congrArg (fun q : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) ↦ q u)
      ((weighted X n).apply_symm_apply
        (((weighted X n σ).comp ⟨bridge n, (bridge n).continuous⟩).comp
          ⟨(bridge n).symm, (bridge n).symm.continuous⟩))).trans
      (congrArg (weighted X n σ) ((bridge n).apply_symm_apply u)))

theorem bridge_symm_map (i : Fin (n + 2)) (u : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (bridge (n + 1)).symm (Convexity.StdSimplex.map i.succAbove u) = δ i ((bridge n).symm u) := by
  apply (bridge (n + 1)).injective
  refine ((bridge (n + 1)).apply_symm_apply _).trans ?_
  exact ((bridge_map i.succAbove ((bridge n).symm u)).trans
    (congrArg (Convexity.StdSimplex.map i.succAbove) ((bridge n).apply_symm_apply u))).symm

theorem δ_sing (i : Fin (n + 2)) (w : C(Simp (n + 1), X)) :
    (sset X).δ i (sing (n + 1) w) = sing n (face i w) := by
  refine (weighted X n).injective (ContinuousMap.ext fun u ↦ ?_)
  exact congrArg w (bridge_symm_map i u)

/-- The chain of one simplex. -/
noncomputable def single (σ : C(Simp n, X)) : ModuleCat.of ℤ ℤ ⟶ (chains X).X n :=
  (sset X).ιChainComplex (sing n σ)

theorem single_d (w : C(Simp (n + 1), X)) :
    single w ≫ (chains X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single (face i w) := by
  refine ((sset X).ιChainComplex_d (ModuleCat.of ℤ ℤ) (sing (n + 1) w)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [δ_sing, single]

/-- The homomorphism from the integers that takes `1` to `a`. -/
noncomputable def pt (A : Type) [AddCommGroup A] :
    A →+ (ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ A) :=
  AddMonoidHom.mk' (fun a ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)) fun a b ↦
    ModuleCat.hom_ext (LinearMap.toSpanSingleton_add a b)

theorem pt_injective : Function.Injective (pt A) := by
  intro a b h
  have h1 : LinearMap.toSpanSingleton ℤ A a = LinearMap.toSpanSingleton ℤ A b :=
    congrArg ModuleCat.Hom.hom h
  exact LinearMap.toSpanSingleton_injective ℤ A h1

/-- The homomorphism on chains with given values on the simplices. -/
noncomputable def cochain (L : C(Simp n, X) → A) : (chains X).X n ⟶ ModuleCat.of ℤ A :=
  Cofan.IsColimit.desc ((sset X).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n)
    fun x ↦ pt A (L ((sing n).symm x))

theorem single_cochain (L : C(Simp n, X) → A) (σ : C(Simp n, X)) :
    single σ ≫ cochain L = pt A (L σ) := by
  have h : single σ ≫ cochain L = pt A (L ((sing n).symm (sing n σ))) :=
    Cofan.IsColimit.fac ((sset X).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n)
      (fun x ↦ pt A (L ((sing n).symm x))) (sing n σ)
  rwa [Equiv.symm_apply_apply] at h

/-- A function on simplices whose alternating sum over the faces vanishes is a cocycle. -/
theorem d_cochain {L : C(Simp n, X) → A}
    (hL : ∀ w : C(Simp (n + 1), X), ∑ p : Fin (n + 2), (-1 : ℤ) ^ (p : ℕ) • L (face p w) = 0) :
    (chains X).d (n + 1) n ≫ cochain L = 0 := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  obtain ⟨w, rfl⟩ := (sing (n + 1)).surjective x
  change single w ≫ (chains X).d (n + 1) n ≫ cochain L = single w ≫ 0
  have h : ∀ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ) • single (face i w)) ≫ cochain L =
      pt A ((-1 : ℤ) ^ (i : ℕ) • L (face i w)) := fun i ↦ by
    rw [Preadditive.zsmul_comp, single_cochain, map_zsmul]
  rw [← Category.assoc, single_d, Preadditive.sum_comp, comp_zero,
    Finset.sum_congr rfl fun i _ ↦ h i, ← map_sum, hL, map_zero]

/-- If the homology in degree `m + 1` vanishes, a cocycle takes the same value on two simplices with
the same faces. -/
theorem eq_of_face_eq
    (hz : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    {L : C(Simp (m + 1), X) → A}
    (hL : ∀ w : C(Simp (m + 1 + 1), X),
      ∑ p : Fin (m + 1 + 2), (-1 : ℤ) ^ (p : ℕ) • L (face p w) = 0)
    {σ τ : C(Simp (m + 1), X)} (h : ∀ p, face p σ = face p τ) : L σ = L τ := by
  have h1 : (chains X).ExactAt (m + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology (chains X) (m + 1)).2 hz
  have h2 : ((chains X).sc' (m + 1 + 1) (m + 1) m).Exact :=
    ((chains X).exactAt_iff' (m + 1 + 1) (m + 1) m (ChainComplex.prev _ _)
      (ChainComplex.next_nat_succ _)).1 h1
  have h3 : (single σ - single τ) ≫ (chains X).d (m + 1) m = 0 := by
    rw [Preadditive.sub_comp, single_d, single_d, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]
  have h4 : (single σ - single τ) ≫ cochain L = 0 := h2.comp_eq_zero h3 (d_cochain hL)
  rw [Preadditive.sub_comp, single_cochain, single_cochain, sub_eq_zero] at h4
  exact pt_injective h4

/-! ## The theorem -/

/-- The induction step. -/
theorem subsingleton_of_lower {x₀ : X}
    (hz : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    (ih : ∀ j < m + 2, Subsingleton (HomotopyGroup.Pi j X x₀)) :
    Subsingleton (HomotopyGroup.Pi (m + 2) X x₀) := by
  have hS : ∀ j < m + 2, SpheresContract x₀ j := fun j hj ↦ by
    haveI := ih j hj
    exact spheresContract x₀ j
  obtain ⟨ρ, h1, h2, h3⟩ := exists_retraction hS
  let L : C(Simp (m + 1 + 1), X) → Additive (HomotopyGroup.Pi (m + 2) X x₀) := fun σ ↦
    cls ⟨ρ (m + 2) σ, h1 _ σ⟩
  have hL : ∀ w : C(Simp (m + 1 + 1 + 1), X),
      ∑ p : Fin (m + 1 + 1 + 2), (-1 : ℤ) ^ (p : ℕ) • L (face p w) = 0 := fun w ↦ by
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) (homotopy_addition (h1 (m + 3) w))
    have h4 : (⟨ρ (m + 2) (face p w), h1 _ _⟩ : {σ : C(Simp (m + 2), X) // Good (m + 2) x₀ σ}) =
        ⟨face p (ρ (m + 3) w), (h1 _ w).face p⟩ := Subtype.ext (h2 (m + 2) p w).symm
    exact congrArg (fun s ↦ (-1 : ℤ) ^ (p : ℕ) • cls s) h4
  have h5 : ∀ (τ : C(Simp (m + 2), X)) (hτ : Good (m + 2) x₀ τ), L τ = cls ⟨τ, hτ⟩ := fun τ hτ ↦
    congrArg cls (Subtype.ext (h3 _ τ hτ))
  have hc : Good (m + 2) x₀ (ContinuousMap.const (Simp (m + 2)) x₀) := fun _ _ ↦ rfl
  have key : ∀ a : HomotopyGroup.Pi (m + 2) X x₀, a = ⟦loopOf _ hc⟧ := fun a ↦ by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep a
    obtain ⟨σ, hσ, rfl⟩ := exists_loopOf f
    have h6 : L σ = L (ContinuousMap.const (Simp (m + 2)) x₀) :=
      eq_of_face_eq (m := m + 1) hz hL fun p ↦ ContinuousMap.ext fun u ↦
        hσ.face p u (used_le_top u)
    exact Additive.ofMul.injective ((h5 σ hσ).symm.trans (h6.trans (h5 _ hc)))
  exact ⟨fun a b ↦ (key a).trans (key b).symm⟩

/-- **A simply connected space without homology in positive degrees has trivial homotopy.** -/
theorem subsingleton_homotopyGroup [SimplyConnectedSpace X]
    (hX : ∀ n : ℕ, 1 ≤ n → IsZero (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    (n : ℕ) (x₀ : X) : Subsingleton (HomotopyGroup.Pi n X x₀) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      haveI := (pathConnectedSpace_iff_zerothHomotopy.1
        (inferInstance : PathConnectedSpace X)).2
      exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    | 1, _ => exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    | m + 2, ih => exact subsingleton_of_lower (hX (m + 2) (by omega)) ih

end AsphericalHopfQuestion.ZeroHomology
