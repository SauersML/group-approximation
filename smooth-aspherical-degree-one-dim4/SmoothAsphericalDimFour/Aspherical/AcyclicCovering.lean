/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import SmoothAsphericalDimFour.Aspherical.CircleDeformation
public import SmoothAsphericalDimFour.Aspherical.Extension
public import SmoothAsphericalDimFour.Aspherical.SuspensionCover
public import SmoothAsphericalDimFour.Aspherical.WeakOfHomotopy
public import SmoothAsphericalDimFour.Aspherical.ZeroHomology

/-!
# The complement of a set over the circle with an acyclic infinite cyclic covering

Let `S` be the unit sphere of a finite dimensional space `V`, and let `K ⊆ Circle × S` be closed and
a neighbourhood retract.  Suppose that the infinite cyclic covering `unroll K` is path connected and
has no homology in positive degrees.

* `isZero_homology_compl_of_acyclic`: the infinite cyclic covering of the complement of `K` has no
  homology in positive degrees, wherever `K` lies.  Nothing is said about degree zero.
* `compl_circle_of_acyclic`: if two independent linear functionals vanish on `K` and at a point
  outside of `K`, then this covering is also simply connected.

Nothing is asked of the shape of `K`.  `CircleDeformation.lean` has the same theorem for the complex
of a presentation, where no homology is used.

The proof.  Let `M = suspension K` be the double mapping cylinder of `K → Circle`.  Its covering is
simply connected and acyclic, so all maps from the boundary of a cube to it extend to the cube.
Therefore a family of points of `M` that is given near a closed set `A ⊆ X` extends to `X`, for each
compact neighbourhood retract `X` over the circle (`exists_family`).  This is used twice:

1. `X = Circle × [0, 1]`: a path from the lower to the upper apex, for each point of the circle.
2. `X = K × [0, 1]²`: a homotopy from the vertical paths over `K` to the paths of step 1.

By `exists_deformation_of_motion` this deforms `M` into the circle of its upper apexes, and
`CircleComplement.lean` applies.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace SmoothAsphericalDimFour.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open SmoothAsphericalDimFour.Construction
open SmoothAsphericalDimFour.Aspherical.PathsOver
open scoped unitInterval

noncomputable section

/-! ## 1. The integers act on the covering of a set over the circle -/

section Shift

variable {P : Type}

/-- The first coordinate moves by `n` times `2 π`. -/
def deckShift (M : Set (Circle × P)) (n : ℤ) (x : unroll M) : unroll M :=
  ⟨((x : ℝ × P).1 + (n : ℝ) * (2 * Real.pi), (x : ℝ × P).2), by
    show (Circle.exp ((x : ℝ × P).1 + (n : ℝ) * (2 * Real.pi)), (x : ℝ × P).2) ∈ M
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact x.2⟩

instance unrollAction (M : Set (Circle × P)) : MulAction (Multiplicative ℤ) ↥(unroll M) where
  smul n x := deckShift M (Multiplicative.toAdd n) x
  one_smul x := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show (x : ℝ × P).1 + ((0 : ℤ) : ℝ) * (2 * Real.pi) = (x : ℝ × P).1
    rw [Int.cast_zero, zero_mul, add_zero]
  mul_smul m n x := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show (x : ℝ × P).1 + ((Multiplicative.toAdd m + Multiplicative.toAdd n : ℤ) : ℝ) *
      (2 * Real.pi) = (x : ℝ × P).1 + ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) +
        ((Multiplicative.toAdd m : ℤ) : ℝ) * (2 * Real.pi)
    rw [Int.cast_add]
    ring

theorem unroll_smul_fst {M : Set (Circle × P)} (n : Multiplicative ℤ) (x : unroll M) :
    ((n • x : unroll M) : ℝ × P).1 =
      (x : ℝ × P).1 + ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) := rfl

theorem unroll_smul_snd {M : Set (Circle × P)} (n : Multiplicative ℤ) (x : unroll M) :
    ((n • x : unroll M) : ℝ × P).2 = (x : ℝ × P).2 := rfl

instance unrollContinuousAction [TopologicalSpace P] (M : Set (Circle × P)) :
    ContinuousConstSMul (Multiplicative ℤ) ↥(unroll M) where
  continuous_const_smul n := by
    have h₁ : Continuous fun x : unroll M =>
        (x : ℝ × P).1 + ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) :=
      (continuous_fst.comp continuous_subtypeVal).add continuous_const
    have h₂ : Continuous fun x : unroll M => (x : ℝ × P).2 :=
      continuous_snd.comp continuous_subtypeVal
    exact continuous_induced_rng.2 (h₁.prodMk h₂)

end Shift

/-! ## 2. The covering of a space over the circle -/

section Pull

variable {X : Type} [TopologicalSpace X]

/-- The graph of a map to the circle, as a set over the circle. -/
def graphOver (φ : C(X, Circle)) : Set (Circle × X) := {y | y.1 = φ y.2}

/-- The covering of `X` that belongs to a map to the circle. -/
def pullProj (φ : C(X, Circle)) (y : unroll (graphOver φ)) : X := (y : ℝ × X).2

theorem exp_eq_pullProj (φ : C(X, Circle)) (y : unroll (graphOver φ)) :
    Circle.exp (y : ℝ × X).1 = φ (pullProj φ y) := y.2

theorem continuous_pullProj (φ : C(X, Circle)) : Continuous (pullProj φ) :=
  continuous_snd.comp continuous_subtypeVal

theorem isQuotientMap_pullProj [CompactSpace X] [T2Space X] (φ : C(X, Circle)) :
    IsQuotientMap (pullProj φ) := by
  let Z : Set (ℝ × X) :=
    {y | y.1 ∈ Set.Icc (-Real.pi) Real.pi} ∩ {y | Circle.exp y.1 = φ y.2}
  have hZ : IsCompact Z := by
    have h₁ : IsCompact (Set.Icc (-Real.pi) Real.pi ×ˢ (Set.univ : Set X)) :=
      isCompact_Icc.prod isCompact_univ
    have h₂ : IsClosed Z := (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_eq (Circle.exp.continuous.comp continuous_fst) (φ.continuous.comp continuous_snd))
    exact h₁.of_isClosed_subset h₂ fun y hy => ⟨hy.1, Set.mem_univ _⟩
  haveI : CompactSpace Z := isCompact_iff_compactSpace.1 hZ
  let j : Z → unroll (graphOver φ) := fun y => ⟨(y : ℝ × X), y.2.2⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  have hp : Continuous (pullProj φ ∘ j) := (continuous_pullProj φ).comp hj
  have hs : Function.Surjective (pullProj φ ∘ j) := fun x =>
    ⟨⟨(Complex.arg (φ x : ℂ), x),
      ⟨(Complex.neg_pi_lt_arg (φ x : ℂ)).le, Complex.arg_le_pi (φ x : ℂ)⟩,
      Circle.exp_arg (φ x)⟩, rfl⟩
  exact IsQuotientMap.of_comp hj (continuous_pullProj φ)
    (IsClosedMap.isQuotientMap hp.isClosedMap hp hs)

theorem isQuotientCoveringMap_pullProj [CompactSpace X] [T2Space X] (φ : C(X, Circle)) :
    IsQuotientCoveringMap (pullProj φ) (Multiplicative ℤ) where
  toIsQuotientMap := isQuotientMap_pullProj φ
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    constructor
    · intro h
      have h' : Circle.exp (e₁ : ℝ × X).1 = Circle.exp (e₂ : ℝ × X).1 :=
        (exp_eq_pullProj φ e₁).trans ((congrArg φ h).trans (exp_eq_pullProj φ e₂).symm)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h'
      exact MulAction.mem_orbit_iff.2
        ⟨Multiplicative.ofAdd n, Subtype.ext (Prod.ext hn.symm h.symm)⟩
    · intro h
      obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.1 h
      rw [← hn]
      exact unroll_smul_snd n e₂
  disjoint e := by
    have hc : Continuous fun y : unroll (graphOver φ) => |(y : ℝ × X).1 - (e : ℝ × X).1| :=
      ((continuous_fst.comp continuous_subtypeVal).sub continuous_const).abs
    refine ⟨{y | |(y : ℝ × X).1 - (e : ℝ × X).1| < 1},
      (isOpen_lt hc continuous_const).mem_nhds ?_, ?_⟩
    · show |(e : ℝ × X).1 - (e : ℝ × X).1| < 1
      rw [sub_self, abs_zero]
      exact one_pos
    · rintro n ⟨_, ⟨y, hy, rfl⟩, hy'⟩
      have h₁ : |(y : ℝ × X).1 - (e : ℝ × X).1| < 1 := hy
      have h₂ : |(y : ℝ × X).1 + ((Multiplicative.toAdd n : ℤ) : ℝ) * (2 * Real.pi) -
        (e : ℝ × X).1| < 1 := hy'
      have h₃ := abs_lt.1 h₁
      have h₄ := abs_lt.1 h₂
      have hπ := Real.pi_gt_three
      have h₅ : Multiplicative.toAdd n = 0 := by
        by_contra hn
        rcases lt_or_gt_of_ne hn with h | h
        · have h₆ : ((Multiplicative.toAdd n : ℤ) : ℝ) ≤ -1 := by
            exact_mod_cast (show Multiplicative.toAdd n ≤ -1 by omega)
          have h₇ := mul_le_mul_of_nonneg_right h₆ (show 0 ≤ 2 * Real.pi by linarith)
          linarith [h₃.1, h₃.2, h₄.1, h₄.2]
        · have h₆ : (1 : ℝ) ≤ ((Multiplicative.toAdd n : ℤ) : ℝ) := by
            exact_mod_cast (show 1 ≤ Multiplicative.toAdd n by omega)
          have h₇ := mul_le_mul_of_nonneg_right h₆ (show 0 ≤ 2 * Real.pi by linarith)
          linarith [h₃.1, h₃.2, h₄.1, h₄.2]
      exact Multiplicative.toAdd.injective h₅

/-- **Families of points of a set over the circle.**  Let `M ⊆ Circle × P` have a weakly
contractible infinite cyclic covering.  Let `X` be a compact neighbourhood retract with a map `φ` to
the circle.  A function `g` on `X` with values `(δ, p)` stands for the family of the points
`(φ x · exp (i δ), p)`.  If such a family in `M` is given near the closed set `A`, then there is one
on `X` with the same values on `A`. -/
theorem exists_family [CompactSpace X] [T2Space X] (hX : IsEuclideanRetract X) (φ : C(X, Circle))
    {P : Type} [TopologicalSpace P] {M : Set (Circle × P)}
    (hT : WeaklyContractible (Set.univ : Set ↥(unroll M))) {A O : Set X} (hA : IsClosed A)
    (hO : IsOpen O) (hAO : A ⊆ O) {g₀ : X → ℝ × P} (hg₀ : ContinuousOn g₀ O)
    (hM : ∀ x ∈ O, (φ x * Circle.exp (g₀ x).1, (g₀ x).2) ∈ M) :
    ∃ g : C(X, ℝ × P), (∀ x, (φ x * Circle.exp (g x).1, (g x).2) ∈ M) ∧ ∀ x ∈ A, g x = g₀ x := by
  classical
  obtain ⟨t₀, -⟩ := hT.1
  have hmem : ∀ y : unroll (graphOver φ), pullProj φ y ∈ O →
      ((y : ℝ × X).1 + (g₀ (pullProj φ y)).1, (g₀ (pullProj φ y)).2) ∈ unroll M := by
    intro y hy
    show (Circle.exp ((y : ℝ × X).1 + (g₀ (pullProj φ y)).1), (g₀ (pullProj φ y)).2) ∈ M
    rw [Circle.exp_add, exp_eq_pullProj φ y]
    exact hM _ hy
  let f : unroll (graphOver φ) → unroll M := fun y =>
    if hy : pullProj φ y ∈ O then ⟨_, hmem y hy⟩ else t₀
  have hf₀ : ∀ y, pullProj φ y ∈ O →
      (f y : ℝ × P) = ((y : ℝ × X).1 + (g₀ (pullProj φ y)).1, (g₀ (pullProj φ y)).2) :=
    fun y hy => congrArg Subtype.val (dif_pos hy)
  have hf : ContinuousOn f (pullProj φ ⁻¹' O) := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h₁ : ContinuousOn (fun y : unroll (graphOver φ) => g₀ (pullProj φ y))
        (pullProj φ ⁻¹' O) := hg₀.comp (continuous_pullProj φ).continuousOn fun _ hy => hy
    have h₂ : ContinuousOn (fun y : unroll (graphOver φ) => (y : ℝ × X).1) (pullProj φ ⁻¹' O) :=
      (continuous_fst.comp continuous_subtypeVal).continuousOn
    have h₃ : ContinuousOn (fun y : unroll (graphOver φ) => (g₀ (pullProj φ y)).1)
        (pullProj φ ⁻¹' O) := continuous_fst.comp_continuousOn h₁
    have h₄ : ContinuousOn (fun y : unroll (graphOver φ) => (g₀ (pullProj φ y)).2)
        (pullProj φ ⁻¹' O) := continuous_snd.comp_continuousOn h₁
    have h₅ : ContinuousOn (fun y : unroll (graphOver φ) =>
        (y : ℝ × X).1 + (g₀ (pullProj φ y)).1) (pullProj φ ⁻¹' O) := h₂.add h₃
    exact (h₅.prodMk h₄).congr fun y hy => hf₀ y hy
  have hfm : ∀ y ∈ pullProj φ ⁻¹' O, ∀ m : Multiplicative ℤ, f (m • y) = m • f y := by
    intro y hy m
    have e₁ := hf₀ (m • y) hy
    have e₂ := hf₀ y hy
    refine Subtype.ext (Prod.ext ?_ ?_)
    · have a₁ : (f (m • y) : ℝ × P).1 =
          (y : ℝ × X).1 + ((Multiplicative.toAdd m : ℤ) : ℝ) * (2 * Real.pi) +
            (g₀ (pullProj φ y)).1 := congrArg Prod.fst e₁
      have a₂ : (f y : ℝ × P).1 = (y : ℝ × X).1 + (g₀ (pullProj φ y)).1 := congrArg Prod.fst e₂
      rw [unroll_smul_fst, a₁, a₂]
      ring
    · exact (congrArg Prod.snd e₁).trans (congrArg Prod.snd e₂).symm
  obtain ⟨F, hF, hFA⟩ := WeaklyContractible.exists_equivariant_extension hX
    (isQuotientCoveringMap_pullProj φ) hT hA hO hAO hf hfm
  -- the difference of the first coordinates does not change under the group
  have c₁ : Continuous fun y : unroll (graphOver φ) => (F y : ℝ × P).1 - (y : ℝ × X).1 :=
    (continuous_fst.comp (continuous_subtypeVal.comp F.continuous)).sub
      (continuous_fst.comp continuous_subtypeVal)
  have c₂ : Continuous fun y : unroll (graphOver φ) => (F y : ℝ × P).2 :=
    continuous_snd.comp (continuous_subtypeVal.comp F.continuous)
  let d : C(unroll (graphOver φ), ℝ × P) :=
    ⟨fun y => ((F y : ℝ × P).1 - (y : ℝ × X).1, (F y : ℝ × P).2), c₁.prodMk c₂⟩
  have hd : ∀ a b : unroll (graphOver φ), pullProj φ a = pullProj φ b → d a = d b := by
    intro a b h
    obtain ⟨m, hm⟩ := MulAction.mem_orbit_iff.1
      ((isQuotientCoveringMap_pullProj φ).apply_eq_iff_mem_orbit.1 h)
    subst hm
    have e : (F (m • b) : ℝ × P).1 =
        (F b : ℝ × P).1 + ((Multiplicative.toAdd m : ℤ) : ℝ) * (2 * Real.pi) :=
      congrArg (fun t : unroll M => (t : ℝ × P).1) (hF m b)
    have e' : (F (m • b) : ℝ × P).2 = (F b : ℝ × P).2 :=
      (congrArg (fun t : unroll M => (t : ℝ × P).2) (hF m b)).trans (unroll_smul_snd m (F b))
    refine Prod.ext ?_ e'
    show (F (m • b) : ℝ × P).1 - ((b : ℝ × X).1 + ((Multiplicative.toAdd m : ℤ) : ℝ) *
      (2 * Real.pi)) = (F b : ℝ × P).1 - (b : ℝ × X).1
    rw [e]
    ring
  let p : C(unroll (graphOver φ), X) := ⟨pullProj φ, continuous_pullProj φ⟩
  have hq : IsQuotientMap p := isQuotientMap_pullProj φ
  obtain ⟨g, hg⟩ : ∃ g : C(X, ℝ × P), ∀ y, g (pullProj φ y) = d y :=
    ⟨hq.lift d fun a b h => hd a b h, fun y =>
      DFunLike.congr_fun (hq.lift_comp d fun a b h => hd a b h) y⟩
  refine ⟨g, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y, pullProj φ y = x := hq.surjective x
    rw [hg y, ← exp_eq_pullProj φ y]
    show (Circle.exp (y : ℝ × X).1 * Circle.exp ((F y : ℝ × P).1 - (y : ℝ × X).1),
      (F y : ℝ × P).2) ∈ M
    rw [← Circle.exp_add, add_sub_cancel]
    exact (F y).2
  · obtain ⟨y, rfl⟩ : ∃ y, pullProj φ y = x := hq.surjective x
    have e₁ : F y = f y := hFA y hx
    have e₂ := hf₀ y (hAO hx)
    have e₃ : (F y : ℝ × P).1 = (y : ℝ × X).1 + (g₀ (pullProj φ y)).1 :=
      (congrArg (fun t : unroll M => (t : ℝ × P).1) e₁).trans (congrArg Prod.fst e₂)
    have e₂' := congrArg Prod.snd e₂
    have e₄ : (F y : ℝ × P).2 = (g₀ (pullProj φ y)).2 :=
      (congrArg (fun t : unroll M => (t : ℝ × P).2) e₁).trans e₂'
    rw [hg y]
    refine Prod.ext ?_ e₄
    show (F y : ℝ × P).1 - (y : ℝ × X).1 = (g₀ (pullProj φ y)).1
    rw [e₃, add_sub_cancel_left]

end Pull

/-! ## 3. The circle is a neighbourhood retract -/

theorem isEuclideanRetract_circle : IsEuclideanRetract Circle := by
  have ci : Continuous fun z : Circle => (z : ℂ) := continuous_subtypeVal
  have hi : IsInducing fun z : Circle => (z : ℂ) :=
    (ci.isClosedEmbedding Circle.coe_injective).isInducing
  let c : (Bool → ℝ) → ℂ := fun v => (v true : ℂ) + (v false : ℂ) * Complex.I
  have hc : Continuous c := (Complex.continuous_ofReal.comp (continuous_apply true)).add
    ((Complex.continuous_ofReal.comp (continuous_apply false)).mul continuous_const)
  have ce : Continuous fun (z : Circle) (b : Bool) => cond b (z : ℂ).re (z : ℂ).im := by
    refine continuous_pi ?_
    rintro (_ | _)
    · exact Complex.continuous_im.comp ci
    · exact Complex.continuous_re.comp ci
  have hce : ∀ z : Circle, c (fun b => cond b (z : ℂ).re (z : ℂ).im) = z := fun z =>
    Complex.re_add_im (z : ℂ)
  have hR : ContinuousOn (fun v => Circle.exp (Complex.arg (c v))) {v | c v ≠ 0} := by
    refine hi.continuousOn_iff.2 ?_
    have h₁ : ContinuousOn (fun v => c v / ((‖c v‖ : ℝ) : ℂ)) {v | c v ≠ 0} :=
      hc.continuousOn.div (Complex.continuous_ofReal.comp hc.norm).continuousOn
        fun v hv => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    refine h₁.congr fun v hv => ?_
    have h₂ : ((‖c v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
    show Complex.exp ((Complex.arg (c v) : ℂ) * Complex.I) = c v / ((‖c v‖ : ℝ) : ℂ)
    rw [eq_div_iff h₂, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I (c v)
  refine ⟨Bool, inferInstance, ⟨_, ce⟩, {v | c v ≠ 0}, fun v => Circle.exp (Complex.arg (c v)),
    isOpen_ne_fun hc continuous_const, hR, fun z => ⟨?_, ?_⟩⟩
  · show c (fun b => cond b (z : ℂ).re (z : ℂ).im) ≠ 0
    rw [hce]
    exact Circle.coe_ne_zero z
  · show Circle.exp (Complex.arg (c fun b => cond b (z : ℂ).re (z : ℂ).im)) = z
    rw [hce]
    exact Circle.exp_arg z

/-! ## 4. A path between the apexes for each point of the circle -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem apex_mem_suspension (K : Set (Circle × Metric.sphere (0 : V) 1)) (z : Circle) {ε : ℝ}
    (hε : |ε| = 1) : (z, ((0 : V), ε)) ∈ suspension K := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)

theorem exists_apex_paths {K : Set (Circle × Metric.sphere (0 : V) 1)}
    (hT : WeaklyContractible (Set.univ : Set ↥(unroll (suspension K)))) :
    ∃ g : C(Circle × I, ℝ × (V × ℝ)),
      (∀ x, (x.1 * Circle.exp (g x).1, (g x).2) ∈ suspension K) ∧
        (∀ z, g (z, 0) = (0, (0, -1))) ∧ ∀ z, g (z, 1) = (0, (0, 1)) := by
  let φ : C(Circle × I, Circle) := ⟨Prod.fst, continuous_fst⟩
  have c : Continuous fun x : Circle × I => 2 * (x.2 : ℝ) - 1 :=
    (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const
  let O : Set (Circle × I) := {x | 2 * (x.2 : ℝ) - 1 ≠ 0}
  let A : Set (Circle × I) := {x | 2 * (x.2 : ℝ) - 1 = -1} ∪ {x | 2 * (x.2 : ℝ) - 1 = 1}
  have hO : IsOpen O := isOpen_ne_fun c continuous_const
  have hA : IsClosed A := (isClosed_eq c continuous_const).union (isClosed_eq c continuous_const)
  have hAO : A ⊆ O := by
    rintro x (h | h)
    · have h' : 2 * (x.2 : ℝ) - 1 = -1 := h
      show 2 * (x.2 : ℝ) - 1 ≠ 0
      rw [h']
      norm_num
    · have h' : 2 * (x.2 : ℝ) - 1 = 1 := h
      show 2 * (x.2 : ℝ) - 1 ≠ 0
      rw [h']
      norm_num
  let ε : Circle × I → ℝ := fun x => (2 * (x.2 : ℝ) - 1) / |2 * (x.2 : ℝ) - 1|
  have hε : ContinuousOn ε O :=
    c.continuousOn.div c.abs.continuousOn fun x hx => abs_ne_zero.2 hx
  have hε' : ∀ x ∈ O, |ε x| = 1 := by
    intro x hx
    have hx' : |2 * (x.2 : ℝ) - 1| ≠ 0 := abs_ne_zero.2 hx
    show |(2 * (x.2 : ℝ) - 1) / abs (2 * (x.2 : ℝ) - 1)| = 1
    rw [abs_div, abs_abs, div_self hx']
  obtain ⟨g, hg, hgA⟩ := exists_family (isEuclideanRetract_circle.prod isEuclideanRetract_interval)
    φ hT hA hO hAO (g₀ := fun x => ((0 : ℝ), ((0 : V), ε x)))
    (continuousOn_const.prodMk (continuousOn_const.prodMk hε)) fun x hx => by
      show (φ x * Circle.exp 0, ((0 : V), ε x)) ∈ suspension K
      rw [Circle.exp_zero, mul_one]
      exact apex_mem_suspension K _ (hε' x hx)
  refine ⟨g, hg, fun z => ?_, fun z => ?_⟩
  · have e : 2 * ((0 : I) : ℝ) - 1 = -1 := by
      show 2 * (0 : ℝ) - 1 = -1
      norm_num
    have e' : ε (z, 0) = -1 := by
      show (2 * ((0 : I) : ℝ) - 1) / |2 * ((0 : I) : ℝ) - 1| = -1
      rw [e, abs_neg, abs_one, div_one]
    exact (hgA (z, 0) (Or.inl e)).trans
      (congrArg (fun s : ℝ => ((0 : ℝ), ((0 : V), s))) e')
  · have e : 2 * ((1 : I) : ℝ) - 1 = 1 := by
      show 2 * (1 : ℝ) - 1 = 1
      norm_num
    have e' : ε (z, 1) = 1 := by
      show (2 * ((1 : I) : ℝ) - 1) / |2 * ((1 : I) : ℝ) - 1| = 1
      rw [e, abs_one, div_one]
    exact (hgA (z, 1) (Or.inr e)).trans
      (congrArg (fun s : ℝ => ((0 : ℝ), ((0 : V), s))) e')

/-! ## 5. The homotopy over `K` -/

/-- A function on the square: it is `s` for `u = 0` and `u = 1`, at most `0` for `s = 0`, at least
`1` for `s = 1`, and `3 s - 1` for `u = 1 / 2`. -/
def edgeStretch (q : I × I) : ℝ :=
  (q.2 : ℝ) + 2 * min (q.1 : ℝ) (1 - (q.1 : ℝ)) * (2 * (q.2 : ℝ) - 1)

theorem continuous_edgeStretch : Continuous edgeStretch := by
  have c₁ : Continuous fun q : I × I => (q.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  have c₂ : Continuous fun q : I × I => (q.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  have c₃ : Continuous fun q : I × I => 1 - (q.1 : ℝ) := continuous_const.sub c₁
  have c₄ : Continuous fun q : I × I => 2 * min (q.1 : ℝ) (1 - (q.1 : ℝ)) :=
    continuous_const.mul (c₁.min c₃)
  have c₅ : Continuous fun q : I × I => 2 * (q.2 : ℝ) - 1 :=
    (continuous_const.mul c₂).sub continuous_const
  have c₆ : Continuous fun q : I × I =>
      2 * min (q.1 : ℝ) (1 - (q.1 : ℝ)) * (2 * (q.2 : ℝ) - 1) := c₄.mul c₅
  exact c₂.add c₆

theorem edgeStretch_half {q : I × I} (h : (q.1 : ℝ) = 1 / 2) :
    edgeStretch q = 3 * (q.2 : ℝ) - 1 := by
  have e : min (q.1 : ℝ) (1 - (q.1 : ℝ)) = 1 / 2 := by
    rw [h, min_eq_left (show (1 / 2 : ℝ) ≤ 1 - 1 / 2 by norm_num)]
  show (q.2 : ℝ) + 2 * min (q.1 : ℝ) (1 - (q.1 : ℝ)) * (2 * (q.2 : ℝ) - 1) = 3 * (q.2 : ℝ) - 1
  rw [e]
  ring

theorem edgeStretch_left (s : I) : edgeStretch (0, s) = s := by
  have e : min ((0 : I) : ℝ) (1 - ((0 : I) : ℝ)) = 0 :=
    min_eq_left (show (0 : ℝ) ≤ 1 - 0 by norm_num)
  show (s : ℝ) + 2 * min ((0 : I) : ℝ) (1 - ((0 : I) : ℝ)) * (2 * (s : ℝ) - 1) = s
  rw [e, mul_zero, zero_mul, add_zero]

theorem edgeStretch_right (s : I) : edgeStretch (1, s) = s := by
  have e : min ((1 : I) : ℝ) (1 - ((1 : I) : ℝ)) = 0 :=
    (min_eq_right (show (1 : ℝ) - 1 ≤ 1 by norm_num)).trans (sub_self (1 : ℝ))
  show (s : ℝ) + 2 * min ((1 : I) : ℝ) (1 - ((1 : I) : ℝ)) * (2 * (s : ℝ) - 1) = s
  rw [e, mul_zero, zero_mul, add_zero]

theorem min_nonneg_of_interval (u : I) : 0 ≤ min (u : ℝ) (1 - (u : ℝ)) :=
  le_min u.2.1 (sub_nonneg.2 u.2.2)

theorem edgeStretch_bottom (u : I) : edgeStretch (u, 0) ≤ 0 := by
  have h := min_nonneg_of_interval u
  show (0 : ℝ) + 2 * min (u : ℝ) (1 - (u : ℝ)) * (2 * (0 : ℝ) - 1) ≤ 0
  linarith

theorem edgeStretch_top (u : I) : 1 ≤ edgeStretch (u, 1) := by
  have h := min_nonneg_of_interval u
  show (1 : ℝ) ≤ (1 : ℝ) + 2 * min (u : ℝ) (1 - (u : ℝ)) * (2 * (1 : ℝ) - 1)
  linarith

/-- Two maps that agree where `r < 0` and where `1 < r` are glued along `u = 1 / 2`. -/
theorem continuousOn_glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {u r : X → ℝ}
    (hu : Continuous u) (hr : Continuous r) {a₀ a₁ : X → Y} (h₀ : Continuous a₀)
    (h₁ : Continuous a₁) (h : ∀ x, r x < 0 ∨ 1 < r x → a₀ x = a₁ x) :
    ContinuousOn (fun x => if u x < 1 / 2 then a₀ x else a₁ x)
      ({x | u x ≠ 1 / 2} ∪ ({x | r x < 0} ∪ {x | 1 < r x})) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy (u x) (1 / 2) with hx' | hx' | hx'
  · refine h₀.continuousAt.congr (Filter.eventuallyEq_of_mem
      ((isOpen_lt hu continuous_const).mem_nhds hx') fun y hy => ?_)
    have hy' : u y < 1 / 2 := hy
    exact (if_pos hy').symm
  · have hx₁ : r x < 0 ∨ 1 < r x := Or.resolve_left hx fun h' => h' hx'
    have ho : IsOpen ({x | r x < 0} ∪ {x | 1 < r x}) :=
      (isOpen_lt hr continuous_const).union (isOpen_lt continuous_const hr)
    refine h₀.continuousAt.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hx₁) fun y hy => ?_)
    show a₀ y = if u y < 1 / 2 then a₀ y else a₁ y
    by_cases hy' : u y < 1 / 2
    · exact (if_pos hy').symm
    · exact (h y hy).trans (if_neg hy').symm
  · refine h₁.continuousAt.congr (Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const hu).mem_nhds hx') fun y hy => ?_)
    have hy' : ¬ u y < 1 / 2 := not_lt.2 (le_of_lt hy)
    exact (if_neg hy').symm

theorem exists_cone_motion {K : Set (Circle × Metric.sphere (0 : V) 1)} [CompactSpace K]
    (hR : IsEuclideanRetract K)
    (hT : WeaklyContractible (Set.univ : Set ↥(unroll (suspension K))))
    (g₁ : C(Circle × I, ℝ × (V × ℝ)))
    (h₁ : ∀ x, (x.1 * Circle.exp (g₁ x).1, (g₁ x).2) ∈ suspension K)
    (h₁₀ : ∀ z, g₁ (z, 0) = (0, (0, -1))) (h₁₁ : ∀ z, g₁ (z, 1) = (0, (0, 1))) :
    ∃ g : C(K × (I × I), ℝ × (V × ℝ)),
      (∀ x, (toCircle K x.1 * Circle.exp (g x).1, (g x).2) ∈ suspension K) ∧
        (∀ k s, g (k, (0, s)) = (0, (coneCylinder K (k, s) : Circle × (V × ℝ)).2)) ∧
          (∀ k s, g (k, (1, s)) = g₁ (toCircle K k, s)) ∧
            (∀ k u, g (k, (u, 0)) = (0, (0, -1))) ∧ ∀ k u, g (k, (u, 1)) = (0, (0, 1)) := by
  let φ : C(K × (I × I), Circle) := (toCircle K).comp ⟨Prod.fst, continuous_fst⟩
  let τ : K × (I × I) → I := fun x => clamp (edgeStretch x.2)
  have cr : Continuous fun x : K × (I × I) => edgeStretch x.2 :=
    continuous_edgeStretch.comp continuous_snd
  have cτ : Continuous τ := clamp.continuous.comp cr
  have cu : Continuous fun x : K × (I × I) => (x.2.1 : ℝ) :=
    continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)
  have cs : Continuous fun x : K × (I × I) => (x.2.2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  let a₀ : K × (I × I) → ℝ × (V × ℝ) := fun x =>
    ((0 : ℝ), (coneCylinder K (x.1, τ x) : Circle × (V × ℝ)).2)
  let a₁ : K × (I × I) → ℝ × (V × ℝ) := fun x => g₁ (toCircle K x.1, τ x)
  have ca₀ : Continuous a₀ := continuous_const.prodMk (continuous_snd.comp
    (continuous_subtypeVal.comp ((coneCylinder K).continuous.comp (continuous_fst.prodMk cτ))))
  have ca₁ : Continuous a₁ :=
    g₁.continuous.comp (((toCircle K).continuous.comp continuous_fst).prodMk cτ)
  have low₀ : ∀ x, edgeStretch x.2 ≤ 0 → a₀ x = (0, (0, -1)) := by
    intro x hx
    have e : τ x = 0 := clamp_of_nonpos hx
    exact congrArg (fun t : suspension K => ((0 : ℝ), (t : Circle × (V × ℝ)).2))
      ((congrArg (fun s => coneCylinder K (x.1, s)) e).trans (coneCylinder_zero K x.1))
  have low₁ : ∀ x, edgeStretch x.2 ≤ 0 → a₁ x = (0, (0, -1)) := by
    intro x hx
    have e : τ x = 0 := clamp_of_nonpos hx
    exact (congrArg (fun s => g₁ (toCircle K x.1, s)) e).trans (h₁₀ _)
  have high₀ : ∀ x, 1 ≤ edgeStretch x.2 → a₀ x = (0, (0, 1)) := by
    intro x hx
    have e : τ x = 1 := clamp_of_one_le hx
    exact congrArg (fun t : suspension K => ((0 : ℝ), (t : Circle × (V × ℝ)).2))
      ((congrArg (fun s => coneCylinder K (x.1, s)) e).trans (coneCylinder_one K x.1))
  have high₁ : ∀ x, 1 ≤ edgeStretch x.2 → a₁ x = (0, (0, 1)) := by
    intro x hx
    have e : τ x = 1 := clamp_of_one_le hx
    exact (congrArg (fun s => g₁ (toCircle K x.1, s)) e).trans (h₁₁ _)
  let g₀ : K × (I × I) → ℝ × (V × ℝ) := fun x => if (x.2.1 : ℝ) < 1 / 2 then a₀ x else a₁ x
  let O : Set (K × (I × I)) :=
    {x | (x.2.1 : ℝ) ≠ 1 / 2} ∪ ({x | edgeStretch x.2 < 0} ∪ {x | 1 < edgeStretch x.2})
  let A : Set (K × (I × I)) :=
    ({x | (x.2.1 : ℝ) = 0} ∪ {x | (x.2.1 : ℝ) = 1}) ∪
      ({x | (x.2.2 : ℝ) = 0} ∪ {x | (x.2.2 : ℝ) = 1})
  have hO : IsOpen O := (isOpen_ne_fun cu continuous_const).union
    ((isOpen_lt cr continuous_const).union (isOpen_lt continuous_const cr))
  have hA : IsClosed A :=
    ((isClosed_eq cu continuous_const).union (isClosed_eq cu continuous_const)).union
      ((isClosed_eq cs continuous_const).union (isClosed_eq cs continuous_const))
  have hAO : A ⊆ O := by
    rintro x ((h | h) | (h | h))
    · have h' : (x.2.1 : ℝ) = 0 := h
      refine Or.inl ?_
      show (x.2.1 : ℝ) ≠ 1 / 2
      rw [h']
      norm_num
    · have h' : (x.2.1 : ℝ) = 1 := h
      refine Or.inl ?_
      show (x.2.1 : ℝ) ≠ 1 / 2
      rw [h']
      norm_num
    · have h' : (x.2.2 : ℝ) = 0 := h
      by_cases hu : (x.2.1 : ℝ) = 1 / 2
      · refine Or.inr (Or.inl ?_)
        show edgeStretch x.2 < 0
        rw [edgeStretch_half hu, h']
        norm_num
      · exact Or.inl hu
    · have h' : (x.2.2 : ℝ) = 1 := h
      by_cases hu : (x.2.1 : ℝ) = 1 / 2
      · refine Or.inr (Or.inr ?_)
        show 1 < edgeStretch x.2
        rw [edgeStretch_half hu, h']
        norm_num
      · exact Or.inl hu
  have hg₀ : ContinuousOn g₀ O := by
    refine continuousOn_glue cu cr ca₀ ca₁ fun x hx => ?_
    rcases hx with hx | hx
    · exact (low₀ x hx.le).trans (low₁ x hx.le).symm
    · exact (high₀ x hx.le).trans (high₁ x hx.le).symm
  have hM : ∀ x ∈ O, (φ x * Circle.exp (g₀ x).1, (g₀ x).2) ∈ suspension K := by
    intro x _
    by_cases hu : (x.2.1 : ℝ) < 1 / 2
    · have e : g₀ x = a₀ x := if_pos hu
      rw [e]
      show (φ x * Circle.exp 0, (coneCylinder K (x.1, τ x) : Circle × (V × ℝ)).2) ∈ suspension K
      rw [Circle.exp_zero, mul_one]
      exact (coneCylinder K (x.1, τ x)).2
    · have e : g₀ x = a₁ x := if_neg hu
      rw [e]
      exact h₁ (toCircle K x.1, τ x)
  obtain ⟨g, hg, hgA⟩ := exists_family
    (hR.prod (isEuclideanRetract_interval.prod isEuclideanRetract_interval)) φ hT hA hO hAO hg₀ hM
  refine ⟨g, hg, fun k s => ?_, fun k s => ?_, fun k u => ?_, fun k u => ?_⟩
  · have e₁ : g₀ (k, (0, s)) = a₀ (k, (0, s)) :=
      if_pos (show ((0 : I) : ℝ) < 1 / 2 from (show (0 : ℝ) < 1 / 2 by norm_num))
    have e₂ : τ (k, (0, s)) = s := (congrArg clamp (edgeStretch_left s)).trans (clamp_coe s)
    exact (hgA (k, (0, s)) (Or.inl (Or.inl rfl))).trans (e₁.trans
      (congrArg (fun t : I => ((0 : ℝ), (coneCylinder K (k, t) : Circle × (V × ℝ)).2)) e₂))
  · have e₁ : g₀ (k, (1, s)) = a₁ (k, (1, s)) :=
      if_neg (show ¬ ((1 : I) : ℝ) < 1 / 2 from (show ¬ (1 : ℝ) < 1 / 2 by norm_num))
    have e₂ : τ (k, (1, s)) = s := (congrArg clamp (edgeStretch_right s)).trans (clamp_coe s)
    exact (hgA (k, (1, s)) (Or.inl (Or.inr rfl))).trans (e₁.trans
      (congrArg (fun t : I => g₁ (toCircle K k, t)) e₂))
  · refine (hgA (k, (u, 0)) (Or.inr (Or.inl rfl))).trans ?_
    by_cases hu : (u : ℝ) < 1 / 2
    · exact (if_pos hu).trans (low₀ (k, (u, 0)) (edgeStretch_bottom u))
    · exact (if_neg hu).trans (low₁ (k, (u, 0)) (edgeStretch_bottom u))
  · refine (hgA (k, (u, 1)) (Or.inr (Or.inr rfl))).trans ?_
    by_cases hu : (u : ℝ) < 1 / 2
    · exact (if_pos hu).trans (high₀ (k, (u, 1)) (edgeStretch_top u))
    · exact (if_neg hu).trans (high₁ (k, (u, 1)) (edgeStretch_top u))

/-! ## 6. The paths over the circle and their motion

The two families are definitions of their own, and `proj` and `run` are computed for each of them.
So two members are compared by their points and paths, one after the other.  Comparing them as a
whole by `rfl` would unfold the exponential function. -/

/-- The point over the circle that belongs to a point `z` and to `(δ, p)`: it is
`(z · exp (i δ), p)`. -/
def pointAt (z : Circle) (q : ℝ × (V × ℝ)) : Circle × (V × ℝ) := (z * Circle.exp q.1, q.2)

theorem pointAt_zero (z : Circle) (p : V × ℝ) : pointAt z (0, p) = (z, p) := by
  show (z * Circle.exp 0, p) = (z, p)
  rw [Circle.exp_zero, mul_one]

theorem continuous_pointAt {X : Type} [TopologicalSpace X] {β : X → Circle}
    {q : X → ℝ × (V × ℝ)} (hβ : Continuous β) (hq : Continuous q) :
    Continuous fun x => pointAt (β x) (q x) := by
  have c : Continuous fun x => β x * Circle.exp (q x).1 :=
    hβ.mul (Circle.exp.continuous.comp (continuous_fst.comp hq))
  exact c.prodMk (continuous_snd.comp hq)

theorem pointAt_congr {K : Set (Circle × Metric.sphere (0 : V) 1)} (z : Circle)
    {q q' : ℝ × (V × ℝ)} (e : q = q') (h : pointAt z q ∈ suspension K)
    (h' : pointAt z q' ∈ suspension K) :
    (⟨pointAt z q, h⟩ : suspension K) = ⟨pointAt z q', h'⟩ :=
  Subtype.ext (congrArg (pointAt z) e)

/-- A continuous family of paths from the lower to the upper apexes.  The path of `x` lies over the
points `β x · exp (i δ)`, where `δ` is the first coordinate of `q (x, s)`. -/
def pointPaths {K : Set (Circle × Metric.sphere (0 : V) 1)} {X : Type} [TopologicalSpace X]
    (β : C(X, Circle)) (q : X × I → ℝ × (V × ℝ)) (hq : Continuous q)
    (h : ∀ x : X × I, pointAt (β x.1) (q x) ∈ suspension K)
    (h₀ : ∀ x, q (x, 0) = (0, (0, -1))) (h₁ : ∀ x, q (x, 1) = (0, (0, 1))) :
    C(X, PathsOver (lowerApex K) (upperApex K)) :=
  family (a := lowerApex K) (b := upperApex K) β (fun x => ⟨pointAt (β x.1) (q x), h x⟩)
    ((continuous_pointAt (β := fun x : X × I => β x.1) (β.continuous.comp continuous_fst)
      hq).subtype_mk h)
    (fun x => Subtype.ext ((congrArg (pointAt (β x)) (h₀ x)).trans (pointAt_zero (β x) (0, -1))))
    fun x => Subtype.ext ((congrArg (pointAt (β x)) (h₁ x)).trans (pointAt_zero (β x) (0, 1)))

section Motion

variable {K : Set (Circle × Metric.sphere (0 : V) 1)}
  (g₁ : C(Circle × I, ℝ × (V × ℝ))) (h₁ : ∀ x : Circle × I, pointAt x.1 (g₁ x) ∈ suspension K)
  (h₁₀ : ∀ z, g₁ (z, 0) = (0, (0, -1))) (h₁₁ : ∀ z, g₁ (z, 1) = (0, (0, 1)))
  (g : C(K × (I × I), ℝ × (V × ℝ)))
  (hg : ∀ x : K × (I × I), pointAt (toCircle K x.1) (g x) ∈ suspension K)
  (hg₂ : ∀ k u, g (k, (u, 0)) = (0, (0, -1))) (hg₃ : ∀ k u, g (k, (u, 1)) = (0, (0, 1)))

/-- The paths of the points of the circle. -/
def circlePaths : C(Circle, PathsOver (lowerApex K) (upperApex K)) :=
  pointPaths (ContinuousMap.id Circle) (fun x => g₁ x) g₁.continuous h₁ h₁₀ h₁₁

theorem proj_circlePaths (z : Circle) :
    proj (lowerApex K) (upperApex K) (circlePaths g₁ h₁ h₁₀ h₁₁ z) = z := rfl

theorem run_circlePaths (z : Circle) (s : I) :
    run (circlePaths g₁ h₁ h₁₀ h₁₁ z) s =
      (⟨pointAt z (g₁ (z, s)), h₁ (z, s)⟩ : suspension K) := rfl

/-- The paths of the points of `K`, at the time `u` of the motion. -/
def conePaths : C(I × K, PathsOver (lowerApex K) (upperApex K)) :=
  pointPaths ((toCircle K).comp ⟨Prod.snd, continuous_snd⟩)
    (fun x : (I × K) × I => g (x.1.2, (x.1.1, x.2)))
    (g.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
    (fun x => hg (x.1.2, (x.1.1, x.2))) (fun x => hg₂ x.2 x.1) fun x => hg₃ x.2 x.1

theorem proj_conePaths (u : I) (k : K) :
    proj (lowerApex K) (upperApex K) (conePaths g hg hg₂ hg₃ (u, k)) = toCircle K k := rfl

theorem run_conePaths (u : I) (k : K) (s : I) :
    run (conePaths g hg hg₂ hg₃ (u, k)) s =
      (⟨pointAt (toCircle K k) (g (k, (u, s))), hg (k, (u, s))⟩ : suspension K) := rfl

theorem coneCylinder_fst (k : K) (s : I) :
    (coneCylinder K (k, s) : Circle × (V × ℝ)).1 = toCircle K k := rfl

theorem mk_snd_eq {A B : Type} {a : A} {p : A × B} (h : p.1 = a) : (a, p.2) = p :=
  Prod.ext h.symm rfl

/-- At the time `0` the paths over `K` are the vertical ones. -/
theorem run_conePaths_zero
    (hg₀ : ∀ k s, g (k, (0, s)) = (0, (coneCylinder K (k, s) : Circle × (V × ℝ)).2))
    (k : K) (s : I) : run (conePaths g hg hg₂ hg₃ (0, k)) s = coneCylinder K (k, s) := by
  refine (run_conePaths g hg hg₂ hg₃ 0 k s).trans (Subtype.ext ?_)
  exact ((congrArg (pointAt (toCircle K k)) (hg₀ k s)).trans
    (pointAt_zero (toCircle K k) (coneCylinder K (k, s) : Circle × (V × ℝ)).2)).trans
      (mk_snd_eq (coneCylinder_fst k s))

/-- At the time `1` the path of a point of `K` depends on its point of the circle only. -/
theorem conePaths_one (hg₁ : ∀ k s, g (k, (1, s)) = g₁ (toCircle K k, s)) (k : K) :
    conePaths g hg hg₂ hg₃ (1, k) = circlePaths g₁ h₁ h₁₀ h₁₁ (toCircle K k) := by
  refine PathsOver.ext ?_ fun s => ?_
  · exact (proj_conePaths g hg hg₂ hg₃ 1 k).trans
      (proj_circlePaths g₁ h₁ h₁₀ h₁₁ (toCircle K k)).symm
  · exact ((run_conePaths g hg hg₂ hg₃ 1 k s).trans
      (pointAt_congr (toCircle K k) (hg₁ k s) (hg (k, (1, s))) (h₁ (toCircle K k, s)))).trans
        (run_circlePaths g₁ h₁ h₁₀ h₁₁ (toCircle K k) s).symm

end Motion

/-- The paths from the lower to the upper apexes, and the motion of the vertical paths over `K` to
these paths. -/
theorem exists_motion {K : Set (Circle × Metric.sphere (0 : V) 1)} [CompactSpace K]
    (hR : IsEuclideanRetract K)
    (hT : WeaklyContractible (Set.univ : Set ↥(unroll (suspension K)))) :
    ∃ (G : C(Circle, PathsOver (lowerApex K) (upperApex K)))
      (Ψ : C(I × K, PathsOver (lowerApex K) (upperApex K))),
      (∀ z, proj (lowerApex K) (upperApex K) (G z) = z) ∧
        (∀ k s, run (Ψ (0, k)) s = coneCylinder K (k, s)) ∧ (∀ k, Ψ (1, k) = G (toCircle K k)) ∧
          ∀ u k, proj (lowerApex K) (upperApex K) (Ψ (u, k)) = toCircle K k := by
  obtain ⟨g₁, h₁, h₁₀, h₁₁⟩ := exists_apex_paths hT
  obtain ⟨g, hg, hg₀, hg₁, hg₂, hg₃⟩ := exists_cone_motion hR hT g₁ h₁ h₁₀ h₁₁
  have h₁' : ∀ x : Circle × I, pointAt x.1 (g₁ x) ∈ suspension K := h₁
  have hg' : ∀ x : K × (I × I), pointAt (toCircle K x.1) (g x) ∈ suspension K := hg
  exact ⟨circlePaths g₁ h₁' h₁₀ h₁₁, conePaths g hg' hg₂ hg₃,
    proj_circlePaths g₁ h₁' h₁₀ h₁₁, run_conePaths_zero g hg' hg₂ hg₃ hg₀,
    conePaths_one g₁ h₁' h₁₀ h₁₁ g hg' hg₂ hg₃ hg₁, proj_conePaths g hg' hg₂ hg₃⟩

/-! ## 7. The theorems -/

/-- If the infinite cyclic covering of `K` is path connected and has no homology in positive
degrees, then the covering of the double mapping cylinder of `K → Circle` is weakly contractible. -/
theorem weaklyContractible_unroll_suspension {K : Set (Circle × Metric.sphere (0 : V) 1)}
    (hC : IsPathConnected (unroll K)) (h : ∀ i : ℕ, 1 ≤ i → IsZero (Homology i ↥(unroll K))) :
    WeaklyContractible (Set.univ : Set ↥(unroll (suspension K))) := by
  rw [unroll_suspension]
  haveI := simplyConnectedSpace_susp hC
  exact WeaklyContractible.of_higherHomotopyTrivial fun k _ x =>
    ZeroHomology.subsingleton_homotopyGroup (fun _ hn => isZero_homology_susp hC h hn) k x

/-- **The homology of the complement of a set over the circle.**  Let `K ⊆ Circle × S` be closed, a
neighbourhood retract, and not everything.  If the infinite cyclic covering of `K` is path connected
and has no homology in positive degrees, then the infinite cyclic covering of the complement of `K`
has no homology in positive degrees.  Nothing is assumed about the position of `K`. -/
theorem isZero_homology_compl_of_acyclic [FiniteDimensional ℝ V]
    {K : Set (Circle × Metric.sphere (0 : V) 1)} (hK : IsClosed K) (hR : IsEuclideanRetract K)
    (hC : IsPathConnected (unroll K)) (h : ∀ i : ℕ, 1 ≤ i → IsZero (Homology i ↥(unroll K)))
    (hne : (Kᶜ).Nonempty) {j : ℕ} (hj : 1 ≤ j) : IsZero (Homology j ↥((unroll K)ᶜ)) := by
  haveI : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨G, Ψ, hG, hΨ₀, hΨ₁, hΨ⟩ :=
    exists_motion hR (weaklyContractible_unroll_suspension hC h)
  obtain ⟨D, hD₀, hD₁⟩ := exists_deformation_of_motion hK G Ψ hG hΨ₀ hΨ₁ hΨ
  exact isZero_homology_compl_circle hK hne D hD₀ hD₁ hj

/-- **The complement of a set over the circle.**  Suppose in addition that two independent linear
functionals vanish on `K`, and also at some point outside of `K`.  Then the infinite cyclic covering
of the complement of `K` in `Circle × S` is simply connected and has no homology in positive
degrees. -/
theorem compl_circle_of_acyclic [FiniteDimensional ℝ V]
    {K : Set (Circle × Metric.sphere (0 : V) 1)} (hK : IsClosed K) (hR : IsEuclideanRetract K)
    (hC : IsPathConnected (unroll K)) (h : ∀ i : ℕ, 1 ≤ i → IsZero (Homology i ↥(unroll K)))
    (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0) (hgv : g v = 1)
    (hKf : ∀ q ∈ K, f (q.2 : V) = 0) (hKg : ∀ q ∈ K, g (q.2 : V) = 0)
    {y : Circle × Metric.sphere (0 : V) 1} (hyf : f (y.2 : V) = 0) (hyg : g (y.2 : V) = 0)
    (hy : y ∉ K) :
    SimplyConnectedSpace ↥((unroll K)ᶜ) ∧
      ∀ j : ℕ, 1 ≤ j → IsZero (Homology j ↥((unroll K)ᶜ)) :=
  ⟨simplyConnectedSpace_compl_circle hK f g u v hfu hfv hgu hgv hKf hKg hyf hyg hy,
    fun _ hj => isZero_homology_compl_of_acyclic hK hR hC h ⟨y, hy⟩ hj⟩

end

end SmoothAsphericalDimFour.Aspherical
