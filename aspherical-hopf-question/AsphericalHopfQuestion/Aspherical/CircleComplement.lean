/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Cylinder
public import AsphericalHopfQuestion.Aspherical.DoubleCone

/-!
# The complement of a set over the circle

Let `S` be the unit sphere of a finite dimensional inner product space `V`, and let `K` be a closed
subset of `Circle × S`.  Over each point `z` of the circle take the double cone of the fibre of `K`,
in `V × ℝ`, with the two apexes `(0, 1)` and `(0, -1)`.  All these points form a compact set
`suspension K ⊆ Circle × (V × ℝ)`.  It is the double mapping cylinder of the projection
`K → Circle`, and it contains the circle of all upper apexes.

* `isZero_homology_compl_circle`: **if `suspension K` can be deformed into the circle of its upper
  apexes, then the infinite cyclic covering of `Circle × S ∖ K` has no homology in positive
  degrees.**
* `simplyConnectedSpace_compl_circle`: if `K` lies in codimension two, this covering is simply
  connected.

This is used for a complex `K` such that the infinite cyclic covering of `K` is connected and
acyclic.  Then the covering of `suspension K` is simply connected, as the union of two contractible
sets with connected intersection, and acyclic by Mayer-Vietoris, so the hypothesis holds.

The proof.  The infinite cyclic covering of `suspension K` is the union of two closed sets `B₁` and
`B₂` in `ℝ × (V × ℝ)`, and `B₁ ∩ B₂` is the covering of `K`.  The deformation is lifted to the
covering.  There it moves the first coordinate by a bounded amount, because `suspension K` is
compact.  So `Ends.lean` applies, and then `Cylinder.lean`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction
open scoped unitInterval

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## 1. The double mapping cylinder -/

/-- The points over the heights of sign `ε`, and the circle of the apexes. -/
def sheet (K : Set (Circle × Metric.sphere (0 : V) 1)) (ε : ℝ) : Set (Circle × (V × ℝ)) :=
  (fun x : (Circle × Metric.sphere (0 : V) 1) × ℝ => (x.1.1, coneMap 0 ((x.1.2 : V), x.2))) ''
    (K ×ˢ arm ε) ∪ {y | y.2 = (0, ε)}

/-- The double mapping cylinder of the projection `K → Circle`. -/
def suspension (K : Set (Circle × Metric.sphere (0 : V) 1)) : Set (Circle × (V × ℝ)) :=
  sheet K 1 ∪ sheet K (-1)

theorem isCompact_sheet [FiniteDimensional ℝ V] {K : Set (Circle × Metric.sphere (0 : V) 1)}
    (hK : IsClosed K) (ε : ℝ) : IsCompact (sheet K ε) := by
  haveI : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have c : Continuous fun x : (Circle × Metric.sphere (0 : V) 1) × ℝ =>
      (x.1.1, coneMap (0 : V) ((x.1.2 : V), x.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_coneMap 0).comp
      ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  refine ((hK.isCompact.prod (isCompact_arm ε)).image c).union ?_
  have e : {y : Circle × (V × ℝ) | y.2 = (0, ε)} = Set.univ ×ˢ {((0 : V), ε)} :=
    Set.ext fun y => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  rw [e]
  exact isCompact_univ.prod isCompact_singleton

theorem sheet_height {K : Set (Circle × Metric.sphere (0 : V) 1)} {ε : ℝ} (hε : |ε| = 1)
    {y : Circle × (V × ℝ)} (h : y ∈ sheet K ε) : y.2.2 ∈ arm ε := by
  rcases h with ⟨x, hx, rfl⟩ | h
  · exact hx.2
  · have h' : y.2.2 = ε := congrArg Prod.snd h
    rw [h']
    exact ⟨by rw [hε, mul_one], hε.le⟩

theorem norm_sheet_le {K : Set (Circle × Metric.sphere (0 : V) 1)} {ε : ℝ} (hε : |ε| = 1)
    {y : Circle × (V × ℝ)} (h : y ∈ sheet K ε) : ‖y.2‖ ≤ 1 := by
  rcases h with ⟨x, hx, rfl⟩ | h
  · have h₁ : |x.2| ≤ 1 := hx.2.2
    refine norm_prod_le_iff.2 ⟨?_, h₁⟩
    show ‖(0 : V) + (1 - |x.2|) • ((x.1.2 : V) - 0)‖ ≤ 1
    rw [zero_add, sub_zero, norm_smul, norm_eq_of_mem_sphere x.1.2, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 h₁)]
    exact sub_le_self _ (abs_nonneg _)
  · have h' : y.2 = (0, ε) := h
    rw [h']
    exact norm_prod_le_iff.2 ⟨by rw [norm_zero]; exact zero_le_one, hε.le⟩

/-- The fibres of a sheet are star-shaped around the apex. -/
theorem sheet_star {K : Set (Circle × Metric.sphere (0 : V) 1)} {ε : ℝ} (hε : |ε| = 1) {z : Circle}
    {p : V × ℝ} (h : (z, p) ∈ sheet K ε) {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hμν : μ + ν = 1) :
    (z, μ • ((0, ε) : V × ℝ) + ν • p) ∈ sheet K ε := by
  rcases h with ⟨x, hx, e⟩ | h
  · have hz : x.1.1 = z := (Prod.ext_iff.1 e).1
    have hp : coneMap (0 : V) ((x.1.2 : V), x.2) = p := (Prod.ext_iff.1 e).2
    have hs := starConvex_cone_arm {(x.1.2 : V)} 0 hε
      ⟨((x.1.2 : V), x.2), ⟨rfl, hx.2⟩, hp⟩ hμ hν hμν
    obtain ⟨q, ⟨hq₁, hq₂⟩, hq⟩ := hs
    have hq₃ : q.1 = (x.1.2 : V) := hq₁
    refine Or.inl ⟨(x.1, q.2), ⟨hx.1, hq₂⟩, Prod.ext hz ?_⟩
    show coneMap (0 : V) ((x.1.2 : V), q.2) = _
    rw [← hq₃]
    exact hq
  · refine Or.inr ?_
    have h' : p = (0, ε) := h
    show μ • ((0, ε) : V × ℝ) + ν • p = (0, ε)
    rw [h', ← add_smul, hμν, one_smul]

/-! ## 2. The infinite cyclic coverings -/

/-- The covering of a set over the circle. -/
def unroll {P : Type} (M : Set (Circle × P)) : Set (ℝ × P) := {x | (Circle.exp x.1, x.2) ∈ M}

theorem continuous_unroll {P : Type} [TopologicalSpace P] :
    Continuous fun x : ℝ × P => (Circle.exp x.1, x.2) :=
  (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd

theorem isClosed_unroll {P : Type} [TopologicalSpace P] {M : Set (Circle × P)} (hM : IsClosed M) :
    IsClosed (unroll M) := hM.preimage continuous_unroll

/-- The two sheets meet in `K`. -/
theorem unroll_sheet_inter (K : Set (Circle × Metric.sphere (0 : V) 1)) :
    unroll (sheet K 1) ∩ unroll (sheet K (-1)) =
      (fun x : ℝ × V => (x.1, (x.2, (0 : ℝ)))) '' toLine (unroll K) := by
  have h₁ : |(1 : ℝ)| = 1 := abs_one
  have h₂ : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  ext y
  constructor
  · rintro ⟨h, h'⟩
    have a₁ : 1 * |y.2.2| = y.2.2 := (sheet_height h₁ h).1
    have a₂ : -1 * |y.2.2| = y.2.2 := (sheet_height h₂ h').1
    have h₀ : y.2.2 = 0 := by linarith
    rcases h with ⟨x, hx, e⟩ | h
    · have e₁ : x.1.1 = Circle.exp y.1 := (Prod.ext_iff.1 e).1
      have e₂ : coneMap (0 : V) ((x.1.2 : V), x.2) = y.2 := (Prod.ext_iff.1 e).2
      have e₃ : x.2 = 0 := (Prod.ext_iff.1 e₂).2.trans h₀
      rw [coneMap_of_height_zero 0 (p := ((x.1.2 : V), x.2)) e₃] at e₂
      refine ⟨(y.1, (x.1.2 : V)), ⟨(y.1, x.1.2), ?_, rfl⟩, ?_⟩
      · show (Circle.exp y.1, x.1.2) ∈ K
        rw [← e₁]
        exact hx.1
      · refine Prod.ext rfl ?_
        show ((x.1.2 : V), (0 : ℝ)) = y.2
        rw [← e₂, e₃]
    · have h' : y.2.2 = 1 := congrArg Prod.snd (show y.2 = (0, 1) from h)
      rw [h₀] at h'
      exact absurd h' zero_ne_one
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have h : ∀ ε : ℝ, (Circle.exp q.1, ((q.2 : V), (0 : ℝ))) ∈ sheet K ε := fun ε =>
      Or.inl ⟨((Circle.exp q.1, q.2), 0), ⟨hq, zero_mem_arm ε⟩,
        Prod.ext rfl (coneMap_of_height_zero 0 (p := ((q.2 : V), (0 : ℝ))) rfl)⟩
    exact ⟨h 1, h (-1)⟩

/-- The two ends do not see an additional coordinate that is `0`. -/
theorem withEnds_image (B : Set (ℝ × V)) :
    withEnds ((fun x : ℝ × V => (x.1, (x.2, (0 : ℝ)))) '' B) =
      (fun x : ℝ × V => (x.1, (x.2, (0 : ℝ)))) '' withEnds B := by
  have hs : ∀ x : ℝ × V, squash ((x.1, (x.2, (0 : ℝ))) : ℝ × (V × ℝ)) =
      ((squash x).1, ((squash x).2, (0 : ℝ))) := fun x =>
    Prod.ext rfl (Prod.ext rfl (smul_zero (wgt x.1)))
  ext y
  constructor
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨h₁, h₂⟩)
    · exact ⟨squash x, Or.inl ⟨x, hx, rfl⟩, (hs x).symm⟩
    · refine ⟨(y.1, 0), Or.inr ⟨h₁, rfl⟩, Prod.ext rfl ?_⟩
      show ((0 : V), (0 : ℝ)) = y.2
      rw [h₂]
      rfl
  · rintro ⟨_, ⟨x, hx, rfl⟩ | ⟨h₁, h₂⟩, rfl⟩
    · exact Or.inl ⟨_, ⟨x, hx, rfl⟩, hs x⟩
    · refine Or.inr ⟨h₁, ?_⟩
      show (_, (0 : ℝ)) = (0 : V × ℝ)
      rw [h₂]
      rfl

theorem shrinksToLine_sheet (K : Set (Circle × Metric.sphere (0 : V) 1)) {ε : ℝ} (hε : |ε| = 1) :
    ShrinksToLine (unroll (sheet K ε)) := by
  refine ⟨(0, ε), 0, fun q => ((q.2 : ℝ × (V × ℝ)).1,
    (q.1 : ℝ) • ((0, ε) : V × ℝ) + (1 - (q.1 : ℝ)) • (q.2 : ℝ × (V × ℝ)).2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c₁ : Continuous fun q : I × unroll (sheet K ε) => (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have c₂ : Continuous fun q : I × unroll (sheet K ε) => (q.2 : ℝ × (V × ℝ)) :=
      continuous_subtypeVal.comp continuous_snd
    exact (continuous_fst.comp c₂).prodMk ((c₁.smul continuous_const).add
      ((continuous_const.sub c₁).smul (continuous_snd.comp c₂)))
  · intro q
    exact sheet_star hε q.2.2 q.1.2.1 (sub_nonneg.2 q.1.2.2) (add_sub_cancel _ _)
  · intro b
    refine Prod.ext rfl ?_
    show (0 : ℝ) • ((0, ε) : V × ℝ) + (1 - (0 : ℝ)) • (b : ℝ × (V × ℝ)).2 = (b : ℝ × (V × ℝ)).2
    rw [zero_smul, sub_zero, one_smul, zero_add]
  · intro b
    show (1 : ℝ) • ((0, ε) : V × ℝ) + (1 - (1 : ℝ)) • (b : ℝ × (V × ℝ)).2 = (0, ε)
    rw [one_smul, sub_self, zero_smul, add_zero]
  · exact fun t => Or.inr rfl
  · intro q
    show |(q.2 : ℝ × (V × ℝ)).1 - (q.2 : ℝ × (V × ℝ)).1| ≤ 0
    rw [sub_self, abs_zero]

/-! ## 3. Lifting a deformation -/

/-- **A deformation of a compact set over the circle into the circle `Circle × {p₀}` lifts to the
covering, and there it moves the points by a bounded amount.** -/
theorem shrinksToLine_unroll {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {M : Set (Circle × P)} (hM : IsCompact M) {p₀ : P} (hp : ∀ z : Circle, (z, p₀) ∈ M)
    (h : C(I × M, M)) (h₀ : ∀ b, h (0, b) = b) (h₁ : ∀ b, (h (1, b) : Circle × P).2 = p₀) :
    ShrinksToLine (unroll M) := by
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 hM
  have cb : Continuous fun q : I × M => (q.2 : Circle × P).1 :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have ch : Continuous fun q : I × M => (h q : Circle × P).1 :=
    continuous_fst.comp (continuous_subtypeVal.comp h.continuous)
  let H : C(I × M, Circle) := ⟨fun q => (h q : Circle × P).1 / (q.2 : Circle × P).1, ch.div' cb⟩
  have H₀ : ∀ b : M, H (0, b) = Circle.exp ((ContinuousMap.const M (0 : ℝ)) b) := by
    intro b
    show (h (0, b) : Circle × P).1 / (b : Circle × P).1 = Circle.exp 0
    rw [h₀, div_self', Circle.exp_zero]
  let δ : C(I × M, ℝ) := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const M 0) H₀
  have hδ : ∀ q, Circle.exp (δ q) = (h q : Circle × P).1 / (q.2 : Circle × P).1 := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H (ContinuousMap.const M 0) H₀) q
  have hδ₀ : ∀ b, δ (0, b) = 0 := fun b =>
    Circle.isCoveringMap_exp.liftHomotopy_zero H (ContinuousMap.const M 0) H₀ b
  obtain ⟨D, hD⟩ := (isCompact_univ (X := I × M)).exists_bound_of_continuousOn
    δ.continuous.continuousOn
  let π : unroll M → M := fun b => ⟨(Circle.exp (b : ℝ × P).1, (b : ℝ × P).2), b.2⟩
  have cπ : Continuous π := (continuous_unroll.comp continuous_subtypeVal).subtype_mk _
  have cq : Continuous fun q : I × unroll M => (q.1, π q.2) :=
    continuous_fst.prodMk (cπ.comp continuous_snd)
  refine ⟨p₀, D, fun q => ((q.2 : ℝ × P).1 + δ (q.1, π q.2), (h (q.1, π q.2) : Circle × P).2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).add
      (δ.continuous.comp cq)).prodMk
        (continuous_snd.comp (continuous_subtypeVal.comp (h.continuous.comp cq)))
  · intro q
    show (Circle.exp ((q.2 : ℝ × P).1 + δ (q.1, π q.2)), (h (q.1, π q.2) : Circle × P).2) ∈ M
    have e : Circle.exp ((q.2 : ℝ × P).1 + δ (q.1, π q.2)) = (h (q.1, π q.2) : Circle × P).1 := by
      rw [Circle.exp_add, hδ]
      exact mul_div_cancel (Circle.exp (q.2 : ℝ × P).1) _
    rw [e]
    exact (h (q.1, π q.2)).2
  · intro b
    refine Prod.ext ?_ ?_
    · show (b : ℝ × P).1 + δ (0, π b) = (b : ℝ × P).1
      rw [hδ₀, add_zero]
    · show (h (0, π b) : Circle × P).2 = (b : ℝ × P).2
      rw [h₀]
  · exact fun b => h₁ (π b)
  · exact fun t => hp (Circle.exp t)
  · intro q
    show |(q.2 : ℝ × P).1 + δ (q.1, π q.2) - (q.2 : ℝ × P).1| ≤ D
    rw [add_sub_cancel_left]
    exact hD _ (Set.mem_univ _)

/-! ## 4. The two theorems -/

/-- **The infinite cyclic covering of the complement of `K` in `Circle × S` has no homology in
positive degrees**, if the double mapping cylinder of `K → Circle` can be deformed into the circle
of its upper apexes. -/
theorem isZero_homology_compl_circle [FiniteDimensional ℝ V]
    {K : Set (Circle × Metric.sphere (0 : V) 1)} (hK : IsClosed K) (hne : (Kᶜ).Nonempty)
    (h : C(I × suspension K, suspension K)) (h₀ : ∀ b, h (0, b) = b)
    (h₁ : ∀ b, (h (1, b) : Circle × (V × ℝ)).2 = (0, 1)) {j : ℕ} (hj : 1 ≤ j) :
    IsZero (Homology j ↥((unroll K)ᶜ)) := by
  have a₁ : |(1 : ℝ)| = 1 := abs_one
  have a₂ : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have c₁ := isCompact_sheet hK 1
  have c₂ := isCompact_sheet hK (-1)
  have hs := isSplit_withEnds (R := 1) (isClosed_unroll c₁.isClosed) (isClosed_unroll c₂.isClosed)
    (fun x hx => norm_sheet_le a₁ hx) (fun x hx => norm_sheet_le a₂ hx) (shrinksToLine_sheet K a₁)
    (shrinksToLine_sheet K a₂)
    (shrinksToLine_unroll (c₁.union c₂) (p₀ := ((0 : V), (1 : ℝ)))
      (fun z => Or.inl (Or.inr rfl)) h h₀ h₁)
  rw [unroll_sheet_inter, withEnds_image] at hs
  have he : IsEmbedding fun x : ℝ × V => (x.1, (x.2, (0 : ℝ))) :=
    Function.LeftInverse.isEmbedding (f := fun y : ℝ × (V × ℝ) => (y.1, y.2.1)) (fun _ => rfl)
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hs' := hs.of_homeomorph (he.homeomorphImage (withEnds (toLine (unroll K)))).symm
  obtain ⟨⟨z, u⟩, hz⟩ := hne
  refine isZero_homology_compl_cylinder (isClosed_unroll hK)
    ⟨(Complex.arg (z : ℂ), u), fun h' => hz ?_⟩ hs' hj
  have h'' : (Circle.exp (Complex.arg (z : ℂ)), u) ∈ K := h'
  rwa [Circle.exp_arg] at h''

/-- **The infinite cyclic covering of the complement of `K` in `Circle × S` is simply connected**,
if two independent functionals of `V` vanish on `K` and at a point outside of `K`. -/
theorem simplyConnectedSpace_compl_circle {K : Set (Circle × Metric.sphere (0 : V) 1)}
    (hK : IsClosed K) (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0)
    (hgv : g v = 1) (hKf : ∀ q ∈ K, f (q.2 : V) = 0) (hKg : ∀ q ∈ K, g (q.2 : V) = 0)
    {y : Circle × Metric.sphere (0 : V) 1} (hyf : f (y.2 : V) = 0) (hyg : g (y.2 : V) = 0)
    (hy : y ∉ K) : SimplyConnectedSpace ↥((unroll K)ᶜ) := by
  refine simplyConnectedSpace_compl_cylinder (isClosed_unroll hK) f g u v hfu hfv hgu hgv
    (fun q hq => hKf _ hq) (fun q hq => hKg _ hq) (y := (Complex.arg (y.1 : ℂ), y.2)) hyf hyg
    fun h => hy ?_
  have h' : (Circle.exp (Complex.arg (y.1 : ℂ)), y.2) ∈ K := h
  rwa [Circle.exp_arg] at h'

end

end AsphericalHopfQuestion.Aspherical
