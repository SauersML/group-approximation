/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Action
public import QuaternionicCayleyMERigidity.Taut.Plane.Cayley
public import QuaternionicCayleyMERigidity.Taut.Simplex.Chart

/-!
# An equivariant map with integrable minors for a lattice of the Cayley hyperbolic plane

The hyperbolic plane over a product that multiplies the norms (`Plane.Model`) has a `Pairing`: with
`form` for the projection to the lines, `|⟨x, z⟩|² = form x z`. Its `Motions` are the group of all
isometries. So `exists_integrable_family_of_motions` holds for every group that acts on the plane by
isometries, freely, properly and with compact quotient (`exists_integrable_family_plane`), and in
particular for the Cayley hyperbolic plane (`exists_integrable_family_cayley`).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Simplex

open Deform
open Plane (pt ofPt norm_pt_lt ofPt_pt pt_ofPt pt_zero contDiff_pt)
open Plane.Model

section Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Plane.Model E W V)

/-! ### The pairing -/

theorem form_le (x z : E) : M.form (M.φ x) (M.φ z) ≤ ‖x‖ ^ 2 * ‖z‖ ^ 2 := by
  have h1 := real_inner_le_norm (M.mul (M.φ x).1 (M.φ x).2) (M.mul (M.φ z).1 (M.φ z).2)
  rw [M.norm_mul, M.norm_mul] at h1
  have h2 : M.form (M.φ x) (M.φ z) = ‖(M.φ x).1‖ ^ 2 * ‖(M.φ z).1‖ ^ 2 +
      ‖(M.φ x).2‖ ^ 2 * ‖(M.φ z).2‖ ^ 2 +
        2 * ⟪M.mul (M.φ x).1 (M.φ x).2, M.mul (M.φ z).1 (M.φ z).2⟫ := rfl
  rw [h2, M.norm_sq_eq x, M.norm_sq_eq z]
  nlinarith [sq_nonneg (‖(M.φ x).1‖ * ‖(M.φ z).2‖ - ‖(M.φ x).2‖ * ‖(M.φ z).1‖)]

open scoped ContDiff in
theorem contDiff_form : ContDiff ℝ ∞ fun q : E × E => M.form (M.φ q.1) (M.φ q.2) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have h1 : ContDiffAt ℝ ∞ (fun q : E × E => M.φ q.1) q :=
    (M.φ.contDiff.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun q : E × E => M.φ q.2) q :=
    (M.φ.contDiff.comp contDiff_snd).contDiffAt
  exact (((h1.fst.norm_sq ℝ).mul (h2.fst.norm_sq ℝ)).add
    ((h1.snd.norm_sq ℝ).mul (h2.snd.norm_sq ℝ))).add
      (contDiffAt_const.mul ((M.toComp.contDiffAt_mul h1.fst h1.snd).inner ℝ
        (M.toComp.contDiffAt_mul h2.fst h2.snd)))

/-- The square of the absolute value of the product of two vectors of the plane. -/
noncomputable def planePairing : Pairing E where
  absSq x z := M.form (M.φ x) (M.φ z)
  contDiff_absSq := contDiff_form M
  absSq_smul t x z := by
    rw [map_smul, M.form_smul_left]
  inner_sq_le := M.inner_sq_le_form
  absSq_le := form_le M

theorem coshSq_plane (y z : E) :
    (planePairing M).coshSq (pt y) (pt z) = Real.cosh (M.dst y z) ^ 2 := by
  have h1 := one_sub_sq_pos (mem_ball_zero_iff.2 (norm_pt_lt y))
  have h2 := one_sub_sq_pos (mem_ball_zero_iff.2 (norm_pt_lt z))
  have h3 : (planePairing M).coshSq (pt y) (pt z) =
      M.q (pt y) (pt z) / ((1 - ‖pt y‖ ^ 2) * (1 - ‖pt z‖ ^ 2)) := by
    rw [M.q_eq]
    rfl
  rw [h3, ← cosh_sq_dst, mul_div_cancel_right₀ _ (mul_pos h1 h2).ne']

/-! ### The motions -/

/-- The isometries of the plane onto itself, in the chart. -/
def isometries : Subgroup (Equiv.Perm E) where
  carrier := {e | ∀ y z, M.dst (e y) (e z) = M.dst y z}
  mul_mem' {a b} ha hb y z := (ha (b y) (b z)).trans (hb y z)
  one_mem' _ _ := rfl
  inv_mem' {a} ha y z := by
    have h := ha (a.symm y) (a.symm z)
    rw [a.apply_symm_apply, a.apply_symm_apply] at h
    exact h.symm

variable {M}

/-- The isometry that takes `y` to the centre. -/
noncomputable def toCentre (y : E) : isometries M where
  val :=
    { toFun := fun z => ofPt (M.mot (pt y) (pt z))
      invFun := fun z => ofPt (M.mot (M.mot (pt y) 0) (pt z))
      left_inv := fun z => by
        change ofPt (M.mot (M.mot (pt y) 0) (pt (ofPt (M.mot (pt y) (pt z))))) = z
        rw [pt_ofPt (norm_mot_pt_lt y z), mot_inv_mot (norm_pt_lt y) (norm_pt_lt z).le, ofPt_pt]
      right_inv := fun z => by
        change ofPt (M.mot (pt y) (pt (ofPt (M.mot (M.mot (pt y) 0) (pt z))))) = z
        rw [pt_ofPt (norm_mot_lt (norm_mot_zero (norm_pt_lt y)) (norm_pt_lt z)),
          mot_mot_inv (norm_pt_lt y) (norm_pt_lt z).le, ofPt_pt] }
  property a b := by
    change M.dst (ofPt (M.mot (pt y) (pt a))) (ofPt (M.mot (pt y) (pt b))) = M.dst a b
    rw [dst, dst, pt_ofPt (norm_mot_pt_lt y a), pt_ofPt (norm_mot_pt_lt y b),
      mot_mot (norm_pt_lt y) (norm_pt_lt a) (norm_pt_lt b).le]

theorem pt_toCentre (y z : E) :
    pt ((toCentre (M := M) y : Equiv.Perm E) z) = M.mot (pt y) (pt z) := by
  change pt (ofPt (M.mot (pt y) (pt z))) = M.mot (pt y) (pt z)
  exact pt_ofPt (norm_mot_pt_lt y z)

/-- An isometry is a linear isometry followed by a motion that takes the centre to its image. -/
theorem exists_pt_eq_mot [FiniteDimensional ℝ E] {f : E → E}
    (hf : ∀ y z, M.dst (f y) (f z) = M.dst y z) :
    ∃ B : E ≃ₗᵢ[ℝ] E, ∀ z, pt (f z) = M.mot (M.mot (pt (f 0)) 0) (B (pt z)) := by
  obtain ⟨B, hB⟩ := exists_frame hf 0
  refine ⟨B, fun z => ?_⟩
  have h1 := hB z
  rw [pt_zero, mot_zero_left] at h1
  rw [← h1, mot_inv_mot (norm_pt_lt (f 0)) (norm_pt_lt (f z)).le]

variable (M) in
open scoped ContDiff in
/-- The isometries of the plane are `Motions` of the ball. -/
noncomputable def planeMotions [FiniteDimensional ℝ E] :
    Motions (planePairing M) (isometries M) where
  act g x := pt ((g : Equiv.Perm E) (ofPt x))
  mapsTo g x _ := mem_ball_zero_iff.2 (norm_pt_lt _)
  one_act x hx := by
    change pt (ofPt x) = x
    exact pt_ofPt (mem_ball_zero_iff.1 hx)
  mul_act g h x _ := by
    change pt ((g : Equiv.Perm E) ((h : Equiv.Perm E) (ofPt x))) =
      pt ((g : Equiv.Perm E) (ofPt (pt ((h : Equiv.Perm E) (ofPt x)))))
    rw [ofPt_pt]
  smooth g := by
    obtain ⟨B, hB⟩ := exists_pt_eq_mot (f := (g : Equiv.Perm E)) g.2
    have h0 := norm_mot_zero (M := M) (norm_pt_lt ((g : Equiv.Perm E) 0))
    have h1 : ContDiffOn ℝ ∞
        (fun x => M.mot (M.mot (pt ((g : Equiv.Perm E) 0)) 0) (B x)) (ball 0 1) := by
      intro x hx
      have h2 : ‖B x‖ < 1 := by
        rw [B.norm_map]
        exact mem_ball_zero_iff.1 hx
      exact (ContDiffAt.comp (g := M.mot (M.mot (pt ((g : Equiv.Perm E) 0)) 0)) (f := B) x
        (contDiffAt_mot_right h0 h2) B.contDiff.contDiffAt).contDiffWithinAt
    refine h1.congr fun x hx => ?_
    rw [hB, pt_ofPt (mem_ball_zero_iff.1 hx)]
  coshSq_act g x hx z hz := by
    have h1 : (planePairing M).coshSq x z = Real.cosh (M.dst (ofPt x) (ofPt z)) ^ 2 := by
      rw [← coshSq_plane, pt_ofPt (mem_ball_zero_iff.1 hx), pt_ofPt (mem_ball_zero_iff.1 hz)]
    have h2 : M.dst ((g : Equiv.Perm E) (ofPt x)) ((g : Equiv.Perm E) (ofPt z)) =
        M.dst (ofPt x) (ofPt z) := g.2 (ofPt x) (ofPt z)
    change (planePairing M).coshSq (pt ((g : Equiv.Perm E) (ofPt x)))
      (pt ((g : Equiv.Perm E) (ofPt z))) = (planePairing M).coshSq x z
    rw [h1, coshSq_plane, h2]
  transitive x hx := by
    refine ⟨toCentre (ofPt x), ?_⟩
    rw [pt_toCentre, pt_ofPt (mem_ball_zero_iff.1 hx), mot_self (mem_ball_zero_iff.1 hx)]

/-! ### The theorem -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E]

/-- **Lemma 5 for a hyperbolic plane.** The group `Γ` acts by isometries, freely, properly and with
compact quotient. For each side `i` of an integrable coupling of `Γ` with itself, and each
measurable `D` with compact closure, there are a fundamental domain `X` in `Ω` and a measurable
family of continuously differentiable maps `S ω` of the plane, equivariant from side `i` to the
other side, whose minors of every order are integrable over `X × D`. -/
theorem exists_integrable_family_plane {B : Type*} [MeasurableSpace B] (𝓗 : Space E B)
    (hL : ∀ y, (𝓗.L y : E →L[ℝ] E) = M.fr y)
    (hd : ∀ (g : Γ) (y z : E), M.dst (g • y) (g • z) = M.dst y z) (hΓ : IsUniformAction Γ E)
    {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω] {m : Measure Ω}
    (hc : IsCoupling Γ Γ m) (hint : IsIntegrable Γ Γ m) (i : Bool) {D : Set E}
    (hDm : MeasurableSet D) (hDc : IsCompact (closure D)) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → E → E,
      (Measurable fun p : Ω × E => S p.1 p.2) ∧ (∀ ω, ContDiff ℝ 1 (S ω)) ∧
      Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ k ≤ Module.finrank ℝ E,
        Integrable (fun p : Ω × E => minorNorm k (frameDeriv 𝓗.L (S p.1) p.2))
          ((m.prod 𝓗.vol).restrict (X ×ˢ D)) := by
  refine exists_integrable_family_of_motions 𝓗 (A := planeMotions M)
    (j := (MulAction.toPermHom Γ E).codRestrict (isometries M) fun g => hd g)
    (fun g y => ?_) (fun y => ⟨toCentre y, ?_, ?_⟩) hΓ hc hint i hDm hDc
  · change pt (g • y) = pt (g • ofPt (pt y))
    rw [ofPt_pt]
  · change pt ((toCentre (M := M) y : Equiv.Perm E) (ofPt (pt y))) = 0
    rw [ofPt_pt, pt_toCentre, mot_self (norm_pt_lt y)]
  · have h1 : (fun z : E => (planeMotions M).act (toCentre y) (pt z)) =
        fun z => M.mot (pt y) (pt z) := funext fun z => by
      change pt ((toCentre (M := M) y : Equiv.Perm E) (ofPt (pt z))) = _
      rw [ofPt_pt, pt_toCentre]
    rw [hL, h1, (hasFDerivAt_fr y).fderiv]

end Model

/-! ### The Cayley hyperbolic plane -/

open Plane Cayley.Octo in
/-- **Lemma 5 for the Cayley hyperbolic plane.** The group `Γ` is any group that acts on the plane
by isometries, freely, properly and with compact quotient. -/
theorem exists_integrable_family_cayley [MeasurableSpace Tangent] [BorelSpace Tangent] {Γ : Type*}
    [Group Γ] [MulAction Γ Tangent]
    (hd : ∀ (g : Γ) (y z : Tangent), cayleyPlane.dist (g • y) (g • z) = cayleyPlane.dist y z)
    (hΓ : IsUniformAction Γ Tangent) {Ω : Type*} [MeasurableSpace Ω] [MulAction (Γ × Γ) Ω]
    {m : Measure Ω} (hc : IsCoupling Γ Γ m) (hint : IsIntegrable Γ Γ m) (i : Bool)
    {D : Set Tangent} (hDm : MeasurableSet D) (hDc : IsCompact (closure D)) :
    ∃ X : Set Ω, IsSideDomain (Γ := Γ) m i X ∧ ∃ S : Ω → Tangent → Tangent,
      (Measurable fun p : Ω × Tangent => S p.1 p.2) ∧ (∀ ω, ContDiff ℝ 1 (S ω)) ∧
      Equivariant (Γ := Γ) m i (!i) S ∧
      ∀ k ≤ Module.finrank ℝ Tangent,
        Integrable (fun p : Ω × Tangent => minorNorm k (frameDeriv cayleyPlane.L (S p.1) p.2))
          ((m.prod cayleyPlane.vol).restrict (X ×ˢ D)) :=
  exists_integrable_family_plane (M := cayleyModel) cayleyPlane
    (fun y => coe_frEquiv (M := cayleyModel) y) hd hΓ hc hint i hDm hDc

end QuaternionicCayleyMERigidity.Lib.Taut.Simplex
