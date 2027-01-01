/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneAxis
public import QuaternionicCayleyMERigidity.Taut.Couplings.ICC
public import QuaternionicCayleyMERigidity.Taut.Ergodic.NoInvariant
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomHaar
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomLattice
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The isometry group of the plane is unimodular and strongly ICC

`M.Isom` is the isometry group of a hyperbolic plane `M`, for example of the Cayley plane. It acts
transitively on the unit sphere of the chart, the boundary of the plane. Proved here:

* The isometries that fix the centre are transitive on the boundary (`exists_fix_smul`). For the
  isometries `tra x` fix the pole and take the centre to any given point. No other isometries are
  needed, and for the Cayley plane this means that the group `Spin(9)` doesn't appear. It follows
  that the plane is two-point homogeneous and that `M.Isom` is unimodular
  (`isMulRightInvariant_isom`).
* The action on the boundary is faithful (`eq_one_of_forall_smul_eq`). Suppose that `g` fixes every
  boundary point. Up to a linear map `g` is one of the `tra x`, and then `tra x` fixes the antipode of
  the pole. In the Siegel domain, where `tra x` is affine, this says that the second coordinate of
  `g 0` is zero. It also holds for all conjugates of `g`. The isometries that fix the centre are
  transitive on the directions, hence `g 0 = 0`. So `g` is linear and fixes every unit vector.
* The only probability measure on `M.Isom` that is invariant under conjugation is the point mass at `1`
  (`stronglyICC_isom`), and the same holds for invariance under a torsion-free cocompact lattice
  (`stronglyICC_isomHom`). This follows with `Couplings.stronglyICC_id_of_dynamics` from the
  translation `northSouth` and its two ends.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Topology

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} [FiniteDimensional ℝ E]

/-! ### Two-point homogeneity -/

theorem exists_fix_smul_pole (ξ : Bary.Boundary E) :
    ∃ g : M.Isom, act g 0 = 0 ∧ g • M.pole = ξ := by
  haveI := isPretransitive_boundary (M := M)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M.Isom M.pole ξ
  refine ⟨g * M.tra (act g⁻¹ 0), ?_, ?_⟩
  · rw [act_mul, act_tra_zero, act_act_inv]
  · rw [mul_smul, tra_smul_pole, hg]

/-- The isometries that fix the centre are transitive on the boundary. -/
theorem exists_fix_smul (ξ η : Bary.Boundary E) : ∃ g : M.Isom, act g 0 = 0 ∧ g • ξ = η := by
  obtain ⟨g, hg0, hg⟩ := exists_fix_smul_pole (M := M) ξ
  obtain ⟨k, hk0, hk⟩ := exists_fix_smul_pole (M := M) η
  have h1 : act g⁻¹ 0 = 0 := by
    have h := act_inv_act g 0
    rwa [hg0] at h
  refine ⟨k * g⁻¹, ?_, ?_⟩
  · rw [act_mul, h1, hk0]
  · rw [mul_smul, ← hg, inv_smul_smul, hk]

theorem exists_fix_of_dst_eq {a b : E} (h : M.dst 0 a = M.dst 0 b) :
    ∃ g : M.Isom, act g 0 = 0 ∧ act g a = b := by
  haveI := M.nontrivial
  have hn : ∀ y : E, Real.tanh (M.dst 0 y) = ‖pt y‖ := fun y => by
    rw [tanh_dst, pt_zero, mot_zero_left]
  have h1 : ‖pt a‖ = ‖pt b‖ := by rw [← hn, ← hn, h]
  obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (pt a)
  obtain ⟨η, hη⟩ := exists_eq_norm_smul (pt b)
  obtain ⟨g, hg0, hg⟩ := exists_fix_smul (M := M) ξ η
  obtain ⟨A, hA, hAb, -⟩ := exists_linear_of_fix g hg0
  have h2 : pt (act g a) = pt b := by
    rw [hA, hξ, map_smul, ← hAb, hg, h1, ← hη]
  refine ⟨g, hg0, ?_⟩
  rw [← ofPt_pt (act g a), h2, ofPt_pt]

theorem exists_act_eq_of_dst_eq {x y x' y' : E} (h : M.dst x y = M.dst x' y') :
    ∃ g : M.Isom, act g x = x' ∧ act g y = y' := by
  have h0 : ∀ p : E, act (M.tra p)⁻¹ p = 0 := fun p => by
    have h1 := act_inv_act (M.tra p) 0
    rwa [act_tra_zero] at h1
  have h1 : ∀ p r : E, M.dst 0 (act (M.tra p)⁻¹ r) = M.dst p r := fun p r => by
    have h2 := dst_act (M.tra p)⁻¹ p r
    rwa [h0] at h2
  obtain ⟨g, hg0, hg⟩ := exists_fix_of_dst_eq (M := M) ((h1 x y).trans (h.trans (h1 x' y').symm))
  refine ⟨M.tra x' * g * (M.tra x)⁻¹, ?_, ?_⟩
  · rw [act_mul, act_mul, h0, hg0, act_tra_zero]
  · rw [act_mul, act_mul, hg, act_act_inv]

variable (M) in
/-- **The plane is two-point homogeneous.** -/
theorem twoPointHomogeneous : IsomGroup.TwoPointHomogeneous M.Point :=
  fun _ _ _ _ h => exists_act_eq_of_dst_eq (M := M) h

variable (M) in
/-- **The isometry group of the plane is unimodular.** -/
theorem isMulRightInvariant_isom (μ : Measure M.Isom) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  IsomGroup.isMulRightInvariant M.twoPointHomogeneous μ

/-! ### The action on the boundary is faithful -/

/-- If `tra x` fixes the antipode of the pole, the second coordinate of `x` is zero. -/
theorem snd_eq_zero_of_fix {x : E} (h : M.tra x • M.sym • M.pole = M.sym • M.pole) :
    (M.φ (pt x)).2 = 0 := by
  have h1 := (cay_tra_smul (M := M) x reg_sym_pole).2
  rw [h, cay_sym_pole] at h1
  have h2 : (0 : V) = (M.siegel x).2 + √(M.height (M.siegel x)) • (0 : V) := congrArg Prod.snd h1
  rw [smul_zero, add_zero] at h2
  have h3 : (‖M.one - (M.φ (pt x)).1‖ ^ 2)⁻¹ • M.mul (M.one - (M.φ (pt x)).1) (M.φ (pt x)).2 = 0 :=
    h2.symm
  have hr : ‖M.one - (M.φ (pt x)).1‖ ≠ 0 := norm_ne_zero_iff.2 (M.reg_of_lt (norm_pt_lt x))
  have h4 := M.norm_mul (M.one - (M.φ (pt x)).1) (M.φ (pt x)).2
  rw [(smul_eq_zero.1 h3).resolve_left (inv_ne_zero (pow_ne_zero 2 hr)), norm_zero] at h4
  exact norm_eq_zero.1 ((mul_eq_zero.1 h4.symm).resolve_left hr)

theorem snd_eq_zero_of_forall_smul_eq (g : M.Isom) (hg : ∀ ξ : Bary.Boundary E, g • ξ = ξ) :
    (M.φ (pt (act g 0))).2 = 0 := by
  have hk0 : act ((M.tra (act g 0))⁻¹ * g) 0 = 0 := by
    have h := act_inv_act (M.tra (act g 0)) 0
    rwa [act_tra_zero, ← act_mul] at h
  obtain ⟨A, -, hA, -⟩ := exists_linear_of_fix _ hk0
  have h1 : ∀ ξ : Bary.Boundary E, (((M.tra (act g 0))⁻¹ • ξ : Bary.Boundary E) : E) = A ξ :=
    fun ξ => by rw [← hA ξ, mul_smul, hg ξ]
  have h2 : A (M.pole : E) = M.pole := by
    rw [← h1, inv_smul_eq_iff.2 (tra_smul_pole (M := M) (act g 0)).symm]
  refine snd_eq_zero_of_fix (inv_smul_eq_iff.1 (Subtype.ext ?_)).symm
  rw [h1, coe_sym_pole, map_neg, h2]

variable (M) in
omit [FiniteDimensional ℝ E] in
theorem exists_snd_ne_zero [Nontrivial V] : ∃ η : Bary.Boundary E, (M.φ η).2 ≠ 0 := by
  haveI := M.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨η, hη⟩ := exists_eq_norm_smul (M.φ.symm (0, v))
  refine ⟨η, fun h => hv ?_⟩
  have h1 := congrArg M.φ hη
  rw [M.φ.apply_symm_apply, map_smul] at h1
  have h2 : v = ‖M.φ.symm (0, v)‖ • (M.φ η).2 := congrArg Prod.snd h1
  rw [h2, h, smul_zero]

/-- **The action on the boundary is faithful.** -/
theorem eq_one_of_forall_smul_eq [Nontrivial V] (g : M.Isom)
    (hg : ∀ ξ : Bary.Boundary E, g • ξ = ξ) : g = 1 := by
  haveI := M.nontrivial
  have h0 : act g 0 = 0 := by
    obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (pt (act g 0))
    obtain ⟨η, hη⟩ := M.exists_snd_ne_zero
    obtain ⟨k, hk0, hk⟩ := exists_fix_smul (M := M) ξ η
    obtain ⟨A, hA, hAb, -⟩ := exists_linear_of_fix k hk0
    have hk' : act k⁻¹ 0 = 0 := by
      have h := act_inv_act k 0
      rwa [hk0] at h
    have h1 := snd_eq_zero_of_forall_smul_eq (k * g * k⁻¹) fun ω => by
      rw [mul_smul, mul_smul, hg, smul_inv_smul]
    rw [act_mul, act_mul, hk', hA, hξ, map_smul, ← hAb, hk, map_smul] at h1
    have h2 : ‖pt (act g 0)‖ • (M.φ η).2 = 0 := h1
    have h3 : pt (act g 0) = 0 := norm_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hη)
    rw [← ofPt_pt (act g 0), h3, ofPt_zero]
  obtain ⟨A, hA, hAb, -⟩ := exists_linear_of_fix g h0
  have h1 : ∀ y : E, act g y = y := fun y => by
    obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (pt y)
    have h2 : pt (act g y) = pt y := by rw [hA, hξ, map_smul, ← hAb, hg]
    rw [← ofPt_pt (act g y), h2, ofPt_pt]
  exact IsometryEquiv.ext h1

/-! ### Strongly ICC -/

variable (M) in
/-- **The isometry group of the plane is strongly ICC.** -/
theorem stronglyICC_isom [Nontrivial V] : Couplings.StronglyICC (MonoidHom.id M.Isom) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  haveI := isPretransitive_boundary (M := M)
  obtain ⟨η, hη⟩ := M.exists_snd_ne_zero
  have h1 : η ≠ M.pole := fun h => hη (by rw [h, φ_pole])
  have h2 : η ≠ M.sym • M.pole := fun h => hη (by
    rw [h, coe_sym_pole, map_neg, φ_pole]
    exact neg_zero)
  obtain ⟨g, hg, hg', -⟩ := (northSouth M).exists_fix_q η h2
  refine Couplings.stronglyICC_id_of_dynamics (B := Bary.Boundary E) eq_one_of_forall_smul_eq
    (northSouth M).smul_q (fun b hb => (northSouth M).tendsto_pow_smul hb) hg fun h => h1 ?_
  exact hg'.symm.trans h

/-- The isometry group is strongly ICC relative to a torsion-free cocompact lattice. -/
theorem stronglyICC_isomHom [Nontrivial V] {Γ : Type*} [Group Γ] [Countable Γ]
    [MulAction Γ M.Point] [IsIsometricSMul Γ M.Point] (h : IsUniformAction Γ M.Point) :
    Couplings.StronglyICC (IsomGroup.isomHom Γ M.Point) := by
  have key : ∀ (μ : Measure M.Isom) [μ.IsHaarMeasure],
      Couplings.StronglyICC (IsomGroup.isomHom Γ M.Point) := by
    intro μ _
    haveI : μ.IsMulRightInvariant := M.isMulRightInvariant_isom μ
    haveI : NeZero μ := ⟨Measure.measure_univ_ne_zero.1
      (isOpen_univ.measure_pos μ Set.univ_nonempty).ne'⟩
    exact Couplings.stronglyICC_of_isLattice (μ := μ) (IsomGroup.isomHom_injective h)
      (IsomGroup.isLattice_range h μ) M.stronglyICC_isom
  exact key Measure.haar

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Model
