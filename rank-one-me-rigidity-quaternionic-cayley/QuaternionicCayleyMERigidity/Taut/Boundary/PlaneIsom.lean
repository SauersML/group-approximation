/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.PlaneMetric
public import QuaternionicCayleyMERigidity.Taut.Frame.IsomGroup
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The isometry group of a hyperbolic plane acts on the sphere at infinity

`M.Isom` is the group of all isometries of the plane `M.Point`, with the topology of pointwise
convergence. Every isometry is a motion, so it also acts on the sphere. A boundary point is
determined by its Busemann function, and

  `β_{g ξ}(z) = β_ξ(g⁻¹ z) - β_ξ(g⁻¹ 0)`,

so the action on the sphere is continuous in both variables together. An isometry that fixes the
centre is linear in the ball (`exists_linear_of_fix`). `M.tra x` is an isometry that takes the
centre to `x` and fixes the pole, and `M.sym` is the reflection in the centre.
-/

set_option autoImplicit false

@[expose] public section

open Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ofPt_zero : ofPt (0 : E) = 0 := smul_zero _

theorem ofPt_neg (p : E) : ofPt (-p) = -ofPt p := by
  rw [ofPt, ofPt, norm_neg, smul_neg]

theorem pt_neg (y : E) : pt (-y) = -pt y := by
  rw [pt, pt, norm_neg, smul_neg]

end Chart

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

variable (M) in
/-- The group of all isometries of the plane. -/
abbrev Isom : Type _ := M.Point ≃ᵢ M.Point

noncomputable instance : MulAction M.Isom M.Point where
  smul g y := g y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul M.Isom M.Point := ⟨IsomGroup.continuous_apply_apply⟩

instance : IsIsometricSMul M.Isom M.Point := ⟨fun g => g.isometry⟩

/-! ### Isometries as maps of the chart -/

/-- An isometry as a map of the chart. -/
noncomputable def act (g : M.Isom) (y : E) : E := g y

theorem dst_act (g : M.Isom) (y z : E) : M.dst (act g y) (act g z) = M.dst y z := g.dist_eq y z

theorem smul_chart_symm (g : M.Isom) (y : E) : g • M.chart.symm y = M.chart.symm (act g y) := rfl

theorem chart_smul (g : M.Isom) (y : M.Point) : M.chart (g • y) = act g (M.chart y) := rfl

theorem act_mul (g h : M.Isom) (y : E) : act (g * h) y = act g (act h y) := rfl

theorem act_one (y : E) : act (1 : M.Isom) y = y := rfl

theorem act_act_inv (g : M.Isom) (y : E) : act g (act g⁻¹ y) = y := g.apply_inv_self y

theorem act_inv_act (g : M.Isom) (y : E) : act g⁻¹ (act g y) = y := g.inv_apply_self y

theorem continuous_act : Continuous fun p : M.Isom × E => act p.1 p.2 :=
  M.chart.continuous.comp (IsomGroup.continuous_apply_apply.comp
    (continuous_fst.prodMk (M.chart.symm.continuous.comp continuous_snd)))

/-- Two maps of the chart that are inverse to each other and keep the distances. -/
def mkIsom (f f' : E → E) (h1 : ∀ y, f' (f y) = y) (h2 : ∀ y, f (f' y) = y)
    (h : ∀ y z, M.dst (f y) (f z) = M.dst y z) : M.Isom :=
  ⟨⟨f, f', h1, h2⟩, isometry_iff_dist_eq.2 h⟩

/-- A map of the ball that keeps the kernel gives a map of the chart that keeps the distances. -/
theorem dst_of_isIso {G : E → E} (hG : M.IsIso G) (y z : E) :
    M.dst (ofPt (G (pt y))) (ofPt (G (pt z))) = M.dst y z := by
  have hy := norm_pt_lt y
  have hz := norm_pt_lt z
  have hy' := hG.lt _ hy
  have hz' := hG.lt _ hz
  have h1 := cosh_sq_dst (M := M) (ofPt (G (pt y))) (ofPt (G (pt z)))
  have h2 := cosh_sq_dst (M := M) y z
  have h3 := hG.gap _ _ hy hz
  rw [pt_ofPt hy', pt_ofPt hz'] at h1
  have p1 := mul_pos (one_sub_sq_pos' hy) (one_sub_sq_pos' hz)
  have p2 := mul_pos (one_sub_sq_pos' hy') (one_sub_sq_pos' hz')
  have h4 : Real.cosh (M.dst (ofPt (G (pt y))) (ofPt (G (pt z)))) ^ 2 =
      Real.cosh (M.dst y z) ^ 2 := by
    refine mul_right_cancel₀ (mul_pos p1 p2).ne' ?_
    linear_combination ((1 - ‖pt y‖ ^ 2) * (1 - ‖pt z‖ ^ 2)) * h1 + h3 -
      ((1 - ‖G (pt y)‖ ^ 2) * (1 - ‖G (pt z)‖ ^ 2)) * h2
  exact Real.cosh_strictMonoOn.injOn (mem_Ici.2 (dst_nonneg _ _)) (mem_Ici.2 (dst_nonneg _ _))
    ((pow_left_inj₀ (Real.cosh_pos _).le (Real.cosh_pos _).le two_ne_zero).1 h4)

/-! ### Busemann functions determine the boundary points -/

theorem busemann_injective {ξ η : Bary.Boundary E}
    (h : ∀ y : E, M.lines.busemann ξ (pt y) = M.lines.busemann η (pt y)) : ξ = η := by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := Bary.zero_mem_ball
  have h1 : HasFDerivAt (M.lines.busemann ξ) (innerSL ℝ (M.lines.grad η 0)) 0 := by
    refine (M.lines.hasFDerivAt_busemann η h0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with p hp
    have h2 := h (ofPt p)
    rwa [pt_ofPt (mem_ball_zero_iff.1 hp)] at h2
  have h2 : M.lines.grad ξ 0 = M.lines.grad η 0 := ext_inner_right ℝ fun w =>
    congrArg (fun A : E →L[ℝ] ℝ => A w) ((M.lines.hasFDerivAt_busemann ξ h0).unique h1)
  rw [Bary.Lines.grad_zero, Bary.Lines.grad_zero] at h2
  exact Subtype.ext (neg_injective h2)

theorem isInducing_busemann [FiniteDimensional ℝ E] :
    IsInducing fun (ξ : Bary.Boundary E) (y : E) => M.lines.busemann ξ (pt y) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : Continuous fun (ξ : Bary.Boundary E) (y : E) => M.lines.busemann ξ (pt y) :=
    continuous_pi fun y => continuous_busemann_left (M := M) (norm_pt_lt y)
  exact (hc.isClosedEmbedding fun ξ η h =>
    busemann_injective (M := M) fun y => congrFun h y).isInducing

/-! ### The action on the sphere -/

section Boundary

variable [FiniteDimensional ℝ E]

/-- An isometry as a motion of the ball and the sphere. -/
noncomputable def isoMotion (g : M.Isom) : M.lines.Motion :=
  (exists_motion_of_dst (M := M) (f := act g) (dst_act g)).choose

theorem isoMotion_pt (g : M.Isom) (y : E) : (isoMotion g).toFun (pt y) = pt (act g y) :=
  (exists_motion_of_dst (M := M) (f := act g) (dst_act g)).choose_spec y

theorem isoMotion_bd_eq (g : M.Isom) (m : M.lines.Motion) (h : ∀ y, m.toFun (pt y) = pt (act g y))
    (ξ : Bary.Boundary E) : (isoMotion g).bd ξ = m.bd ξ :=
  bd_unique (isoMotion g) m (fun p hp => by
    have h1 := (isoMotion_pt g (ofPt p)).trans (h (ofPt p)).symm
    rwa [pt_ofPt (mem_ball_zero_iff.1 hp)] at h1) ξ

noncomputable instance : MulAction M.Isom (Bary.Boundary E) where
  smul g ξ := (isoMotion g).bd ξ
  one_smul ξ := isoMotion_bd_eq 1 (Bary.Lines.Motion.refl M.lines) (fun _ => rfl) ξ
  mul_smul g h ξ := isoMotion_bd_eq (g * h) ((isoMotion g).comp (isoMotion h)) (fun y =>
    (congrArg (isoMotion g).toFun (isoMotion_pt h y)).trans (isoMotion_pt g (act h y))) ξ

/-- Any motion that agrees with the isometry in the ball gives its action on the sphere. -/
theorem smul_eq_bd (g : M.Isom) (m : M.lines.Motion) (h : ∀ y, m.toFun (pt y) = pt (act g y))
    (ξ : Bary.Boundary E) : g • ξ = m.bd ξ := isoMotion_bd_eq g m h ξ

theorem busemann_smul (g : M.Isom) (ξ : Bary.Boundary E) (z : E) :
    M.lines.busemann (g • ξ) (pt z) =
      M.lines.busemann ξ (pt (act g⁻¹ z)) - M.lines.busemann ξ (pt (act g⁻¹ 0)) := by
  have h := (isoMotion g).busemann_sub ξ (pt (act g⁻¹ 0)) (mem_ball_zero_iff.2 (norm_pt_lt _))
    (pt (act g⁻¹ z)) (mem_ball_zero_iff.2 (norm_pt_lt _))
  rw [isoMotion_pt, isoMotion_pt, act_act_inv, act_act_inv, pt_zero, Bary.Lines.busemann_zero,
    sub_zero] at h
  exact h

instance : ContinuousSMul M.Isom (Bary.Boundary E) := by
  refine ⟨(isInducing_busemann (M := M)).continuous_iff.2 (continuous_pi fun z => ?_)⟩
  have h : ∀ w : E, Continuous fun p : M.Isom × Bary.Boundary E =>
      M.lines.busemann p.2 (pt (act p.1⁻¹ w)) := fun w => by
    have h1 : Continuous fun p : M.Isom × Bary.Boundary E => act p.1⁻¹ w :=
      continuous_act.comp' (f := fun p : M.Isom × Bary.Boundary E => (p.1⁻¹, w))
        ((continuous_inv.comp continuous_fst).prodMk continuous_const)
    have h2 : Continuous fun p : M.Isom × Bary.Boundary E => pt (act p.1⁻¹ w) :=
      (contDiff_pt (n := 0)).continuous.comp' (f := fun p : M.Isom × Bary.Boundary E =>
        act p.1⁻¹ w) h1
    exact M.lines.continuousOn_busemann.comp_continuous
      (f := fun p : M.Isom × Bary.Boundary E => (p.2, pt (act p.1⁻¹ w)))
      (continuous_snd.prodMk h2) fun p => ⟨mem_univ _, mem_ball_zero_iff.2 (norm_pt_lt _)⟩
  exact ((h z).sub (h 0)).congr fun p => (busemann_smul p.1 p.2 z).symm

/-! ### Isometries that fix the centre -/

/-- An isometry that fixes the centre is a linear isometry in the ball and on the sphere. -/
theorem exists_linear_of_fix (k : M.Isom) (hk : act k 0 = 0) :
    ∃ A : E ≃ₗᵢ[ℝ] E, (∀ y, pt (act k y) = A (pt y)) ∧
      (∀ ξ : Bary.Boundary E, ((k • ξ : Bary.Boundary E) : E) = A ξ) ∧
      ∀ p r, M.q (A p) (A r) = M.q p r := by
  have h0 : pt (act k (ofPt 0)) = 0 := by rw [ofPt_zero, hk, pt_zero]
  obtain ⟨A, hA, hF⟩ := (isIso_of_dst (M := M) (f := act k) (dst_act k)).exists_linear h0
  have h1 : ∀ y, pt (act k y) = A (pt y) := fun y => by
    have h : pt (act k (ofPt (pt y))) = A (pt y) := hA (pt y) (norm_pt_lt y)
    rwa [ofPt_pt] at h
  refine ⟨A, h1, fun ξ => ?_, fun p r => ?_⟩
  · exact congrArg Subtype.val (smul_eq_bd k (linMotion A hF) (fun y => (h1 y).symm) ξ)
  · rw [M.q_eq, M.q_eq, A.inner_map_map, hF]

end Boundary

/-! ### An isometry that takes the centre to a given point -/

variable (M) in
/-- The isometry that takes the centre to `x` and fixes the pole. -/
noncomputable def tra (x : E) : M.Isom :=
  mkIsom (fun z => ofPt (M.mot (M.mot (pt x) 0) (pt z))) (fun z => ofPt (M.mot (pt x) (pt z)))
    (fun z => by
      have hz := norm_pt_lt z
      have hx := norm_pt_lt x
      change ofPt (M.mot (pt x) (pt (ofPt (M.mot (M.mot (pt x) 0) (pt z))))) = z
      rw [pt_ofPt (norm_mot_lt (M := M) (norm_mot_zero hx) hz), mot_mot_inv hx hz.le, ofPt_pt])
    (fun z => by
      have hz := norm_pt_lt z
      have hx := norm_pt_lt x
      change ofPt (M.mot (M.mot (pt x) 0) (pt (ofPt (M.mot (pt x) (pt z))))) = z
      rw [pt_ofPt (norm_mot_lt (M := M) hx hz), mot_inv_mot hx hz.le, ofPt_pt])
    (dst_of_isIso (isIso_mot (norm_mot_zero (norm_pt_lt x))))

theorem pt_tra (x z : E) : pt (act (M.tra x) z) = M.mot (M.mot (pt x) 0) (pt z) :=
  pt_ofPt (norm_mot_lt (M := M) (norm_mot_zero (norm_pt_lt x)) (norm_pt_lt z))

theorem act_tra_zero (x : E) : act (M.tra x) 0 = x := by
  have h := pt_tra (M := M) x 0
  rw [pt_zero, mot_inv_zero (norm_pt_lt x)] at h
  rw [← ofPt_pt (act (M.tra x) 0), h, ofPt_pt]

theorem coe_tra_smul [FiniteDimensional ℝ E] (x : E) (ξ : Bary.Boundary E) :
    ((M.tra x • ξ : Bary.Boundary E) : E) = M.mot (M.mot (pt x) 0) ξ :=
  congrArg Subtype.val (smul_eq_bd (M.tra x) (motion (M := M) (norm_pt_lt x)).symm
    (fun y => (pt_tra x y).symm) ξ)

theorem tra_smul_pole [FiniteDimensional ℝ E] (x : E) : M.tra x • M.pole = M.pole := by
  refine Subtype.ext ((coe_tra_smul x M.pole).trans (M.mot_of_not_reg _ ?_))
  rw [φ_pole]
  exact sub_self _

/-! ### The reflection in the centre -/

theorem q_neg_neg (p r : E) : M.q (-p) (-r) = M.q p r := by
  rw [← neg_one_smul ℝ p, ← neg_one_smul ℝ r, M.q_smul_smul, M.q_eq]
  ring

theorem isIso_neg : M.IsIso fun p => -p := by
  refine ⟨fun p hp => ?_, fun p r _ _ => ?_⟩
  · rwa [norm_neg]
  · rw [norm_neg, norm_neg, q_neg_neg]

variable (M) in
/-- The reflection in the centre. -/
noncomputable def sym : M.Isom :=
  mkIsom (fun y => -y) (fun y => -y) neg_neg neg_neg fun y z => by
    have h := dst_of_isIso (M := M) isIso_neg y z
    rwa [ofPt_neg, ofPt_neg, ofPt_pt, ofPt_pt] at h

theorem act_sym (y : E) : act M.sym y = -y := rfl

theorem sym_mul_sym : M.sym * M.sym = 1 :=
  IsometryEquiv.ext fun y => (neg_neg : ∀ z : E, - -z = z) y

theorem coe_sym_smul [FiniteDimensional ℝ E] (ξ : Bary.Boundary E) :
    ((M.sym • ξ : Bary.Boundary E) : E) = -(ξ : E) := by
  have hA : ∀ p r : E, M.form (M.φ (LinearIsometryEquiv.neg ℝ p))
      (M.φ (LinearIsometryEquiv.neg ℝ r)) = M.form (M.φ p) (M.φ r) := fun p r => by
    change M.form (M.φ (-p)) (M.φ (-r)) = _
    rw [← neg_one_smul ℝ p, ← neg_one_smul ℝ r, M.form_smul_smul]
    ring
  exact congrArg Subtype.val (smul_eq_bd M.sym (linMotion (LinearIsometryEquiv.neg ℝ) hA)
    (fun y => (pt_neg y).symm) ξ)

theorem sym_smul_sym_smul [FiniteDimensional ℝ E] (ξ : Bary.Boundary E) :
    M.sym • M.sym • ξ = ξ := by
  rw [smul_smul, sym_mul_sym, one_smul]

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
