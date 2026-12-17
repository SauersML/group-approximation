import GroupApproximation.Taut.Bary.Unique
import GroupApproximation.Taut.Plane.Space
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false

/-!
# A map that keeps the distances is a motion

No group of isometries is written down. If a map `G` of the ball keeps the distances and the centre,
then it keeps the norms and `q p r = 1 - 2 ⟪p, r⟫ + form p r`, and it carries the middle of `0` and
`p`, in the sense of the vector space, to the middle of `0` and `G p`. The first term of `q` has
degree 2 and the second one has degree 4, so the values at `p, r` and at `p / 2, r / 2` show that
`G` keeps both the inner products and the form. Hence `G` is linear, and it carries Busemann
functions to Busemann functions (`IsIso.exists_linear`). With the motions `mot y` this gives a
motion for each map that keeps the distances (`exists_motion_of_dst`).

The map of the ball determines the map of the sphere (`bd_unique`), so a group that acts by
isometries also acts on the boundary (`boundaryAction`).
-/

open Metric Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Plane

theorem exists_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ∃ c : ℝ, 0 < c ∧ ‖c • v‖ < 1 := by
  have h : 0 < 2 * (1 + ‖v‖) := by positivity
  refine ⟨(2 * (1 + ‖v‖))⁻¹, inv_pos.2 h, ?_⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_lt_iff₀ h]
  linarith [norm_nonneg v]

/-! ### The boundary map is determined -/

/-- Two motions that agree on the ball agree on the sphere. -/
theorem bd_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Bary.Lines E}
    (m m' : L.Motion) (h : ∀ p ∈ ball (0 : E) 1, m.toFun p = m'.toFun p) (ξ : Bary.Boundary E) :
    m.bd ξ = m'.bd ξ := by
  have h0 : (0 : E) ∈ ball (0 : E) 1 := Bary.zero_mem_ball
  have h1 : ∀ x ∈ ball (0 : E) 1, L.busemann (m.bd ξ) x = L.busemann (m'.bd ξ) x +
      (L.busemann (m.bd ξ) (m.toFun 0) - L.busemann (m'.bd ξ) (m.toFun 0)) := fun x hx => by
    have hx' := m.mapsTo_inv hx
    have e1 := m.busemann_sub ξ 0 h0 _ hx'
    have e2 := m'.busemann_sub ξ 0 h0 _ hx'
    rw [m.right_inv hx] at e1
    rw [← h _ hx', ← h 0 h0, m.right_inv hx] at e2
    linarith
  have h2 := L.hasFDerivAt_busemann (m.bd ξ) h0
  have h3 : HasFDerivAt (L.busemann (m.bd ξ)) (innerSL ℝ (L.grad (m'.bd ξ) 0)) 0 := by
    refine ((hasFDerivAt_add_const_iff (L.busemann (m.bd ξ) (m.toFun 0) -
      L.busemann (m'.bd ξ) (m.toFun 0))).2
        (L.hasFDerivAt_busemann (m'.bd ξ) h0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds h0] with x hx
    exact h1 x hx
  have h4 : L.grad (m.bd ξ) 0 = L.grad (m'.bd ξ) 0 := ext_inner_right ℝ fun w =>
    congrArg (fun A : E →L[ℝ] ℝ => A w) (h2.unique h3)
  rw [Bary.Lines.grad_zero, Bary.Lines.grad_zero] at h4
  exact Subtype.ext (neg_injective h4)

/-! ### Linear isometries -/

/-- A linear isometry on the unit sphere. -/
noncomputable def sphereMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) : Bary.Boundary E ≃ₜ Bary.Boundary E where
  toFun ξ := ⟨A ξ, mem_sphere_zero_iff_norm.2 ((A.norm_map ξ).trans (norm_eq_of_mem_sphere ξ))⟩
  invFun ξ := ⟨A.symm ξ,
    mem_sphere_zero_iff_norm.2 ((A.symm.norm_map ξ).trans (norm_eq_of_mem_sphere ξ))⟩
  left_inv ξ := Subtype.ext (A.symm_apply_apply ξ)
  right_inv ξ := Subtype.ext (A.apply_symm_apply ξ)
  continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} {G : E → E} {p r y : E}

variable (M) in
theorem form_smul_smul (a b : ℝ) (p r : E) : M.form (M.φ (a • p)) (M.φ (b • r)) =
    a ^ 2 * (b ^ 2 * M.form (M.φ p) (M.φ r)) := by
  rw [M.form_smul_right, map_smul, M.form_smul_left]
  ring

variable (M) in
theorem q_smul_smul (c : ℝ) (p r : E) : M.q (c • p) (c • r) =
    1 - 2 * c ^ 2 * ⟪p, r⟫ + c ^ 4 * M.form (M.φ p) (M.φ r) := by
  rw [M.q_eq, M.form_smul_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- A linear isometry that keeps the form is a motion. -/
noncomputable def linMotion (A : E ≃ₗᵢ[ℝ] E)
    (hA : ∀ p r, M.form (M.φ (A p)) (M.φ (A r)) = M.form (M.φ p) (M.φ r)) : M.lines.Motion where
  toFun := A
  invFun := A.symm
  bd := sphereMap A
  mapsTo p hp := mem_ball_zero_iff.2 ((A.norm_map p).trans_lt (mem_ball_zero_iff.1 hp))
  mapsTo_inv p hp :=
    mem_ball_zero_iff.2 ((A.symm.norm_map p).trans_lt (mem_ball_zero_iff.1 hp))
  left_inv p _ := A.symm_apply_apply p
  right_inv p _ := A.apply_symm_apply p
  smooth := A.contDiff.contDiffOn
  smooth_inv := A.symm.contDiff.contDiffOn
  busemann_sub ξ x _ z _ := by
    have h : ∀ p, M.lines.busemann (sphereMap A ξ) (A p) = M.lines.busemann ξ p := fun p => by
      have h1 : M.q (A ξ) (A p) = M.q ξ p := by
        rw [M.q_eq, M.q_eq, A.inner_map_map, hA]
      rw [busemann_eq, busemann_eq, A.norm_map]
      change (Real.log (M.q (A ξ) (A p)) - _) / 2 = _
      rw [h1]
    rw [h, h]

/-! ### Maps that keep the distances -/

variable (M) in
/-- `G` maps the ball to itself and keeps the distances. -/
structure IsIso (G : E → E) : Prop where
  lt : ∀ p, ‖p‖ < 1 → ‖G p‖ < 1
  gap : ∀ p r, ‖p‖ < 1 → ‖r‖ < 1 → M.q (G p) (G r) * ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) =
    M.q p r * ((1 - ‖G p‖ ^ 2) * (1 - ‖G r‖ ^ 2))

namespace IsIso

theorem mot_comp (hG : M.IsIso G) (hy : ‖y‖ < 1) : M.IsIso fun p => M.mot y (G p) := by
  refine ⟨fun p hp => norm_mot_lt hy (hG.lt p hp), fun p r hp hr => ?_⟩
  change M.q (M.mot y (G p)) (M.mot y (G r)) * ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) =
    M.q p r * ((1 - ‖M.mot y (G p)‖ ^ 2) * (1 - ‖M.mot y (G r)‖ ^ 2))
  have hp' := hG.lt p hp
  have hr' := hG.lt r hr
  have h1 := q_mot (M := M) hy hp'.le hr'.le
  have h2 := one_sub_norm_mot (M := M) hy hp'.le
  have h3 := one_sub_norm_mot (M := M) hy hr'.le
  have h4 := hG.gap p r hp hr
  have h5 : M.q y (G p) * M.q y (G r) ≠ 0 :=
    mul_ne_zero (M.q_pos hy hp'.le).ne' (M.q_pos hy hr'.le).ne'
  refine mul_right_cancel₀ h5 ?_
  linear_combination ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) * h1 + (1 - ‖y‖ ^ 2) ^ 2 * h4 -
    M.q p r * ((1 - ‖M.mot y (G r)‖ ^ 2) * M.q y (G r)) * h2 -
    M.q p r * ((1 - ‖y‖ ^ 2) * (1 - ‖G p‖ ^ 2)) * h3

theorem comp {H : E → E} (hG : M.IsIso G) (hH : M.IsIso H) : M.IsIso fun p => G (H p) := by
  refine ⟨fun p hp => hG.lt _ (hH.lt p hp), fun p r hp hr => ?_⟩
  change M.q (G (H p)) (G (H r)) * ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) =
    M.q p r * ((1 - ‖G (H p)‖ ^ 2) * (1 - ‖G (H r)‖ ^ 2))
  have h1 := hG.gap _ _ (hH.lt p hp) (hH.lt r hr)
  have h2 := hH.gap p r hp hr
  have h3 : (1 - ‖H p‖ ^ 2) * (1 - ‖H r‖ ^ 2) ≠ 0 :=
    (mul_pos (one_sub_sq_pos' (hH.lt p hp)) (one_sub_sq_pos' (hH.lt r hr))).ne'
  refine mul_right_cancel₀ h3 ?_
  linear_combination ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) * h1 +
    ((1 - ‖G (H p)‖ ^ 2) * (1 - ‖G (H r)‖ ^ 2)) * h2

section Centre

variable (hG : M.IsIso G) (h0 : G 0 = 0)

include hG h0

theorem norm_eq (hp : ‖p‖ < 1) : ‖G p‖ = ‖p‖ := by
  have h := hG.gap 0 p (by rw [norm_zero]; exact one_pos) hp
  rw [h0, M.q_zero_left, M.q_zero_left, norm_zero] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

theorem q_map (hp : ‖p‖ < 1) (hr : ‖r‖ < 1) : M.q (G p) (G r) = M.q p r := by
  have h := hG.gap p r hp hr
  rw [hG.norm_eq h0 hp, hG.norm_eq h0 hr] at h
  exact mul_right_cancel₀ (mul_pos (one_sub_sq_pos' hp) (one_sub_sq_pos' hr)).ne' h

omit hG h0 in
theorem norm_half_lt (hp : ‖p‖ < 1) : ‖(1 / 2 : ℝ) • p‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg one_half_pos.le]
  linarith [norm_nonneg p]

/-- The middle of `0` and `p` goes to the middle of `0` and `G p`. -/
theorem map_half (hp : ‖p‖ < 1) : G ((1 / 2 : ℝ) • p) = (1 / 2 : ℝ) • G p := by
  have hp' := norm_half_lt hp
  have ha := hG.norm_eq h0 hp
  have hb : ‖G ((1 / 2 : ℝ) • p)‖ = 1 / 2 * ‖p‖ := by
    rw [hG.norm_eq h0 hp', norm_smul, Real.norm_of_nonneg one_half_pos.le]
  have h1 : M.q (G p) (G ((1 / 2 : ℝ) • p)) = (1 - ‖p‖ ^ 2 / 2) ^ 2 := by
    rw [hG.q_map h0 hp hp', M.q_eq, M.form_smul_right, M.form_self, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  have h2 := M.inner_sq_le_form (G p) (G ((1 / 2 : ℝ) • p))
  have h3 := real_inner_le_norm (G p) (G ((1 / 2 : ℝ) • p))
  rw [M.q_eq] at h1
  rw [ha, hb] at h3
  have h4 : 0 < 1 - ‖p‖ ^ 2 := one_sub_sq_pos' hp
  have h5 : 1 - ⟪G p, G ((1 / 2 : ℝ) • p)⟫ ≤ 1 - ‖p‖ ^ 2 / 2 := by
    refine (pow_le_pow_iff_left₀ ?_ ?_ two_ne_zero).1 ?_
    · linarith [sq_nonneg ‖p‖]
    · linarith [sq_nonneg ‖p‖]
    · linarith
  have h6 : ‖G ((1 / 2 : ℝ) • p) - (1 / 2 : ℝ) • G p‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hb, ha,
      Real.norm_of_nonneg one_half_pos.le]
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm h6 (sq_nonneg _))))

/-- The two terms of `q` have different degrees, so both are kept. -/
theorem inner_form (hp : ‖p‖ < 1) (hr : ‖r‖ < 1) : ⟪G p, G r⟫ = ⟪p, r⟫ ∧
    M.form (M.φ (G p)) (M.φ (G r)) = M.form (M.φ p) (M.φ r) := by
  have h1 := hG.q_map h0 hp hr
  have h2 := hG.q_map h0 (norm_half_lt hp) (norm_half_lt hr)
  rw [M.q_eq, M.q_eq] at h1
  rw [hG.map_half h0 hp, hG.map_half h0 hr, M.q_smul_smul, M.q_smul_smul] at h2
  constructor <;> linarith

/-- A map that keeps the distances and the centre is linear, and it keeps the form. -/
theorem exists_linear [FiniteDimensional ℝ E] : ∃ A : E ≃ₗᵢ[ℝ] E, (∀ p, ‖p‖ < 1 → G p = A p) ∧
    ∀ p r, M.form (M.φ (A p)) (M.φ (A r)) = M.form (M.φ p) (M.φ r) := by
  choose c hc hsm using exists_small (E := E)
  have hcc : ∀ v, (c v)⁻¹ * c v = 1 := fun v => inv_mul_cancel₀ (hc v).ne'
  obtain ⟨A, hA⟩ : ∃ A : E → E, ∀ v, A v = (c v)⁻¹ • G (c v • v) := ⟨_, fun _ => rfl⟩
  have hAi : ∀ v w, ⟪A v, A w⟫ = ⟪v, w⟫ := fun v w => by
    rw [hA, hA, real_inner_smul_left, real_inner_smul_right, (hG.inner_form h0 (hsm v) (hsm w)).1,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination (⟪v, w⟫ * ((c w)⁻¹ * c w)) * hcc v + ⟪v, w⟫ * hcc w
  have hAp : ∀ p, ‖p‖ < 1 → A p = G p := fun p hp => by
    have h1 : ⟪A p, G p⟫ = ⟪p, p⟫ := by
      rw [hA, real_inner_smul_left, (hG.inner_form h0 (hsm p) hp).1, real_inner_smul_left]
      linear_combination ⟪p, p⟫ * hcc p
    refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (A p) (G p), hAi, h1,
      (hG.inner_form h0 hp hp).1]
    ring
  have hadd : ∀ v w, A (v + w) = A v + A w := fun v w => by
    refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hAi]
    ring
  have hsmul : ∀ (t : ℝ) (v : E), A (t • v) = t • A v := fun t v => by
    refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hAi]
    ring
  have hnorm : ∀ v, ‖A v‖ = ‖v‖ := fun v => by
    have h := hAi v v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  let A₀ : E →ₗ[ℝ] E := { toFun := A, map_add' := hadd, map_smul' := hsmul }
  let A₁ : E →ₗᵢ[ℝ] E := ⟨A₀, hnorm⟩
  refine ⟨A₁.toLinearIsometryEquiv rfl, fun p hp => (hAp p hp).symm, fun p r => ?_⟩
  change M.form (M.φ (A p)) (M.φ (A r)) = _
  have h1 := (hG.inner_form h0 (hsm p) (hsm r)).2
  rw [hA, hA, M.form_smul_smul, h1, M.form_smul_smul]
  linear_combination (M.form (M.φ p) (M.φ r) * ((c p)⁻¹ * c p + 1) * ((c r)⁻¹ * c r) ^ 2) * hcc p +
    (M.form (M.φ p) (M.φ r) * ((c r)⁻¹ * c r + 1)) * hcc r

end Centre

/-- A map of the ball that keeps the distances is a motion. -/
theorem exists_motion [FiniteDimensional ℝ E] (hG : M.IsIso G) :
    ∃ m : M.lines.Motion, ∀ p, ‖p‖ < 1 → m.toFun p = G p := by
  have hy : ‖G 0‖ < 1 := hG.lt 0 (by rw [norm_zero]; exact one_pos)
  obtain ⟨A, hA, hF⟩ := (hG.mot_comp hy).exists_linear (mot_self hy)
  refine ⟨(motion (M := M) hy).symm.comp (linMotion A hF), fun p hp => ?_⟩
  change M.mot (M.mot (G 0) 0) (A p) = G p
  have h1 : A p = M.mot (G 0) (G p) := (hA p hp).symm
  rw [h1]
  exact mot_inv_mot hy (hG.lt p hp).le

end IsIso

theorem isIso_mot (hy : ‖y‖ < 1) : M.IsIso (M.mot y) :=
  IsIso.mot_comp (G := fun p => p) ⟨fun _ hp => hp, fun _ _ _ _ => rfl⟩ hy

/-- A map that keeps the distances, read in the ball. -/
theorem isIso_of_dst {f : E → E} (hf : ∀ y z, M.dst (f y) (f z) = M.dst y z) :
    M.IsIso fun p => pt (f (ofPt p)) := by
  refine ⟨fun p _ => norm_pt_lt _, fun p r hp hr => ?_⟩
  have h1 := cosh_sq_dst (M := M) (f (ofPt p)) (f (ofPt r))
  have h2 := cosh_sq_dst (M := M) (ofPt p) (ofPt r)
  rw [hf] at h1
  rw [pt_ofPt hp, pt_ofPt hr] at h2
  change M.q (pt (f (ofPt p))) (pt (f (ofPt r))) * ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) =
    M.q p r * ((1 - ‖pt (f (ofPt p))‖ ^ 2) * (1 - ‖pt (f (ofPt r))‖ ^ 2))
  linear_combination ((1 - ‖pt (f (ofPt p))‖ ^ 2) * (1 - ‖pt (f (ofPt r))‖ ^ 2)) * h2 -
    ((1 - ‖p‖ ^ 2) * (1 - ‖r‖ ^ 2)) * h1

/-- **Every map that keeps the distances of the plane is a motion**, read in the chart. -/
theorem exists_motion_of_dst [FiniteDimensional ℝ E] {f : E → E}
    (hf : ∀ y z, M.dst (f y) (f z) = M.dst y z) :
    ∃ m : M.lines.Motion, ∀ y, m.toFun (pt y) = pt (f y) := by
  obtain ⟨m, hm⟩ := (isIso_of_dst hf).exists_motion
  exact ⟨m, fun y => (hm _ (norm_pt_lt y)).trans (congrArg (fun z => pt (f z)) (ofPt_pt y))⟩

/-! ### Groups of isometries -/

section Action

variable [FiniteDimensional ℝ E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  (hΓ : ∀ (g : Γ) (y z : E), M.dst (g • y) (g • z) = M.dst y z)

/-- The motion of an element of the group. -/
noncomputable def grpMotion (g : Γ) : M.lines.Motion := (exists_motion_of_dst (hΓ g)).choose

theorem grpMotion_pt (g : Γ) (y : E) : (grpMotion hΓ g).toFun (pt y) = pt (g • y) :=
  (exists_motion_of_dst (hΓ g)).choose_spec y

theorem grpMotion_apply (g : Γ) (hp : p ∈ ball (0 : E) 1) :
    (grpMotion hΓ g).toFun p = pt (g • ofPt p) := by
  have h := grpMotion_pt hΓ g (ofPt p)
  rwa [pt_ofPt (mem_ball_zero_iff.1 hp)] at h

/-- The action of a group of isometries on the boundary. -/
@[reducible]
noncomputable def boundaryAction : MulAction Γ (Bary.Boundary E) where
  smul g ξ := (grpMotion hΓ g).bd ξ
  one_smul ξ := bd_unique (grpMotion hΓ 1) (Bary.Lines.Motion.refl M.lines) (fun p hp => by
    rw [grpMotion_apply hΓ 1 hp, one_smul, pt_ofPt (mem_ball_zero_iff.1 hp)]
    rfl) ξ
  mul_smul g g' ξ := bd_unique (grpMotion hΓ (g * g'))
    ((grpMotion hΓ g).comp (grpMotion hΓ g')) (fun p hp => by
      change _ = (grpMotion hΓ g).toFun ((grpMotion hΓ g').toFun p)
      rw [grpMotion_apply hΓ g' hp, grpMotion_pt, grpMotion_apply hΓ (g * g') hp, mul_smul]) ξ

end Action

end Model

end GroupApproximation.Taut.Plane
