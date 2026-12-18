import GroupApproximation.Taut.Frame.IsomGroup
import GroupApproximation.Taut.Frame.IsomHaar
import GroupApproximation.Taut.Plane.Isometry

/-!
# The isometry group of the plane and its action on the boundary

`M.Points` is the set `E` with the distance `M.dst` of a hyperbolic plane `M`. It is a proper metric
space with the topology of `E`, so by `Frame/IsomGroup.lean` its isometry group is locally compact and
Polish. A `Motion` is the same as an isometry (`ofMotion`, `exists_motion`), and so the group acts on
the unit sphere of `E`, the boundary of the plane. Proved here:

* the action on the boundary is continuous and transitive;
* the isometries that fix the centre are transitive on the boundary (`exists_fix_smul`), so the plane
  is two-point homogeneous and its isometry group is unimodular (`isMulRightInvariant_points`).

The motions `mot y` fix one point of the sphere, the pole. In the Siegel domain they are affine maps,
and it can be read off there that they move every other point of the sphere to the antipode of the pole.
Together with the map `x ↦ -x` this gives the transitivity. No other isometry has to be written down;
for the Cayley plane this means that the group `Spin(9)` is not needed.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Plane.Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (M : Model E W V)

/-! ### The metric space -/

theorem dst_triangle [Nontrivial E] (x y z : E) : M.dst x z ≤ M.dst x y + M.dst y z := by
  obtain ⟨b, hb⟩ := exists_busemann_sub_eq (M := M) x z
  have h1 := busemann_sub_le (M := M) b x y
  have h2 := busemann_sub_le (M := M) b y z
  linarith

/-- The distance gives the topology of the chart. -/
theorem isOpen_iff_dst [FiniteDimensional ℝ E] (s : Set E) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, M.dst x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    have hK : IsCompact ({y | M.dst x y ≤ 1} ∩ sᶜ) :=
      (isCompact_dst_le (M := M) x 1).inter_right hs.isClosed_compl
    rcases ({y | M.dst x y ≤ 1} ∩ sᶜ).eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, one_pos, fun y hy => by_contra fun h => ?_⟩
      have h1 : y ∈ {y | M.dst x y ≤ 1} ∩ sᶜ := ⟨le_of_lt hy, h⟩
      rw [h0] at h1
      exact h1
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h0 (continuous_dst (M := M) x).continuousOn
      have hpos : 0 < M.dst x z := by
        refine lt_of_le_of_ne (dst_nonneg x z) fun h => hz.2 ?_
        rw [← eq_of_dst (M := M) h.symm]
        exact hx
      refine ⟨min 1 (M.dst x z), lt_min one_pos hpos, fun y hy => by_contra fun h => ?_⟩
      have h1 : M.dst x z ≤ M.dst x y :=
        isMinOn_iff.1 hmin y ⟨(hy.trans_le (min_le_left _ _)).le, h⟩
      exact absurd (hy.trans_le (min_le_right _ _)) (not_lt.2 h1)
  · intro h
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨ε, hε, hs⟩ := h x hx
    have h1 : IsOpen {y | M.dst x y < ε} := isOpen_lt (continuous_dst (M := M) x) continuous_const
    have h2 : M.dst x x < ε := by
      rw [dst_self]
      exact hε
    exact Filter.mem_of_superset (h1.mem_nhds h2) fun y hy => hs y hy

/-- The points of the plane: the set `E` with the distance `M.dst`. -/
def Points (_M : Model E W V) : Type _ := E

instance : TopologicalSpace M.Points := inferInstanceAs (TopologicalSpace E)

instance : Zero M.Points := inferInstanceAs (Zero E)

instance : Nonempty M.Points := ⟨0⟩

instance [MeasurableSpace E] : MeasurableSpace M.Points := inferInstanceAs (MeasurableSpace E)

instance [MeasurableSpace E] [BorelSpace E] : BorelSpace M.Points := inferInstanceAs (BorelSpace E)

noncomputable instance [FiniteDimensional ℝ E] [Nontrivial E] : MetricSpace M.Points :=
  MetricSpace.ofDistTopology (α := M.Points) M.dst (fun y => dst_self y) (fun y z => dst_comm y z)
    M.dst_triangle M.isOpen_iff_dst fun _ _ h => eq_of_dst h

theorem dist_points [FiniteDimensional ℝ E] [Nontrivial E] (y z : M.Points) :
    dist y z = M.dst y z := rfl

instance [FiniteDimensional ℝ E] [Nontrivial E] : ProperSpace M.Points := by
  refine ⟨fun x r => ?_⟩
  have h : closedBall x r = {z : M.Points | M.dst x z ≤ r} := by
    ext z
    rw [mem_closedBall, dist_comm]
    exact Iff.rfl
  rw [h]
  exact isCompact_dst_le (M := M) x r

/-! ### Busemann functions determine the points of the boundary -/

theorem q_pos_boundary (ξ : Bary.Boundary E) {r : E} (hr : ‖r‖ < 1) : 0 < M.q ξ r := by
  rw [M.q_comm]
  exact M.q_pos hr (norm_eq_of_mem_sphere ξ).le

theorem continuous_busemann_pt :
    Continuous fun p : Bary.Boundary E × E => M.lines.busemann p.1 (pt p.2) := by
  have h0 : Continuous fun p : Bary.Boundary E × E => pt p.2 :=
    (contDiff_pt (E := E) (n := 0)).continuous.comp continuous_snd
  have h1 : Continuous fun p : Bary.Boundary E × E => M.q p.1 (pt p.2) :=
    M.continuous_q.comp ((continuous_subtype_val.comp continuous_fst).prodMk h0)
  have h2 : Continuous fun p : Bary.Boundary E × E => 1 - ‖pt p.2‖ ^ 2 :=
    continuous_const.sub (h0.norm.pow 2)
  simp only [busemann_eq]
  exact ((h1.log fun p => (M.q_pos_boundary p.1 (norm_pt_lt p.2)).ne').sub
    (h2.log fun p => (one_sub_sq_pos' (norm_pt_lt p.2)).ne')).div_const 2

theorem eq_of_busemann_eq {ξ η : Bary.Boundary E}
    (h : ∀ y : E, M.lines.busemann ξ (pt y) = M.lines.busemann η (pt y)) : ξ = η := by
  have h1 : ∀ r : E, ‖r‖ < 1 → M.q ξ r = M.q η r := fun r hr => by
    have h2 := h (ofPt r)
    rw [pt_ofPt hr, busemann_eq, busemann_eq] at h2
    exact Real.log_injOn_pos (mem_Ioi.2 (M.q_pos_boundary ξ hr)) (mem_Ioi.2 (M.q_pos_boundary η hr))
      (by linarith)
  have h2 : ∀ t : ℝ, |t| < 1 →
      1 - 2 * (t * ⟪(ξ : E), (ξ : E)⟫) + t ^ 2 * M.form (M.φ ξ) (M.φ ξ) =
        1 - 2 * (t * ⟪(η : E), (ξ : E)⟫) + t ^ 2 * M.form (M.φ η) (M.φ ξ) := fun t ht => by
    have h3 := h1 (t • (ξ : E)) (by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one]
      exact ht)
    rwa [M.q_eq, M.q_eq, M.form_smul_right, M.form_smul_right, real_inner_smul_right,
      real_inner_smul_right] at h3
  have h3 := h2 (1 / 2) (by rw [abs_of_pos] <;> norm_num)
  have h4 := h2 (1 / 4) (by rw [abs_of_pos] <;> norm_num)
  have h5 : ⟪(η : E), (ξ : E)⟫ = ⟪(ξ : E), (ξ : E)⟫ := by linarith
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h5
  have h6 : ‖(η : E) - ξ‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h5, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    norm_num
  exact (Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h6)))).symm

theorem isInducing_busemann [FiniteDimensional ℝ E] :
    IsInducing fun (ξ : Bary.Boundary E) (y : E) => M.lines.busemann ξ (pt y) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hc : Continuous fun (ξ : Bary.Boundary E) (y : E) => M.lines.busemann ξ (pt y) :=
    continuous_pi fun y => M.continuous_busemann_pt.comp
      (f := fun ξ : Bary.Boundary E => (ξ, y)) (continuous_id.prodMk continuous_const)
  exact (hc.isClosedEmbedding fun ξ η h => M.eq_of_busemann_eq (congrFun h)).isInducing

/-! ### The pole and its antipode -/

/-- The point of the sphere that all the motions `mot y` fix. -/
noncomputable def pole : Bary.Boundary E :=
  ⟨M.φ.symm (M.one, 0), mem_sphere_zero_iff_norm.2 (by
    have h := M.norm_sq_eq (M.φ.symm (M.one, 0))
    rw [M.φ.apply_symm_apply, M.norm_one, norm_zero] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h.trans (by norm_num)))⟩

theorem φ_pole : M.φ M.pole = (M.one, 0) := M.φ.apply_symm_apply _

/-- The map `x ↦ -x` is a motion. -/
noncomputable def negMotion : M.lines.Motion :=
  linMotion (M := M) (LinearIsometryEquiv.neg ℝ) fun p r => by
    have h := M.form_smul_smul (-1) (-1) p r
    rw [neg_one_smul, neg_one_smul] at h
    change M.form (M.φ (-p)) (M.φ (-r)) = _
    rw [h]
    ring

theorem bd_pole {y : E} (hy : ‖y‖ < 1) : bd (M := M) hy M.pole = M.pole :=
  Subtype.ext (mot_of_not_reg y (by rw [φ_pole]; exact sub_self _))

/-- Every point of the sphere except the pole is moved to the antipode of the pole by some `mot y`. -/
theorem exists_bd_eq_neg_pole {η : Bary.Boundary E} (h : M.one - (M.φ η).1 ≠ 0) :
    ∃ (y : E) (hy : ‖y‖ < 1), bd (M := M) hy η = M.negMotion.bd M.pole := by
  obtain ⟨z, hz⟩ : ∃ z, M.cay (M.φ η) = z := ⟨_, rfl⟩
  have hh : ⟪z.1, M.one⟫ - 1 - ‖z.2‖ ^ 2 = 0 := by
    have h1 := M.height_cay h
    rw [← M.norm_sq_eq, norm_eq_of_mem_sphere, one_pow, sub_self, hz] at h1
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 h))
  obtain ⟨w, hwd⟩ : ∃ w : W × V, w = (z.1 + M.one, z.2) := ⟨_, rfl⟩
  have hw : M.height w = 1 := by
    rw [hwd]
    change ⟪z.1 + M.one, M.one⟫ - 1 - ‖z.2‖ ^ 2 = 1
    rw [inner_add_left, M.inner_one_one]
    linarith
  have hw1 : w.1 ≠ 0 := fun h0 => by
    have h1 : ⟪w.1, M.one⟫ - 1 - ‖w.2‖ ^ 2 = 1 := hw
    rw [h0, inner_zero_left] at h1
    linarith [sq_nonneg ‖w.2‖]
  have hc : M.cay (M.φ (M.φ.symm (M.cayInv w))) = w := by
    rw [M.φ.apply_symm_apply, M.cay_cayInv hw1]
  have hr : M.one - (M.φ (M.φ.symm (M.cayInv w))).1 ≠ 0 := by
    rw [M.φ.apply_symm_apply, M.one_sub_cayInv]
    exact Comp.ivs_ne_zero hw1
  have hy : ‖M.φ.symm (M.cayInv w)‖ < 1 := by
    have h1 := M.height_cay hr
    rw [hc, hw, one_mul, ← M.norm_sq_eq] at h1
    have h2 := pow_pos (norm_pos_iff.2 hr) 2
    rw [h1] at h2
    nlinarith [norm_nonneg (M.φ.symm (M.cayInv w))]
  have ht : M.trInv w z = (M.one, 0) := by
    rw [Comp.trInv, hw, hwd]
    refine Prod.ext ?_ ?_
    · change (1 : ℝ)⁻¹ • (z.1 - (z.1 + M.one) + (1 : ℝ) • M.one -
        (2 : ℝ) • M.star z.2 (z.2 - z.2)) + M.one = M.one
      rw [sub_self, map_zero, smul_zero, inv_one, one_smul, one_smul]
      abel
    · change (√(1 : ℝ))⁻¹ • (z.2 - z.2) = 0
      rw [sub_self, smul_zero]
  have hi : Comp.ivs M.one = (2 : ℝ) • M.one := by
    rw [Comp.ivs, M.norm_one]
    norm_num
  refine ⟨_, hy, Subtype.ext ?_⟩
  rw [coe_bd, mot_of_reg _ h, hc, hz, ht]
  change M.φ.symm (M.one - Comp.ivs M.one, M.mul (M.conj (Comp.ivs M.one)) 0) =
    -(M.φ.symm (M.one, 0))
  rw [hi, map_zero, ← map_neg]
  refine congrArg M.φ.symm (Prod.ext ?_ ?_)
  · change M.one - (2 : ℝ) • M.one = -M.one
    rw [two_smul]
    abel
  · change (0 : V) = -0
    rw [neg_zero]

/-! ### Motions and isometries -/

section Group

variable [FiniteDimensional ℝ E] [Nontrivial E]

variable {M} in
theorem dst_motion (m : M.lines.Motion) (y z : E) :
    M.dst (ofPt (m.toFun (pt y))) (ofPt (m.toFun (pt z))) = M.dst y z := by
  have hb : ∀ x : E, pt x ∈ ball (0 : E) 1 := fun x => mem_ball_zero_iff.2 (norm_pt_lt x)
  have hp : ∀ x : E, pt (ofPt (m.toFun (pt x))) = m.toFun (pt x) := fun x =>
    pt_ofPt (mem_ball_zero_iff.1 (m.mapsTo (hb x)))
  have h : ∀ b, M.lines.busemann (m.bd b) (m.toFun (pt y)) -
      M.lines.busemann (m.bd b) (m.toFun (pt z)) =
        M.lines.busemann b (pt y) - M.lines.busemann b (pt z) := fun b =>
    m.busemann_sub b _ (hb z) _ (hb y)
  refine le_antisymm ?_ ?_
  · obtain ⟨b, h1⟩ := exists_busemann_sub_eq (M := M) (ofPt (m.toFun (pt y)))
      (ofPt (m.toFun (pt z)))
    rw [hp y, hp z, ← m.bd.apply_symm_apply b, h] at h1
    rw [← h1]
    exact busemann_sub_le _ _ _
  · obtain ⟨b, h1⟩ := exists_busemann_sub_eq (M := M) y z
    have h2 := busemann_sub_le (M := M) (m.bd b) (ofPt (m.toFun (pt y))) (ofPt (m.toFun (pt z)))
    rw [hp y, hp z, h, h1] at h2
    exact h2

variable {M} in
/-- A motion as an isometry. -/
noncomputable def ofMotion (m : M.lines.Motion) : M.Points ≃ᵢ M.Points :=
  IsometryEquiv.mk' (fun y : M.Points => (ofPt (E := E) (m.toFun (pt (E := E) y)) : M.Points))
    (fun y : M.Points => (ofPt (E := E) (m.invFun (pt (E := E) y)) : M.Points))
    (fun y => by
      have hy : pt (E := E) y ∈ ball (0 : E) 1 := mem_ball_zero_iff.2 (norm_pt_lt (E := E) y)
      change ofPt (E := E) (m.toFun (pt (ofPt (m.invFun (pt (E := E) y))))) = y
      rw [pt_ofPt (mem_ball_zero_iff.1 (m.mapsTo_inv hy)), m.right_inv hy]
      exact ofPt_pt (E := E) y)
    (isometry_iff_dist_eq.2 fun y z => dst_motion m y z)

variable {M} in
theorem pt_ofMotion (m : M.lines.Motion) (y : E) : pt (E := E) (ofMotion m y) = m.toFun (pt y) :=
  pt_ofPt (mem_ball_zero_iff.1 (m.mapsTo (mem_ball_zero_iff.2 (norm_pt_lt y))))

/-- The isometry group acts on the set `E`. -/
@[reducible]
def isomAction : MulAction (M.Points ≃ᵢ M.Points) E where
  smul g y := g y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The isometry group acts on the boundary. -/
noncomputable instance : MulAction (M.Points ≃ᵢ M.Points) (Bary.Boundary E) :=
  letI := M.isomAction
  boundaryAction (M := M) fun g y z => g.dist_eq y z

variable {M}

/-- The action on the boundary is that of the motion that belongs to the isometry. -/
theorem isom_smul_eq (g : M.Points ≃ᵢ M.Points) (m : M.lines.Motion)
    (hm : ∀ y : E, m.toFun (pt y) = pt (E := E) (g y)) (ξ : Bary.Boundary E) : g • ξ = m.bd ξ := by
  letI := M.isomAction
  have hΓ : ∀ (g : M.Points ≃ᵢ M.Points) (y z : E), M.dst (g • y) (g • z) = M.dst y z :=
    fun g y z => g.dist_eq y z
  refine bd_unique (grpMotion hΓ g) m (fun p hp => ?_) ξ
  have h := hm (ofPt p)
  rw [pt_ofPt (mem_ball_zero_iff.1 hp)] at h
  rw [grpMotion_apply hΓ g hp, h]
  rfl

theorem exists_motion (g : M.Points ≃ᵢ M.Points) : ∃ m : M.lines.Motion,
    (∀ y : E, m.toFun (pt y) = pt (E := E) (g y)) ∧ ∀ ξ : Bary.Boundary E, g • ξ = m.bd ξ := by
  obtain ⟨m, hm⟩ := exists_motion_of_dst (M := M) (f := fun y : E => (g y : E))
    fun y z => g.dist_eq y z
  exact ⟨m, hm, isom_smul_eq g m hm⟩

theorem ofMotion_smul (m : M.lines.Motion) (ξ : Bary.Boundary E) : ofMotion m • ξ = m.bd ξ :=
  isom_smul_eq _ m (fun y => (pt_ofMotion m y).symm) ξ

/-- Isometries carry Busemann functions to Busemann functions, up to constants. -/
theorem busemann_isom_smul (g : M.Points ≃ᵢ M.Points) (ξ : Bary.Boundary E) (y : E) :
    M.lines.busemann (g • ξ) (pt y) = M.lines.busemann ξ (pt (E := E) (g⁻¹ y)) -
      M.lines.busemann ξ (pt (E := E) (g⁻¹ (0 : M.Points))) := by
  obtain ⟨m, hm, hb⟩ := exists_motion g
  have h1 : M.lines.busemann (g • ξ) (pt y) - M.lines.busemann (g • ξ) (pt (0 : E)) =
      M.lines.busemann ξ (pt (E := E) (g⁻¹ y)) -
        M.lines.busemann ξ (pt (E := E) (g⁻¹ (0 : M.Points))) := by
    have h := m.busemann_sub ξ (pt (E := E) (g⁻¹ (0 : M.Points)))
      (mem_ball_zero_iff.2 (norm_pt_lt (E := E) _)) (pt (E := E) (g⁻¹ y))
      (mem_ball_zero_iff.2 (norm_pt_lt (E := E) _))
    rw [hm, hm, IsometryEquiv.apply_inv_self, IsometryEquiv.apply_inv_self, ← hb] at h
    exact h
  rwa [pt_zero, Bary.Lines.busemann_zero, sub_zero] at h1

instance : ContinuousSMul (M.Points ≃ᵢ M.Points) (Bary.Boundary E) := by
  refine ⟨M.isInducing_busemann.continuous_iff.2 (continuous_pi fun y => ?_)⟩
  have h : ∀ z : M.Points, Continuous fun p : (M.Points ≃ᵢ M.Points) × Bary.Boundary E =>
      ((p.2, p.1⁻¹ z) : Bary.Boundary E × E) := fun z =>
    continuous_snd.prodMk ((IsomGroup.continuous_eval z).comp (continuous_inv.comp continuous_fst))
  have h1 := (M.continuous_busemann_pt.comp (h y)).sub (M.continuous_busemann_pt.comp (h 0))
  exact h1.congr fun p => (busemann_isom_smul p.1 p.2 y).symm

/-! ### Transitivity -/

theorem exists_smul_pole (ξ : Bary.Boundary E) : ∃ g : M.Points ≃ᵢ M.Points, g • M.pole = ξ := by
  by_cases h : M.one - (M.φ ξ).1 = 0
  · refine ⟨1, ?_⟩
    obtain ⟨h1, h2, -⟩ := M.pole_of_not_reg (norm_eq_of_mem_sphere ξ).le h
    rw [one_smul]
    refine Subtype.ext (M.φ.injective ?_)
    rw [φ_pole]
    exact Prod.ext h1.symm h2.symm
  · obtain ⟨y, hy, hb⟩ := M.exists_bd_eq_neg_pole h
    refine ⟨(ofMotion (motion (M := M) hy))⁻¹ * ofMotion M.negMotion, ?_⟩
    rw [mul_smul, inv_smul_eq_iff, ofMotion_smul, ofMotion_smul]
    exact hb.symm

/-- The isometry group is transitive on the boundary. -/
instance : MulAction.IsPretransitive (M.Points ≃ᵢ M.Points) (Bary.Boundary E) := by
  refine ⟨fun ξ η => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_pole (M := M) ξ
  obtain ⟨k, hk⟩ := exists_smul_pole (M := M) η
  exact ⟨k * g⁻¹, by rw [mul_smul, ← hg, inv_smul_smul, hk]⟩

variable (M) in
/-- The isometry `mot y`, which takes `y` to the centre. -/
noncomputable def toCentre (y : M.Points) : M.Points ≃ᵢ M.Points :=
  ofMotion (motion (M := M) (norm_pt_lt (E := E) y))

theorem toCentre_self (y : M.Points) : M.toCentre y y = 0 := by
  change ofPt (M.mot (pt (E := E) y) (pt (E := E) y)) = (0 : E)
  rw [mot_self (norm_pt_lt (E := E) y)]
  exact smul_zero _

theorem toCentre_inv_zero (y : M.Points) : (M.toCentre y)⁻¹ 0 = y :=
  (congrArg (⇑(M.toCentre y)⁻¹) (toCentre_self y).symm).trans
    (IsometryEquiv.inv_apply_self (M.toCentre y) y)

theorem exists_fix_smul_pole (ξ : Bary.Boundary E) :
    ∃ g : M.Points ≃ᵢ M.Points, g 0 = 0 ∧ g • M.pole = ξ := by
  obtain ⟨g, hg⟩ := exists_smul_pole (M := M) ξ
  have h1 : M.toCentre (g⁻¹ 0) • M.pole = M.pole := (ofMotion_smul _ _).trans (M.bd_pole _)
  refine ⟨g * (M.toCentre (g⁻¹ 0))⁻¹, ?_, ?_⟩
  · change g ((M.toCentre (g⁻¹ 0))⁻¹ 0) = 0
    rw [toCentre_inv_zero, IsometryEquiv.apply_inv_self]
  · rw [mul_smul, inv_smul_eq_iff.2 h1.symm, hg]

/-- The isometries that fix the centre are transitive on the boundary. -/
theorem exists_fix_smul (ξ η : Bary.Boundary E) :
    ∃ g : M.Points ≃ᵢ M.Points, g 0 = 0 ∧ g • ξ = η := by
  obtain ⟨g, hg0, hg⟩ := exists_fix_smul_pole (M := M) ξ
  obtain ⟨k, hk0, hk⟩ := exists_fix_smul_pole (M := M) η
  refine ⟨k * g⁻¹, ?_, by rw [mul_smul, ← hg, inv_smul_smul, hk]⟩
  have h1 : g⁻¹ 0 = 0 := (congrArg (⇑g⁻¹) hg0.symm).trans (IsometryEquiv.inv_apply_self g 0)
  change k (g⁻¹ 0) = 0
  rw [h1, hk0]

/-- An isometry that fixes the centre is linear in the ball, and it acts on the sphere by the same
linear map. -/
theorem exists_linear_of_fix (g : M.Points ≃ᵢ M.Points) (h0 : g 0 = 0) : ∃ A : E ≃ₗᵢ[ℝ] E,
    (∀ y : E, pt (E := E) (g y) = A (pt y)) ∧ ∀ ξ : Bary.Boundary E, ((g • ξ : Bary.Boundary E) : E) =
      A ξ := by
  have hG := isIso_of_dst (M := M) (f := fun y : E => (g y : E)) fun y z => g.dist_eq y z
  have h1 : pt (E := E) (g (ofPt (0 : E))) = 0 := by
    have h2 : ofPt (0 : E) = 0 := smul_zero _
    rw [h2]
    exact (congrArg (fun z : M.Points => pt (E := E) z) h0).trans pt_zero
  obtain ⟨A, hA, hF⟩ := hG.exists_linear h1
  have h2 : ∀ y : E, pt (E := E) (g y) = A (pt y) := fun y => by
    have h : pt (E := E) (g (ofPt (pt y))) = A (pt y) := hA (pt y) (norm_pt_lt y)
    rwa [ofPt_pt] at h
  exact ⟨A, h2, fun ξ => congrArg Subtype.val
    (isom_smul_eq g (linMotion A hF) (fun y => (h2 y).symm) ξ)⟩

theorem exists_fix_of_dst_eq {a b : E} (h : M.dst 0 a = M.dst 0 b) :
    ∃ g : M.Points ≃ᵢ M.Points, g 0 = 0 ∧ g a = b := by
  have hn : ∀ y : E, Real.tanh (M.dst 0 y) = ‖pt y‖ := fun y => by
    rw [tanh_dst, pt_zero, mot_zero_left]
  have h1 : ‖pt a‖ = ‖pt b‖ := by rw [← hn, ← hn, h]
  obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (pt a)
  obtain ⟨η, hη⟩ := exists_eq_norm_smul (pt b)
  obtain ⟨g, hg0, hg⟩ := exists_fix_smul (M := M) ξ η
  obtain ⟨A, hA, hAb⟩ := exists_linear_of_fix g hg0
  have h2 : pt (E := E) (g a) = pt b := by
    rw [hA, hξ, map_smul, ← hAb, hg, h1, ← hη]
  exact ⟨g, hg0, (ofPt_pt (E := E) (g a)).symm.trans ((congrArg ofPt h2).trans (ofPt_pt b))⟩

variable (M) in
/-- **The plane is two-point homogeneous.** -/
theorem twoPointHomogeneous_points : IsomGroup.TwoPointHomogeneous M.Points := by
  intro x y x' y' h
  have h1 : ∀ p r : M.Points, M.dst 0 (M.toCentre p r) = M.dst p r := fun p r => by
    have h2 : dist (M.toCentre p p) (M.toCentre p r) = dist p r := (M.toCentre p).dist_eq p r
    rw [toCentre_self] at h2
    exact h2
  obtain ⟨g, hg0, hg⟩ := exists_fix_of_dst_eq (M := M) ((h1 x y).trans (h.trans (h1 x' y').symm))
  refine ⟨(M.toCentre x')⁻¹ * g * M.toCentre x, ?_, ?_⟩
  · change (M.toCentre x')⁻¹ (g (M.toCentre x x)) = x'
    rw [toCentre_self, hg0, toCentre_inv_zero]
  · exact (congrArg (⇑(M.toCentre x')⁻¹) hg).trans
      (IsometryEquiv.inv_apply_self (M.toCentre x') y')

variable (M) in
/-- **The isometry group of the plane is unimodular.** -/
theorem isMulRightInvariant_points (μ : Measure (M.Points ≃ᵢ M.Points)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant :=
  IsomGroup.isMulRightInvariant M.twoPointHomogeneous_points μ

end Group

end GroupApproximation.Taut.Plane.Model
