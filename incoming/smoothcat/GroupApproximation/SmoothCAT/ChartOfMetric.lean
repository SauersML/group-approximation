import GroupApproximation.SmoothCAT.Christoffel
import GroupApproximation.SmoothCAT.LeviCivitaExists

/-!
# A Riemannian metric in a chart

Let `g` be a smooth Riemannian metric on `M` and `p` a point. The inverse of the chart at `p` pulls
`g` back to a metric `chartMetric g p` on an open set of `ℝⁿ`. Here: if the sectional curvature of
`g` is nonpositive, in the sense of `NonposSectional`, then `chartMetric g p` with its Christoffel
symbols satisfies all conditions of `ChartData` (`chartData_chartMetric`).

The steps: Koszul's formula in the coordinates of the chart (`koszul_chart`), so the covariant
derivative in these coordinates (`nabla_frame`), so the curvature tensor for two fields whose
coordinates are constant near the point.
-/

open scoped Manifold ContDiff Topology
open Bundle VectorField Set

namespace SmoothCAT

/-! ### Two rules for derivatives, in any normed space

They are proved here for a space `E` without further structure: in Euclidean space the search for
the instances on spaces of bilinear maps takes too long. -/

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {z : E}

/-- The product rule for `y ↦ G y (a y) (b y)`. -/
theorem fderiv_form_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hz : z ∈ U) {a b : E → E} (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) (c : E) :
    fderiv ℝ (fun y => G y (a y) (b y)) z c =
      fderiv ℝ G z c (a z) (b z) + G z (fderiv ℝ a z c) (b z) + G z (a z) (fderiv ℝ b z c) := by
  have dG : HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.contDiffAt (hU.mem_nhds hz)).differentiableAt infty_ne_zero).hasFDerivAt
  have d : HasFDerivAt (fun y => G y (a y) (b y)) _ z :=
    (dG.clm_apply ha.hasFDerivAt).clm_apply hb.hasFDerivAt
  rw [d.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

/-- The derivative of `y ↦ Γ y a b`, for constant vectors `a` and `b`. -/
theorem fderiv_symbol_apply {Γ : E → E →L[ℝ] E →L[ℝ] E} (hU : IsOpen U) (hΓ : ContDiffOn ℝ 2 Γ U)
    (hz : z ∈ U) (a b c : E) : fderiv ℝ (fun y => Γ y a b) z c = fderiv ℝ Γ z c a b := by
  have dΓ : HasFDerivAt Γ (fderiv ℝ Γ z) z :=
    ((hΓ.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
  have d : HasFDerivAt (fun y => Γ y a b) (((fderiv ℝ Γ z).flip a).flip b) z := by
    have k := (dΓ.clm_apply (hasFDerivAt_const a z)).clm_apply (hasFDerivAt_const b z)
    refine k.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  exact congrArg (fun L : E →L[ℝ] E => L c) d.fderiv

end Rules

-- `TangentSpace` is a definition; the unifier must look through it in the types of linear maps.
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

section Frame

variable (p : M) {z : EuclideanSpace ℝ (Fin n)}

/-- The derivative at `z` of the inverse of the chart at `p`. -/
noncomputable def frame (z : 𝔼) : 𝔼 →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) p).symm z) :=
  mfderiv 𝓘(ℝ, 𝔼) (𝓡 n) (extChartAt (𝓡 n) p).symm z

theorem contMDiffAt_symm (hz : z ∈ (extChartAt (𝓡 n) p).target) :
    ContMDiffAt 𝓘(ℝ, 𝔼) (𝓡 n) ∞ (extChartAt (𝓡 n) p).symm z :=
  (contMDiffOn_extChartAt_symm p).contMDiffAt ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz)

theorem isInvertible_frame (hz : z ∈ (extChartAt (𝓡 n) p).target) : (frame p z).IsInvertible := by
  have k := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at k
  exact k

theorem inverse_mfderiv_chart (hz : z ∈ (extChartAt (𝓡 n) p).target) :
    (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) p).symm z)).inverse =
      frame p z := by
  have k1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  have k2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at k1 k2
  exact ContinuousLinearMap.inverse_eq k1 k2

/-- The coordinates of a vector field in the chart at `p`. -/
noncomputable def coords (W : Π x : M, TangentSpace (𝓡 n) x) (z : 𝔼) : 𝔼 :=
  (frame p z).inverse (W ((extChartAt (𝓡 n) p).symm z))

theorem frame_coords (hz : z ∈ (extChartAt (𝓡 n) p).target) (W : Π x : M, TangentSpace (𝓡 n) x) :
    frame p z (coords p W z) = W ((extChartAt (𝓡 n) p).symm z) :=
  (isInvertible_frame p hz).self_apply_inverse _

theorem coords_eq (hz : z ∈ (extChartAt (𝓡 n) p).target) {W : Π x : M, TangentSpace (𝓡 n) x}
    {w : 𝔼} (h : W ((extChartAt (𝓡 n) p).symm z) = frame p z w) : coords p W z = w := by
  unfold coords
  rw [h]
  exact (isInvertible_frame p hz).inverse_apply_self w

theorem differentiableAt_coords (hz : z ∈ (extChartAt (𝓡 n) p).target)
    {W : Π x : M, TangentSpace (𝓡 n) x} (hW : FieldDiffAt W ((extChartAt (𝓡 n) p).symm z)) :
    DifferentiableAt ℝ (coords p W) z := by
  have k := MDifferentiableAt.mpullback_vectorField (I := 𝓘(ℝ, 𝔼)) (I' := 𝓡 n) (n := ∞)
    (f := (extChartAt (𝓡 n) p).symm) (V := W) hW (contMDiffAt_symm p hz) (isInvertible_frame p hz)
    two_le_infty
  have s : MDifferentiableAt 𝓘(ℝ, 𝔼).tangent 𝓘(ℝ, 𝔼)
      (fun q : TangentBundle 𝓘(ℝ, 𝔼) 𝔼 => q.2)
      (⟨z, mpullback 𝓘(ℝ, 𝔼) (𝓡 n) (extChartAt (𝓡 n) p).symm W z⟩ : TangentBundle 𝓘(ℝ, 𝔼) 𝔼) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := 1) 𝔼 𝓘(ℝ, 𝔼)).mdifferentiableAt one_ne_zero
  exact mdifferentiableAt_iff_differentiableAt.1 (s.comp z k)

/-- The vector field on the domain of the chart at `p` with the coordinates `w`. -/
noncomputable def fieldOf (w : 𝔼 → 𝔼) : Π x : M, TangentSpace (𝓡 n) x := fun x =>
  (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x).inverse (w (extChartAt (𝓡 n) p x))

theorem fieldOf_apply (hz : z ∈ (extChartAt (𝓡 n) p).target) (w : 𝔼 → 𝔼) :
    fieldOf p w ((extChartAt (𝓡 n) p).symm z) = frame p z (w z) := by
  have e : w (extChartAt (𝓡 n) p ((extChartAt (𝓡 n) p).symm z)) = w z :=
    congrArg w ((extChartAt (𝓡 n) p).right_inv hz)
  have k := congrArg (fun L : 𝔼 →L[ℝ] TangentSpace (𝓡 n) ((extChartAt (𝓡 n) p).symm z) =>
    L (w z)) (inverse_mfderiv_chart p hz)
  refine Eq.trans ?_ k
  exact congrArg (fun v : 𝔼 => (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p)
    ((extChartAt (𝓡 n) p).symm z)).inverse v) e

theorem contMDiffAt_fieldOf {x : M} (hx : x ∈ (extChartAt (𝓡 n) p).source) {w : 𝔼 → 𝔼} {m : ℕ∞ω}
    (hm : m + 1 ≤ ∞) (hw : ContDiffAt ℝ m w (extChartAt (𝓡 n) p x)) :
    ContMDiffAt (𝓡 n) (𝓡 n).tangent m
      (fun y => (⟨y, fieldOf p w y⟩ : TangentBundle (𝓡 n) M)) x := by
  have hV := (contMDiffAt_vectorSpace_iff_contDiffAt (V := w)).2 hw
  exact ContMDiffAt.mpullback_vectorField_preimage (I := 𝓡 n) (I' := 𝓘(ℝ, 𝔼))
    (f := extChartAt (𝓡 n) p) (V := w) (n := ∞) hV
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 n)]; exact hx))
    (isInvertible_mfderiv_extChartAt hx) hm

/-- A field with differentiable coordinates near a point is differentiable at the point. -/
theorem fieldDiffAt_of_coords (hz : z ∈ (extChartAt (𝓡 n) p).target)
    {W : Π x : M, TangentSpace (𝓡 n) x} {w : 𝔼 → 𝔼} (hw : ContDiffAt ℝ 1 w z)
    (h : ∀ᶠ y in 𝓝 z, W ((extChartAt (𝓡 n) p).symm y) = frame p y (w y)) :
    FieldDiffAt W ((extChartAt (𝓡 n) p).symm z) := by
  have hs := (extChartAt (𝓡 n) p).map_target hz
  have rz := (extChartAt (𝓡 n) p).right_inv hz
  have k := (contMDiffAt_fieldOf p hs (w := w) (m := 1) one_add_one_le_infty
    (by rw [rz]; exact hw)).mdifferentiableAt one_ne_zero
  have c : Filter.Tendsto (extChartAt (𝓡 n) p) (𝓝 ((extChartAt (𝓡 n) p).symm z)) (𝓝 z) := by
    have c := continuousAt_extChartAt' hs
    unfold ContinuousAt at c
    rwa [rz] at c
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [c.eventually h, extChartAt_source_mem_nhds' hs] with x hx hxs
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (extChartAt (𝓡 n) p).target, (extChartAt (𝓡 n) p).symm y = x :=
    ⟨_, (extChartAt (𝓡 n) p).map_source hxs, (extChartAt (𝓡 n) p).left_inv hxs⟩
  rw [(extChartAt (𝓡 n) p).right_inv hy] at hx
  exact congrArg (fun v => (⟨(extChartAt (𝓡 n) p).symm y, v⟩ : TangentBundle (𝓡 n) M))
    (hx.trans (fieldOf_apply p hy w).symm)

/-- The field with constant coordinates `a`: its value and its differentiability. -/
theorem fieldDiffAt_const (hz : z ∈ (extChartAt (𝓡 n) p).target) (a : 𝔼) :
    FieldDiffAt (fieldOf p fun _ => a) ((extChartAt (𝓡 n) p).symm z) :=
  fieldDiffAt_of_coords p hz (w := fun _ => a) contDiffAt_const <| by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz] with y hy
    exact fieldOf_apply p hy _

/-- There is a smooth field on `M` whose coordinates are constant near a given point. -/
theorem exists_smoothField [T2Space M] (hz : z ∈ (extChartAt (𝓡 n) p).target) (a : 𝔼) :
    ∃ X : Π x : M, TangentSpace (𝓡 n) x, IsSmoothField X ∧ ∀ᶠ y in 𝓝 z, coords p X y = a := by
  have hs := (extChartAt (𝓡 n) p).map_target hz
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n)
    (c := (extChartAt (𝓡 n) p).symm z)).mem_iff.1 (extChartAt_source_mem_nhds' hs)
  refine ⟨(χ : M → ℝ) • fieldOf p fun _ => a, ?_, ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport (u := (extChartAt (𝓡 n) p).source)
      χ.contMDiff.contMDiffOn (isOpen_extChartAt_source (I := 𝓡 n) p) hχ fun x hx => ?_
    exact (contMDiffAt_fieldOf p hx (w := fun _ => a) (m := ∞) infty_add_one_le
      contDiffAt_const).contMDiffWithinAt
  · have c := (contMDiffAt_symm p hz).continuousAt.eventually χ.eventuallyEq_one
    filter_upwards [c, (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz] with y h1 hy
    refine coords_eq p hy ?_
    have e : ((χ : M → ℝ) • fieldOf p fun _ => a) ((extChartAt (𝓡 n) p).symm y) =
        (χ : M → ℝ) ((extChartAt (𝓡 n) p).symm y) •
          fieldOf p (fun _ => a) ((extChartAt (𝓡 n) p).symm y) := rfl
    have h2 : (χ : M → ℝ) ((extChartAt (𝓡 n) p).symm y) = 1 := h1
    rw [e, h2, one_smul, fieldOf_apply p hy]

theorem mfderiv_chart_frame (hz : z ∈ (extChartAt (𝓡 n) p).target) (a : 𝔼) :
    mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) p).symm z) (frame p z a) =
      a := by
  have k1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at k1
  exact congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L a) k1

theorem frame_mfderiv_chart (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (v : TangentSpace (𝓡 n) ((extChartAt (𝓡 n) p).symm z)) :
    frame p z (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) ((extChartAt (𝓡 n) p).symm z) v) =
      v := by
  have k1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at k1
  exact congrArg (fun L : 𝔼 →L[ℝ] 𝔼 => L v) k1

/-- The exponential map at `x`, computed in the chart at `p`. -/
noncomputable def expAt (e : 𝔼 → 𝔼 → 𝔼) (x : M) (v : TangentSpace (𝓡 n) x) : M :=
  (extChartAt (𝓡 n) p).symm
    (e (extChartAt (𝓡 n) p x) (mfderiv (𝓡 n) 𝓘(ℝ, 𝔼) (extChartAt (𝓡 n) p) x v))

theorem expAt_frame (e : 𝔼 → 𝔼 → 𝔼) {z : 𝔼} (hz : z ∈ (extChartAt (𝓡 n) p).target) (a : 𝔼) :
    expAt p e ((extChartAt (𝓡 n) p).symm z) (frame p z a) =
      (extChartAt (𝓡 n) p).symm (e z a) := by
  have k : ∀ z' b : 𝔼, z' = z → b = a →
      (extChartAt (𝓡 n) p).symm (e z' b) = (extChartAt (𝓡 n) p).symm (e z a) := by
    rintro z' b rfl rfl
    rfl
  exact k _ _ ((extChartAt (𝓡 n) p).right_inv hz) (mfderiv_chart_frame p hz a)

end Frame

section Metric

variable (g : SmoothMetric (n := n) M) (p : M) {z : EuclideanSpace ℝ (Fin n)}
  {X Y Z V W : Π x : M, TangentSpace (𝓡 n) x}

/-- The metric `g` in the chart at `p`. -/
noncomputable def chartMetric (z : 𝔼) : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
  let B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := g.inner ((extChartAt (𝓡 n) p).symm z)
  let S : 𝔼 →L[ℝ] 𝔼 := frame p z
  B.bilinearComp S S

theorem chartMetric_apply (z a b : 𝔼) :
    chartMetric g p z a b =
      g.inner ((extChartAt (𝓡 n) p).symm z) (frame p z a) (frame p z b) :=
  rfl

theorem chartMetric_symm (z a b : 𝔼) : chartMetric g p z a b = chartMetric g p z b a := by
  rw [chartMetric_apply, chartMetric_apply]
  exact g.symm _ _ _

theorem chartMetric_pos (hz : z ∈ (extChartAt (𝓡 n) p).target) (a : 𝔼) (ha : a ≠ 0) :
    0 < chartMetric g p z a a := by
  rw [chartMetric_apply]
  refine g.pos _ _ fun h => ha ?_
  refine (isInvertible_frame p hz).injective ?_
  rw [h, map_zero]

/-- The scalar product of two smooth fields is smooth. -/
theorem contMDiffAt_inner {x : M}
    (hX : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) x)
    (hY : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (X y) (Y y)) x := by
  have h := ContMDiffAt.clm_bundle_apply₂ (F₁ := 𝔼) (F₂ := 𝔼) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace (𝓡 n) x) (E₂ := fun x : M => TangentSpace (𝓡 n) x)
    (E₃ := Bundle.Trivial M ℝ) (IB := 𝓡 n) (IM := 𝓡 n) (b := fun x : M => x)
    (ψ := fun y => g.inner y) (v := X) (w := Y) (x := x) (n := ∞) g.contMDiff.contMDiffAt hX hY
  rw [contMDiffAt_totalSpace] at h
  exact h.2

theorem contDiffOn_chartMetric :
    ContDiffOn ℝ ∞ (chartMetric g p) (extChartAt (𝓡 n) p).target := by
  rw [contDiffOn_clm_apply]
  intro a
  rw [contDiffOn_clm_apply]
  intro b z hz
  have hs := (extChartAt (𝓡 n) p).map_target hz
  have hA := contMDiffAt_fieldOf p hs (w := fun _ => a) (m := ∞) infty_add_one_le contDiffAt_const
  have hB := contMDiffAt_fieldOf p hs (w := fun _ => b) (m := ∞) infty_add_one_le contDiffAt_const
  have h := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_inner g hA hB).comp z (contMDiffAt_symm p hz))
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz] with y hy
  show chartMetric g p y a b = g.inner ((extChartAt (𝓡 n) p).symm y)
    (fieldOf p (fun _ => a) ((extChartAt (𝓡 n) p).symm y))
    (fieldOf p (fun _ => b) ((extChartAt (𝓡 n) p).symm y))
  rw [fieldOf_apply p hy, fieldOf_apply p hy, chartMetric_apply]

/-- The derivative of a function on `M` in the coordinates of the chart. -/
theorem dirDeriv_frame (hz : z ∈ (extChartAt (𝓡 n) p).target) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f ((extChartAt (𝓡 n) p).symm z)) (c : 𝔼) :
    dirDeriv f ((extChartAt (𝓡 n) p).symm z) (frame p z c) =
      fderiv ℝ (fun y => f ((extChartAt (𝓡 n) p).symm y)) z c := by
  have k := mfderiv_comp z hf ((contMDiffAt_symm p hz).mdifferentiableAt infty_ne_zero)
  rw [mfderiv_eq_fderiv] at k
  exact (congrArg (fun L : 𝔼 →L[ℝ] ℝ => L c) k).symm

theorem dirDeriv_inner_chart (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hY : FieldDiffAt Y ((extChartAt (𝓡 n) p).symm z))
    (hZ : FieldDiffAt Z ((extChartAt (𝓡 n) p).symm z)) (X : Π x : M, TangentSpace (𝓡 n) x) :
    dirDeriv (fun y => g.inner y (Y y) (Z y)) ((extChartAt (𝓡 n) p).symm z)
        (X ((extChartAt (𝓡 n) p).symm z)) =
      fderiv ℝ (chartMetric g p) z (coords p X z) (coords p Y z) (coords p Z z) +
        chartMetric g p z (fderiv ℝ (coords p Y) z (coords p X z)) (coords p Z z) +
        chartMetric g p z (coords p Y z) (fderiv ℝ (coords p Z) z (coords p X z)) := by
  have nz := (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz
  rw [← frame_coords p hz X, dirDeriv_frame p hz (mdifferentiableAt_inner g hY hZ)]
  have e : (fun y => g.inner ((extChartAt (𝓡 n) p).symm y) (Y ((extChartAt (𝓡 n) p).symm y))
      (Z ((extChartAt (𝓡 n) p).symm y))) =ᶠ[𝓝 z]
      fun y => chartMetric g p y (coords p Y y) (coords p Z y) := by
    filter_upwards [nz] with y hy
    rw [chartMetric_apply, frame_coords p hy, frame_coords p hy]
  rw [e.fderiv_eq]
  exact fderiv_form_apply (isOpen_extChartAt_target (I := 𝓡 n) p) (contDiffOn_chartMetric g p) hz
    (differentiableAt_coords p hz hY) (differentiableAt_coords p hz hZ) _

theorem mlieBracket_eq_lieBracket' (v w : 𝔼 → 𝔼) (z : 𝔼) :
    mlieBracket 𝓘(ℝ, 𝔼) v w z = fderiv ℝ w z (v z) - fderiv ℝ v z (w z) := by
  have e : mlieBracket 𝓘(ℝ, 𝔼) v w = lieBracket ℝ v w := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ]
  exact congrFun e z

/-- The bracket of two fields in the coordinates of the chart. -/
theorem mlieBracket_chart (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hV : FieldDiffAt V ((extChartAt (𝓡 n) p).symm z))
    (hW : FieldDiffAt W ((extChartAt (𝓡 n) p).symm z)) :
    mlieBracket (𝓡 n) V W ((extChartAt (𝓡 n) p).symm z) =
      frame p z (fderiv ℝ (coords p W) z (coords p V z) -
        fderiv ℝ (coords p V) z (coords p W z)) := by
  have two : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact two_le_infty
  haveI : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le two
  have k := mpullback_mlieBracket (I := 𝓘(ℝ, 𝔼)) (I' := 𝓡 n) (f := (extChartAt (𝓡 n) p).symm)
    (V := V) (W := W) (x₀ := z) (n := ∞) hV hW (contMDiffAt_symm p hz) two
  have k2 : (frame p z).inverse (mlieBracket (𝓡 n) V W ((extChartAt (𝓡 n) p).symm z)) =
      fderiv ℝ (coords p W) z (coords p V z) - fderiv ℝ (coords p V) z (coords p W z) :=
    k.trans (mlieBracket_eq_lieBracket' (coords p V) (coords p W) z)
  rw [← k2]
  exact ((isInvertible_frame p hz).self_apply_inverse _).symm

theorem inner_mlieBracket_chart (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hV : FieldDiffAt V ((extChartAt (𝓡 n) p).symm z))
    (hW : FieldDiffAt W ((extChartAt (𝓡 n) p).symm z)) (Y : Π x : M, TangentSpace (𝓡 n) x) :
    g.inner ((extChartAt (𝓡 n) p).symm z) (Y ((extChartAt (𝓡 n) p).symm z))
        (mlieBracket (𝓡 n) V W ((extChartAt (𝓡 n) p).symm z)) =
      chartMetric g p z (coords p Y z) (fderiv ℝ (coords p W) z (coords p V z)) -
        chartMetric g p z (coords p Y z) (fderiv ℝ (coords p V) z (coords p W z)) := by
  rw [mlieBracket_chart p hz hV hW, ← frame_coords p hz Y, ← chartMetric_apply, map_sub]

/-- Koszul's formula in the coordinates of the chart. -/
theorem koszul_chart (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hX : FieldDiffAt X ((extChartAt (𝓡 n) p).symm z))
    (hY : FieldDiffAt Y ((extChartAt (𝓡 n) p).symm z))
    (hZ : FieldDiffAt Z ((extChartAt (𝓡 n) p).symm z)) :
    koszul g X Y Z ((extChartAt (𝓡 n) p).symm z) =
      chartMetric g p z (fderiv ℝ (coords p Y) z (coords p X z)) (coords p Z z) +
        1 / 2 * (fderiv ℝ (chartMetric g p) z (coords p X z) (coords p Y z) (coords p Z z) +
          fderiv ℝ (chartMetric g p) z (coords p Y z) (coords p Z z) (coords p X z) -
          fderiv ℝ (chartMetric g p) z (coords p Z z) (coords p X z) (coords p Y z)) := by
  unfold koszul
  rw [dirDeriv_inner_chart g p hz hY hZ X, dirDeriv_inner_chart g p hz hZ hX Y,
    dirDeriv_inner_chart g p hz hX hY Z, inner_mlieBracket_chart g p hz hX hZ Y,
    inner_mlieBracket_chart g p hz hY hX Z, inner_mlieBracket_chart g p hz hZ hY X]
  have s1 := chartMetric_symm g p z (coords p Z z) (fderiv ℝ (coords p Y) z (coords p X z))
  have s2 := chartMetric_symm g p z (fderiv ℝ (coords p Z) z (coords p Y z)) (coords p X z)
  have s3 := chartMetric_symm g p z (coords p Y z) (fderiv ℝ (coords p X) z (coords p Z z))
  linear_combination (s1 + s2 + s3) / 2

variable {D : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)}
  (hD : ∀ (X Y Z : Π x : M, TangentSpace (𝓡 n) x) (x : M), FieldDiffAt X x → FieldDiffAt Y x →
    FieldDiffAt Z x → g.inner x (D.toFun Y x (X x)) (Z x) = koszul g X Y Z x)

include hD in
/-- The covariant derivative in the coordinates of the chart. -/
theorem nabla_frame (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hW : FieldDiffAt W ((extChartAt (𝓡 n) p).symm z)) (c : 𝔼) :
    D.toFun W ((extChartAt (𝓡 n) p).symm z) (frame p z c) =
      frame p z (fderiv ℝ (coords p W) z c + christoffel (chartMetric g p) z c (coords p W z)) := by
  refine eq_of_inner_eq g fun Z hZ => ?_
  have hC := fieldDiffAt_const p hz c
  have eC : fieldOf p (fun _ => c) ((extChartAt (𝓡 n) p).symm z) = frame p z c :=
    fieldOf_apply p hz _
  have k := hD _ W Z _ hC hW hZ
  rw [koszul_chart g p hz hC hW hZ, coords_eq p hz eC, eC] at k
  rw [k, ← frame_coords p hz Z, ← chartMetric_apply, map_add, add_apply,
    christoffel_spec (fun y hy => chartMetric_pos g p hy) hz,
    fderiv_metric_symm (isOpen_extChartAt_target (I := 𝓡 n) p) (contDiffOn_chartMetric g p)
      (fun y _ => chartMetric_symm g p y) hz (coords p W z) c]

include hD in
/-- The covariant derivative of a field whose coordinates are constant near the point. -/
theorem nabla_const (hz : z ∈ (extChartAt (𝓡 n) p).target)
    (hW : FieldDiffAt W ((extChartAt (𝓡 n) p).symm z)) {b : 𝔼}
    (h : ∀ᶠ y in 𝓝 z, coords p W y = b) (c : 𝔼) :
    D.toFun W ((extChartAt (𝓡 n) p).symm z) (frame p z c) =
      frame p z (christoffel (chartMetric g p) z c b) := by
  have e : coords p W =ᶠ[𝓝 z] fun _ => b := h
  have d0 : fderiv ℝ (fun _ : 𝔼 => b) z = 0 := by simp
  rw [nabla_frame g p hD hz hW, e.fderiv_eq, h.self_of_nhds, d0, zero_apply,
    zero_add]

include hD in
/-- The curvature tensor in the coordinates of the chart, for smooth fields with constant
coordinates near the point. -/
theorem curvature_chart (hz : z ∈ (extChartAt (𝓡 n) p).target) (hX : IsSmoothField X)
    (hY : IsSmoothField Y) {a b : 𝔼} (ha : ∀ᶠ y in 𝓝 z, coords p X y = a)
    (hb : ∀ᶠ y in 𝓝 z, coords p Y y = b) :
    curvature D X Y Y ((extChartAt (𝓡 n) p).symm z) =
      frame p z (chartCurv (christoffel (chartMetric g p)) z a b b) := by
  have nz := (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hz
  have sΓ := contDiffOn_christoffel (isOpen_extChartAt_target (I := 𝓡 n) p)
    (contDiffOn_chartMetric g p) (fun y hy => chartMetric_pos g p hy)
  -- the field `∇_V Y`, if the coordinates of `V` are constant near the point
  have key : ∀ (V : Π x : M, TangentSpace (𝓡 n) x) (v : 𝔼), (∀ᶠ y in 𝓝 z, coords p V y = v) →
      ∀ c : 𝔼, D.toFun (fun x => D.toFun Y x (V x)) ((extChartAt (𝓡 n) p).symm z) (frame p z c) =
        frame p z (fderiv ℝ (christoffel (chartMetric g p)) z c v b +
          christoffel (chartMetric g p) z c (christoffel (chartMetric g p) z v b)) := by
    intro V v hv c
    have ev : ∀ᶠ y in 𝓝 z, D.toFun Y ((extChartAt (𝓡 n) p).symm y)
        (V ((extChartAt (𝓡 n) p).symm y)) = frame p y (christoffel (chartMetric g p) y v b) := by
      filter_upwards [nz, hv, hb.eventually_nhds] with y hy hvy hby
      rw [← frame_coords p hy V, hvy]
      exact nabla_const g p hD hy (hY.fieldDiffAt _) hby v
    have sw : ContDiffAt ℝ 1 (fun y => christoffel (chartMetric g p) y v b) z :=
      (((sΓ.contDiffAt nz).of_le one_le_two).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    have fd := fieldDiffAt_of_coords p hz (W := fun x => D.toFun Y x (V x)) sw ev
    have ec : coords p (fun x => D.toFun Y x (V x)) =ᶠ[𝓝 z]
        fun y => christoffel (chartMetric g p) y v b := by
      filter_upwards [nz, ev] with y hy hey
      exact coords_eq p hy hey
    have d2 : fderiv ℝ (fun y => christoffel (chartMetric g p) y v b) z c =
        fderiv ℝ (christoffel (chartMetric g p)) z c v b :=
      fderiv_symbol_apply (isOpen_extChartAt_target (I := 𝓡 n) p) sΓ hz v b c
    rw [nabla_frame g p hD hz fd, ec.fderiv_eq, ec.eq_of_nhds, d2]
  have hx := frame_coords p hz X
  have hy := frame_coords p hz Y
  rw [ha.self_of_nhds] at hx
  rw [hb.self_of_nhds] at hy
  have ea : coords p X =ᶠ[𝓝 z] fun _ => a := ha
  have eb : coords p Y =ᶠ[𝓝 z] fun _ => b := hb
  have da : fderiv ℝ (fun _ : 𝔼 => a) z = 0 := by simp
  have db : fderiv ℝ (fun _ : 𝔼 => b) z = 0 := by simp
  have lie : mlieBracket (𝓡 n) X Y ((extChartAt (𝓡 n) p).symm z) = 0 := by
    rw [mlieBracket_chart p hz (hX.fieldDiffAt _) (hY.fieldDiffAt _), ea.fderiv_eq, eb.fderiv_eq,
      da, db, zero_apply, zero_apply, sub_zero, map_zero]
  unfold curvature
  rw [lie, map_zero, sub_zero, ← hx, ← hy, key Y b hb a, key X a ha b, ← (frame p z).map_sub]
  refine congrArg (frame p z) ?_
  unfold chartCurv
  abel

/-- **The metric in a chart**: if the sectional curvature is nonpositive, then the metric in the
chart at `p` satisfies all conditions of `ChartData`. -/
theorem chartData_chartMetric [T2Space M] (h : NonposSectional g) :
    ChartData (extChartAt (𝓡 n) p).target (chartMetric g p) (christoffel (chartMetric g p)) := by
  refine chartData_of_curv (isOpen_extChartAt_target (I := 𝓡 n) p) (contDiffOn_chartMetric g p)
    (fun y _ => chartMetric_symm g p y) (fun y hy => chartMetric_pos g p hy) ?_
  intro z hz a b
  obtain ⟨D, hLC, hD⟩ := exists_leviCivita g
  obtain ⟨X, hX, ha⟩ := exists_smoothField p hz a
  obtain ⟨Y, hY, hb⟩ := exists_smoothField p hz b
  have k := h D hLC X Y hX hY ((extChartAt (𝓡 n) p).symm z)
  rw [curvature_chart g p hD hz hX hY ha hb, ← frame_coords p hz X, ha.self_of_nhds] at k
  exact k

end Metric

end SmoothCAT
