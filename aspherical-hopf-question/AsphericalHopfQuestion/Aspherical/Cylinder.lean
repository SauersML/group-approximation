/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Ends
public import AsphericalHopfQuestion.Aspherical.SphereComplement

/-!
# The complement of a closed set in `ℝ × S`

Let `S` be the unit sphere of a finite dimensional inner product space `V`.  The unit sphere of
`ℝ × V` without its two poles is homeomorphic to `ℝ × S`.  So for a closed set `C ⊆ ℝ × S` the
complement of `C` is the complement, in the sphere of `ℝ × V`, of the compact set `polar C`, which
is `C` with the two poles added.

* `isZero_homology_compl_cylinder`: if `C` with its two ends is split, then the complement of `C`
  has no homology in positive degrees.
* `simplyConnectedSpace_compl_cylinder`: if two independent linear functionals of `V` vanish on
  `C`, then the complement of `C` is simply connected, provided that one point of their common
  kernel lies outside of `C`.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AsphericalHopfQuestion.Aspherical

open CategoryTheory CategoryTheory.Limits Topology
open AsphericalHopfQuestion.Construction

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## 1. The sphere without its poles -/

/-- The two coordinates of a point of `ℝ × V` with the euclidean norm. -/
def coords (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (ℝ × V) ≃L[ℝ] ℝ × V :=
  WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V

/-- The unit sphere of `ℝ × V`. -/
abbrev Round (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type :=
  Metric.sphere (0 : WithLp 2 (ℝ × V)) 1

theorem norm_sq_coords (x : WithLp 2 (ℝ × V)) :
    ‖x‖ ^ 2 = (coords V x).1 ^ 2 + ‖(coords V x).2‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 x
  have h' : ‖(coords V x).1‖ ^ 2 = (coords V x).1 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [← h']
  exact h

theorem sq_add_sq_round (x : Round V) :
    (coords V x).1 ^ 2 + ‖(coords V x).2‖ ^ 2 = 1 := by
  rw [← norm_sq_coords, norm_eq_of_mem_sphere x, one_pow]

/-- A point of the sphere with given coordinates. -/
def ofCoords (y : ℝ × V) (h : y.1 ^ 2 + ‖y.2‖ ^ 2 = 1) : Round V :=
  ⟨(coords V).symm y, mem_sphere_zero_iff_norm.2 (by
    have h₁ := norm_sq_coords ((coords V).symm y)
    rw [ContinuousLinearEquiv.apply_symm_apply, h] at h₁
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h₁)⟩

theorem coords_ofCoords (y : ℝ × V) (h : y.1 ^ 2 + ‖y.2‖ ^ 2 = 1) :
    coords V (ofCoords y h : Round V) = y := (coords V).apply_symm_apply y

/-- `1 / √(1 + t²)`. -/
def latRad (t : ℝ) : ℝ := (√(1 + t ^ 2))⁻¹

theorem latRad_pos (t : ℝ) : 0 < latRad t :=
  inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)))

theorem latRad_sq (t : ℝ) : latRad t ^ 2 * (1 + t ^ 2) = 1 := by
  have h : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)
  unfold latRad
  rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem continuous_latRad : Continuous latRad :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).inv₀ fun t =>
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))).ne'

/-- `(t, u) ↦ (t, u) / √(1 + t²)`. -/
def bipolar (q : ℝ × Metric.sphere (0 : V) 1) : Round V :=
  ofCoords (latRad q.1 * q.1, latRad q.1 • (q.2 : V)) (by
    show (latRad q.1 * q.1) ^ 2 + ‖latRad q.1 • (q.2 : V)‖ ^ 2 = 1
    rw [norm_smul, norm_eq_of_mem_sphere q.2, mul_one, Real.norm_of_nonneg (latRad_pos _).le]
    linear_combination latRad_sq q.1)

theorem coords_bipolar (q : ℝ × Metric.sphere (0 : V) 1) :
    coords V (bipolar q : Round V) = (latRad q.1 * q.1, latRad q.1 • (q.2 : V)) :=
  coords_ofCoords _ _

theorem norm_coords_bipolar (q : ℝ × Metric.sphere (0 : V) 1) :
    ‖(coords V (bipolar q : Round V)).2‖ = latRad q.1 := by
  rw [coords_bipolar]
  show ‖latRad q.1 • (q.2 : V)‖ = latRad q.1
  rw [norm_smul, norm_eq_of_mem_sphere q.2, mul_one, Real.norm_of_nonneg (latRad_pos _).le]

theorem coords_bipolar_ne (q : ℝ × Metric.sphere (0 : V) 1) :
    (coords V (bipolar q : Round V)).2 ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_coords_bipolar]; exact (latRad_pos _).ne')

theorem continuous_coords_round : Continuous fun x : Round V => coords V x :=
  (coords V).continuous.comp continuous_subtypeVal

theorem continuous_bipolar : Continuous (bipolar : ℝ × Metric.sphere (0 : V) 1 → Round V) := by
  have c : Continuous fun q : ℝ × Metric.sphere (0 : V) 1 => latRad q.1 :=
    continuous_latRad.comp continuous_fst
  exact ((coords V).symm.continuous.comp ((c.mul continuous_fst).prodMk
    (c.smul (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _

/-- The sphere without its poles. -/
def bipolarHomeo : ℝ × Metric.sphere (0 : V) 1 ≃ₜ {x : Round V // (coords V x).2 ≠ 0} where
  toFun q := ⟨bipolar q, coords_bipolar_ne q⟩
  invFun x := (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1, ⟨‖(coords V x.1).2‖⁻¹ • (coords V x.1).2,
    mem_sphere_zero_iff_norm.2 (norm_normalize x.2)⟩)
  left_inv q := by
    have h := (latRad_pos q.1).ne'
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show ‖(coords V (bipolar q : Round V)).2‖⁻¹ * (coords V (bipolar q : Round V)).1 = q.1
      rw [norm_coords_bipolar, coords_bipolar]
      exact inv_mul_cancel_left₀ h q.1
    · show ‖(coords V (bipolar q : Round V)).2‖⁻¹ • (coords V (bipolar q : Round V)).2 = (q.2 : V)
      rw [norm_coords_bipolar, coords_bipolar]
      exact inv_smul_smul₀ h (q.2 : V)
  right_inv x := by
    refine Subtype.ext (Subtype.ext ((coords V).injective ?_))
    have hv : 0 < ‖(coords V x.1).2‖ := norm_pos_iff.2 x.2
    have h := sq_add_sq_round x.1
    have hr : latRad (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1) = ‖(coords V x.1).2‖ := by
      have h₁ : 1 + (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1) ^ 2 = (‖(coords V x.1).2‖⁻¹) ^ 2 := by
        have h₂ : ‖(coords V x.1).2‖⁻¹ * ‖(coords V x.1).2‖ = 1 := inv_mul_cancel₀ hv.ne'
        linear_combination (‖(coords V x.1).2‖⁻¹) ^ 2 * h
          - (‖(coords V x.1).2‖⁻¹ * ‖(coords V x.1).2‖ + 1) * h₂
      unfold latRad
      rw [h₁, Real.sqrt_sq (inv_nonneg.2 hv.le), inv_inv]
    refine (coords_bipolar _).trans ?_
    show (latRad (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1) *
        (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1),
      latRad (‖(coords V x.1).2‖⁻¹ * (coords V x.1).1) •
        (‖(coords V x.1).2‖⁻¹ • (coords V x.1).2)) =
        coords V x.1
    rw [hr]
    exact Prod.ext (mul_inv_cancel_left₀ hv.ne' _) (smul_inv_smul₀ hv.ne' _)
  continuous_toFun := continuous_bipolar.subtype_mk _
  continuous_invFun := by
    have c : Continuous fun x : {x : Round V // (coords V x).2 ≠ 0} => coords V x.1 :=
      continuous_coords_round.comp continuous_subtypeVal
    have c' : Continuous fun x : {x : Round V // (coords V x).2 ≠ 0} => ‖(coords V x.1).2‖⁻¹ :=
      (continuous_norm.comp (continuous_snd.comp c)).inv₀ fun x => norm_ne_zero_iff.2 x.2
    exact (c'.mul (continuous_fst.comp c)).prodMk
      ((c'.smul (continuous_snd.comp c)).subtype_mk _)

theorem isOpenEmbedding_bipolar :
    IsOpenEmbedding (bipolar : ℝ × Metric.sphere (0 : V) 1 → Round V) := by
  have h : IsOpen {x : Round V | (coords V x).2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp continuous_coords_round) continuous_const
  exact h.isOpenEmbedding_subtypeVal.comp bipolarHomeo.isOpenEmbedding

/-! ## 2. The set with the two poles added -/

/-- The complement of the image of the complement of `C`: this is `C` with the two poles. -/
def polar (C : Set (ℝ × Metric.sphere (0 : V) 1)) : Set (Round V) := (bipolar '' Cᶜ)ᶜ

theorem isClosed_polar {C : Set (ℝ × Metric.sphere (0 : V) 1)} (hC : IsClosed C) :
    IsClosed (polar C) :=
  (isOpenEmbedding_bipolar.isOpenMap _ hC.isOpen_compl).isClosed_compl

theorem mem_polar {C : Set (ℝ × Metric.sphere (0 : V) 1)} {x : Round V} :
    x ∈ polar C ↔ (coords V x).2 = 0 ∨ ∃ q ∈ C, bipolar q = x := by
  constructor
  · intro h
    by_cases h₀ : (coords V x).2 = 0
    · exact Or.inl h₀
    · have e : bipolar (bipolarHomeo.symm ⟨x, h₀⟩) = x :=
        congrArg Subtype.val (bipolarHomeo.apply_symm_apply ⟨x, h₀⟩)
      refine Or.inr ⟨_, ?_, e⟩
      by_contra h'
      exact h ⟨_, h', e⟩
  · rintro (h | ⟨q, hq, rfl⟩) ⟨q', hq', e⟩
    · rw [← e] at h
      exact coords_bipolar_ne q' h
    · rw [isOpenEmbedding_bipolar.injective e] at hq'
      exact hq' hq

/-- The complement of `C` and the complement of `polar C`. -/
def complPolarHomeo (C : Set (ℝ × Metric.sphere (0 : V) 1)) : ↥(Cᶜ) ≃ₜ ↥((polar C)ᶜ) :=
  (isOpenEmbedding_bipolar.toIsEmbedding.homeomorphImage Cᶜ).trans
    (Homeomorph.setCongr (compl_compl _).symm)

/-- `C` as a subset of `ℝ × V`. -/
def toLine (C : Set (ℝ × Metric.sphere (0 : V) 1)) : Set (ℝ × V) :=
  (fun q : ℝ × Metric.sphere (0 : V) 1 => (q.1, (q.2 : V))) '' C

/-- Radial projection from the sphere to the set `|s| + ‖v‖ = 1`. -/
def joinCoords (x : Round V) : ℝ × V :=
  (|(coords V x).1| + ‖(coords V x).2‖)⁻¹ • coords V x

theorem joinCoords_pos (x : Round V) : 0 < |(coords V x).1| + ‖(coords V x).2‖ := by
  have h := sq_add_sq_round x
  have h₁ := abs_nonneg (coords V x).1
  have h₂ := norm_nonneg (coords V x).2
  rcases h₁.lt_or_eq with h₃ | h₃
  · linarith
  · rcases h₂.lt_or_eq with h₄ | h₄
    · linarith
    · rw [← h₄, abs_eq_zero.1 h₃.symm] at h
      norm_num at h

theorem continuous_joinCoords : Continuous (joinCoords : Round V → ℝ × V) := by
  have c₁ : Continuous fun x : Round V => |(coords V x).1| :=
    continuous_abs.comp (continuous_fst.comp continuous_coords_round)
  have c₂ : Continuous fun x : Round V => ‖(coords V x).2‖ :=
    continuous_norm.comp (continuous_snd.comp continuous_coords_round)
  have c₃ : Continuous fun x : Round V => |(coords V x).1| + ‖(coords V x).2‖ := c₁.add c₂
  have c₄ : Continuous fun x : Round V => (|(coords V x).1| + ‖(coords V x).2‖)⁻¹ :=
    c₃.inv₀ fun x => (joinCoords_pos x).ne'
  have c₅ : Continuous fun x : Round V =>
      (|(coords V x).1| + ‖(coords V x).2‖)⁻¹ • coords V x := c₄.smul continuous_coords_round
  exact c₅

theorem joinCoords_injective : Function.Injective (joinCoords : Round V → ℝ × V) := by
  intro x y h
  have hx := inv_pos.2 (joinCoords_pos x)
  have hy := inv_pos.2 (joinCoords_pos y)
  obtain ⟨a, ha⟩ : ∃ a, a = (|(coords V x).1| + ‖(coords V x).2‖)⁻¹ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (|(coords V y).1| + ‖(coords V y).2‖)⁻¹ := ⟨_, rfl⟩
  have e : a • coords V x = b • coords V y := by
    rw [ha, hb]
    exact h
  rw [← ha] at hx
  rw [← hb] at hy
  have e₁ : a * (coords V x).1 = b * (coords V y).1 := (Prod.ext_iff.1 e).1
  have e₂ : a * ‖(coords V x).2‖ = b * ‖(coords V y).2‖ := by
    have h' := congrArg (fun p : ℝ × V => ‖p.2‖) e
    have h'' : ‖a • (coords V x).2‖ = ‖b • (coords V y).2‖ := h'
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hx.le, Real.norm_of_nonneg hy.le] at h''
  have hsq : a ^ 2 = b ^ 2 := by
    have h₁ := sq_add_sq_round x
    have h₂ := sq_add_sq_round y
    linear_combination (-(a ^ 2)) * h₁ + b ^ 2 * h₂
      + (a * (coords V x).1 + b * (coords V y).1) * e₁
      + (a * ‖(coords V x).2‖ + b * ‖(coords V y).2‖) * e₂
  have hab : a = b := (pow_left_inj₀ hx.le hy.le two_ne_zero).1 hsq
  rw [← hab] at e
  have e' := congrArg (fun p : ℝ × V => a⁻¹ • p) e
  simp only [inv_smul_smul₀ hx.ne'] at e'
  exact Subtype.ext ((coords V).injective e')

theorem joinCoords_bipolar (q : ℝ × Metric.sphere (0 : V) 1) :
    joinCoords (bipolar q) = squash (q.1, (q.2 : V)) := by
  have hr := latRad_pos q.1
  have h : |(coords V (bipolar q : Round V)).1| + ‖(coords V (bipolar q : Round V)).2‖ =
      latRad q.1 * (1 + |q.1|) := by
    rw [norm_coords_bipolar, coords_bipolar]
    show |latRad q.1 * q.1| + latRad q.1 = latRad q.1 * (1 + |q.1|)
    rw [abs_mul, abs_of_pos hr]
    ring
  have h' : coords V (bipolar q : Round V) = latRad q.1 • (q.1, (q.2 : V)) := coords_bipolar q
  show (|(coords V (bipolar q : Round V)).1| + ‖(coords V (bipolar q : Round V)).2‖)⁻¹ •
    coords V (bipolar q : Round V) = (1 + |q.1|)⁻¹ • (q.1, (q.2 : V))
  rw [h, h', smul_smul, mul_inv, mul_comm (latRad q.1)⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne',
    mul_one]

theorem image_flatten_polar (C : Set (ℝ × Metric.sphere (0 : V) 1)) :
    joinCoords '' polar C = withEnds (toLine C) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_polar.1 hx with h | ⟨q, hq, rfl⟩
    · have h₁ := sq_add_sq_round x
      rw [h, norm_zero] at h₁
      have h₂ : |(coords V x).1| = 1 := by
        rw [← sq_abs] at h₁
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by linarith)
      have h₃ : joinCoords x = coords V x := by
        unfold joinCoords
        rw [h, h₂, norm_zero, add_zero, inv_one, one_smul]
      rw [h₃]
      exact Or.inr ⟨h₂, h⟩
    · rw [joinCoords_bipolar]
      exact Or.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨h₁, h₂⟩)
    · exact ⟨bipolar q, mem_polar.2 (Or.inr ⟨q, hq, rfl⟩), joinCoords_bipolar q⟩
    · have h₃ : y.1 ^ 2 + ‖y.2‖ ^ 2 = 1 := by
        rw [h₂, norm_zero, ← sq_abs, h₁]
        norm_num
      refine ⟨ofCoords y h₃, mem_polar.2 (Or.inl ?_), ?_⟩
      · rw [coords_ofCoords]
        exact h₂
      · unfold joinCoords
        rw [coords_ofCoords, h₁, h₂, norm_zero, add_zero, inv_one, one_smul]

/-! ## 3. The two theorems -/

theorem polar_nonempty (C : Set (ℝ × Metric.sphere (0 : V) 1)) : (polar C).Nonempty := by
  have h : ((1 : ℝ), (0 : V)).1 ^ 2 + ‖((1 : ℝ), (0 : V)).2‖ ^ 2 = 1 := by
    show (1 : ℝ) ^ 2 + ‖(0 : V)‖ ^ 2 = 1
    rw [norm_zero]
    norm_num
  refine ⟨ofCoords (1, 0) h, mem_polar.2 (Or.inl ?_)⟩
  rw [coords_ofCoords]

/-- **The complement of a closed set `C` in `ℝ × S` has no homology in positive degrees**, if `C`
with its two ends is split. -/
theorem isZero_homology_compl_cylinder [FiniteDimensional ℝ V]
    {C : Set (ℝ × Metric.sphere (0 : V) 1)} (hC : IsClosed C) (hne : (Cᶜ).Nonempty)
    (hs : IsSplit ↥(withEnds (toLine C))) {j : ℕ} (hj : 1 ≤ j) : IsZero (Homology j ↥(Cᶜ)) := by
  haveI : FiniteDimensional ℝ (WithLp 2 (ℝ × V)) :=
    LinearEquiv.finiteDimensional (coords V).symm.toLinearEquiv
  haveI : CompactSpace (Round V) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have he : IsClosedEmbedding (joinCoords : Round V → ℝ × V) :=
    continuous_joinCoords.isClosedEmbedding joinCoords_injective
  have hs' : IsSplit ↥(polar C) := hs.of_homeomorph
    ((he.toIsEmbedding.homeomorphImage (polar C)).trans
      (Homeomorph.setCongr (image_flatten_polar C))).symm
  obtain ⟨q, hq⟩ := hne
  have h := isZero_homology_compl_sphere (isClosed_polar hC) (polar_nonempty C)
    ⟨bipolar q, fun h' => h' ⟨q, hq, rfl⟩⟩ hs' hj
  haveI := isIso_homologyMap_of_homeomorph j (complPolarHomeo C)
  exact h.of_iso (asIso (homologyMap j
    (⟨complPolarHomeo C, (complPolarHomeo C).continuous⟩ : C(↥(Cᶜ), ↥((polar C)ᶜ)))))

/-- **The complement of a closed set `C` in `ℝ × S` is simply connected**, if two independent
functionals vanish on `C` and at a point outside of `C`. -/
theorem simplyConnectedSpace_compl_cylinder {C : Set (ℝ × Metric.sphere (0 : V) 1)}
    (hC : IsClosed C) (f g : V →L[ℝ] ℝ) (u v : V) (hfu : f u = 1) (hfv : f v = 0) (hgu : g u = 0)
    (hgv : g v = 1) (hCf : ∀ q ∈ C, f (q.2 : V) = 0) (hCg : ∀ q ∈ C, g (q.2 : V) = 0)
    {y : ℝ × Metric.sphere (0 : V) 1} (hyf : f (y.2 : V) = 0) (hyg : g (y.2 : V) = 0)
    (hy : y ∉ C) : SimplyConnectedSpace ↥(Cᶜ) := by
  let ext : (V →L[ℝ] ℝ) → WithLp 2 (ℝ × V) →L[ℝ] ℝ := fun F =>
    (F.comp (ContinuousLinearMap.snd ℝ ℝ V)).comp (coords V).toContinuousLinearMap
  have hext : ∀ F x, ext F x = F (coords V x).2 := fun _ _ => rfl
  have hs : ∀ F w, ext F ((coords V).symm (0, w)) = F w := fun F w => by
    rw [hext, ContinuousLinearEquiv.apply_symm_apply]
  have hb : ∀ (F : V →L[ℝ] ℝ) (q : ℝ × Metric.sphere (0 : V) 1), F (q.2 : V) = 0 →
      ext F (bipolar q : Round V) = 0 := by
    intro F q h
    rw [hext, coords_bipolar]
    show F (latRad q.1 • (q.2 : V)) = 0
    rw [map_smul, h, smul_zero]
  have hp : ∀ F : V →L[ℝ] ℝ, (∀ q ∈ C, F (q.2 : V) = 0) →
      ∀ x ∈ polar C, ext F (x : Round V) = 0 := by
    intro F hF x hx
    rcases mem_polar.1 hx with h | ⟨q, hq, rfl⟩
    · rw [hext, h, map_zero]
    · exact hb F q (hF q hq)
  haveI : SimplyConnectedSpace ↥((polar C)ᶜ) :=
    (isSimplyConnected_compl_sphere (isClosed_polar hC) (ext f) (ext g) ((coords V).symm (0, u))
      ((coords V).symm (0, v)) ((hs f u).trans hfu) ((hs f v).trans hfv) ((hs g u).trans hgu)
      ((hs g v).trans hgv) (hp f hCf) (hp g hCg) (y := bipolar y) (hb f y hyf) (hb g y hyg)
      fun h => h ⟨y, hy, rfl⟩).simplyConnectedSpace
  exact (complPolarHomeo C).toHomotopyEquiv.simplyConnectedSpace

end

end AsphericalHopfQuestion.Aspherical
