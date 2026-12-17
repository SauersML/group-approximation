import GroupApproximation.SmoothCAT.ConicPieces
import GroupApproximation.SmoothCAT.PLCone
import GroupApproximation.SmoothCAT.SphericalComplex

/-!
# The spherical complex of a piecewise linear sphere is a sphere

`sphereOfPLCone` proves `SphereOfPLCone`. Let `f` be a homogeneous homeomorphism from the cone over
`L` to a normed space `E`. Each ray of the cone contains exactly one vector `c` of length `1`, and
`f` maps rays to rays. So `c ↦ ‖f c‖⁻¹ • f c` is a continuous bijection from a compact space to the
unit sphere of `E`.

The topology of the metric of lengths is the old one, because the identity is continuous from the
old topology, which is compact (`exists_homeo_metric`).
-/

namespace SmoothCAT

namespace PLCone

variable {U : Type} [Fintype U] {L : Cx U} {G : Matrix U U ℝ}

/-- The vectors of length `1` in the cone, with the topology of coordinates. -/
abbrev Pts (L : Cx U) (G : Matrix U U ℝ) : Type := {c : U → ℝ // c ∈ L.cone ∧ gramForm G c c = 1}

theorem compactSpace_pts (hG : IsGram L G) : CompactSpace (Pts L G) := compactSpace_sph hG

/-- **Radial projection.** Only continuity of `f` is used, and that it is homogeneous. -/
theorem exists_homeo_sphere (hG : IsGram L G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (U → ℝ) → E} {g : E → U → ℝ} (fc : ContinuousOn f L.cone)
    (hf : ∀ x ∈ L.cone, ∀ t : ℝ, 0 ≤ t → f (t • x) = t • f x) (gm : ∀ p, g p ∈ L.cone)
    (gf : ∀ x ∈ L.cone, g (f x) = x) (fg : ∀ p, f (g p) = p) :
    Nonempty (Pts L G ≃ₜ Metric.sphere (0 : E) 1) := by
  haveI := compactSpace_pts hG
  have f0 : f 0 = 0 := by
    have k := hf 0 (zero_mem_cone L) 0 le_rfl
    rwa [zero_smul, zero_smul] at k
  have ne : ∀ c : Pts L G, f c.1 ≠ 0 := by
    intro c k
    have k1 := gf c.1 c.2.1
    have k2 := gf 0 (zero_mem_cone L)
    rw [f0] at k2
    rw [k, k2] at k1
    have k3 := c.2.2
    rw [← k1, gramForm_zero_left] at k3
    exact zero_ne_one k3
  have cf : Continuous fun c : Pts L G => f c.1 :=
    fc.comp_continuous continuous_subtype_val fun c => c.2.1
  have ci : Continuous fun c : Pts L G => ‖f c.1‖⁻¹ :=
    cf.norm.inv₀ fun c => norm_ne_zero_iff.2 (ne c)
  have cF : Continuous fun c : Pts L G => ‖f c.1‖⁻¹ • f c.1 := ci.smul cf
  have one : ∀ c : Pts L G, ‖f c.1‖⁻¹ • f c.1 ∈ Metric.sphere (0 : E) 1 := by
    intro c
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne c))]
  obtain ⟨φ, hφ, cφ⟩ : ∃ φ : Pts L G → Metric.sphere (0 : E) 1,
      (∀ c, (φ c : E) = ‖f c.1‖⁻¹ • f c.1) ∧ Continuous φ :=
    ⟨fun c => ⟨‖f c.1‖⁻¹ • f c.1, one c⟩, fun _ => rfl, cF.subtype_mk one⟩
  have inj : Function.Injective φ := by
    intro c c' k
    have k1 : ‖f c.1‖⁻¹ • f c.1 = ‖f c'.1‖⁻¹ • f c'.1 := by rw [← hφ, ← hφ, k]
    obtain ⟨r, r0, k3⟩ : ∃ r : ℝ, 0 ≤ r ∧ c.1 = r • c'.1 := by
      have r0 : 0 ≤ ‖f c.1‖ * ‖f c'.1‖⁻¹ :=
        mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
      have k2 : f c.1 = f ((‖f c.1‖ * ‖f c'.1‖⁻¹) • c'.1) := by
        rw [hf _ c'.2.1 _ r0, mul_smul, ← k1, smul_inv_smul₀ (norm_ne_zero_iff.2 (ne c))]
      exact ⟨_, r0, (gf c.1 c.2.1).symm.trans
        ((congrArg g k2).trans (gf _ (smul_mem_cone c'.2.1 r0)))⟩
    have k4 := c.2.2
    rw [k3, gramForm_smul_self, c'.2.2, mul_one] at k4
    have r1 : r = 1 := (pow_eq_one_iff_of_nonneg r0 two_ne_zero).1 k4
    exact Subtype.ext (by rw [k3, r1, one_smul])
  have surj : Function.Surjective φ := by
    intro s
    have n : ‖(s : E)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    have x0 : g s ≠ 0 := by
      intro k
      have k1 := fg s
      rw [k, f0] at k1
      rw [← k1, norm_zero] at n
      exact zero_ne_one n
    have q0 : 0 < gramForm G (g s) (g s) := by
      rcases (gm s).2 with k | ⟨t, ht, k⟩
      · exact absurd k x0
      · exact hG.pos t ht _ k x0
    have k0 : 0 < (√(gramForm G (g s) (g s)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 q0)
    obtain ⟨k, hk⟩ : ∃ k, k = (√(gramForm G (g s) (g s)))⁻¹ := ⟨_, rfl⟩
    rw [← hk] at k0
    have k1 : gramForm G (k • g s) (k • g s) = 1 := by
      rw [gramForm_smul_self, hk, inv_pow, Real.sq_sqrt q0.le, inv_mul_cancel₀ q0.ne']
    refine ⟨⟨k • g s, smul_mem_cone (gm s) k0.le, k1⟩, Subtype.ext ?_⟩
    rw [hφ]
    show ‖f (k • g s)‖⁻¹ • f (k • g s) = s
    rw [hf _ (gm s) k k0.le, fg, norm_smul_of_nonneg k0.le, n, mul_one, inv_smul_smul₀ k0.ne']
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨inj, surj⟩) cφ⟩

/-- The metric of lengths has the topology of coordinates. -/
theorem exists_homeo_metric (hG : IsGram L G) [d : MetricSpace (Sph L G)]
    (hd : IsLinkMetric L G d) : Nonempty (Pts L G ≃ₜ Sph L G) := by
  haveI := compactSpace_pts hG
  obtain ⟨r, r0, hr⟩ := sph_upper hG
  obtain ⟨ψ, near, upper⟩ : ∃ ψ : Pts L G ≃ Sph L G,
      (∀ c : Pts L G, ∃ ε > 0, ∀ c' : Pts L G, dist c c' < ε → Sph.cell (ψ c) (ψ c')) ∧
      ∀ c c' : Pts L G, Sph.cell (ψ c) (ψ c') → Sph.len (ψ c) (ψ c') ≤ r * dist c c' :=
    ⟨Equiv.refl _, fun c => sph_near (L := L) (G := G) c, hr⟩
  have cont : Continuous ψ := by
    refine Metric.continuous_iff.2 fun b ε hε => ?_
    obtain ⟨δ, δ0, hδ⟩ := near b
    refine ⟨min δ (ε / r), lt_min δ0 (div_pos hε r0), fun a ha => ?_⟩
    rw [dist_comm] at ha ⊢
    have k1 := hδ a (ha.trans_le (min_le_left _ _))
    have k2 := (lt_div_iff₀' r0).1 (ha.trans_le (min_le_right _ _))
    exact ((hd.le _ _ k1).trans (upper b a k1)).trans_lt k2
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := ψ) cont⟩

end PLCone

/-- **The spherical complex of a piecewise linear sphere is a sphere.** -/
theorem sphereOfPLCone : SphereOfPLCone := by
  intro m U _ L G hG hL d hd
  obtain ⟨f₀, g₀, h₀⟩ := hL
  obtain ⟨f, g, h, hf, -⟩ := PLCone.exists_homogeneous (PLCone.zero_mem_cone L)
    (fun x hx t ht => PLCone.smul_mem_cone hx ht) h₀
  obtain ⟨e⟩ : Nonempty ((Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm⟩
  obtain ⟨φ⟩ := PLCone.exists_homeo_sphere hG (f := fun x => e (f x)) (g := fun p => g (e.symm p))
    (e.continuous.comp_continuousOn h.affine.1)
    (fun x hx t ht => (congrArg e (hf x hx t ht)).trans (e.map_smul t (f x)))
    (fun p => h.mapsTo_inv (Set.mem_univ _))
    (fun x hx => (congrArg g (e.symm_apply_apply (f x))).trans (h.left_inv x hx))
    (fun p => (congrArg e (h.right_inv _ (Set.mem_univ _))).trans (e.apply_symm_apply p))
  obtain ⟨ψ⟩ := PLCone.exists_homeo_metric hG hd
  exact ⟨ψ.symm.trans φ⟩

end SmoothCAT
