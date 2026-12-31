/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ProximityRoutesKPZ.Campbell
public import ProximityRoutesKPZ.Geometry

/-!
# The networks are planar

Almost surely no three points of a Poisson process are on a line and no four on a circle. Then two
edges of the Delaunay triangulation, hence of every network covered, meet only in common ends.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Metric Set

namespace ProximityRoutesKPZ

universe u

/-- Twice the signed area of the triangle `a b c`. -/
noncomputable def cross (a b c : ℂ) : ℝ :=
  (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)

/-- The determinant which vanishes when four points are on a circle. -/
noncomputable def incircle (a b c d : ℂ) : ℝ :=
  Complex.normSq a * cross b c d - Complex.normSq b * cross a c d
    + Complex.normSq c * cross a b d - Complex.normSq d * cross a b c

/-- No three points of `V` on a line and no four on a circle. -/
structure GeneralPosition (V : Set ℂ) : Prop where
  three : ∀ f : Fin 3 → ℂ, Function.Injective f → (∀ i, f i ∈ V) → cross (f 0) (f 1) (f 2) ≠ 0
  four : ∀ f : Fin 4 → ℂ, Function.Injective f → (∀ i, f i ∈ V) →
    incircle (f 0) (f 1) (f 2) (f 3) ≠ 0

lemma incircle_eq_zero {a b c d o : ℂ} {ρ : ℝ} (ha : dist a o = ρ) (hb : dist b o = ρ)
    (hc : dist c o = ρ) (hd : dist d o = ρ) : incircle a b c d = 0 := by
  have key : ∀ z : ℂ, dist z o = ρ → Complex.normSq z =
      2 * (z.re * o.re + z.im * o.im) + (ρ ^ 2 - Complex.normSq o) := by
    intro z hz
    have : Complex.normSq (z - o) = ρ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, hz]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this ⊢
    linear_combination this
  unfold incircle cross
  rw [key a ha, key b hb, key c hc, key d hd]
  ring

/-- The difference of the powers of a point with respect to two circles is affine in the point. -/
lemma power_sub_affine (x y o o' : ℂ) (ρ ρ' a b : ℝ) (hab : a + b = 1) :
    (dist (a • x + b • y) o ^ 2 - ρ ^ 2) - (dist (a • x + b • y) o' ^ 2 - ρ' ^ 2)
      = a * ((dist x o ^ 2 - ρ ^ 2) - (dist x o' ^ 2 - ρ' ^ 2))
        + b * ((dist y o ^ 2 - ρ ^ 2) - (dist y o' ^ 2 - ρ' ^ 2)) := by
  have sq : ∀ v w : ℂ, dist v w ^ 2 = Complex.normSq (v - w) := by
    intro v w
    rw [Complex.normSq_eq_norm_sq, dist_eq_norm]
  obtain rfl : b = 1 - a := by linarith
  simp only [sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

lemma cross_eq_zero_of_mem_segment {u v y : ℂ} (hy : y ∈ segment ℝ u v) : cross y u v = 0 := by
  obtain ⟨c, d, _, _, hcd, rfl⟩ := hy
  obtain rfl : d = 1 - c := by linarith
  simp only [cross, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

/-- **Delaunay edges do not cross.** Two edges with four different ends have no common point. -/
theorem delaunay_edges_disjoint {V : Set ℂ} (hV : GeneralPosition V) {x y u v : ℂ}
    (hx : x ∈ V) (hy : y ∈ V) (hu : u ∈ V) (hv : v ∈ V) (hinj : Function.Injective ![x, y, u, v])
    (h1 : delaunayAdj V x y) (h2 : delaunayAdj V u v) :
    Disjoint (segment ℝ x y) (segment ℝ u v) := by
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨_, o, ρ, hox, hoy, hd⟩ := h1
  obtain ⟨_, o', ρ', hou, hov, hd'⟩ := h2
  have hρ : 0 ≤ ρ := hox ▸ dist_nonneg
  have hρ' : 0 ≤ ρ' := hou ▸ dist_nonneg
  have out : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → Disjoint (ball c r) V → ∀ w ∈ V, r ^ 2 ≤ dist w c ^ 2 := by
    intro c r hr hdis w hw
    have : ¬ dist w c < r := fun hlt => Set.disjoint_left.1 hdis (mem_ball.2 hlt) hw
    exact pow_le_pow_left₀ hr (not_lt.1 this) 2
  set F : ℂ → ℝ := fun w => (dist w o ^ 2 - ρ ^ 2) - (dist w o' ^ 2 - ρ' ^ 2) with hF
  have eq_on : ∀ w : ℂ, dist o w = ρ → dist w o ^ 2 - ρ ^ 2 = 0 := by
    intro w hw; rw [dist_comm, hw, sub_self]
  have eq_on' : ∀ w : ℂ, dist o' w = ρ' → dist w o' ^ 2 - ρ' ^ 2 = 0 := by
    intro w hw; rw [dist_comm, hw, sub_self]
  have Fx : F x ≤ 0 := by
    simp only [hF]; rw [eq_on x hox]; linarith [out o' ρ' hρ' hd' x hx]
  have Fy : F y ≤ 0 := by
    simp only [hF]; rw [eq_on y hoy]; linarith [out o' ρ' hρ' hd' y hy]
  have Fu : 0 ≤ F u := by
    simp only [hF]; rw [eq_on' u hou]; linarith [out o ρ hρ hd u hu]
  have Fv : 0 ≤ F v := by
    simp only [hF]; rw [eq_on' v hov]; linarith [out o ρ hρ hd v hv]
  have three : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      cross (![x, y, u, v] i) (![x, y, u, v] j) (![x, y, u, v] k) ≠ 0 := by
    intro i j k hij hik hjk
    have hm : ∀ n : Fin 4, ![x, y, u, v] n ∈ V := by
      intro n; fin_cases n <;> assumption
    refine hV.three ![_, _, _] (fun a b hab => ?_) fun n => by fin_cases n <;> exact hm _
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd (hinj hab) hij
      | exact absurd (hinj hab).symm hij
      | exact absurd (hinj hab) hik
      | exact absurd (hinj hab).symm hik
      | exact absurd (hinj hab) hjk
      | exact absurd (hinj hab).symm hjk
  obtain ⟨a, b, ha, hb, hab, ez⟩ := hz
  obtain ⟨c, d, hc, hd2, hcd, ez'⟩ := hz'
  have ha0 : a ≠ 0 := by
    intro h0
    have hb1 : b = 1 := by linarith
    have : y ∈ segment ℝ u v := by
      refine ⟨c, d, hc, hd2, hcd, ?_⟩
      rw [ez', ← ez, h0, hb1, zero_smul, one_smul, zero_add]
    exact three 1 2 3 (by decide) (by decide) (by decide) (cross_eq_zero_of_mem_segment this)
  have hb0 : b ≠ 0 := by
    intro h0
    have ha1 : a = 1 := by linarith
    have : x ∈ segment ℝ u v := by
      refine ⟨c, d, hc, hd2, hcd, ?_⟩
      rw [ez', ← ez, h0, ha1, zero_smul, one_smul, add_zero]
    exact three 0 2 3 (by decide) (by decide) (by decide) (cross_eq_zero_of_mem_segment this)
  have h1' : F z = a * F x + b * F y := by
    rw [← ez]; exact power_sub_affine x y o o' ρ ρ' a b hab
  have h2' : F z = c * F u + d * F v := by
    rw [← ez']; exact power_sub_affine u v o o' ρ ρ' c d hcd
  have hz0 : a * F x + b * F y = 0 := by
    have l : a * F x + b * F y ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha Fx) (mul_nonpos_of_nonneg_of_nonpos hb Fy)
    have r : 0 ≤ c * F u + d * F v := add_nonneg (mul_nonneg hc Fu) (mul_nonneg hd2 Fv)
    linarith
  have hFx : F x = 0 := by
    have l1 := mul_nonpos_of_nonneg_of_nonpos ha Fx
    have l2 := mul_nonpos_of_nonneg_of_nonpos hb Fy
    have : a * F x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ha0
  have hFy : F y = 0 := by
    rw [hFx, mul_zero, zero_add] at hz0
    exact (mul_eq_zero.1 hz0).resolve_left hb0
  have on' : ∀ w : ℂ, dist o w = ρ → F w = 0 → dist w o' = ρ' := by
    intro w hw h0
    simp only [hF] at h0
    rw [eq_on w hw] at h0
    have : dist w o' ^ 2 = ρ' ^ 2 := by linarith
    exact (pow_left_inj₀ dist_nonneg hρ' two_ne_zero).1 this
  refine hV.four ![x, y, u, v] hinj (fun n => by fin_cases n <;> assumption) ?_
  exact incircle_eq_zero (on' x hox hFx) (on' y hoy hFy) (by rw [dist_comm]; exact hou)
    (by rw [dist_comm]; exact hov)

/-! ### General position holds almost surely -/

/-- A set of tuples whose sections in the last point are null, for almost all first points, is
null. -/
lemma volume_eq_zero_of_sections {n : ℕ} {S : Set (Fin (n + 1) → ℂ)} (hS : MeasurableSet S)
    (h : ∀ᵐ g : Fin n → ℂ, volume {d : ℂ | Fin.snoc g d ∈ S} = 0) : volume S = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) (Fin.last n) with he
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) (Fin.last n)
  have hes : ∀ (d : ℂ) (g : Fin n → ℂ), e.symm (d, g) = Fin.snoc g d := by
    intro d g
    change Fin.insertNth (α := fun _ => ℂ) (Fin.last n) d g = _
    rw [Fin.insertNth_last']
  have hT : MeasurableSet (e.symm ⁻¹' S) := hS.preimage e.symm.measurable
  have h0 : volume (e.symm ⁻¹' S) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h] with g hg
    have : (fun d : ℂ => (d, g)) ⁻¹' (e.symm ⁻¹' S) = {d : ℂ | Fin.snoc g d ∈ S} := by
      ext d
      simp only [mem_preimage, mem_setOf_eq, hes]
    rw [this]
    exact hg
  rwa [(hmp.symm e).measure_preimage hS.nullMeasurableSet] at h0

lemma volume_line (a b : ℂ) (hab : a ≠ b) : volume {d : ℂ | cross a b d = 0} = 0 := by
  set L : ℂ →ₗ[ℝ] ℝ := (b.re - a.re) • Complex.imLm - (b.im - a.im) • Complex.reLm with hL
  have e : {d : ℂ | cross a b d = 0} = (fun d => d + (-a)) ⁻¹' (LinearMap.ker L : Set ℂ) := by
    ext d
    simp [cross, hL, ← sub_eq_add_neg]
  rw [e, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => hab ?_
  have h0 : ∀ z, L z = 0 := fun z => by
    have : z ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    exact this
  have h1 := h0 1
  have h2 := h0 Complex.I
  simp [hL] at h1 h2
  exact Complex.ext (by linarith) (by linarith)

lemma volume_circle (α β γ δ : ℝ) (hα : α ≠ 0) :
    volume {d : ℂ | α * Complex.normSq d + β * d.re + γ * d.im + δ = 0} = 0 := by
  set c : ℂ := ⟨-β / (2 * α), -γ / (2 * α)⟩ with hc
  refine measure_mono_null (t := sphere c (Real.sqrt (Complex.normSq c - δ / α))) (fun d hd => ?_)
    (Measure.addHaar_sphere volume _ _)
  have key : Complex.normSq (d - c) = Complex.normSq c - δ / α := by
    have h0 : α * Complex.normSq d + β * d.re + γ * d.im + δ = 0 := hd
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc] at h0 ⊢
    field_simp
    linear_combination (4 * α) * h0
  rw [mem_sphere, dist_eq_norm, ← key, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma measurableSet_cross :
    MeasurableSet {f : Fin 3 → ℂ | cross (f 0) (f 1) (f 2) = 0} := by
  refine (isClosed_eq ?_ continuous_const).measurableSet
  unfold cross
  fun_prop

lemma measurableSet_incircle :
    MeasurableSet {f : Fin 4 → ℂ | incircle (f 0) (f 1) (f 2) (f 3) = 0} := by
  refine (isClosed_eq ?_ continuous_const).measurableSet
  unfold incircle cross
  have := Complex.continuous_normSq
  fun_prop

lemma volume_collinear : volume {f : Fin 3 → ℂ | cross (f 0) (f 1) (f 2) = 0} = 0 := by
  have hdiag : volume {g : Fin 2 → ℂ | g 0 = g 1} = 0 := by
    refine volume_eq_zero_of_sections
      (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)) (ae_of_all _ fun g => ?_)
    refine measure_mono_null (t := {g 0}) (fun d hd => ?_) (measure_singleton _)
    have h : g 0 = d := hd
    exact h.symm
  refine volume_eq_zero_of_sections measurableSet_cross ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hdiag] with g hg
  exact volume_line (g 0) (g 1) hg

lemma volume_cocircular :
    volume {f : Fin 4 → ℂ | incircle (f 0) (f 1) (f 2) (f 3) = 0} = 0 := by
  refine volume_eq_zero_of_sections measurableSet_incircle ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 volume_collinear] with g hg
  set a := g 0
  set b := g 1
  set c := g 2
  have hα : -cross a b c ≠ 0 := neg_ne_zero.2 hg
  have e : ∀ d : ℂ, incircle a b c d = -cross a b c * Complex.normSq d
      + (Complex.normSq a * (b.im - c.im) - Complex.normSq b * (a.im - c.im)
          + Complex.normSq c * (a.im - b.im)) * d.re
      + (-(Complex.normSq a * (b.re - c.re) - Complex.normSq b * (a.re - c.re)
          + Complex.normSq c * (a.re - b.re))) * d.im
      + (Complex.normSq a * (b.re * c.im - b.im * c.re)
          - Complex.normSq b * (a.re * c.im - a.im * c.re)
          + Complex.normSq c * (a.re * b.im - a.im * b.re)) := by
    intro d
    unfold incircle cross
    ring
  change volume {d : ℂ | incircle a b c d = 0} = 0
  refine measure_mono_null (fun d hd => ?_) (volume_circle _ _ _ _ hα)
  have h0 : incircle a b c d = 0 := hd
  rw [e] at h0
  exact h0

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {ω : Ω → Set ℂ}
  [IsProbabilityMeasure P]

/-- Almost surely no tuple of different points lies in a given null set. -/
lemma IsPoissonProcess.ae_tuples_notMem (h : IsPoissonProcess P ω) {k : ℕ}
    {B : Set (Fin k → ℂ)} (hB : MeasurableSet B) (h0 : volume B = 0) :
    ∀ᵐ a ∂P, ∀ f ∈ tuples (ω a) k, f ∉ B := by
  have h1 : P {a | (tuples (ω a) k ∩ B).Nonempty} = 0 :=
    le_antisymm ((h.measure_exists_tuple_le hB).trans h0.le) zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with a ha f hf hfB
  exact ha ⟨f, hf, hfB⟩

/-- **A Poisson process is almost surely in general position.** -/
theorem IsPoissonProcess.ae_generalPosition (h : IsPoissonProcess P ω) :
    ∀ᵐ a ∂P, GeneralPosition (ω a) := by
  filter_upwards [h.ae_tuples_notMem measurableSet_cross volume_collinear,
    h.ae_tuples_notMem measurableSet_incircle volume_cocircular] with a h3 h4
  exact ⟨fun f hf hm => h3 f ⟨hf, hm⟩, fun f hf hm => h4 f ⟨hf, hm⟩⟩

end ProximityRoutesKPZ
