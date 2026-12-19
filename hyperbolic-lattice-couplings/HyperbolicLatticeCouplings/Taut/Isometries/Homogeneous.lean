/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Taut.Isometries.Local
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Isometries of `L ^ r` keep the integrals of homogeneous functions of several functions

Let `π` be a real linear isometry of `L ^ r` onto itself, `r ≠ 2`, over a sigma-finite measure
space, for real or complex functions. Let `f i` be a family of functions in `L ^ r`, and let `Φ ≥ 0`
be a measurable function of a family of numbers such that `Φ (s v) = |s| ^ r Φ v` for `s ≠ 0`, and
`Φ` does not change if all numbers are conjugated. Then

  `∫ Φ (fun i => π (f i) x) = ∫ Φ (fun i => f i x)`   (`lintegral_homogeneous_map`).

For the proof take a function `h` in `L ^ r` without zeros. At almost every point `π (i h)` is
`i π h` or `-i π h` (`ae_map_smul`), because `|h + i h| = |h - i h|` and `π` keeps the order of
absolute values. The quotients `f i / h` have the same joint law for the measure `|h| ^ r m` as the
quotients `π (f i) / π h` for the measure `|π h| ^ r m`, if these are conjugated at the points of
the second kind (`map_ratio`): both laws are fixed by the half planes `|v - c| ≤ |v - d|`, and
`|f i - c h| ≤ |f i - d h|` is again a matter of absolute values.

If `r` is not an even integer and `π` is linear over the scalars, `map_ratio` is a case of the
theorem of A. I. Plotkin and W. Rudin on equimeasurable families (*`L ^ p`-isometries and
equimeasurability*, Indiana Univ. Math. J. 25, 1976), which holds for isometries between subspaces
too. Here `r` may be even, and `π` is onto. That a real linear isometry is, up to a factor and a map
of the space, a linear isometry of the plane at each point is a case of a theorem of M. Cambern
(*The isometries of `L ^ p (X, K)`*, Pacific J. Math. 55, 1974). It is not used here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace HyperbolicLatticeCouplings.Lib.Taut.Isometries

/-! ### Half planes -/

section Planes

variable {𝕜 : Type*} [RCLike 𝕜]

theorem re_le_iff (z : 𝕜) (t : ℝ) :
    RCLike.re z ≤ t ↔ ‖z - ((t - 1 : ℝ) : 𝕜)‖ ≤ ‖z - ((t + 1 : ℝ) : 𝕜)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg (z - ((t - 1 : ℝ) : 𝕜))) (norm_nonneg (z - ((t + 1 : ℝ) : 𝕜))),
    RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def,
    map_sub, map_sub, map_sub, map_sub, RCLike.ofReal_re, RCLike.ofReal_re, RCLike.ofReal_im,
    RCLike.ofReal_im]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem im_le_iff (hI : RCLike.im (RCLike.I : 𝕜) = 1) (z : 𝕜) (t : ℝ) :
    RCLike.im z ≤ t ↔ ‖z - ((t - 1 : ℝ) : 𝕜) * RCLike.I‖ ≤ ‖z - ((t + 1 : ℝ) : 𝕜) * RCLike.I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg (z - ((t - 1 : ℝ) : 𝕜) * RCLike.I))
      (norm_nonneg (z - ((t + 1 : ℝ) : 𝕜) * RCLike.I)),
    RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def,
    map_sub, map_sub, map_sub, map_sub, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
    RCLike.im_ofReal_mul, RCLike.im_ofReal_mul, RCLike.I_re, hI]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- A function is measurable if the preimages of the half planes `|v - c| ≤ |v - d|` are. -/
theorem measurable_of_planes {α : Type*} [MeasurableSpace α] {f : α → 𝕜}
    (h : ∀ c d : 𝕜, MeasurableSet {x | ‖f x - c‖ ≤ ‖f x - d‖}) : Measurable f := by
  refine measurable_of_re_im (measurable_of_Iic fun t => ?_) ?_
  · have e : (fun x => RCLike.re (f x)) ⁻¹' Set.Iic t =
        {x | ‖f x - ((t - 1 : ℝ) : 𝕜)‖ ≤ ‖f x - ((t + 1 : ℝ) : 𝕜)‖} :=
      Set.ext fun x => re_le_iff (f x) t
    rw [e]
    exact h _ _
  · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · have e : (fun x => RCLike.im (f x)) = fun _ => (0 : ℝ) :=
        funext fun x => RCLike.im_eq_zero hI (f x)
      rw [e]
      exact measurable_const
    · refine measurable_of_Iic fun t => ?_
      have e : (fun x => RCLike.im (f x)) ⁻¹' Set.Iic t =
          {x | ‖f x - ((t - 1 : ℝ) : 𝕜) * RCLike.I‖ ≤ ‖f x - ((t + 1 : ℝ) : 𝕜) * RCLike.I‖} :=
        Set.ext fun x => im_le_iff hI (f x) t
      rw [e]
      exact h _ _

variable (𝕜) (ι : Type*)

/-- The families of numbers that lie in finitely many given half planes. -/
def plane {ι : Type*} (J : Finset (ι × 𝕜 × 𝕜)) : Set (ι → 𝕜) :=
  {v | ∀ j ∈ J, ‖v j.1 - j.2.1‖ ≤ ‖v j.1 - j.2.2‖}

theorem isPiSystem_planes : IsPiSystem (Set.range (plane 𝕜 (ι := ι))) := by
  classical
  rintro _ ⟨J, rfl⟩ _ ⟨J', rfl⟩ -
  refine ⟨J ∪ J', Set.ext fun v => ⟨fun h => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun h j hj => ?_⟩⟩
  · exact h j (Finset.mem_union_left _ hj)
  · exact h j (Finset.mem_union_right _ hj)
  · exact (Finset.mem_union.1 hj).elim (h.1 j) (h.2 j)

theorem measurableSet_plane (J : Finset (ι × 𝕜 × 𝕜)) : MeasurableSet (plane 𝕜 J) := by
  have h : plane 𝕜 J = ⋂ j ∈ J, {v : ι → 𝕜 | ‖v j.1 - j.2.1‖ ≤ ‖v j.1 - j.2.2‖} := by
    ext v
    simp only [plane, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  exact Finset.measurableSet_biInter J fun j _ =>
    measurableSet_le ((measurable_pi_apply j.1).sub measurable_const).norm
      ((measurable_pi_apply j.1).sub measurable_const).norm

theorem pi_eq_generateFrom_planes : (MeasurableSpace.pi : MeasurableSpace (ι → 𝕜)) =
    MeasurableSpace.generateFrom (Set.range (plane 𝕜 (ι := ι))) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · refine measurable_iff_comap_le.1 ?_
    refine @measurable_of_planes 𝕜 _ (ι → 𝕜) (MeasurableSpace.generateFrom _) _ fun c d => ?_
    refine MeasurableSpace.measurableSet_generateFrom ⟨{(i, c, d)}, ?_⟩
    ext v
    simp only [plane, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
  · rintro _ ⟨J, rfl⟩
    exact measurableSet_plane 𝕜 ι J

end Planes

/-! ### Conjugation at some of the points -/

section Twist

variable {𝕜 : Type*} [RCLike 𝕜]

open Classical in
/-- The number `c` if `b = i a`, and the conjugate of `c` otherwise. -/
noncomputable def twist (a b c : 𝕜) : 𝕜 := if b = RCLike.I * a then c else conj c

theorem twist_sub (a b c d : 𝕜) : twist a b (c - d) = twist a b c - twist a b d := by
  by_cases h : b = RCLike.I * a
  · rw [twist, twist, twist, ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [twist, twist, twist, ite_eq_right h, ite_eq_right h, ite_eq_right h, map_sub]

theorem twist_twist (a b c : 𝕜) : twist a b (twist a b c) = c := by
  by_cases h : b = RCLike.I * a
  · rw [twist, twist, ite_eq_left h, ite_eq_left h]
  · rw [twist, twist, ite_eq_right h, ite_eq_right h, starRingEnd_self_apply]

theorem norm_twist (a b c : 𝕜) : ‖twist a b c‖ = ‖c‖ := by
  by_cases h : b = RCLike.I * a
  · rw [twist, ite_eq_left h]
  · rw [twist, ite_eq_right h, RCLike.norm_conj]

theorem norm_twist_sub (a b c d : 𝕜) : ‖twist a b c - d‖ = ‖c - twist a b d‖ := by
  rw [← norm_twist a b (c - twist a b d), twist_sub, twist_twist]

/-- Two numbers of the same length are at a right angle if their sum and their difference have the
same length. -/
theorem eq_or_eq_of_norm {a b : 𝕜} (ha : a ≠ 0) (h1 : ‖b‖ = ‖a‖) (h2 : ‖a + b‖ = ‖a - b‖) :
    b = RCLike.I * a ∨ b = -(RCLike.I * a) := by
  obtain ⟨p, rfl⟩ : ∃ p, b = p * a := ⟨b / a, (div_mul_cancel₀ b ha).symm⟩
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have k1 : ‖p‖ = 1 := by
    rw [norm_mul] at h1
    exact mul_right_cancel₀ ha' (h1.trans (one_mul _).symm)
  have e1 : a + p * a = (1 + p) * a := by ring
  have e2 : a - p * a = (1 - p) * a := by ring
  have k2 : ‖1 + p‖ = ‖1 - p‖ := by
    rw [e1, e2, norm_mul, norm_mul] at h2
    exact mul_right_cancel₀ ha' h2
  have k3 : ‖p‖ ^ 2 = 1 := by rw [k1, one_pow]
  have k4 : ‖1 + p‖ ^ 2 = ‖1 - p‖ ^ 2 := by rw [k2]
  rw [RCLike.norm_sq_eq_def] at k3
  rw [RCLike.norm_sq_eq_def, RCLike.norm_sq_eq_def, map_add, map_add, map_sub, map_sub,
    RCLike.one_re, RCLike.one_im] at k4
  have k5 : RCLike.re p = 0 := by linarith
  have k6 : RCLike.im p * RCLike.im p = 1 := by
    rw [k5] at k3
    linarith
  have k7 := RCLike.re_add_im p
  rw [k5, RCLike.ofReal_zero, zero_add] at k7
  rcases mul_self_eq_one_iff.1 k6 with k8 | k8
  · rw [k8, RCLike.ofReal_one, one_mul] at k7
    exact Or.inl (by rw [k7])
  · rw [k8, RCLike.ofReal_neg, RCLike.ofReal_one, neg_one_mul] at k7
    exact Or.inr (by rw [← k7, neg_mul])

theorem combine_eq_twist {a b : 𝕜} (c : 𝕜) (h : b = RCLike.I * a ∨ b = -(RCLike.I * a)) :
    (RCLike.re c : 𝕜) * a + (RCLike.im c : 𝕜) * b = twist a b c * a := by
  by_cases hb : b = RCLike.I * a
  · rw [twist, ite_eq_left hb, hb, ← mul_assoc, ← add_mul, RCLike.re_add_im]
  · have h1 := RCLike.re_add_im (conj c)
    rw [RCLike.conj_re, RCLike.conj_im, RCLike.ofReal_neg] at h1
    rw [twist, ite_eq_right hb, h.resolve_left hb, ← h1]
    ring

theorem measurable_twist {α : Type*} [MeasurableSpace α] {a b c : α → 𝕜} (ha : Measurable a)
    (hb : Measurable b) (hc : Measurable c) : Measurable fun x => twist (a x) (b x) (c x) := by
  classical
  have h : MeasurableSet {x | b x = RCLike.I * a x} := measurableSet_eq_fun hb (ha.const_mul _)
  have e : (fun x => twist (a x) (b x) (c x)) =
      fun x => if b x = RCLike.I * a x then c x else conj (c x) := by
    funext x
    by_cases hx : b x = RCLike.I * a x
    · simp only [twist, ite_eq_left hx]
    · simp only [twist, ite_eq_right hx]
  rw [e]
  exact Measurable.ite h hc (RCLike.continuous_conj.measurable.comp hc)

theorem mul_div_eq_self {a b : 𝕜} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hb, mul_one]

theorem norm_div_sub {a b : 𝕜} (hb : b ≠ 0) (c : 𝕜) : ‖a / b - c‖ * ‖b‖ = ‖a - c * b‖ := by
  rw [← norm_mul, sub_mul, div_mul_cancel₀ a hb]

theorem norm_div_sub_le_iff {a b : 𝕜} (hb : b ≠ 0) (c d : 𝕜) :
    ‖a / b - c‖ ≤ ‖a / b - d‖ ↔ ‖a - c * b‖ ≤ ‖a - d * b‖ := by
  rw [← norm_div_sub hb c, ← norm_div_sub hb d]
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.2 hb)).symm

end Twist

/-! ### Measures with the density `|h| ^ r` -/

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [MeasurableSpace X] {m : Measure X} {r : ℝ}

/-- The measure with the density `|h| ^ r`. -/
noncomputable def weigh (m : Measure X) (r : ℝ) (h : X → 𝕜) : Measure X :=
  m.withDensity fun x => ‖h x‖ₑ ^ r

variable [Fact (1 ≤ ENNReal.ofReal r)]

theorem weigh_apply (hr : 0 < r) (h : Lp 𝕜 (ENNReal.ofReal r) m) {A : Set X}
    (hA : MeasurableSet A) : weigh m r h A = ‖cut hA h‖ₑ ^ r :=
  (withDensity_apply _ hA).trans (enorm_cut_rpow hr hA h).symm

theorem weigh_univ (hr : 0 < r) (h : Lp 𝕜 (ENNReal.ofReal r) m) :
    weigh m r h Set.univ = ‖h‖ₑ ^ r := by
  rw [enorm_rpow_eq_lintegral hr, weigh, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

theorem isFiniteMeasure_weigh (hr : 0 < r) (h : Lp 𝕜 (ENNReal.ofReal r) m) :
    IsFiniteMeasure (weigh m r h) :=
  ⟨by
    rw [weigh_univ hr]
    exact ENNReal.rpow_lt_top_of_nonneg hr.le eNorm_ne_top⟩

/-- If the inequalities `|u j| ≤ |w j|` hold on `A`, and the inequalities `|π (u j)| ≤ |π (w j)|`
hold on `S` only, then `S` is not smaller than `A`. -/
theorem weigh_le (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) {κ : Type*} (J : Finset κ)
    (u w : κ → Lp 𝕜 (ENNReal.ofReal r) m) {A S : Set X} (hA : MeasurableSet A)
    (h3 : ∀ j ∈ J, ∀ᵐ x ∂m, x ∈ A → ‖u j x‖ ≤ ‖w j x‖)
    (h4 : ∀ᵐ x ∂m, (∀ j ∈ J, ‖π (u j) x‖ ≤ ‖π (w j) x‖) → x ∈ S) :
    weigh m r h A ≤ weigh m r (π h) S := by
  have hh' := ae_ne_zero_map hr h2 π hh
  obtain ⟨B, hB, hcut⟩ := exists_cut hr h2 π.symm hh' hA
  have hcut' : ∀ g, cut hB (π g) = π (cut hA g) := fun g => by
    have h5 := hcut (π g)
    rw [π.symm_apply_apply] at h5
    rw [← h5, π.apply_symm_apply]
  have hsub : ∀ j ∈ J, ∀ᵐ x ∂m, x ∈ B → ‖π (u j) x‖ ≤ ‖π (w j) x‖ := by
    intro j hj
    have k1 : ∀ᵐ x ∂m, ‖cut hA (u j) x‖ ≤ ‖cut hA (w j) x‖ := by
      filter_upwards [ae_cut hA (u j), ae_cut hA (w j), h3 j hj] with x a b c
      by_cases hx : x ∈ A
      · rw [a.1 hx, b.1 hx]
        exact c hx
      · rw [a.2 hx, b.2 hx]
    have k2 := map_norm_le hr h2 π hh k1
    rw [← hcut', ← hcut'] at k2
    filter_upwards [k2, ae_cut hB (π (u j)), ae_cut hB (π (w j))] with x a b c hx
    rwa [b.1 hx, c.1 hx] at a
  have hsub' : B ≤ᵐ[m] S := by
    filter_upwards [(Filter.eventually_all_finset J).2 hsub, h4] with x hx hS hxB
    exact hS fun j hj => hx j hj hxB
  calc weigh m r h A = ‖cut hA h‖ₑ ^ r := weigh_apply hr h hA
    _ = ‖cut hB (π h)‖ₑ ^ r := by rw [hcut', π.eNorm_map]
    _ = weigh m r (π h) B := (weigh_apply hr (π h) hB).symm
    _ ≤ weigh m r (π h) S := measure_mono_ae ((withDensity_absolutelyContinuous m _).ae_le hsub')

/-! ### Multiples of a function without zeros -/

/-- **The image of `c h` is `c π h` or `(conj c) π h` at almost every point.** The choice does not
depend on `c`. -/
theorem ae_map_smul (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0) (c : 𝕜) :
    ∀ᵐ x ∂m, π (c • h) x = twist (π h x) (π ((RCLike.I : 𝕜) • h) x) c * π h x := by
  obtain ⟨k, hk⟩ : ∃ k, k = (RCLike.I : 𝕜) • h := ⟨_, rfl⟩
  have e : c • h = (RCLike.re c : ℝ) • h + (RCLike.im c : ℝ) • k := by
    rw [hk, RCLike.real_smul_eq_coe_smul (K := 𝕜) (RCLike.re c) h,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) (RCLike.im c) ((RCLike.I : 𝕜) • h), smul_smul,
      ← add_smul, RCLike.re_add_im]
  have hk' : ∀ᵐ x ∂m, k x = RCLike.I * h x := by
    rw [hk]
    exact Lp.coeFn_smul _ _
  have k3 : ∀ᵐ x ∂m, π k x = RCLike.I * π h x ∨ π k x = -(RCLike.I * π h x) := by
    by_cases hI : (RCLike.I : 𝕜) = 0
    · have h0 : k = 0 := by rw [hk, hI, zero_smul]
      have h1 : π k = 0 := by rw [h0, map_zero]
      filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) m] with x hx
      have h3 : π k x = 0 := by
        rw [h1]
        exact hx
      exact Or.inl (h3.trans (by rw [hI, zero_mul]))
    · have a1 : ∀ᵐ x ∂m, ‖k x‖ = ‖h x‖ := by
        filter_upwards [hk'] with x a
        rw [a, norm_mul, RCLike.norm_I_of_ne_zero hI, one_mul]
      have a2 : ∀ᵐ x ∂m, ‖(h + k : Lp 𝕜 (ENNReal.ofReal r) m) x‖ =
          ‖(h - k : Lp 𝕜 (ENNReal.ofReal r) m) x‖ := by
        filter_upwards [hk', Lp.coeFn_add h k, Lp.coeFn_sub h k] with x a b c
        have e1 : h x + RCLike.I * h x = (1 + RCLike.I) * h x := by ring
        have e2 : h x - RCLike.I * h x = conj (1 + RCLike.I : 𝕜) * h x := by
          rw [map_add, map_one, RCLike.conj_I]
          ring
        rw [b, c, Pi.add_apply, Pi.sub_apply, a, e1, e2, norm_mul, norm_mul, RCLike.norm_conj]
      have b1 := map_norm_eq hr h2 π hh a1
      have b2 := map_norm_eq hr h2 π hh a2
      rw [map_add, map_sub] at b2
      filter_upwards [b1, b2, ae_ne_zero_map hr h2 π hh, Lp.coeFn_add (π h) (π k),
        Lp.coeFn_sub (π h) (π k)] with x a b c d e
      rw [d, e, Pi.add_apply, Pi.sub_apply] at b
      exact eq_or_eq_of_norm c a b
  have k4 : π (c • h) = (RCLike.re c : ℝ) • π h + (RCLike.im c : ℝ) • π k := by
    rw [e, map_add, map_smul, map_smul]
  rw [← hk, k4]
  filter_upwards [k3, Lp.coeFn_add ((RCLike.re c : ℝ) • π h) ((RCLike.im c : ℝ) • π k),
    Lp.coeFn_smul (RCLike.re c : ℝ) (π h), Lp.coeFn_smul (RCLike.im c : ℝ) (π k)] with x a b d g
  rw [b, Pi.add_apply, d, g, Pi.smul_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]
  exact combine_eq_twist c a

/-! ### The joint law of the quotients -/

variable {ι : Type*}

/-- The quotients `f i / h`. -/
noncomputable def ratio (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (h : Lp 𝕜 (ENNReal.ofReal r) m)
    (x : X) : ι → 𝕜 := fun i => f i x / h x

/-- The quotients `f i / h`, conjugated at the points where `k` is not `i h`. -/
noncomputable def ratio' (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (h k : Lp 𝕜 (ENNReal.ofReal r) m)
    (x : X) : ι → 𝕜 := fun i => twist (h x) (k x) (f i x / h x)

theorem ratio'_apply (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (h k : Lp 𝕜 (ENNReal.ofReal r) m) (x : X)
    (i : ι) : ratio' f h k x i = twist (h x) (k x) (f i x / h x) := rfl

theorem measurable_ratio (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (h : Lp 𝕜 (ENNReal.ofReal r) m) :
    Measurable (ratio f h) :=
  measurable_pi_iff.2 fun i => (measurable_coe (f i)).div (measurable_coe h)

theorem measurable_ratio' (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (h k : Lp 𝕜 (ENNReal.ofReal r) m) :
    Measurable (ratio' f h k) :=
  measurable_pi_iff.2 fun i => measurable_twist (measurable_coe h) (measurable_coe k)
    ((measurable_coe (f i)).div (measurable_coe h))

theorem measurable_family (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) : Measurable fun x i => f i x :=
  measurable_pi_iff.2 fun i => measurable_coe (f i)

theorem ae_sub_smul (f h : Lp 𝕜 (ENNReal.ofReal r) m) (c : 𝕜) :
    ∀ᵐ x ∂m, (f - c • h : Lp 𝕜 (ENNReal.ofReal r) m) x = f x - c * h x := by
  filter_upwards [Lp.coeFn_sub f (c • h), Lp.coeFn_smul c h] with x a b
  rw [a, Pi.sub_apply, b, Pi.smul_apply, smul_eq_mul]

/-- The quotients `f i / h` lie in a half plane where `|f i - c h| ≤ |f i - d h|`. -/
theorem ae_ratio_mem {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0)
    (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (j : ι × 𝕜 × 𝕜) :
    ∀ᵐ x ∂m, ‖ratio f h x j.1 - j.2.1‖ ≤ ‖ratio f h x j.1 - j.2.2‖ ↔
      ‖(f j.1 - j.2.1 • h : Lp 𝕜 (ENNReal.ofReal r) m) x‖ ≤
        ‖(f j.1 - j.2.2 • h : Lp 𝕜 (ENNReal.ofReal r) m) x‖ := by
  filter_upwards [hh, ae_sub_smul (f j.1) h j.2.1, ae_sub_smul (f j.1) h j.2.2] with x a b c
  rw [b, c]
  exact norm_div_sub_le_iff a _ _

/-- The same for the images, with a conjugation at some of the points. -/
theorem ae_ratio'_mem (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0)
    (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) (j : ι × 𝕜 × 𝕜) :
    ∀ᵐ x ∂m, ‖ratio' (fun i => π (f i)) (π h) (π ((RCLike.I : 𝕜) • h)) x j.1 - j.2.1‖ ≤
        ‖ratio' (fun i => π (f i)) (π h) (π ((RCLike.I : 𝕜) • h)) x j.1 - j.2.2‖ ↔
      ‖π (f j.1 - j.2.1 • h) x‖ ≤ ‖π (f j.1 - j.2.2 • h) x‖ := by
  have k : ∀ c : 𝕜, ∀ᵐ x ∂m, π (f j.1 - c • h) x =
      π (f j.1) x - twist (π h x) (π ((RCLike.I : 𝕜) • h) x) c * π h x := fun c => by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (π (f j.1)) (π (c • h)), ae_map_smul hr h2 π hh c] with x a b
    rw [a, Pi.sub_apply, b]
  filter_upwards [ae_ne_zero_map hr h2 π hh, k j.2.1, k j.2.2] with x a b c
  rw [b, c, ratio'_apply, norm_twist_sub, norm_twist_sub]
  exact norm_div_sub_le_iff a _ _

/-- **The joint law of the quotients does not change**, up to conjugation at some of the points. -/
theorem map_ratio (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m)
    {h : Lp 𝕜 (ENNReal.ofReal r) m} (hh : ∀ᵐ x ∂m, h x ≠ 0)
    (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) :
    (weigh m r h).map (ratio f h) =
      (weigh m r (π h)).map (ratio' (fun i => π (f i)) (π h) (π ((RCLike.I : 𝕜) • h))) := by
  haveI := isFiniteMeasure_weigh hr h
  haveI := Measure.isFiniteMeasure_map (weigh m r h) (ratio f h)
  have m1 := measurable_ratio f h
  have m2 := measurable_ratio' (fun i => π (f i)) (π h) (π ((RCLike.I : 𝕜) • h))
  have a1 := ae_ratio_mem hh f
  have a2 := ae_ratio'_mem hr h2 π hh f
  refine ext_of_generate_finite _ (pi_eq_generateFrom_planes 𝕜 ι) (isPiSystem_planes 𝕜 ι) ?_ ?_
  · rintro _ ⟨J, rfl⟩
    have hJ := measurableSet_plane 𝕜 ι J
    rw [Measure.map_apply m1 hJ, Measure.map_apply m2 hJ]
    refine le_antisymm ?_ ?_
    · refine weigh_le hr h2 π hh J (fun j => f j.1 - j.2.1 • h) (fun j => f j.1 - j.2.2 • h)
        (m1 hJ) (fun j hj => ?_) ?_
      · filter_upwards [a1 j] with x hx hxA
        exact hx.1 (hxA j hj)
      · filter_upwards [(Filter.eventually_all_finset J).2 fun j _ => a2 j] with x hx hS j hj
        exact (hx j hj).2 (hS j hj)
    · have k := weigh_le hr h2 π.symm (ae_ne_zero_map hr h2 π hh) J
        (fun j => π (f j.1 - j.2.1 • h)) (fun j => π (f j.1 - j.2.2 • h))
        (S := ratio f h ⁻¹' plane 𝕜 J) (m2 hJ) (fun j hj => ?_) ?_
      · rwa [π.symm_apply_apply] at k
      · filter_upwards [a2 j] with x hx hxA
        exact hx.1 (hxA j hj)
      · simp only [π.symm_apply_apply]
        filter_upwards [(Filter.eventually_all_finset J).2 fun j _ => a1 j] with x hx hS j hj
        exact (hx j hj).2 (hS j hj)
  · rw [Measure.map_apply m1 MeasurableSet.univ, Measure.map_apply m2 MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, weigh_univ hr, weigh_univ hr, π.eNorm_map]

/-! ### Homogeneous functions -/

theorem lintegral_eq_lintegral_weigh {Φ : (ι → 𝕜) → ℝ≥0∞} (hΦ : Measurable Φ)
    (h : Lp 𝕜 (ENNReal.ofReal r) m) (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) {ρ : X → ι → 𝕜}
    (hρ : Measurable ρ) (e : ∀ᵐ x ∂m, Φ (fun i => f i x) = ‖h x‖ₑ ^ r * Φ (ρ x)) :
    ∫⁻ x, Φ (fun i => f i x) ∂m = ∫⁻ v, Φ v ∂(weigh m r h).map ρ := by
  have m2 : Measurable fun x => ‖h x‖ₑ ^ r := (measurable_coe h).enorm.pow_const r
  refine Eq.trans ?_ (lintegral_map hΦ hρ).symm
  refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul m m2 (hΦ.comp hρ)).symm
  exact lintegral_congr_ae e

theorem homogeneous_ratio {Φ : (ι → 𝕜) → ℝ≥0∞}
    (hhom : ∀ s : 𝕜, s ≠ 0 → ∀ v, Φ (fun i => s * v i) = ‖s‖ₑ ^ r * Φ v) {b : 𝕜} (hb : b ≠ 0)
    (a : ι → 𝕜) : Φ a = ‖b‖ₑ ^ r * Φ (fun i => a i / b) := by
  rw [← hhom b hb]
  exact congrArg Φ (funext fun i => (mul_div_eq_self hb).symm)

/-- A sigma-finite measure space carries a function in `L ^ r` without zeros. -/
theorem exists_ae_ne_zero [SigmaFinite m] (hr : 0 < r) :
    ∃ h : Lp 𝕜 (ENNReal.ofReal r) m, ∀ᵐ x ∂m, h x ≠ 0 := by
  obtain ⟨g, hg, hgm, hgi⟩ := exists_pos_lintegral_lt_of_sigmaFinite m one_ne_zero
  have h1 : Measurable fun x => (((g x : ℝ) ^ r⁻¹ : ℝ) : 𝕜) :=
    RCLike.measurable_ofReal.comp (hgm.coe_nnreal_real.pow_const _)
  have h2 : ∀ x, ‖(((g x : ℝ) ^ r⁻¹ : ℝ) : 𝕜)‖ₑ ^ r = g x := fun x => by
    have h0 : 0 ≤ (g x : ℝ) := NNReal.coe_nonneg (g x)
    have h3 : 0 ≤ (g x : ℝ) ^ r⁻¹ := Real.rpow_nonneg h0 _
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg h3,
      ENNReal.ofReal_rpow_of_nonneg h3 hr.le, Real.rpow_inv_rpow h0 hr.ne',
      ENNReal.ofReal_coe_nnreal]
  have h4 : MemLp (fun x => (((g x : ℝ) ^ r⁻¹ : ℝ) : 𝕜)) (ENNReal.ofReal r) m := by
    refine ⟨h1.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ofReal_ne_zero' hr) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr.le, lintegral_congr h2]
    exact hgi.trans ENNReal.one_lt_top
  refine ⟨h4.toLp _, ?_⟩
  filter_upwards [h4.coeFn_toLp] with x hx
  rw [hx]
  exact RCLike.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (NNReal.coe_pos.2 (hg x)) _).ne'

/-- **Integrals of homogeneous functions of several functions do not change under isometries.** -/
theorem lintegral_homogeneous_map [SigmaFinite m] (hr : 0 < r) (h2 : r ≠ 2)
    (π : Lp 𝕜 (ENNReal.ofReal r) m ≃ₗᵢ[ℝ] Lp 𝕜 (ENNReal.ofReal r) m) {Φ : (ι → 𝕜) → ℝ≥0∞}
    (hΦ : Measurable Φ) (hhom : ∀ s : 𝕜, s ≠ 0 → ∀ v, Φ (fun i => s * v i) = ‖s‖ₑ ^ r * Φ v)
    (hconj : ∀ v, Φ (fun i => conj (v i)) = Φ v) (f : ι → Lp 𝕜 (ENNReal.ofReal r) m) :
    ∫⁻ x, Φ (fun i => π (f i) x) ∂m = ∫⁻ x, Φ (fun i => f i x) ∂m := by
  obtain ⟨h, hh⟩ := exists_ae_ne_zero (𝕜 := 𝕜) (m := m) hr
  have h3 : ∀ (a b : 𝕜) (v : ι → 𝕜), Φ (fun i => twist a b (v i)) = Φ v := fun a b v => by
    by_cases hb : b = RCLike.I * a
    · exact congrArg Φ (funext fun i => by rw [twist, ite_eq_left hb])
    · have e : (fun i => twist a b (v i)) = fun i => conj (v i) :=
        funext fun i => by rw [twist, ite_eq_right hb]
      rw [e]
      exact hconj v
  have e1 := lintegral_eq_lintegral_weigh hΦ h f (measurable_ratio f h)
    (hh.mono fun x hx => homogeneous_ratio hhom hx fun i => f i x)
  have e2 := lintegral_eq_lintegral_weigh hΦ (π h) (fun i => π (f i))
    (measurable_ratio' (fun i => π (f i)) (π h) (π ((RCLike.I : 𝕜) • h)))
    ((ae_ne_zero_map hr h2 π hh).mono fun x hx =>
      (homogeneous_ratio hhom hx fun i => π (f i) x).trans (congrArg (fun t => ‖π h x‖ₑ ^ r * t)
        (h3 (π h x) (π ((RCLike.I : 𝕜) • h) x) fun i => π (f i) x / π h x).symm))
  exact e2.trans ((congrArg (fun μ => ∫⁻ v, Φ v ∂μ) (map_ratio hr h2 π hh f).symm).trans e1.symm)

end HyperbolicLatticeCouplings.Lib.Taut.Isometries
