/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import AsphericalHopfQuestion.Soft
public import AsphericalHopfQuestion.Aspherical.Slide
public import AsphericalHopfQuestion.Aspherical.WCover

/-!
# Near a flat subcomplex, `W` is the zero set of a linear function

`W` is a fibre of a map from `Theta` to the circle.  Let `V₁` be a set of vertices such that the
integers of all edges in `V₁` are zero.  Then the copy of the complex of `V₁` lies in `W`.  Let `φ` be a
linear function on the space of the fan with opposite values `c y > 0` and `- c y` on the two rays of
each pair in `V₁`.  Then `φ` is zero on this copy too.

Both the map to the circle and `φ` grow along the flow of `Theta`, as long as all numbers `om y` stay
in the right half plane and no pair outside of `V₁` turns.  So the lemma on sliding applies (`Sphere.exists_slide_W`): near the copy of
the complex, `W` is homeomorphic to the part of `Theta` where `φ` is zero, and the copy does not move.
-/

@[expose] public section

-- Several terms are compared after unfolding definitions in their types.
set_option backward.isDefEq.respectTransparency.types false

namespace AsphericalHopfQuestion.Aspherical

open Set Topology

noncomputable section

/-! ## 1. Turning in the right half plane -/

theorem turn_im (t : ℝ) : (Sphere.turn t).im = Real.sin (2 * Real.pi * t) := by
  have h : Sphere.turn t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    simp only [Sphere.turn, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h, Complex.exp_ofReal_mul_I_im]

theorem turn_im_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 2) : 0 < (Sphere.turn t).im := by
  rw [turn_im]
  have h2 := mul_lt_mul_of_pos_left h1 Real.two_pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos h0) (by linarith)

theorem cross_lt {u z : ℂ} (hu : 0 < u.im) (hz : 0 < z.re) :
    z.im * (u * z).re < (u * z).im * z.re := by
  have h1 : (u * z).im * z.re - z.im * (u * z).re = u.im * (z.re ^ 2 + z.im ^ 2) := by
    rw [Complex.mul_re, Complex.mul_im]
    ring
  have h2 : 0 < u.im * (z.re ^ 2 + z.im ^ 2) :=
    mul_pos hu (add_pos_of_pos_of_nonneg (pow_pos hz 2) (sq_nonneg _))
  linarith

/-- The slope grows. -/
theorem slope_lt {u z : ℂ} (hu : 0 < u.im) (hz : 0 < z.re) (hw : 0 < (u * z).re) :
    z.im / z.re < (u * z).im / (u * z).re :=
  (div_lt_div_iff₀ hz hw).2 (cross_lt hu hz)

theorem lt_of_cross {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : a * a + b * b = a' * a' + b' * b') (hc : b * a' < b' * a) : b < b' := by
  by_contra h1
  have h2 : b' ≤ b := not_lt.1 h1
  have h3 : b' * a ≤ b * a := mul_le_mul_of_nonneg_right h2 ha.le
  rcases le_total 0 b with h4 | h4
  · have h5 : a' < a := by
      by_contra h5
      have h6 : b * a ≤ b * a' := mul_le_mul_of_nonneg_left (not_lt.1 h5) h4
      linarith
    have h6 : 0 < b' := by
      by_contra h6
      have h7 : b' * a ≤ 0 * a := mul_le_mul_of_nonneg_right (not_lt.1 h6) ha.le
      have h8 : 0 ≤ b * a' := mul_nonneg h4 ha'.le
      linarith
    have h7 := mul_self_le_mul_self h6.le h2
    have h8 := mul_self_lt_mul_self ha'.le h5
    linarith
  · have h5 : a < a' := by
      by_contra h5
      have h6 : b * a ≤ b * a' := mul_le_mul_of_nonpos_left (not_lt.1 h5) h4
      linarith
    have h6 := mul_self_le_mul_self (neg_nonneg.2 h4) (neg_le_neg h2)
    rw [neg_mul_neg, neg_mul_neg] at h6
    have h7 := mul_self_lt_mul_self ha.le h5
    linarith

/-- The imaginary part grows, if the number only turns. -/
theorem im_lt_of_turn {u z : ℂ} (hn : ‖u‖ = 1) (hu : 0 < u.im) (hz : 0 < z.re)
    (hw : 0 < (u * z).re) : z.im < (u * z).im := by
  refine lt_of_cross hz hw ?_ (cross_lt hu hz)
  rw [← Complex.normSq_apply, ← Complex.normSq_apply, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq u, hn, one_pow, one_mul]

namespace Sphere

variable {V I : Type} {G : SimpleGraph V} (S : Sphere G I) [Fintype V]

/-! ## 2. A linear function grows when the pairs turn -/

omit [Fintype V] in
theorem apply_toFan (φ : (I → ℝ) →ₗ[ℝ] ℝ) (x : S.U → ℝ) :
    φ (S.toFan x) = ∑ u, x u * φ (S.w u) := by
  unfold toFan
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]

variable {S} {V₁ : Set V} {φ : (I → ℝ) →ₗ[ℝ] ℝ} {c : V → ℝ}

/-- If only pairs in `V₁` turn, no imaginary part falls and one grows, then `φ` grows. -/
theorem apply_toFan_lt
    (hφ : ∀ y ∈ V₁, 0 < c y ∧ φ (S.w (S.ι (y, true))) = c y ∧ φ (S.w (S.ι (y, false))) = -c y)
    {a : V → ℝ} (ha : ∀ y ∉ V₁, a y = 0) {x : S.U → ℝ}
    (h1 : ∀ y ∈ V₁, (S.om y x).im ≤ (S.om y (S.rot a x)).im)
    (h2 : ∃ y ∈ V₁, (S.om y x).im < (S.om y (S.rot a x)).im) :
    φ (S.toFan x) < φ (S.toFan (S.rot a x)) := by
  have h0 : ∀ u ∉ range S.ι, S.rot a x u * φ (S.w u) - x u * φ (S.w u) = 0 := fun u hu ↦ by
    rw [S.rot_of_ne a x fun e he ↦ hu ⟨e, he⟩, sub_self]
  have h3 : ∑ e : V × Bool, (S.rot a x (S.ι e) * φ (S.w (S.ι e)) - x (S.ι e) * φ (S.w (S.ι e))) =
      ∑ u, (S.rot a x u * φ (S.w u) - x u * φ (S.w u)) :=
    Fintype.sum_of_injective S.ι S.ι.injective _ _ h0 fun _ ↦ rfl
  have h4 : ∀ y ∈ V₁, ∑ b, (S.rot a x (S.ι (y, b)) * φ (S.w (S.ι (y, b))) -
      x (S.ι (y, b)) * φ (S.w (S.ι (y, b)))) =
        c y * ((S.om y (S.rot a x)).im - (S.om y x).im) := fun y hy ↦ by
    rw [Fintype.sum_bool, (hφ y hy).2.1, (hφ y hy).2.2, om_im, om_im]
    ring
  rw [← sub_pos, S.apply_toFan, S.apply_toFan, ← Finset.sum_sub_distrib, ← h3,
    Fintype.sum_prod_type]
  refine Finset.sum_pos' (fun y _ ↦ ?_) ?_
  · by_cases hy : y ∈ V₁
    · rw [h4 y hy]
      exact mul_nonneg (hφ y hy).1.le (sub_nonneg.2 (h1 y hy))
    · refine (Finset.sum_eq_zero fun b _ ↦ ?_).ge
      rw [S.rot_of_zero x (ha y hy) b, sub_self]
  · obtain ⟨y, hy, h5⟩ := h2
    refine ⟨y, Finset.mem_univ y, ?_⟩
    rw [h4 y hy]
    exact mul_pos (hφ y hy).1 (sub_pos.2 h5)

variable (S)

theorem nwt_nonneg {x : S.U → ℝ} (hx : x ∈ S.Theta) (y : V) : 0 ≤ S.nwt y x :=
  div_nonneg (S.wt_nonneg y x) (S.sum_wt_pos hx).le

theorem nwt_le_one {x : S.U → ℝ} (hx : x ∈ S.Theta) (y : V) : S.nwt y x ≤ 1 :=
  (Finset.single_le_sum (f := fun z ↦ S.nwt z x) (fun z _ ↦ S.nwt_nonneg hx z)
    (Finset.mem_univ y)).trans_eq (S.sum_nwt hx)

theorem isFlow_flowT : IsFlow S.flowT where
  cont := by
    have h := S.actsOn_flow.cont
    rwa [univ_prod_univ, continuousOn_univ] at h
  zero x := S.actsOn_flow.zero x (mem_univ x)
  add s t x := S.actsOn_flow.add s t x (mem_univ x)

/-! ## 3. The neighbourhood in which both functions grow -/

variable {Γ : Type} [Group Γ] (γ : Voltage G Γ) (l : Γ →* Multiplicative ℤ) (V₁)

/-- All angles are small, and the pairs outside of `V₁` have no weight. -/
def chartZone : Set S.Theta :=
  {x | 0 < (S.phase γ l x).re ∧ (∀ y, 0 < (S.om y x.1).re) ∧ ∀ y ∉ V₁, 5 / 16 < ‖S.om y x.1‖}

theorem isOpen_chartZone : IsOpen (S.chartZone V₁ γ l) := by
  have e : S.chartZone V₁ γ l = {x : S.Theta | 0 < (S.phase γ l x).re} ∩
      ((⋂ y, {x : S.Theta | 0 < (S.om y x.1).re}) ∩
        ⋂ (y) (_ : y ∉ V₁), {x : S.Theta | 5 / 16 < ‖S.om y x.1‖}) := by
    ext x
    simp only [chartZone, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  have h1 : ∀ y, Continuous fun x : S.Theta ↦ S.om y x.1 := fun y ↦
    (S.om_continuous y).comp continuous_subtypeVal
  refine IsOpen.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (S.continuous_phase γ l))) (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun y ↦
      isOpen_lt continuous_const (Complex.continuous_re.comp (h1 y))
  · exact isOpen_iInter_of_finite fun y ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt continuous_const (h1 y).norm

theorem grows_phase : Grows S.flowT (S.chartZone V₁ γ l) (1 / 4)
    fun x ↦ (S.phase γ l x).im / (S.phase γ l x).re := by
  intro x hx s h0 h1 hs
  have h2 := S.phase_flowT γ l s x
  have h3 : 0 < (turn s * S.phase γ l x).re := by
    rw [← h2]
    exact hs.1
  change (S.phase γ l x).im / (S.phase γ l x).re <
    (S.phase γ l (S.flowT s x)).im / (S.phase γ l (S.flowT s x)).re
  rw [h2]
  exact slope_lt (turn_im_pos h0 (by linarith)) hx.1 h3

variable {V₁} in
theorem grows_linear
    (hφ : ∀ y ∈ V₁, 0 < c y ∧ φ (S.w (S.ι (y, true))) = c y ∧ φ (S.w (S.ι (y, false))) = -c y) :
    Grows S.flowT (S.chartZone V₁ γ l) (1 / 4) fun x ↦ φ (S.toFan x.1) := by
  intro x hx s h0 h1 hs
  have h2 : ∀ y, 0 < S.nwt y x.1 → (S.om y x.1).im < (S.om y (S.flow s x.1)).im := fun y hy ↦ by
    have h3 := S.om_flow s x.1 y
    have h4 : 0 < (turn (s * S.nwt y x.1) * S.om y x.1).re := by
      rw [← h3]
      exact hs.2.1 y
    have h5 := mul_le_mul_of_nonneg_left (S.nwt_le_one x.2 y) h0.le
    rw [h3]
    exact im_lt_of_turn (norm_turn _) (turn_im_pos (mul_pos h0 hy) (by linarith)) (hx.2.1 y) h4
  have h5 : ∀ y ∉ V₁, s * S.nwt y x.1 = 0 := fun y hy ↦ by
    by_contra h6
    exact absurd (S.om_lt_of_nwt (right_ne_zero_of_mul h6)) (not_lt.2 (hx.2.2 y hy).le)
  refine apply_toFan_lt hφ (a := fun y ↦ s * S.nwt y x.1) h5 (fun y _ ↦ ?_) ?_
  · rcases (S.nwt_nonneg x.2 y).eq_or_lt with h6 | h6
    · have h7 : S.om y (S.flow s x.1) = S.om y x.1 := by
        rw [S.om_flow, ← h6, mul_zero, turn_zero, one_mul]
      exact (congrArg Complex.im h7).ge
    · exact (h2 y h6).le
  · obtain ⟨y, hy⟩ := x.2.2.2
    have h6 : 0 < S.nwt y x.1 := by
      refine div_pos ?_ (S.sum_wt_pos x.2)
      unfold wt
      rw [hy]
      exact lt_max_of_lt_right (by norm_num)
    have h7 : y ∈ V₁ := by
      by_contra h7
      have h8 := hx.2.2 y h7
      rw [hy] at h8
      norm_num at h8
    exact ⟨y, h7, h2 y h6⟩

/-! ## 4. The slide -/

variable {V₁} in
/-- **Near the copy of a flat subcomplex, `W` is the part of `Theta` where a linear function is
zero.** -/
theorem exists_slide_W [Fintype I]
    (hl : ∀ y ∈ V₁, ∀ z ∈ V₁, G.Adj y z → γ.zeta l y z = 0)
    (hφ : ∀ y ∈ V₁, 0 < c y ∧ φ (S.w (S.ι (y, true))) = c y ∧ φ (S.w (S.ι (y, false))) = -c y)
    {K : Set S.Theta} (hK : IsCompact K) (hne : K.Nonempty)
    (hKl : ∀ x ∈ K, ∃ u : V → ℝ, x.1 = S.lam u ∧ (∀ w, 0 ≤ u w) ∧ ∀ w, u w ≠ 0 → w ∈ V₁)
    (hKφ : ∀ x ∈ K, φ (S.toFan x.1) = 0) :
    ∃ e : OpenPartialHomeomorph (S.W γ l) {x : S.U → ℝ | x ∈ S.Theta ∧ φ (S.toFan x) = 0},
      ∀ x ∈ K, ∃ (hA : x.1 ∈ S.W γ l) (hB : x.1 ∈ S.Theta ∧ φ (S.toFan x.1) = 0),
        (⟨x.1, hA⟩ : S.W γ l) ∈ e.source ∧ e ⟨x.1, hA⟩ = ⟨x.1, hB⟩ := by
  have hp : ∀ x ∈ K, S.phase γ l x = 1 := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3⟩ := hKl x hx
    exact S.phase_sub γ l h1 h2 h3 hl
  have hKN : K ⊆ S.chartZone V₁ γ l := fun x hx ↦ by
    obtain ⟨u, h1, h2, h3⟩ := hKl x hx
    refine ⟨?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hp x hx, Complex.one_re]
      exact one_pos
    · obtain ⟨r, hr, e⟩ := S.om_lam_pos h2 y
      rw [h1, e, Complex.ofReal_re]
      exact hr
    · have h4 : u y = 0 := not_not.1 fun h ↦ hy (h3 y h)
      rw [h1, S.om_lam_zero h4, norm_one]
      norm_num
  have cp := S.continuous_phase γ l
  have cf : ContinuousOn (fun x ↦ (S.phase γ l x).im / (S.phase γ l x).re) (S.chartZone V₁ γ l) :=
    (Complex.continuous_im.comp cp).continuousOn.div (Complex.continuous_re.comp cp).continuousOn
      fun x (hx : x ∈ S.chartZone V₁ γ l) ↦ hx.1.ne'
  have ct : Continuous S.toFan :=
    continuous_finsetSum _ fun v _ ↦ (continuous_apply v).smul continuous_const
  have cg : Continuous fun x : S.Theta ↦ φ (S.toFan x.1) :=
    φ.continuous_of_finiteDimensional.comp (ct.comp continuous_subtypeVal)
  have hA : ∀ x ∈ S.chartZone V₁ γ l,
      x.1 ∈ S.W γ l ↔ (S.phase γ l x).im / (S.phase γ l x).re = 0 := fun x hx ↦ by
    rw [S.mem_W_iff_phase γ l x]
    constructor
    · intro h
      rw [h, Complex.one_im, zero_div]
    · intro h
      have h1 : (S.phase γ l x).im = 0 := (div_eq_zero_iff.1 h).resolve_right hx.1.ne'
      have h2 : (S.phase γ l x).re * (S.phase γ l x).re +
          (S.phase γ l x).im * (S.phase γ l x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, S.norm_phase γ l x, one_pow]
      rw [h1, mul_zero, add_zero] at h2
      have h3 : (S.phase γ l x).re = 1 := (mul_self_eq_one_iff.1 h2).resolve_right fun h3 ↦ by
        have h4 : 0 < (S.phase γ l x).re := hx.1
        linarith
      exact Complex.ext (h3.trans Complex.one_re.symm) (h1.trans Complex.one_im.symm)
  obtain ⟨e, he⟩ := S.isFlow_flowT.exists_slide_sub (A := S.W γ l)
    (B := {x : S.U → ℝ | x ∈ S.Theta ∧ φ (S.toFan x) = 0}) hK hne (S.isOpen_chartZone V₁ γ l) hKN
    (by norm_num : (0 : ℝ) < 1 / 4) cf cg.continuousOn (S.grows_phase V₁ γ l)
    (S.grows_linear γ l hφ) (fun x hx ↦ hx.1) (fun x hx ↦ hx.1) hA
    (fun x _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩) (fun x hx ↦ (S.mem_W_iff_phase γ l x).2 (hp x hx))
    fun x hx ↦ ⟨x.2, hKφ x hx⟩
  exact ⟨e, fun x hx ↦ ⟨_, _, he x hx⟩⟩

end Sphere

end

end AsphericalHopfQuestion.Aspherical
