/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Covering.Punctured
public import LochNessFiniteQuotients.SurfaceGroup.Horoball

/-!
# The loop around the point `(0, 0)`

A homeomorphism of the surface that fixes the point `(0, 0)` carries a small loop around the point
to such a loop. So it has a lift to the half-plane whose automorphism of `surfaceGroup` maps `loop`
to `loop` or to `loop⁻¹` (`exists_lift_loop`).

The punctured neighbourhoods of the point come from the horoball at the cusp `0`:

* `exists_nhds_horoball`: every point near `(0, 0)`, except `(0, 0)`, is the image of a point of the
  horoball.
* `exists_preconnected`: over every neighbourhood of `(0, 0)` there is a connected set that contains
  a point `z` and `loop • z`.

A lift carries such a connected set into one translate of the horoball, and only the powers of
`loop` carry a point of the horoball to a point of the horoball. So the image of `loop` is conjugate
to a power of `loop` (`exists_conj_loop`). The same holds for the inverse, and some homomorphism to
the integers maps `loop` to `2` (`exists_hom_loop`). So the exponent is `1` or `-1`.
-/

@[expose] public section

set_option autoImplicit false

open Topology
open scoped UpperHalfPlane

noncomputable section

namespace LochNessFiniteQuotients.HalfPlane

open PingPong

/-! ### The covering map and the letters -/

theorem puncturedCover_letter (i : Letter) (z : Plane) :
    puncturedCover (letterMap i z) = sw (puncturedCover z) := by
  have h := isPiece.extend_map (pairOf (word_letter letters i)) z
  rw [onSurface_letter] at h
  exact h

theorem puncturedCover_of_mem (d : piece) : puncturedCover d.1 = pieceMap d :=
    isPiece.extend_of_mem d

theorem puncturedCover_smul (g : surfaceGroup) (z : Plane) :
    puncturedCover (g • z) = puncturedCover z := puncturedCover_eq_iff.2 ⟨g, rfl⟩

theorem sw_sw (x : PuncturedSurface) : sw (sw x) = x := Subtype.ext (swap_swap x.1)

theorem loop_smul (z : Plane) : loop • z = letterMap .par (letterMap .par z) := by
  change (letterMap .par * (letterMap .par * 1)) z = _
  rfl

/-- The powers of the loop preserve the horoball. -/
theorem loop_zpow_mem_horoball (i : ℤ) (z : Plane) : loop ^ i • z ∈ horoball ↔ z ∈ horoball := by
  have h := isMob_loop_zpow i
  have hM := den_pos h.det z.1.1 z.2
  have h1 := norm_aux h.det rfl hM.ne' (h.re z) (h.im z)
  have h2 := h.im z
  change 2 * (((loop.1 ^ i) z).1.1 ^ 2 + ((loop.1 ^ i) z).1.2 ^ 2) < ((loop.1 ^ i) z).1.2 ↔
    2 * (z.1.1 ^ 2 + z.1.2 ^ 2) < z.1.2
  generalize (-8 * (i : ℝ) * z.1.1 + 1) ^ 2 + (-8 * (i : ℝ) * z.1.2) ^ 2 = M at hM h1 h2
  constructor
  · intro h3
    have h4 := mul_lt_mul_of_pos_right h3 hM
    linarith
  · intro h3
    by_contra h4
    have h5 := mul_le_mul_of_nonneg_right (not_lt.1 h4) hM.le
    linarith

/-! ### Points of `piece` near the cusp -/

/-- The map `lift` in coordinates. It is defined and continuous at the cusp too. -/
def coeLift (q : ℝ × ℝ) : ℂ :=
  ((q.1 + 1 / 2 : ℝ) : ℂ) + ((√(q.2 ^ 2 + extra q.1) : ℝ) : ℂ) * Complex.I

theorem continuous_coeLift : Continuous coeLift := by
  change Continuous fun q : ℝ × ℝ =>
    ((q.1 + 1 / 2 : ℝ) : ℂ) + ((√(q.2 ^ 2 + extra q.1) : ℝ) : ℂ) * Complex.I
  exact (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).add
    ((Complex.continuous_ofReal.comp
      ((continuous_snd.pow 2).add
      (continuous_extra.comp continuous_fst)).sqrt).mul continuous_const)

theorem coe_lift (z : Plane) : ((lift z : ℍ) : ℂ) = coeLift z.1 := Complex.mk_eq_add_mul_I _ _

/-- The top of the half circle with the number `0`. -/
def top : Dom := ⟨⟨⟨1 / 2, 1 / 2⟩, one_half_pos⟩, mem_dom_of_strip (n := 0)
  (by
    change ((0 : ℤ) : ℝ) ≤ 1 / 2
    norm_num)
  (by
    change (1 / 2 : ℝ) ≤ ((0 : ℤ) : ℝ) + 1
    norm_num)
  (by
    change 1 / 4 ≤ ((1 : ℝ) / 2 - (((0 : ℤ) : ℝ) + 1 / 2)) ^ 2 + (1 / 2) ^ 2
    norm_num)⟩

theorem base_top : base top = basePoint := base_eq_basePoint rfl rfl

theorem coeLift_zero : coeLift (0, 0) = ((top.1 : ℍ) : ℂ) := by
  have h1 : extra 0 = 1 / 4 := by
    rw [extra_of_ge (u := 0) (by rw [abs_zero]; norm_num), abs_zero]
    norm_num
  refine (Complex.mk_eq_add_mul_I _ _).symm.trans (Complex.ext ?_ ?_)
  · change (0 : ℝ) + 1 / 2 = 1 / 2
    norm_num
  · change √((0 : ℝ) ^ 2 + extra 0) = 1 / 2
    rw [h1, show (0 : ℝ) ^ 2 + 1 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The points of `piece` near the cusp go to points near `(0, 0)`. -/
theorem exists_small {N : Set Surface} (hN : N ∈ 𝓝 basePoint) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : piece, |d.1.1.1| < ε → |d.1.1.2| < ε → (pieceMap d).1 ∈ N := by
  have e1 : IsEmbedding fun z : Dom => ((z.1 : ℍ) : ℂ) :=
    UpperHalfPlane.isEmbedding_coe.comp IsEmbedding.subtypeVal
  have h1 : base ⁻¹' N ∈ 𝓝 top :=
    continuous_base.continuousAt.preimage_mem_nhds (by rw [base_top]; exact hN)
  rw [e1.toIsInducing.nhds_eq_comap, Filter.mem_comap] at h1
  obtain ⟨V, hV, hVN⟩ := h1
  have h2 : coeLift ⁻¹' V ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    continuous_coeLift.continuousAt.preimage_mem_nhds (by rw [coeLift_zero]; exact hV)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨ε, hε, fun d hu hv => ?_⟩
  have h3 : dist d.1.1 ((0, 0) : ℝ × ℝ) < ε := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]
      change |d.1.1.1 - 0| < ε
      rw [sub_zero]
      exact hu
    · rw [Real.dist_eq]
      change |d.1.1.2 - 0| < ε
      rw [sub_zero]
      exact hv
  have h4 : coeLift d.1.1 ∈ V := hb h3
  rw [← coe_lift] at h4
  have h5 : toDom d ∈ (fun z : Dom => ((z.1 : ℍ) : ℂ)) ⁻¹' V := h4
  exact hVN h5

/-! ### A connected set around the cusp -/

/-- The point `-1 / (s + i Y)`. For fixed `Y` these points form a horocycle at the cusp `0`. -/
def arcPt {Y : ℝ} (hY : 0 < Y) (s : ℝ) : Plane :=
  ⟨(-s / (s ^ 2 + Y ^ 2), Y / (s ^ 2 + Y ^ 2)),
    div_pos hY (add_pos_of_nonneg_of_pos (sq_nonneg s) (pow_pos hY 2))⟩

theorem continuous_arcPt {Y : ℝ} (hY : 0 < Y) : Continuous (arcPt hY) := by
  have h : ∀ s : ℝ, s ^ 2 + Y ^ 2 ≠ 0 := fun s =>
    (add_pos_of_nonneg_of_pos (sq_nonneg s) (pow_pos hY 2)).ne'
  have h1 : Continuous fun s : ℝ => s ^ 2 + Y ^ 2 := (continuous_id.pow 2).add continuous_const
  exact Continuous.subtype_mk
    (f := fun s : ℝ => ((-s / (s ^ 2 + Y ^ 2), Y / (s ^ 2 + Y ^ 2)) : ℝ × ℝ))
    ((continuous_id.neg.div h1 h).prodMk (continuous_const.div h1 h)) fun s => (arcPt hY s).2

theorem arcPt_spec {Y : ℝ} (hY : 0 < Y) (s : ℝ) : ∃ q : ℝ, 0 < q ∧ q * (s ^ 2 + Y ^ 2) = 1 ∧
    (arcPt hY s).1.1 = -s * q ∧ (arcPt hY s).1.2 = Y * q := by
  have h : 0 < s ^ 2 + Y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (pow_pos hY 2)
  refine ⟨(s ^ 2 + Y ^ 2)⁻¹, inv_pos.2 h, inv_mul_cancel₀ h.ne', ?_, ?_⟩
  · change -s / (s ^ 2 + Y ^ 2) = -s * (s ^ 2 + Y ^ 2)⁻¹
    exact div_eq_mul_inv _ _
  · change Y / (s ^ 2 + Y ^ 2) = Y * (s ^ 2 + Y ^ 2)⁻¹
    exact div_eq_mul_inv _ _

theorem arcPt_mem_piece {Y : ℝ} (hY : 0 < Y) (hY2 : 2 ≤ Y) {s : ℝ} (h1 : -2 ≤ s) (h2 : s ≤ 2) :
    arcPt hY s ∈ piece := by
  obtain ⟨q, q0, q1, eu, ev⟩ := arcPt_spec hY s
  have q2 : q ≤ 1 / 4 := by
    have h3 : 4 ≤ s ^ 2 + Y ^ 2 := by nlinarith [sq_nonneg s]
    have h4 := mul_le_mul_of_nonneg_left h3 q0.le
    linarith
  have hq : (arcPt hY s).1.1 ^ 2 + (arcPt hY s).1.2 ^ 2 = q := by
    rw [eu, ev]
    linear_combination q * q1
  have k1 : 0 ≤ q * (2 - s) := mul_nonneg q0.le (by linarith)
  have k2 : 0 ≤ q * (2 + s) := mul_nonneg q0.le (by linarith)
  intro i
  cases i with
  | turn j hj =>
    change 0 ≤ ((arcPt hY s).1.1 - ((j : ℝ) - 1 / 2)) * ((arcPt hY s).1.1 - (j + 1 / 2)) +
      (arcPt hY s).1.2 ^ 2
    have b1 : (arcPt hY s).1.1 ≤ 1 / 2 := by
      rw [eu]
      linarith
    have b2 : -(1 / 2) ≤ (arcPt hY s).1.1 := by
      rw [eu]
      linarith
    have b3 := sq_nonneg (arcPt hY s).1.2
    rcases lt_or_gt_of_ne hj with h3 | h3
    · have h4 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have h5 := mul_nonneg (by linarith : 0 ≤ (arcPt hY s).1.1 - ((j : ℝ) - 1 / 2))
        (by linarith : 0 ≤ (arcPt hY s).1.1 - ((j : ℝ) + 1 / 2))
      linarith
    · have h4 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have h5 := mul_nonneg (by linarith : 0 ≤ (j : ℝ) - 1 / 2 - (arcPt hY s).1.1)
        (by linarith : 0 ≤ (j : ℝ) + 1 / 2 - (arcPt hY s).1.1)
      linarith
  | par =>
    change 0 ≤ ((arcPt hY s).1.1 - -1 / 2) * ((arcPt hY s).1.1 - 0) + (arcPt hY s).1.2 ^ 2
    linarith
  | parInv =>
    change 0 ≤ ((arcPt hY s).1.1 - 0) * ((arcPt hY s).1.1 - 1 / 2) + (arcPt hY s).1.2 ^ 2
    linarith

/-- The parabolic letter carries the end `s = -2` of the arc to the end `s = 2`. -/
theorem par_arcPt {Y : ℝ} (hY : 0 < Y) : letterMap .par (arcPt hY (-2)) = arcPt hY 2 := by
  obtain ⟨q, -, q1, eu, ev⟩ := arcPt_spec hY (-2)
  have h : side Letter.par.inv.lo Letter.par.inv.hi (arcPt hY (-2)) = 0 := by
    change ((arcPt hY (-2)).1.1 - 0) * ((arcPt hY (-2)).1.1 - 1 / 2) + (arcPt hY (-2)).1.2 ^ 2 = 0
    rw [eu, ev]
    linear_combination q * q1
  obtain ⟨h1, h2⟩ := letter_reflect h
  refine Subtype.ext (Prod.ext (h1.trans ?_) (h2.trans ?_))
  · change 2 * ((0 : ℤ) : ℝ) - -(-2) / ((-2) ^ 2 + Y ^ 2) = -2 / (2 ^ 2 + Y ^ 2)
    rw [Int.cast_zero, neg_sq]
    ring
  · change Y / ((-2) ^ 2 + Y ^ 2) = Y / (2 ^ 2 + Y ^ 2)
    rw [neg_sq]

/-- Over every neighbourhood of `(0, 0)` there is a connected set with a point `z` and `loop • z`.
-/
theorem exists_preconnected {N : Set Surface} (hN : N ∈ 𝓝 basePoint) :
    ∃ (J : Set Plane) (z : Plane), IsPreconnected J ∧ z ∈ J ∧ loop • z ∈ J ∧
      ∀ w ∈ J, (puncturedCover w).1 ∈ N := by
  have hN' : N ∩ swap ⁻¹' N ∈ 𝓝 basePoint := Filter.inter_mem hN
    (continuous_swap.continuousAt.preimage_mem_nhds (by rw [swap_basePoint]; exact hN))
  obtain ⟨ε, hε, h⟩ := exists_small hN'
  obtain ⟨Y, hYε, hY2⟩ : ∃ Y : ℝ, 1 < Y * ε ∧ 2 ≤ Y := by
    refine ⟨2 + ε⁻¹, ?_, by linarith [inv_pos.2 hε]⟩
    rw [add_mul, inv_mul_cancel₀ hε.ne']
    linarith
  have hY : 0 < Y := by linarith
  -- the arc
  have hA : ∀ s : ℝ, -2 ≤ s → s ≤ 2 →
      (puncturedCover (arcPt hY s)).1 ∈ N ∩ swap ⁻¹' N := by
    intro s h1 h2
    obtain ⟨q, q0, q1, eu, ev⟩ := arcPt_spec hY s
    have b1 : Y * q < ε := by
      have h3 : q * Y ^ 2 ≤ 1 := by
        have h4 := mul_nonneg q0.le (sq_nonneg s)
        linarith
      by_contra h4
      have h5 := mul_le_mul_of_nonneg_left (not_lt.1 h4) hY.le
      linarith
    have b2 : 0 < Y * q := mul_pos hY q0
    have k1 : 0 ≤ q * (Y - s) := mul_nonneg q0.le (by linarith)
    have k2 : 0 ≤ q * (Y + s) := mul_nonneg q0.le (by linarith)
    have h3 := h ⟨arcPt hY s, arcPt_mem_piece hY hY2 h1 h2⟩
      (by
        change |(arcPt hY s).1.1| < ε
        rw [eu, abs_lt]
        constructor <;> linarith)
      (by
        change |(arcPt hY s).1.2| < ε
        rw [ev, abs_of_pos b2]
        exact b1)
    rw [← puncturedCover_of_mem] at h3
    exact h3
  let A : Set Plane := arcPt hY '' Set.Icc (-2) 2
  have hAc : IsPreconnected A := isPreconnected_Icc.image _ (continuous_arcPt hY).continuousOn
  have hl : arcPt hY (-2) ∈ A := ⟨-2, ⟨le_refl _, by norm_num⟩, rfl⟩
  have hr : arcPt hY 2 ∈ A := ⟨2, ⟨by norm_num, le_refl _⟩, rfl⟩
  refine ⟨A ∪ letterMap .par '' A, arcPt hY (-2), ?_, Or.inl hl, Or.inr ⟨arcPt hY 2, hr, ?_⟩, ?_⟩
  · exact IsPreconnected.union (arcPt hY 2) hr ⟨arcPt hY (-2), hl, par_arcPt hY⟩ hAc
      (hAc.image _ (letterMap .par).continuous.continuousOn)
  · rw [loop_smul, par_arcPt]
  · rintro w (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · exact (hA s hs.1 hs.2).1
    · rw [puncturedCover_letter]
      exact (hA s hs.1 hs.2).2

/-! ### The neighbourhoods of the point come from the horoball -/

/-- A point of `piece` near the cusp lies in the horoball. -/
theorem mem_horoball_of_small {d : Plane} (hd : d ∈ piece) (h : d.1.1 ^ 2 + d.1.2 ^ 2 < 1 / 8) :
    d ∈ horoball := by
  have h1 : 0 ≤ (d.1.1 - -1 / 2) * (d.1.1 - 0) + d.1.2 ^ 2 := hd .par
  have h2 : 0 ≤ (d.1.1 - 0) * (d.1.1 - 1 / 2) + d.1.2 ^ 2 := hd .parInv
  have hv : 0 < d.1.2 := d.2
  have hv2 : 0 < d.1.2 ^ 2 := pow_pos hv 2
  change 2 * (d.1.1 ^ 2 + d.1.2 ^ 2) < d.1.2
  obtain ⟨q, hq⟩ : ∃ q, q = d.1.1 ^ 2 + d.1.2 ^ 2 := ⟨_, rfl⟩
  rw [← hq] at h ⊢
  have q0 : 0 < q := by linarith [sq_nonneg d.1.1]
  by_contra h3
  have h4 := mul_nonneg (by linarith : 0 ≤ 2 * q - d.1.1) (by linarith : 0 ≤ 2 * q + d.1.1)
  have h5 := mul_nonneg (by linarith : 0 ≤ 2 * q - d.1.2) (by linarith : 0 ≤ 2 * q + d.1.2)
  have h6 := mul_pos q0 (by linarith : 0 < 1 - 8 * q)
  linarith

/-- Every point near `(0, 0)`, except `(0, 0)`, is the image of a point of the horoball. -/
theorem exists_nhds_horoball : ∃ N ∈ 𝓝 basePoint, ∀ x : PuncturedSurface, x.1 ∈ N →
    ∃ z ∈ horoball, puncturedCover z = x := by
  -- the square of the distance from the cusp, as a function on `Dom`
  let r : Dom → ℝ := fun z => (z.1.re - 1 / 2) ^ 2 + z.1.im ^ 2 - extra (z.1.re - 1 / 2)
  have hre : Continuous fun z : Dom => z.1.re - 1 / 2 :=
    (UpperHalfPlane.continuous_re.comp continuous_subtypeVal).sub continuous_const
  have hr : Continuous r := ((hre.pow 2).add
    ((UpperHalfPlane.continuous_im.comp continuous_subtypeVal).pow 2)).sub
      (continuous_extra.comp hre)
  let O : Set Surface := (base '' {z | 1 / 8 ≤ r z})ᶜ
  have hC : IsClosed (base '' {z | 1 / 8 ≤ r z}) :=
    isProperMap_base.isClosedMap _ (isClosed_le continuous_const hr)
  have hp : basePoint ∈ O := by
    rintro ⟨z, hz, h⟩
    obtain ⟨h1, h2⟩ := of_base_eq_basePoint h
    have h3 : 1 / 8 ≤ (z.1.re - 1 / 2) ^ 2 + z.1.im ^ 2 - extra (z.1.re - 1 / 2) := hz
    have h4 := extra_ge (z.1.re - 1 / 2)
    rw [h1, sub_self, abs_zero] at h4
    rw [h1, h2, sub_self] at h3
    linarith
  have hO : O ∈ 𝓝 basePoint := hC.isOpen_compl.mem_nhds hp
  have hO' : swap ⁻¹' O ∈ 𝓝 basePoint :=
    continuous_swap.continuousAt.preimage_mem_nhds (by rw [swap_basePoint]; exact hO)
  refine ⟨O ∩ swap ⁻¹' O, Filter.inter_mem hO hO', fun x hx => ?_⟩
  have key : ∀ d : piece, base (toDom d) ∈ O → d.1 ∈ horoball := by
    intro d hd
    have hd' : ¬ ∃ z : Dom, 1 / 8 ≤ r z ∧ base z = base (toDom d) := hd
    refine mem_horoball_of_small d.2 (not_le.1 fun h1 => hd' ⟨toDom d, ?_, rfl⟩)
    change 1 / 8 ≤ ((lift d.1).re - 1 / 2) ^ 2 + (lift d.1).im ^ 2 - extra ((lift d.1).re - 1 / 2)
    rw [lift_im_sq, lift_re, add_sub_cancel_right]
    linarith
  obtain ⟨d, hd | hd⟩ := exists_pieceMap x
  · have h1 : base (toDom d) = x.1 := congrArg Subtype.val hd
    exact ⟨d.1, key d (by rw [h1]; exact hx.1), (puncturedCover_of_mem d).trans hd⟩
  · have h1 : base (toDom d) = swap x.1 := congrArg Subtype.val hd
    refine ⟨letterMap .par d.1, parabolic_mem_horoball (key d (by rw [h1]; exact hx.2)), ?_⟩
    rw [puncturedCover_letter, puncturedCover_of_mem, hd, sw_sw]

/-! ### The image of the loop -/

/-- The automorphism of a lift maps `loop` to a conjugate of a power of `loop`. -/
theorem exists_conj_loop {h : Surface ≃ₜ Surface} (hp : h basePoint = basePoint)
    {k : Plane ≃ₜ Plane}
    {φ : surfaceGroup ≃* surfaceGroup} (hk : ∀ z, (puncturedCover (k z)).1 = h (puncturedCover z).1)
    (hφ : ∀ (g : surfaceGroup) z, k (g • z) = φ g • k z) :
    ∃ (g : surfaceGroup) (i : ℤ), g * φ loop * g⁻¹ = loop ^ i := by
  obtain ⟨N, hN, hH⟩ := exists_nhds_horoball
  obtain ⟨J, z₀, hJ, h0, h1, hJN⟩ := exists_preconnected (N := h ⁻¹' N)
    (h.continuous.continuousAt.preimage_mem_nhds (by rw [hp]; exact hN))
  -- every point of the image of `J` lies in a translate of the horoball
  have hcov : ∀ z ∈ J, ∃ g : surfaceGroup, g • k z ∈ horoball := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hH (puncturedCover (k z)) (by rw [hk]; exact hJN z hz)
    obtain ⟨g, hg⟩ := puncturedCover_eq_iff.1 e
    have hg' : g • k z = w := hg
    exact ⟨g, by rw [hg']; exact hw⟩
  obtain ⟨g, hg⟩ := hcov z₀ h0
  let U : Set Plane := {z | g • z ∈ horoball}
  let V : Set Plane := ⋃ (g' : surfaceGroup) (_ : g' * g⁻¹ ∉ Subgroup.zpowers loop),
    {z | g' • z ∈ horoball}
  have hU : IsOpen U := isOpen_horoball.preimage (continuous_const_smul g)
  have hV : IsOpen V := isOpen_iUnion fun g' => isOpen_iUnion fun _ =>
    isOpen_horoball.preimage (continuous_const_smul g')
  have hUV : Disjoint U V := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨g', h2, h3⟩ := Set.mem_iUnion₂.1 hz'
    refine h2 (mem_zpowers_loop (z := g • z) hz ?_)
    rw [mul_smul, inv_smul_smul]
    exact h3
  have hsub : k '' J ⊆ U ∪ V := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g', h2⟩ := hcov z hz
    by_cases h3 : g' * g⁻¹ ∈ Subgroup.zpowers loop
    · left
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h3
      refine (loop_zpow_mem_horoball i (g • k z)).1 ?_
      rw [hi, mul_smul, inv_smul_smul]
      exact h2
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨g', h3, h2⟩)
  have hkJ : k '' J ⊆ U := (hJ.image k k.continuous.continuousOn).subset_left_of_subset_union
    hU hV hUV hsub ⟨k z₀, ⟨z₀, h0, rfl⟩, hg⟩
  have h2 : g • k (loop • z₀) ∈ horoball := hkJ ⟨loop • z₀, h1, rfl⟩
  rw [hφ] at h2
  have h3 : (g * φ loop * g⁻¹) • g • k z₀ ∈ horoball := by
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact h2
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_loop hg h3)
  exact ⟨g, i, hi.symm⟩

/-- The parabolic letters count, with their signs. -/
def parCount : Letter → Multiplicative ℤ
  | .turn _ _ => 1
  | .par => Multiplicative.ofAdd 1
  | .parInv => (Multiplicative.ofAdd 1)⁻¹

theorem parCount_inv (i : Letter) : parCount i.inv = (parCount i)⁻¹ := by
  cases i with
  | turn j h => exact inv_one.symm
  | par => rfl
  | parInv => exact (inv_inv _).symm

theorem exists_hom_loop : ∃ χ : surfaceGroup →* Multiplicative ℤ,
    χ loop = Multiplicative.ofAdd 2 := by
  obtain ⟨χ, hχ⟩ := exists_surfaceHom parCount parCount_inv
  refine ⟨χ, (hχ [.par, .par] ⟨1, rfl⟩).trans ?_⟩
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

/-- **The loop around the point.** A homeomorphism of the surface that fixes the point `(0, 0)` has
a lift whose automorphism of `surfaceGroup` maps `loop` to `loop` or to `loop⁻¹`. -/
theorem exists_lift_loop (h : Surface ≃ₜ Surface) (hp : h basePoint = basePoint) :
    ∃ (k : Plane ≃ₜ Plane) (φ : surfaceGroup ≃* surfaceGroup),
      (∀ z, (puncturedCover (k z)).1 = h (puncturedCover z).1) ∧
      (∀ (g : surfaceGroup) z, k (g • z) = φ g • k z) ∧ (φ loop = loop ∨ φ loop = loop⁻¹) := by
  obtain ⟨k, hk, φ, hφ⟩ := exists_lift_punctured h hp
  obtain ⟨g, i, hi⟩ := exists_conj_loop hp hk hφ
  -- the same for the inverse
  have hp' : h.symm basePoint = basePoint :=
    (congrArg h.symm hp).symm.trans (h.symm_apply_apply basePoint)
  have hk' : ∀ z, (puncturedCover (k.symm z)).1 = h.symm (puncturedCover z).1 := by
    intro z
    apply h.injective
    rw [← hk, k.apply_symm_apply, h.apply_symm_apply]
  have hφ' : ∀ (g : surfaceGroup) z, k.symm (g • z) = φ.symm g • k.symm z := by
    intro g z
    apply k.injective
    rw [hφ (φ.symm g) (k.symm z), φ.apply_symm_apply, k.apply_symm_apply, k.apply_symm_apply]
  obtain ⟨g', j, hj⟩ := exists_conj_loop hp' hk' hφ'
  -- compare the powers in an abelian quotient
  obtain ⟨χ, hχ⟩ := exists_hom_loop
  have e1 : χ (φ loop) = χ loop ^ i := by
    have e := congrArg χ hi
    simp only [map_mul, map_inv, map_zpow, mul_inv_cancel_comm] at e
    exact e
  have e2 : χ loop = χ (φ loop) ^ j := by
    have e : χ (φ (g' * φ.symm loop * g'⁻¹)) = χ (φ (loop ^ j)) := congrArg (fun x => χ (φ x)) hj
    simp only [map_mul, map_inv, map_zpow, MulEquiv.apply_symm_apply, mul_inv_cancel_comm] at e
    exact e
  have e3 : i * j = 1 := by
    rw [e1, ← zpow_mul, hχ] at e2
    have e := congrArg Multiplicative.toAdd e2
    rw [Int.toAdd_zpow, toAdd_ofAdd] at e
    linarith
  refine ⟨g.1 * k, φ.trans (MulAut.conj g), fun z => ?_, fun x z => ?_, ?_⟩
  · change (puncturedCover (g • k z)).1 = _
    rw [puncturedCover_smul, hk]
  · change g • k (x • z) = (g * φ x * g⁻¹) • g • k z
    rw [hφ, mul_smul, mul_smul, inv_smul_smul]
  · change g * φ loop * g⁻¹ = loop ∨ g * φ loop * g⁻¹ = loop⁻¹
    rw [hi]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e3 with h1 | h1
    · left
      rw [h1, zpow_one]
    · right
      rw [h1, zpow_neg_one]

end LochNessFiniteQuotients.HalfPlane

end
