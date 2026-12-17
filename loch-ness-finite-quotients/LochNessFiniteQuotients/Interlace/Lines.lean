/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.Interlace.Parabolic
public import LochNessFiniteQuotients.Interlace.System
public import LochNessFiniteQuotients.SurfaceGroup.FreeAction
public import LochNessFiniteQuotients.SurfaceGroup.Hopf
public import LochNessFiniteQuotients.Twist.Ends

/-!
# A line crosses an element if and only if the axes of the matrices cross

Every element of `surfaceGroup` has an integral matrix (`mat`), after the shift by `1 / 2`, and this
matrix is unique up to sign (`rep_sign`). The matrices are a faithful representation up to sign
(`isRep_mat`).

`crosses_iff_cr`: let `l` be a line with the generator `w`, and let `g` have no power in common with
`w`. Then `l` crosses `g` if and only if `0 < det (W * G - G * W)` for the matrices `W` and `G`.

The line `l` is any lift of a simple closed curve, not a geodesic. But every chart of the plane in
which `w` is the shift by `(1, 0)` sees whether `l` crosses `g` (`Line.crosses_iff_chart`).

* If `w` is hyperbolic, there is a chart whose second coordinate is a multiple of `hgt W`
  (`exists_chart_hyp`), and `ends_iff_cross` applies.
* If `w` is parabolic, there is a chart whose second coordinate is `- log (k * hgt W)`
  (`exists_chart_par`). The number `k * hgt W` is positive on the whole plane, so along the orbit of
  `g` it is large at both ends, or it is constant. Hence `l` crosses no element.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace LochNessFiniteQuotients.Interlace

open Matrix Filter PingPong

local macro "fld" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ### The matrix of a map is unique up to sign -/

theorem mob_sign {γ : Plane ≃ₜ Plane} {a b c d a' b' c' d' : ℝ} (h : IsMob γ a b c d)
    (h' : IsMob γ a' b' c' d') :
    ∃ ε : ℝ, ε * ε = 1 ∧ a' = ε * a ∧ b' = ε * b ∧ c' = ε * c ∧ d' = ε * d := by
  have D : ∀ u v : ℝ, 0 < v →
      (c * u + d) ^ 2 + (c * v) ^ 2 = (c' * u + d') ^ 2 + (c' * v) ^ 2 := by
    intro u v hv
    exact mul_left_cancel₀ (γ ⟨(u, v), hv⟩).2.ne'
      ((h.im ⟨(u, v), hv⟩).trans (h'.im ⟨(u, v), hv⟩).symm)
  have N : ∀ u v : ℝ, 0 < v → (a * u + b) * (c * u + d) + a * c * v ^ 2 =
      (a' * u + b') * (c' * u + d') + a' * c' * v ^ 2 := by
    intro u v hv
    have h1 : (γ ⟨(u, v), hv⟩).1.1 * ((c * u + d) ^ 2 + (c * v) ^ 2) =
        (a * u + b) * (c * u + d) + a * c * v ^ 2 := h.re ⟨(u, v), hv⟩
    have h2 : (γ ⟨(u, v), hv⟩).1.1 * ((c' * u + d') ^ 2 + (c' * v) ^ 2) =
        (a' * u + b') * (c' * u + d') + a' * c' * v ^ 2 := h'.re ⟨(u, v), hv⟩
    rw [← h1, ← h2, D u v hv]
  have d1 := D 0 1 one_pos
  have d2 := D 0 2 two_pos
  have d3 := D 1 1 one_pos
  have n1 := N 0 1 one_pos
  have n2 := N 0 2 two_pos
  have n3 := N 1 1 one_pos
  have hcc : c ^ 2 = c' ^ 2 := by linear_combination (d2 - d1) / 3
  have hdd : d ^ 2 = d' ^ 2 := by linear_combination (4 * d1 - d2) / 3
  have hcd : c * d = c' * d' := by linear_combination (d3 - d1 - hcc) / 2
  have hac : a * c = a' * c' := by linear_combination (n2 - n1) / 3
  have hbd : b * d = b' * d' := by linear_combination (4 * n1 - n2) / 3
  have hs : a * d + b * c = a' * d' + b' * c' := by linear_combination n3 - n1 - hac
  have had : a * d = a' * d' := by linear_combination (hs + h.det - h'.det) / 2
  have hbc : b * c = b' * c' := by linear_combination (hs - h.det + h'.det) / 2
  obtain ⟨ε, he, hc, hd⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ c' = ε * c ∧ d' = ε * d := by
    by_cases h0 : d = 0
    · have h1 : d' = 0 := by
        rw [h0] at hdd
        have h2 : d' ^ 2 = 0 := by linear_combination -hdd
        exact (pow_eq_zero_iff two_ne_zero).1 h2
      have h2 : (c' - c) * (c' + c) = 0 := by linear_combination -hcc
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact ⟨1, by norm_num, by linear_combination h2, by rw [h0, h1, mul_zero]⟩
      · exact ⟨-1, by norm_num, by linear_combination h2, by rw [h0, h1, mul_zero]⟩
    · have h2 : (d' - d) * (d' + d) = 0 := by linear_combination -hdd
      rcases mul_eq_zero.1 h2 with h2 | h2
      · exact ⟨1, by norm_num, mul_right_cancel₀ h0 (by linear_combination -hcd - c' * h2),
          by linear_combination h2⟩
      · exact ⟨-1, by norm_num, mul_right_cancel₀ h0 (by linear_combination hcd + c' * h2),
          by linear_combination h2⟩
  have e1 : (a' - ε * a) * c = 0 := by
    linear_combination (-ε) * hac - ε * a' * hc - a' * c * he
  have e2 : (a' - ε * a) * d = 0 := by
    linear_combination (-ε) * had - ε * a' * hd - a' * d * he
  have e3 : (b' - ε * b) * c = 0 := by
    linear_combination (-ε) * hbc - ε * b' * hc - b' * c * he
  have e4 : (b' - ε * b) * d = 0 := by
    linear_combination (-ε) * hbd - ε * b' * hd - b' * d * he
  refine ⟨ε, he, ?_, ?_, hc, hd⟩
  · linear_combination a * e2 - b * e1 - (a' - ε * a) * h.det
  · linear_combination a * e4 - b * e3 - (b' - ε * b) * h.det

/-- The other sign gives the same map. -/
theorem isMob_sign {γ : Plane ≃ₜ Plane} {a b c d ε : ℝ} (h : IsMob γ a b c d) (he : ε * ε = 1) :
    IsMob γ (ε * a) (ε * b) (ε * c) (ε * d) := by
  refine ⟨?_, fun z => ?_, fun z => ?_⟩
  · linear_combination h.det + (a * d - b * c) * he
  · linear_combination h.im z +
      (γ z).1.2 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) * he
  · linear_combination h.re z + ((γ z).1.1 * ((c * z.1.1 + d) ^ 2 + (c * z.1.2) ^ 2) -
      ((a * z.1.1 + b) * (c * z.1.1 + d) + a * c * z.1.2 ^ 2)) * he

/-- Two integral matrices of the same map are equal up to sign. -/
theorem rep_sign {γ : Plane ≃ₜ Plane} {A B : SpecialLinearGroup (Fin 2) ℤ} (h : PingPong.Rep γ A)
    (h' : PingPong.Rep γ B) : ∃ ε : ℝ, ε * ε = 1 ∧ (toReal B).1 = ε • (toReal A).1 := by
  obtain ⟨ε, he, h1, h2, h3, h4⟩ := mob_sign h h'
  have k00 : (B.1 0 0 : ℝ) = ε * A.1 0 0 := by linear_combination h1 + h3 / 2
  have k11 : (B.1 1 1 : ℝ) = ε * A.1 1 1 := by linear_combination h4 - h3 / 2
  have k01 : (B.1 0 1 : ℝ) = ε * A.1 0 1 := by
    linear_combination h2 - (k00 - k11) / 2 + h3 / 4
  refine ⟨ε, he, mat_ext ?_ ?_ ?_ ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, toReal_apply, toReal_apply]
    exact k00
  · rw [Matrix.smul_apply, smul_eq_mul, toReal_apply, toReal_apply]
    exact k01
  · rw [Matrix.smul_apply, smul_eq_mul, toReal_apply, toReal_apply]
    exact h3
  · rw [Matrix.smul_apply, smul_eq_mul, toReal_apply, toReal_apply]
    exact k11

theorem same_iff_sign {A B : SpecialLinearGroup (Fin 2) ℝ} :
    Same A B ↔ ∃ ε : ℝ, ε * ε = 1 ∧ B.1 = ε • A.1 := by
  constructor
  · rintro (h | h)
    · exact ⟨1, by norm_num, by rw [one_smul, h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_smul, one_smul, h]⟩
  · rintro ⟨ε, he, h⟩
    rcases mul_self_eq_one_iff.1 he with h1 | h1
    · exact Or.inl (by rw [h, h1, one_smul])
    · exact Or.inr (by rw [h, h1, neg_smul, one_smul])

/-! ### The matrix of an element of the group -/

theorem exists_mat (γ : surfaceGroup) :
    ∃ A : SpecialLinearGroup (Fin 2) ℤ, PingPong.Rep γ.1 A := by
  obtain ⟨l, hl, rfl⟩ := exists_evenElt γ
  exact ⟨_, rep_wordProd l⟩

/-- An integral matrix of the element, after the shift by `1 / 2`. -/
def mat (γ : surfaceGroup) : SpecialLinearGroup (Fin 2) ℤ := (exists_mat γ).choose

theorem rep_mat (γ : surfaceGroup) : PingPong.Rep γ.1 (mat γ) := (exists_mat γ).choose_spec

/-- **The matrices are a faithful representation up to sign.** -/
theorem isRep_mat : IsRep mat where
  mul g h := by
    have h1 : PingPong.Rep (g * h).1 (mat g * mat h) := (rep_mat g).mul (rep_mat h)
    have h2 := same_iff_sign.2 (rep_sign h1 (rep_mat (g * h)))
    rwa [map_mul] at h2
  inj g h H := by
    obtain ⟨ε, he, e⟩ := same_iff_sign.1 H
    have k : ∀ i j, ((mat h).1 i j : ℝ) = ε * (mat g).1 i j := fun i j => by
      have h1 := congrFun (congrFun e i) j
      rwa [Matrix.smul_apply, smul_eq_mul, toReal_apply, toReal_apply] at h1
    have hg : IsMob g.1 _ _ _ _ := rep_mat g
    have hh : IsMob h.1 _ _ _ _ := rep_mat h
    refine Subtype.ext (((isMob_sign hg he).congr ?_ ?_ ?_ ?_).unique hh)
    · rw [k, k]
      ring
    · rw [k, k, k, k]
      ring
    · rw [k]
    · rw [k, k]
      ring

/-- The shift by `- 1 / 2`. -/
def shift : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, -1 / 2; 0, 1], by
  rw [Matrix.det_fin_two_of]
  norm_num⟩

theorem shift_conj (A : SpecialLinearGroup (Fin 2) ℝ) :
    (MulAut.conj shift A).1 0 0 = A.1 0 0 - A.1 1 0 / 2 ∧
    (MulAut.conj shift A).1 0 1 = A.1 0 1 + (A.1 0 0 - A.1 1 1) / 2 - A.1 1 0 / 4 ∧
    (MulAut.conj shift A).1 1 0 = A.1 1 0 ∧
    (MulAut.conj shift A).1 1 1 = A.1 1 1 + A.1 1 0 / 2 := by
  have s00 : shift.1 0 0 = 1 := rfl
  have s01 : shift.1 0 1 = -1 / 2 := rfl
  have s10 : shift.1 1 0 = 0 := rfl
  have s11 : shift.1 1 1 = 1 := rfl
  have i00 : (shift⁻¹).1 0 0 = 1 := by
    rw [inv_val]
    exact s11
  have i01 : (shift⁻¹).1 0 1 = 1 / 2 := by
    rw [inv_val]
    change -shift.1 0 1 = 1 / 2
    rw [s01]
    norm_num
  have i10 : (shift⁻¹).1 1 0 = 0 := by
    rw [inv_val]
    change -shift.1 1 0 = 0
    rw [s10, neg_zero]
  have i11 : (shift⁻¹).1 1 1 = 1 := by
    rw [inv_val]
    exact s00
  have h : (MulAut.conj shift A).1 = shift.1 * A.1 * (shift⁻¹).1 := by
    rw [MulAut.conj_apply]
    rfl
  rw [h]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, s00, s01, s10, s11, i00, i01, i10, i11]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The matrix that acts on the plane. -/
def amat (γ : surfaceGroup) : SpecialLinearGroup (Fin 2) ℝ := MulAut.conj shift (toReal (mat γ))

theorem acts_mat (γ : surfaceGroup) : Acts γ.1 (amat γ) := by
  obtain ⟨e00, e01, e10, e11⟩ := shift_conj (toReal (mat γ))
  have h : IsMob γ.1 _ _ _ _ := rep_mat γ
  unfold amat
  refine acts_of (fun z => ?_) fun z => ?_
  · simp only [e10, e11, toReal_apply]
    exact h.im z
  · simp only [e00, e01, e10, e11, toReal_apply]
    exact h.re z

theorem tr_amat (γ : surfaceGroup) : tr (amat γ) = tr (toReal (mat γ)) := tr_conj _ _

/-- The square of the trace is at least 4, because the trace is twice an odd number. -/
theorem four_le_tr (γ : surfaceGroup) : 4 ≤ tr (toReal (mat γ)) ^ 2 := by
  obtain ⟨k, hk⟩ := γ.2
  obtain ⟨r, t, s, q, hm⟩ := entries_of_word hk
  have hdet := hm.det
  have e1 : (r : ℝ) + q = 2 * ((t + k) * s - r * q) := by
    push_cast at hdet
    linear_combination (1 / 2 : ℝ) * hdet
  have e2 : r + q = 2 * ((t + k) * s - r * q) := by exact_mod_cast e1
  obtain ⟨m, hm2⟩ : ∃ m : ℤ, r + q = 2 * m := ⟨_, e2⟩
  obtain ⟨ε, he, h1, -, -, h4⟩ := mob_sign hm (rep_mat γ)
  have e3 : tr (toReal (mat γ)) = 2 * ε * ((r : ℝ) + q + 1) := by
    unfold tr
    rw [toReal_apply, toReal_apply]
    linear_combination h1 + h4
  have e4 : (1 : ℝ) ≤ ((r : ℝ) + q + 1) ^ 2 := by
    have h5 : r + q + 1 ≠ 0 := by omega
    have h6 : 0 < (r + q + 1) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h5).symm
    have h7 : (0 : ℤ) + 1 ≤ (r + q + 1) ^ 2 := Int.add_one_le_iff.2 h6
    rw [zero_add] at h7
    exact_mod_cast h7
  have e5 : (2 * ε * ((r : ℝ) + q + 1)) ^ 2 = 4 * ((r : ℝ) + q + 1) ^ 2 := by
    linear_combination 4 * ((r : ℝ) + q + 1) ^ 2 * he
  rw [e3, e5]
  linarith

/-! ### Charts from a frame -/

/-- The Moebius map of a matrix. -/
def frameMap (A : SpecialLinearGroup (Fin 2) ℝ) : Plane ≃ₜ Plane :=
  mob (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1) (det_eq A)

theorem acts_frameMap (A : SpecialLinearGroup (Fin 2) ℝ) : Acts (frameMap A) A :=
  acts_of (isMob_mob (det_eq A)).im (isMob_mob (det_eq A)).re

theorem inv_mul_val (h : SpecialLinearGroup (Fin 2) ℝ) : (h⁻¹).1 * h.1 = 1 := by
  have e := congrArg Subtype.val (inv_mul_cancel h)
  exact e

/-- The map `γ` in the frame `h`. -/
theorem pt_frameMap {γ : Plane ≃ₜ Plane} {N : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ N)
    (h : SpecialLinearGroup (Fin 2) ℝ) (z : Plane) :
    pt (frameMap h (γ z)) = h.1 * N.1 * (h⁻¹).1 * pt (frameMap h z) *
      (h.1 * (N⁻¹).1 * (h⁻¹).1) := by
  have a1 := acts_frameMap h (γ z)
  have a2 := acts_frameMap h z
  have a3 := hN z
  rw [a1, a2, a3]
  calc h.1 * (N.1 * pt z * (N⁻¹).1) * (h⁻¹).1 =
        h.1 * N.1 * ((h⁻¹).1 * h.1) * pt z * ((h⁻¹).1 * h.1) * (N⁻¹).1 * (h⁻¹).1 := by
        rw [inv_mul_val]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem trace_frame (h : SpecialLinearGroup (Fin 2) ℝ) (A R : Matrix (Fin 2) (Fin 2) ℝ) :
    ((h.1 * A * (h⁻¹).1) * (h.1 * R * (h⁻¹).1)).trace = (A * R).trace := by
  have e : (h.1 * A * (h⁻¹).1) * (h.1 * R * (h⁻¹).1) = h.1 * (A * R * (h⁻¹).1) := by
    calc (h.1 * A * (h⁻¹).1) * (h.1 * R * (h⁻¹).1) =
          h.1 * (A * (((h⁻¹).1 * h.1) * (R * (h⁻¹).1))) := by simp only [Matrix.mul_assoc]
      _ = h.1 * (A * R * (h⁻¹).1) := by
          rw [inv_mul_val, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm, Matrix.mul_assoc (A * R), inv_mul_val, Matrix.mul_one]

/-- **The chart of a hyperbolic map.** -/
theorem exists_chart_hyp {γ : Plane ≃ₜ Plane} {N : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ N)
    (hc : N.1 1 0 ≠ 0) (ht : 4 < tr N ^ 2) : ∃ (Ψ : Plane ≃ₜ ℝ × ℝ) (k : ℝ), k ≠ 0 ∧
      (∀ z, Ψ (γ z) = ((Ψ z).1 + 1, (Ψ z).2)) ∧ ∀ z, (Ψ z).2 = k * hgt N z := by
  obtain ⟨h, l, hl, e⟩ := exists_frame hc ht
  have hl0 : (l : ℝ) ≠ 0 := l.ne_zero
  have e1 : h.1 * N.1 * (h⁻¹).1 = (dg l).1 := by
    rw [← e, MulAut.conj_apply]
    rfl
  have e2 : h.1 * (N⁻¹).1 * (h⁻¹).1 = (dg l⁻¹).1 := by
    rw [map_inv dg l, ← e, ← map_inv (MulAut.conj h) N, MulAut.conj_apply]
    rfl
  -- in the frame the map is the multiplication by `l ^ 2`
  have key : ∀ z, (frameMap h (γ z)).1.2 = (l : ℝ) ^ 2 * (frameMap h z).1.2 ∧
      (frameMap h (γ z)).1.1 = (l : ℝ) ^ 2 * (frameMap h z).1.1 := by
    intro z
    have h1 := pt_frameMap hN h z
    rw [e1, e2] at h1
    generalize frameMap h (γ z) = W at h1 ⊢
    generalize frameMap h z = Z at h1 ⊢
    have hw : W.1.2 ≠ 0 := W.2.ne'
    have hz : Z.1.2 ≠ 0 := Z.2.ne'
    have q10 : 1 / W.1.2 = (l : ℝ)⁻¹ * (1 / Z.1.2) * (l : ℝ)⁻¹ := by
      have h2 := congrFun (congrFun h1 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, dg_00, dg_10,
        dg_11, Units.val_inv_eq_inv_val] at h2
      linear_combination -h2
    have q11 : W.1.1 / W.1.2 = (l : ℝ)⁻¹ * (Z.1.1 / Z.1.2) * (l : ℝ) := by
      have h2 := congrFun (congrFun h1 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, dg_01, dg_10,
        dg_11, inv_inv, Units.val_inv_eq_inv_val] at h2
      linear_combination h2
    have w2 : W.1.2 = (l : ℝ) ^ 2 * Z.1.2 := by
      have h3 : 1 / W.1.2 * ((l : ℝ) ^ 2 * Z.1.2) = 1 := by
        rw [q10]
        fld
      rw [div_mul_eq_mul_div, one_mul, div_eq_one_iff_eq hw] at h3
      exact h3.symm
    refine ⟨w2, ?_⟩
    have h5 : W.1.1 = W.1.1 / W.1.2 * W.1.2 := (div_mul_cancel₀ _ hw).symm
    rw [h5, q11, w2]
    fld
  have hL : Real.log (((l : ℝ) ^ 2) ^ 2) ≠ 0 := (Real.log_pos (one_lt_pow₀ hl two_ne_zero)).ne'
  have hk : (l : ℝ)⁻¹ - l ≠ 0 := by
    intro h0
    have h4 := mul_inv_cancel₀ hl0
    have h3 : (l : ℝ) ^ 2 = 1 := by linear_combination h4 - (l : ℝ) * h0
    linarith
  refine ⟨(frameMap h).trans (polar.trans ((Homeomorph.mulLeft₀ (Real.log (((l : ℝ) ^ 2) ^ 2))⁻¹
    (inv_ne_zero hL)).prodCongr (Homeomorph.refl ℝ))), ((l : ℝ)⁻¹ - l)⁻¹, inv_ne_zero hk,
    fun z => ?_, fun z => ?_⟩
  · obtain ⟨k2, k1⟩ := key z
    refine Prod.ext ?_ ?_
    · change (Real.log (((l : ℝ) ^ 2) ^ 2))⁻¹ *
          Real.log ((frameMap h (γ z)).1.1 ^ 2 + (frameMap h (γ z)).1.2 ^ 2) =
        (Real.log (((l : ℝ) ^ 2) ^ 2))⁻¹ *
          Real.log ((frameMap h z).1.1 ^ 2 + (frameMap h z).1.2 ^ 2) + 1
      have h3 : (frameMap h (γ z)).1.1 ^ 2 + (frameMap h (γ z)).1.2 ^ 2 =
          ((l : ℝ) ^ 2) ^ 2 * ((frameMap h z).1.1 ^ 2 + (frameMap h z).1.2 ^ 2) := by
        rw [k1, k2]
        ring
      have h4 := inv_mul_cancel₀ hL
      rw [h3, Real.log_mul (pow_ne_zero 2 (pow_ne_zero 2 hl0)) (sum_sq_ne _)]
      linear_combination h4
    · change (frameMap h (γ z)).1.1 / (frameMap h (γ z)).1.2 =
        (frameMap h z).1.1 / (frameMap h z).1.2
      rw [k1, k2, mul_div_mul_left _ _ (pow_ne_zero 2 hl0)]
  · change (frameMap h z).1.1 / (frameMap h z).1.2 = ((l : ℝ)⁻¹ - l)⁻¹ * hgt N z
    have h3 : hgt N z = ((l : ℝ)⁻¹ - l) * ((frameMap h z).1.1 / (frameMap h z).1.2) := by
      have h4 : hgt N z = ((dg l).1 * pt (frameMap h z)).trace := by
        have a := acts_frameMap h z
        rw [a, ← e1]
        exact (trace_frame h N.1 (pt z)).symm
      rw [h4, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, dg_00, dg_01, dg_10, dg_11, pt_00, pt_11, Units.val_inv_eq_inv_val]
      ring
    rw [h3, inv_mul_cancel_left₀ hk]

/-! ### The chart of a parabolic map -/

/-- Coordinates in which the horizontal translation by `τ` is the shift. -/
def horo (τ : ℝ) (hτ : τ ≠ 0) : Plane ≃ₜ ℝ × ℝ where
  toFun z := (z.1.1 / τ, Real.log z.1.2)
  invFun p := ⟨(p.1 * τ, Real.exp p.2), Real.exp_pos _⟩
  left_inv z := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change z.1.1 / τ * τ = z.1.1
      exact div_mul_cancel₀ _ hτ
    · change Real.exp (Real.log z.1.2) = z.1.2
      exact Real.exp_log z.2
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change p.1 * τ / τ = p.1
      exact mul_div_cancel_right₀ _ hτ
    · change Real.log (Real.exp p.2) = p.2
      exact Real.log_exp _
  continuous_toFun := by
    have hu : Continuous fun z : Plane => z.1.1 := continuous_fst.comp continuous_subtypeVal
    have hv : Continuous fun z : Plane => z.1.2 := continuous_snd.comp continuous_subtypeVal
    exact (hu.div_const τ).prodMk (Continuous.log hv fun z => z.2.ne')
  continuous_invFun := Continuous.subtype_mk ((continuous_fst.mul continuous_const).prodMk
    (Real.continuous_exp.comp continuous_snd)) _

/-- A frame in which the fixed point of a parabolic map is at infinity. -/
theorem exists_frame_par {x y w : ℝ} (hX : x ^ 2 + y * w = 0) (hne : w ≠ 0 ∨ y ≠ 0) :
    ∃ (h : SpecialLinearGroup (Fin 2) ℝ) (τ : ℝ), τ ≠ 0 ∧
      ∀ s, h.1 * up x y w s * (h⁻¹).1 = up 0 τ 0 s := by
  by_cases hw : w = 0
  · have hx : x = 0 := by
      rw [hw, mul_zero, add_zero] at hX
      exact (pow_eq_zero_iff two_ne_zero).1 hX
    refine ⟨1, y, hne.resolve_left (not_not.2 hw), fun s => ?_⟩
    rw [inv_one, hx, hw]
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) * up 0 y 0 s * (1 : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [Matrix.one_mul, Matrix.mul_one]
  · obtain ⟨ξ, rfl⟩ : ∃ ξ, x = ξ * w := ⟨x / w, (div_mul_cancel₀ x hw).symm⟩
    have hy : y = -(ξ ^ 2 * w) := mul_right_cancel₀ hw (by linear_combination hX)
    subst hy
    have hdet : (!![0, -1; 1, -ξ] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two_of]
      ring
    obtain ⟨h, hh⟩ : ∃ h : SpecialLinearGroup (Fin 2) ℝ, h.1 = !![0, -1; 1, -ξ] :=
      ⟨⟨_, hdet⟩, rfl⟩
    refine ⟨h, -w, neg_ne_zero.2 hw, fun s => ?_⟩
    rw [inv_val, hh]
    change (!![0, -1; 1, -ξ] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1 + s * (ξ * w), s * -(ξ ^ 2 * w); s * w, 1 - s * (ξ * w)] * !![-ξ, - -1; -1, 0] =
      !![1 + s * 0, s * -w; s * 0, 1 - s * 0]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    refine of_congr ?_ ?_ ?_ ?_ <;> ring

/-- A parabolic map in normal form. -/
theorem acts_up {γ : Plane ≃ₜ Plane} {N : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ N)
    (ht : tr N ^ 2 = 4) : ∃ ε x y w : ℝ, ε * ε = 1 ∧ tr N = 2 * ε ∧ x ^ 2 + y * w = 0 ∧
      N.1 = ε • up x y w 1 ∧ (∀ z, pt (γ z) = up x y w 1 * pt z * up x y w (-1)) ∧
      ∀ z, pt (γ⁻¹ z) = up x y w (-1) * pt z * up x y w (- -1) := by
  obtain ⟨ε, he, het, hX, e1, e2⟩ := exists_nilpotent ht
  refine ⟨ε, _, _, _, he, het, hX, e1, fun z => ?_, fun z => ?_⟩
  · have h1 := hN z
    rw [e1, e2] at h1
    rw [h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]
  · have h1 := hN.inv z
    rw [inv_inv, e1, e2] at h1
    rw [h1, neg_neg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]

/-- **The chart of a parabolic map.** -/
theorem exists_chart_par {γ : Plane ≃ₜ Plane} {N : SpecialLinearGroup (Fin 2) ℝ} (hN : Acts γ N)
    (ht : tr N ^ 2 = 4) (h0 : γ ≠ 1) : ∃ (Ψ : Plane ≃ₜ ℝ × ℝ) (k : ℝ),
      (∀ z, Ψ (γ z) = ((Ψ z).1 + 1, (Ψ z).2)) ∧
      ∀ z, 0 < k * hgt N z ∧ (Ψ z).2 = -Real.log (k * hgt N z) := by
  obtain ⟨ε, x, y, w, he, -, hX, e1, g1, -⟩ := acts_up hN ht
  have hne : w ≠ 0 ∨ y ≠ 0 := by
    by_contra hc
    obtain ⟨h1', h2'⟩ := not_or.1 hc
    have h1 := not_ne_iff.1 h1'
    have h2 := not_ne_iff.1 h2'
    have hx : x = 0 := by
      rw [h1, mul_zero, add_zero] at hX
      exact (pow_eq_zero_iff two_ne_zero).1 hX
    refine h0 (Homeomorph.ext fun z => pt_injective ?_)
    have h3 : ∀ s, up x y w s = 1 := by
      intro s
      unfold up
      rw [Matrix.one_fin_two, hx, h1, h2]
      refine of_congr ?_ ?_ ?_ ?_ <;> ring
    rw [g1 z, h3, h3, Matrix.one_mul, Matrix.mul_one]
    rfl
  obtain ⟨h, τ, hτ, hh⟩ := exists_frame_par hX hne
  -- in the frame the map is the translation by `τ`
  have key : ∀ z, (frameMap h (γ z)).1.2 = (frameMap h z).1.2 ∧
      (frameMap h (γ z)).1.1 = (frameMap h z).1.1 + τ := by
    intro z
    have h1 : pt (frameMap h (γ z)) = up 0 τ 0 1 * pt (frameMap h z) * up 0 τ 0 (-1) := by
      have a1 := acts_frameMap h (γ z)
      have a2 := acts_frameMap h z
      rw [a1, a2, g1 z, ← hh, ← hh]
      calc h.1 * (up x y w 1 * pt z * up x y w (-1)) * (h⁻¹).1 =
            h.1 * up x y w 1 * ((h⁻¹).1 * h.1) * pt z * ((h⁻¹).1 * h.1) * up x y w (-1) *
              (h⁻¹).1 := by
            rw [inv_mul_val]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    generalize frameMap h (γ z) = W at h1 ⊢
    generalize frameMap h z = Z at h1 ⊢
    have hw : W.1.2 ≠ 0 := W.2.ne'
    have hz : Z.1.2 ≠ 0 := Z.2.ne'
    have a00 : ∀ s, up 0 τ 0 s 0 0 = 1 + s * 0 := fun _ => rfl
    have a01 : ∀ s, up 0 τ 0 s 0 1 = s * τ := fun _ => rfl
    have a10 : ∀ s, up 0 τ 0 s 1 0 = s * 0 := fun _ => rfl
    have a11 : ∀ s, up 0 τ 0 s 1 1 = 1 - s * 0 := fun _ => rfl
    have q10 : 1 / W.1.2 = 1 / Z.1.2 := by
      have h2 := congrFun (congrFun h1 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, a00, a10,
        a11] at h2
      linear_combination -h2
    have q11 : W.1.1 / W.1.2 = Z.1.1 / Z.1.2 + τ * (1 / Z.1.2) := by
      have h2 := congrFun (congrFun h1 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pt_00, pt_01, pt_10, pt_11, a01, a10,
        a11] at h2
      linear_combination h2
    have w2 : W.1.2 = Z.1.2 := by
      rwa [one_div, one_div, _root_.inv_inj] at q10
    refine ⟨w2, ?_⟩
    have h5 : W.1.1 = W.1.1 / W.1.2 * W.1.2 := (div_mul_cancel₀ _ hw).symm
    rw [h5, q11, w2]
    fld
  have hg : ∀ z, -(ε / τ) * hgt N z = 1 / (frameMap h z).1.2 := by
    intro z
    have h4 : (up x y w 1 * pt z).trace = (up 0 τ 0 1 * pt (frameMap h z)).trace := by
      have a := acts_frameMap h z
      rw [a, ← hh]
      exact (trace_frame h (up x y w 1) (pt z)).symm
    have h5 : hgt N z = ε * (up x y w 1 * pt z).trace := by
      unfold hgt
      rw [e1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h6 : (up 0 τ 0 1 * pt (frameMap h z)).trace = -(τ * (1 / (frameMap h z).1.2)) := by
      have a00 : up 0 τ 0 1 0 0 = 1 + 1 * 0 := rfl
      have a01 : up 0 τ 0 1 0 1 = 1 * τ := rfl
      have a10 : up 0 τ 0 1 1 0 = 1 * 0 := rfl
      have a11 : up 0 τ 0 1 1 1 = 1 - 1 * 0 := rfl
      rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, a00, a01, a10, a11, pt_00, pt_01, pt_10, pt_11]
      ring
    have h7 : τ / τ = 1 := div_self hτ
    rw [h5, h4, h6]
    linear_combination (1 / (frameMap h z).1.2) * (ε * ε) * h7 + (1 / (frameMap h z).1.2) * he
  refine ⟨(frameMap h).trans (horo τ hτ), -(ε / τ), fun z => ?_, fun z => ?_⟩
  · obtain ⟨k2, k1⟩ := key z
    refine Prod.ext ?_ ?_
    · change (frameMap h (γ z)).1.1 / τ = (frameMap h z).1.1 / τ + 1
      rw [k1, add_div, div_self hτ]
    · change Real.log (frameMap h (γ z)).1.2 = Real.log (frameMap h z).1.2
      rw [k2]
  · rw [hg]
    refine ⟨one_div_pos.2 (frameMap h z).2, ?_⟩
    change Real.log (frameMap h z).1.2 = _
    rw [one_div, Real.log_inv, neg_neg]

/-! ### A parabolic line crosses nothing -/

/-- If a positive function is large at both ends of an orbit, or equal at both ends, then its
logarithm does not have different signs there. -/
theorem not_ends_of_log {δ : Plane ≃ₜ Plane} {g f : Plane → ℝ} (hpos : ∀ z, 0 < g z)
    (hf : ∀ z, f z = -Real.log (g z)) (z : Plane)
    (H : ((∀ᶠ n : ℕ in atTop, 1 < g ((δ ^ n) z)) ∧ ∀ᶠ n : ℕ in atTop, 1 < g ((δ⁻¹ ^ n) z)) ∨
      ∀ n : ℕ, g ((δ ^ n) z) = g ((δ⁻¹ ^ n) z)) :
    ¬ (((∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((δ ^ n) z)) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, f ((δ⁻¹ ^ n) z) < 0) ∨
      ((∀ z, ∀ᶠ n : ℕ in atTop, f ((δ ^ n) z) < 0) ∧
        ∀ z, ∀ᶠ n : ℕ in atTop, 0 < f ((δ⁻¹ ^ n) z))) := by
  have a : ∀ z, 0 < f z → g z < 1 := by
    intro z h
    by_contra h1
    have h2 := Real.log_nonneg (not_lt.1 h1)
    rw [hf] at h
    linarith
  have b : ∀ z, f z < 0 → 1 < g z := by
    intro z h
    by_contra h1
    have h2 := Real.log_nonpos (hpos z).le (not_lt.1 h1)
    rw [hf] at h
    linarith
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases H with ⟨h3, -⟩ | h3
    · obtain ⟨n, h5, h6⟩ := ((h1 z).and h3).exists
      exact lt_asymm (a _ h5) h6
    · obtain ⟨n, h5, h6⟩ := ((h1 z).and (h2 z)).exists
      have h7 := a _ h5
      rw [h3 n] at h7
      exact lt_asymm h7 (b _ h6)
  · rcases H with ⟨-, h3⟩ | h3
    · obtain ⟨n, h5, h6⟩ := ((h2 z).and h3).exists
      exact lt_asymm (a _ h5) h6
    · obtain ⟨n, h5, h6⟩ := ((h1 z).and (h2 z)).exists
      have h7 := b _ h5
      rw [h3 n] at h7
      exact lt_asymm h7 (a _ h6)

theorem large_of_pos {K A : ℝ} (hK : 1 < K) (hA : A ≠ 0) (E B : ℝ)
    (h : ∀ n : ℕ, 0 < E + A * K ^ n + B * (K ^ n)⁻¹) :
    ∀ᶠ n : ℕ in atTop, 1 < E + A * K ^ n + B * (K ^ n)⁻¹ := by
  rcases lt_or_gt_of_ne hA with h1 | h1
  · obtain ⟨n, hn⟩ := (growth hK (neg_pos.2 h1) (-E) (-B) 0).exists
    have h2 := h n
    exact absurd hn (not_lt.2 (by linarith))
  · exact growth hK h1 E B 1

/-- The case of a hyperbolic element. The assumption `hp` says that it does not fix the fixed point
of the parabolic matrix `N`. -/
theorem tail_hyp {δ : Plane ≃ₜ Plane} {D N : SpecialLinearGroup (Fin 2) ℝ} (hD : Acts δ D)
    (hc : D.1 1 0 ≠ 0) (ht : 4 < tr D ^ 2) {ε : ℝ} (he : ε * ε = 1) (het : tr N = 2 * ε)
    (hp : ε * (D.1 * N.1).trace ≠ tr D) {k : ℝ} (hpos : ∀ z, 0 < k * hgt N z) (z : Plane) :
    (∀ᶠ n : ℕ in atTop, 1 < k * hgt N ((δ ^ n) z)) ∧
      ∀ᶠ n : ℕ in atTop, 1 < k * hgt N ((δ⁻¹ ^ n) z) := by
  obtain ⟨h, l, hl, e⟩ := exists_frame hc ht
  have e' : MulAut.conj h D⁻¹ = dg l⁻¹ := by rw [map_inv, e, map_inv]
  have hinv : ∀ n : ℕ, (((l⁻¹ : ℝˣ) : ℝ) ^ 2) ^ n = (((l : ℝ) ^ 2) ^ n)⁻¹ := by
    intro n
    rw [Units.val_inv_eq_inv_val, _root_.inv_pow, _root_.inv_pow]
  -- the matrix `N` in the frame of `D` is not triangular
  have hN : (MulAut.conj h N).1 0 1 * (MulAut.conj h N).1 1 0 ≠ 0 := by
    intro h0
    refine hp ?_
    have hd := det_eq (MulAut.conj h N)
    have ht' : tr (MulAut.conj h N) = 2 * ε := (tr_conj h N).trans het
    have hD' : tr D = tr (dg l) := by rw [← e, tr_conj]
    have hDN : (D.1 * N.1).trace = ((dg l).1 * (MulAut.conj h N).1).trace := by
      rw [← e, trace_conj_mul]
    rw [hDN, hD']
    unfold tr at ht' ⊢
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, dg_00, dg_01, dg_10, dg_11]
    generalize (MulAut.conj h N).1 = R at h0 hd ht' ⊢
    have h1 : (R 0 0 - ε) ^ 2 = 0 := by
      linear_combination he + R 0 0 * ht' - hd - h0
    have h2 : R 0 0 = ε := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
    have h3 : R 1 1 = ε := by linear_combination ht' - h2
    rw [h2, h3]
    linear_combination ((l : ℝ) + ((l⁻¹ : ℝˣ) : ℝ)) * he
  obtain ⟨r1, r2⟩ := conj_pt_pos h z
  have hk : k ≠ 0 := fun h0 => by
    have h1 := hpos z
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have v1 : ∀ n : ℕ, k * hgt N ((δ ^ n) z) =
      k * ((MulAut.conj h N).1 0 0 * (h.1 * pt z * (h⁻¹).1) 0 0 +
        (MulAut.conj h N).1 1 1 * (h.1 * pt z * (h⁻¹).1) 1 1) +
      k * ((MulAut.conj h N).1 1 0 * (h.1 * pt z * (h⁻¹).1) 0 1) * ((l : ℝ) ^ 2) ^ n +
      k * ((MulAut.conj h N).1 0 1 * (h.1 * pt z * (h⁻¹).1) 1 0) * (((l : ℝ) ^ 2) ^ n)⁻¹ := by
    intro n
    rw [hgt_pow hD e N z n]
    ring
  have v2 : ∀ n : ℕ, k * hgt N ((δ⁻¹ ^ n) z) =
      k * ((MulAut.conj h N).1 0 0 * (h.1 * pt z * (h⁻¹).1) 0 0 +
        (MulAut.conj h N).1 1 1 * (h.1 * pt z * (h⁻¹).1) 1 1) +
      k * ((MulAut.conj h N).1 0 1 * (h.1 * pt z * (h⁻¹).1) 1 0) * ((l : ℝ) ^ 2) ^ n +
      k * ((MulAut.conj h N).1 1 0 * (h.1 * pt z * (h⁻¹).1) 0 1) * (((l : ℝ) ^ 2) ^ n)⁻¹ := by
    intro n
    rw [hgt_pow hD.inv e' N z n, hinv, inv_inv]
    ring
  constructor
  · simp only [v1]
    refine large_of_pos hl (mul_ne_zero hk (mul_ne_zero (right_ne_zero_of_mul hN) r1.ne')) _ _
      fun n => ?_
    rw [← v1]
    exact hpos _
  · simp only [v2]
    refine large_of_pos hl (mul_ne_zero hk (mul_ne_zero (left_ne_zero_of_mul hN) r2.ne)) _ _
      fun n => ?_
    rw [← v2]
    exact hpos _

/-- The case of a parabolic element. -/
theorem tail_par {δ : Plane ≃ₜ Plane} {D : SpecialLinearGroup (Fin 2) ℝ} (hD : Acts δ D)
    (ht : tr D ^ 2 = 4) {N : SpecialLinearGroup (Fin 2) ℝ} {k : ℝ} (hpos : ∀ z, 0 < k * hgt N z)
    (z : Plane) :
    ((∀ᶠ n : ℕ in atTop, 1 < k * hgt N ((δ ^ n) z)) ∧
      ∀ᶠ n : ℕ in atTop, 1 < k * hgt N ((δ⁻¹ ^ n) z)) ∨
      ∀ n : ℕ, k * hgt N ((δ ^ n) z) = k * hgt N ((δ⁻¹ ^ n) z) := by
  obtain ⟨_, x, y, w, -, -, hX, -, g1, g2⟩ := acts_up hD ht
  obtain ⟨L, c, hL⟩ : ∃ L c : ℝ, ∀ s : ℝ, (N.1 * (up x y w s * pt z * up x y w (-s))).trace =
      (N.1 * pt z).trace + L * s + c * s ^ 2 := by
    obtain ⟨L, h⟩ := trace_up hX N.1 (pt z)
    exact ⟨L, _, h⟩
  have v1 : ∀ n : ℕ, k * hgt N ((δ ^ n) z) =
      k * (N.1 * pt z).trace + k * L * n + k * c * (n : ℝ) ^ 2 := by
    intro n
    have h1 : (N.1 * pt ((δ ^ n) z)).trace = (N.1 * pt z).trace + L * (n * 1) + c * (n * 1) ^ 2 :=
      (congrArg (fun P => (N.1 * P).trace) (pt_up_pow hX g1 n z)).trans (hL _)
    unfold hgt
    linear_combination k * h1
  have v2 : ∀ n : ℕ, k * hgt N ((δ⁻¹ ^ n) z) =
      k * (N.1 * pt z).trace + -(k * L) * n + k * c * (n : ℝ) ^ 2 := by
    intro n
    have h1 : (N.1 * pt ((δ⁻¹ ^ n) z)).trace =
        (N.1 * pt z).trace + L * (n * -1) + c * (n * -1) ^ 2 :=
      (congrArg (fun P => (N.1 * P).trace) (pt_up_pow hX g2 n z)).trans (hL _)
    unfold hgt
    linear_combination k * h1
  have p1 : ∀ n : ℕ, 0 < k * (N.1 * pt z).trace + k * L * n + k * c * (n : ℝ) ^ 2 := fun n => by
    rw [← v1]
    exact hpos _
  have p2 : ∀ n : ℕ, 0 < k * (N.1 * pt z).trace + -(k * L) * n + k * c * (n : ℝ) ^ 2 := fun n => by
    rw [← v2]
    exact hpos _
  generalize k * (N.1 * pt z).trace = E at v1 v2 p1 p2
  generalize k * L = L' at v1 v2 p1 p2
  generalize k * c = c' at v1 v2 p1 p2
  rcases lt_trichotomy c' 0 with h | h | h
  · obtain ⟨n, hn⟩ := (growth_sq (neg_pos.2 h) (-E) (-L')).exists
    have h1 := p1 n
    exact absurd hn (not_lt.2 (by linarith))
  · right
    have hL0 : L' = 0 := by
      by_contra h0
      obtain ⟨n, hn⟩ := exists_nat_gt (E / |L'|)
      rw [div_lt_iff₀ (abs_pos.2 h0)] at hn
      have q1 := p1 n
      have q2 := p2 n
      rw [h, zero_mul, add_zero] at q1 q2
      rcases abs_cases L' with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at hn
        linarith
      · rw [h1] at hn
        linarith
    intro n
    rw [v1, v2, hL0, neg_zero]
  · left
    constructor
    · filter_upwards [growth_sq h (E - 1) L'] with n hn
      rw [v1]
      linarith
    · filter_upwards [growth_sq h (E - 1) (-L')] with n hn
      rw [v2]
      linarith

/-! ### The comparison -/

theorem val_ne_one_of_indep {g w : surfaceGroup} (h : Indep g w) : g.1 ≠ 1 := by
  intro h1
  have h2 : g = 1 := Subtype.ext h1
  have h3 := (h 1 0 (by rw [zpow_one, zpow_zero, h2])).1
  exact one_ne_zero h3

theorem pow_smul_eq (g : surfaceGroup) (i : ℕ) (z : Plane) : g ^ i • z = (g.1 ^ i) z := rfl

theorem inv_pow_smul_eq (g : surfaceGroup) (i : ℕ) (z : Plane) :
    g⁻¹ ^ i • z = (g.1⁻¹ ^ i) z := rfl

theorem amat_lower_ne_zero {γ : surfaceGroup} (h : 4 < tr (toReal (mat γ)) ^ 2) :
    (amat γ).1 1 0 ≠ 0 := by
  have h1 : (amat γ).1 1 0 = (toReal (mat γ)).1 1 0 := (shift_conj _).2.2.1
  rw [h1]
  exact lower_ne_zero h

/-- **A line crosses an element if and only if the axes of the matrices cross**, if the element and
the generator of the line have no common power (`Indep`). -/
theorem crosses_iff_cr (l : Line surfaceGroup Plane) {g : surfaceGroup} (hg : Indep g l.gen) :
    l.Crosses g ↔ Cr mat l.gen g := by
  have hl1 : l.gen.1 ≠ 1 := val_ne_one_of_indep hg.symm
  have hg1 : g.1 ≠ 1 := val_ne_one_of_indep hg
  rcases eq_or_lt_of_le (four_le_tr l.gen) with h | h
  · -- the generator is parabolic
    refine iff_of_false ?_ fun H => (Cross.four_lt H).ne h
    have ht : tr (amat l.gen) ^ 2 = 4 := by rw [tr_amat, ← h]
    obtain ⟨Ψ, k, h1, h2⟩ := exists_chart_par (acts_mat l.gen) ht hl1
    rw [l.crosses_iff_chart (Ψ := Ψ) h1 hg]
    simp only [pow_smul_eq g, inv_pow_smul_eq g]
    refine not_ends_of_log (g := fun z => k * hgt (amat l.gen) z) (f := fun z => (Ψ z).2)
      (fun z => (h2 z).1) (fun z => (h2 z).2) ⟨(0, 1), one_pos⟩ ?_
    rcases eq_or_lt_of_le (four_le_tr g) with h' | h'
    · exact tail_par (acts_mat g) (by rw [tr_amat, ← h']) (fun z => (h2 z).1) _
    · obtain ⟨ε, he, het, -⟩ := exists_nilpotent ht
      exact Or.inl (tail_hyp (acts_mat g) (amat_lower_ne_zero h') (by rw [tr_amat]; exact h') he het
        (trace_ne_int (acts_mat l.gen) hl1 h' he het) (fun z => (h2 z).1) _)
  · -- the generator is hyperbolic
    obtain ⟨Ψ, k, hk, h1, h2⟩ := exists_chart_hyp (acts_mat l.gen) (amat_lower_ne_zero h)
      (by rw [tr_amat]; exact h)
    have far := fun C z => l.eventually_far_chart (Ψ := Ψ) h1 (fun i j e => (hg i j e).1) C z
    have far' := fun C z =>
      l.eventually_far_chart (Ψ := Ψ) h1 (fun i j e => (hg.inv_left i j e).1) C z
    rw [l.crosses_iff_chart (Ψ := Ψ) h1 hg]
    simp only [pow_smul_eq g, inv_pow_smul_eq g] at far far' ⊢
    rcases eq_or_lt_of_le (four_le_tr g) with h' | h'
    · refine iff_of_false ?_ fun H => (Cross.four_lt (cross_comm.1 H)).ne h'
      exact not_ends_of_parabolic_int (f := fun z => (Ψ z).2) (acts_mat g) h'.symm hg1 h hk h2
    · have h3 := ends_iff_cross (f := fun z => (Ψ z).2) (acts_mat g) (amat_lower_ne_zero h')
        (by rw [tr_amat]; exact h') hk h2 far far'
      exact h3.trans ((cross_conj shift).trans cross_comm)

end LochNessFiniteQuotients.Interlace

end
