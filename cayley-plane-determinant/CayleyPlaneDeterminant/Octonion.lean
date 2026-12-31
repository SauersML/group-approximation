/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CayleyPlaneDeterminant.Defs

/-!
# The octonion identities, and the projection onto a Cayley line

The orthogonal projection onto the Cayley line of a unit vector `(a, b)` is
`x ↦ (|a|² x₁ + x₂ (b* a), x₁ (a* b) + |b|² x₂)`. It is quadratic in `(a, b)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Quaternion RealInnerProductSpace

namespace CayleyPlaneDeterminant

lemma oct_ext {x y : Octonion} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

lemma tan_ext {x y : Tangent} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

@[simp] lemma mul_fst (x y : Octonion) :
    (mul x y).fst = x.fst * y.fst - y.snd * star x.snd := rfl

@[simp] lemma mul_snd (x y : Octonion) :
    (mul x y).snd = star x.fst * y.snd + y.fst * x.snd := rfl

@[simp] lemma conj_fst (x : Octonion) : (conj x).fst = star x.fst := rfl

@[simp] lemma conj_snd (x : Octonion) : (conj x).snd = -x.snd := rfl

lemma norm_sq_oct (x : Octonion) :
    ‖x‖ ^ 2 = Quaternion.normSq x.fst + Quaternion.normSq x.snd := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_eq_norm_mul_self, sq, sq]

lemma mul_add_right (x y z : Octonion) : mul x (y + z) = mul x y + mul x z := by
  apply oct_ext <;> simp [mul_add, add_mul] <;> abel

lemma mul_add_left (x y z : Octonion) : mul (x + y) z = mul x z + mul y z := by
  apply oct_ext <;> simp [mul_add, add_mul] <;> abel

lemma mul_smul_right (r : ℝ) (x y : Octonion) : mul x (r • y) = r • mul x y := by
  apply oct_ext <;> simp [smul_add, smul_sub]

lemma mul_smul_left (r : ℝ) (x y : Octonion) : mul (r • x) y = r • mul x y := by
  apply oct_ext <;> simp [smul_add, smul_sub]

@[simp] lemma mul_zero_right (x : Octonion) : mul x 0 = 0 := by
  apply oct_ext <;> simp

@[simp] lemma mul_zero_left (x : Octonion) : mul 0 x = 0 := by
  apply oct_ext <;> simp

lemma mul_sub_left (x y z : Octonion) : mul (x - y) z = mul x z - mul y z := by
  have h := mul_add_left (x - y) y z
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

@[simp] lemma conj_zero : conj 0 = 0 := by
  apply oct_ext <;> simp

lemma conj_add (x y : Octonion) : conj (x + y) = conj x + conj y := by
  apply oct_ext <;> simp [add_comm]

lemma conj_smul (r : ℝ) (x : Octonion) : conj (r • x) = r • conj x := by
  apply oct_ext <;> simp [Quaternion.star_smul]

lemma conj_conj (x : Octonion) : conj (conj x) = x := by
  apply oct_ext <;> simp

lemma norm_conj (x : Octonion) : ‖conj x‖ = ‖x‖ := by
  have h : ‖conj x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma inner_oct (x y : Octonion) :
    ⟪x, y⟫ = x.fst.re * y.fst.re + x.fst.imI * y.fst.imI + x.fst.imJ * y.fst.imJ
      + x.fst.imK * y.fst.imK + (x.snd.re * y.snd.re + x.snd.imI * y.snd.imI
      + x.snd.imJ * y.snd.imJ + x.snd.imK * y.snd.imK) := by
  rw [WithLp.prod_inner_apply, Quaternion.inner_def, Quaternion.inner_def]
  simp [Quaternion.re_mul]

/-- Right alternativity: `(x n) n* = |n|² x`. -/
lemma mul_mul_conj (x n : Octonion) : mul (mul x n) (conj n) = ‖n‖ ^ 2 • x := by
  rw [norm_sq_oct]
  apply oct_ext <;> ext <;>
    simp [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring

lemma mul_conj_mul (x n : Octonion) : mul (mul x (conj n)) n = ‖n‖ ^ 2 • x := by
  have h := mul_mul_conj x (conj n)
  rwa [conj_conj, norm_conj] at h

/-- Left alternativity: `a (a* b) = |a|² b`. -/
lemma mul_conj_cancel_left (a b : Octonion) : mul a (mul (conj a) b) = ‖a‖ ^ 2 • b := by
  rw [norm_sq_oct]
  apply oct_ext <;> ext <;>
    simp [Quaternion.normSq_def', Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring

lemma norm_sq_mul (x y : Octonion) : ‖mul x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [norm_sq_oct, Quaternion.normSq_def']
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

lemma inner_mul_left (d m z : Octonion) : ⟪mul d m, z⟫ = ⟪d, mul z (conj m)⟫ := by
  simp only [inner_oct]
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

lemma conj_mul (x y : Octonion) : conj (mul x y) = mul (conj y) (conj x) := by
  apply oct_ext <;> ext <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-! ### The quadratic formula for the projection -/

/-- The bilinear form in `(v, v')` whose diagonal is the projection onto a Cayley line. -/
noncomputable def qX (v v' : Tangent) : Tangent →ₗ[ℝ] Tangent where
  toFun x := WithLp.toLp 2
    (⟪v.fst, v'.fst⟫ • x.fst + mul x.snd (mul (conj v.snd) v'.fst),
      mul x.fst (mul (conj v.fst) v'.snd) + ⟪v.snd, v'.snd⟫ • x.snd)
  map_add' x y := by
    apply tan_ext <;> simp [mul_add_left, smul_add] <;> abel
  map_smul' r x := by
    apply tan_ext <;> simp [mul_smul_left, smul_add, smul_comm r]

lemma qX_apply (v v' x : Tangent) : qX v v' x = WithLp.toLp 2
    (⟪v.fst, v'.fst⟫ • x.fst + mul x.snd (mul (conj v.snd) v'.fst),
      mul x.fst (mul (conj v.fst) v'.snd) + ⟪v.snd, v'.snd⟫ • x.snd) := rfl

noncomputable def qB : Tangent →ₗ[ℝ] Tangent →ₗ[ℝ] (Tangent →L[ℝ] Tangent) :=
  LinearMap.mk₂ ℝ (fun v v' => (qX v v').toContinuousLinearMap)
    (fun v w v' => by
      apply ContinuousLinearMap.ext
      intro x
      change qX (v + w) v' x = qX v v' x + qX w v' x
      apply tan_ext <;>
        simp [qX_apply, conj_add, mul_add_left, mul_add_right, inner_add_left, add_smul] <;> abel)
    (fun r v v' => by
      apply ContinuousLinearMap.ext
      intro x
      change qX (r • v) v' x = r • qX v v' x
      apply tan_ext <;>
        simp [qX_apply, conj_smul, mul_smul_left, mul_smul_right, inner_smul_left, mul_smul,
          smul_add])
    (fun v v' w => by
      apply ContinuousLinearMap.ext
      intro x
      change qX v (v' + w) x = qX v v' x + qX v w x
      apply tan_ext <;>
        simp [qX_apply, mul_add_right, inner_add_right, add_smul] <;> abel)
    (fun r v v' => by
      apply ContinuousLinearMap.ext
      intro x
      change qX v (r • v') x = r • qX v v' x
      apply tan_ext <;>
        simp [qX_apply, mul_smul_right, inner_smul_right, mul_smul, smul_add])

lemma qB_apply (v v' x : Tangent) : qB v v' x = qX v v' x := rfl

lemma norm_sq_tan (u : Tangent) : ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- The orthogonal projection onto the Cayley line of a unit vector. -/
theorem starProjection_cayleyLine (u : Tangent) (hu : ‖u‖ = 1) :
    (cayleyLine u).starProjection = qB u u := by
  have hab : ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 = 1 := by rw [← norm_sq_tan, hu, one_pow]
  apply ContinuousLinearMap.ext
  intro x
  rw [qB_apply, qX_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have key : ∀ S : Set Tangent, ∀ y : Tangent, y ∈ S → (∀ s ∈ S, ⟪x - y, s⟫ = 0) →
      (Submodule.span ℝ S).starProjection x = y := by
    intro S y hy h
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.subset_span hy) ?_
    intro z hz
    induction hz using Submodule.span_induction with
    | mem s hs => exact h s hs
    | zero => exact inner_zero_right _
    | add s t _ _ hs ht => rw [inner_add_right, hs, ht, add_zero]
    | smul r s _ hs => rw [inner_smul_right, hs, mul_zero]
  unfold cayleyLine
  split_ifs with ha
  · have hb : ‖u.snd‖ ^ 2 = 1 := by simpa [ha] using hab
    apply key
    · refine ⟨x.snd, tan_ext ?_ ?_⟩ <;> simp [ha, hb]
    · rintro s ⟨c, rfl⟩
      rw [WithLp.prod_inner_apply]
      simp [ha, hb]
  · set a := u.fst with hadef
    set b := u.snd with hbdef
    have hα : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 ha)
    set α := ‖a‖ ^ 2 with hαdef
    set n := mul (conj a) b with hndef
    have hn : conj n = mul (conj b) a := by rw [hndef, conj_mul, conj_conj]
    have hnn : ‖n‖ ^ 2 = α * ‖b‖ ^ 2 := by rw [hndef, norm_sq_mul, norm_conj]
    have hm : mul (inv a) b = α⁻¹ • n := by rw [inv, mul_smul_left]
    rw [← hn, hm]
    set c : Octonion := α • x.fst + mul x.snd (conj n) with hc
    have hcm : mul c (α⁻¹ • n) = mul x.fst n + ‖b‖ ^ 2 • x.snd := by
      rw [mul_smul_right, hc, mul_add_left, mul_smul_left, mul_conj_mul, hnn, smul_add,
        smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul, inv_mul_cancel_left₀ hα]
    apply key
    · refine ⟨c, ?_⟩
      rw [hcm]
    · rintro s ⟨d, rfl⟩
      rw [← hcm, WithLp.prod_inner_apply]
      change ⟪x.fst - c, d⟫ + ⟪x.snd - mul c (α⁻¹ • n), mul d (α⁻¹ • n)⟫ = 0
      rw [real_inner_comm (mul d (α⁻¹ • n)), inner_mul_left, real_inner_comm d,
        ← inner_add_right]
      have h0 : x.fst - c + mul (x.snd - mul c (α⁻¹ • n)) (conj (α⁻¹ • n)) = 0 := by
        have hnorm : ‖α⁻¹ • n‖ ^ 2 = α⁻¹ * ‖b‖ ^ 2 := by
          rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hnn]
          field_simp
        rw [mul_sub_left, conj_smul, mul_smul_right x.snd, mul_smul_right (mul c (α⁻¹ • n)),
          ← conj_smul α⁻¹ n, conj_smul α⁻¹ n, ← mul_smul_right (mul c (α⁻¹ • n)),
          ← conj_smul, mul_mul_conj, hnorm]
        have hb : ‖b‖ ^ 2 = 1 - α := by linarith
        have hx : mul x.snd (conj n) = c - α • x.fst := by rw [hc]; abel
        rw [hx, hb, smul_sub, smul_smul, inv_mul_cancel₀ hα, one_smul, mul_sub, mul_one,
          inv_mul_cancel₀ hα, sub_smul, one_smul]
        abel
      rw [h0, inner_zero_right]

end CayleyPlaneDeterminant
