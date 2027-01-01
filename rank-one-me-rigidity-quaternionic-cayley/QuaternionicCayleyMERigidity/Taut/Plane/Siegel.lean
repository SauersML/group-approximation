/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Algebra
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# The Cayley transform and the affine motions of the Siegel domain

Let `A : Comp W V`. A point of `W × V` with `‖(k, v)‖ < 1` is a point of a hyperbolic plane over `A`
in its ball model. The transform `cay (k, v) = (2 η / ‖η‖², η v / ‖η‖²)`, `η = 1 - k`, carries the
ball to the Siegel domain `0 < height w`, where `height (z, x) = ⟪z, 1⟫ - 1 - ‖x‖²`.

For each point `w` of the Siegel domain there is an affine map `tr w` which takes the image `(2, 0)`
of the centre to `w`. These maps form the maximal solvable subgroup of the isometry group, as in
G. D. Mostow, *Strong rigidity of locally symmetric spaces*, Ann. of Math. Stud. 78 (1973), § 19.
Here they are used only through two identities. The form

  `form p q = ‖p₁‖² ‖q₁‖² + ‖p₂‖² ‖q₂‖² + 2 ⟪p₁ p₂, q₁ q₂⟫`

belongs to the projection to the line through `p`. The function `1 - 2 ⟪p, q⟫ + form p q` is, up to
factors that depend on `p` and `q` alone, a kernel on the Siegel domain (`ker_cay`), and this kernel
is multiplied by a constant under `tr w` (`ker_tr`).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane.Comp

section Inversion

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The inversion `k ↦ 2 k / ‖k‖²`. -/
noncomputable def ivs (k : W) : W := (2 * (‖k‖ ^ 2)⁻¹) • k

theorem norm_ivs_sq (k : W) : ‖ivs k‖ ^ 2 = 4 * (‖k‖ ^ 2)⁻¹ := by
  rcases eq_or_ne k 0 with h | h
  · simp [ivs, h]
  · have h1 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 h
    have h2 : (‖k‖ ^ 2)⁻¹ * ‖k‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h1)
    rw [ivs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (4 * (‖k‖ ^ 2)⁻¹) * h2

theorem ivs_ne_zero {k : W} (h : k ≠ 0) : ivs k ≠ 0 := by
  have h1 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 h
  exact smul_ne_zero (by positivity) h

theorem ivs_ivs {k : W} (h : k ≠ 0) : ivs (ivs k) = k := by
  have h1 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 h
  have h2 : ivs (ivs k) = (2 * (‖ivs k‖ ^ 2)⁻¹) • ivs k := rfl
  rw [h2, norm_ivs_sq, ivs, smul_smul]
  have h3 : 2 * (4 * (‖k‖ ^ 2)⁻¹)⁻¹ * (2 * (‖k‖ ^ 2)⁻¹) = 1 := by
    have h4 : (‖k‖ ^ 2)⁻¹ * ‖k‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 h1)
    rw [mul_inv, inv_inv]
    linear_combination h4
  rw [h3, one_smul]

end Inversion

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : Comp W V)

/-! ### The Cayley transform -/

/-- The Cayley transform of the ball. -/
noncomputable def cay (p : W × V) : W × V :=
  (ivs (A.one - p.1), (‖A.one - p.1‖ ^ 2)⁻¹ • A.mul (A.one - p.1) p.2)

/-- The inverse of the Cayley transform. -/
noncomputable def cayInv (w : W × V) : W × V :=
  (A.one - ivs w.1, A.mul (A.conj (ivs w.1)) w.2)

/-- The function that is positive on the Siegel domain. -/
noncomputable def height (w : W × V) : ℝ := ⟪w.1, A.one⟫ - 1 - ‖w.2‖ ^ 2

/-- The kernel of the Siegel domain. -/
noncomputable def ker (w w' : W × V) : ℝ :=
  ‖w.1 + A.conj w'.1 - (2 : ℝ) • A.one - (2 : ℝ) • A.star w'.2 w.2‖ ^ 2

/-- The quadratic form in `q` that belongs to the projection to the line through `p`. -/
noncomputable def form (p q : W × V) : ℝ :=
  ‖p.1‖ ^ 2 * ‖q.1‖ ^ 2 + ‖p.2‖ ^ 2 * ‖q.2‖ ^ 2 + 2 * ⟪A.mul p.1 p.2, A.mul q.1 q.2⟫

/-- The kernel of the ball, `1 - 2 ⟪p, q⟫ + form p q`. -/
noncomputable def ballKer (p q : W × V) : ℝ :=
  1 - 2 * (⟪p.1, q.1⟫ + ⟪p.2, q.2⟫) + A.form p q

theorem cayInv_cay {p : W × V} (h : A.one - p.1 ≠ 0) : A.cayInv (A.cay p) = p := by
  have h1 : ‖A.one - p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have h2 : ivs (A.cay p).1 = A.one - p.1 := ivs_ivs h
  have h3 : (A.cay p).2 = (‖A.one - p.1‖ ^ 2)⁻¹ • A.mul (A.one - p.1) p.2 := rfl
  refine Prod.ext ?_ ?_
  · rw [cayInv, h2]
    exact sub_sub_cancel _ _
  · rw [cayInv, h2, h3, map_smul, A.mul_conj_mul, smul_smul, inv_mul_cancel₀ h1, one_smul]

theorem one_sub_cayInv (w : W × V) : A.one - (A.cayInv w).1 = ivs w.1 := sub_sub_cancel _ _

theorem cay_cayInv {w : W × V} (h : w.1 ≠ 0) : A.cay (A.cayInv w) = w := by
  have h1 : ‖ivs w.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (ivs_ne_zero h))
  have h3 : (A.cayInv w).2 = A.mul (A.conj (ivs w.1)) w.2 := rfl
  refine Prod.ext ?_ ?_
  · rw [cay, A.one_sub_cayInv]
    exact ivs_ivs h
  · rw [cay, A.one_sub_cayInv, h3, A.mul_mul_conj, smul_smul, inv_mul_cancel₀ h1, one_smul]

/-- The height in terms of the ball. -/
theorem height_cay {p : W × V} (h : A.one - p.1 ≠ 0) :
    A.height (A.cay p) * ‖A.one - p.1‖ ^ 2 = 1 - (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  obtain ⟨k, v⟩ := p
  obtain ⟨η, rfl⟩ : ∃ η, k = A.one - η := ⟨A.one - k, (sub_sub_cancel _ _).symm⟩
  simp only [sub_sub_cancel] at h ⊢
  have hi : (‖η‖ ^ 2)⁻¹ * ‖η‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 h))
  have e1 : ⟪(A.cay (A.one - η, v)).1, A.one⟫ = 2 * (‖η‖ ^ 2)⁻¹ * ⟪η, A.one⟫ := by
    simp only [cay, sub_sub_cancel, ivs, real_inner_smul_left]
  have e2 : ‖(A.cay (A.one - η, v)).2‖ ^ 2 = (‖η‖ ^ 2)⁻¹ * ‖v‖ ^ 2 := by
    simp only [cay, sub_sub_cancel, norm_smul, A.norm_mul, mul_pow, norm_inv, norm_pow, norm_norm]
    linear_combination ((‖η‖ ^ 2)⁻¹ * ‖v‖ ^ 2) * hi
  rw [height, e1, e2, norm_sub_sq_real, A.norm_one, real_inner_comm η A.one]
  linear_combination (2 * ⟪η, A.one⟫ - ‖v‖ ^ 2) * hi

theorem norm_sq_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b o s : E) :
    ‖a + b - o - s‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖o‖ ^ 2 + ‖s‖ ^ 2 + 2 * ⟪a, b⟫ - 2 * ⟪a, o⟫ -
      2 * ⟪a, s⟫ - 2 * ⟪b, o⟫ - 2 * ⟪b, s⟫ + 2 * ⟪o, s⟫ := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_add_left, inner_sub_left]
  ring

/-- The identity behind `ker_cay`, without denominators. -/
theorem norm_sq_cay (η θ : W) (v u : V) :
    ‖‖θ‖ ^ 2 • η + ‖η‖ ^ 2 • A.conj θ - (‖η‖ ^ 2 * ‖θ‖ ^ 2) • A.one -
        A.star (A.mul θ u) (A.mul η v)‖ ^ 2 =
      ‖η‖ ^ 2 * ‖θ‖ ^ 2 * A.ballKer (A.one - θ, u) (A.one - η, v) := by
  have i1 : ⟪η, A.conj θ⟫ = 2 * ⟪η, A.one⟫ * ⟪θ, A.one⟫ - ⟪η, θ⟫ := by
    rw [← A.inner_conj_left, A.inner_conj_eq]
  have i2 : ⟪A.conj θ, A.one⟫ = ⟪θ, A.one⟫ := A.inner_conj_one θ
  have i3 : ⟪η, A.star (A.mul θ u) (A.mul η v)⟫ = ‖η‖ ^ 2 * ⟪A.mul θ u, v⟫ := by
    rw [real_inner_comm, A.inner_star, A.inner_mul_left]
  have i4 : ⟪A.conj θ, A.star (A.mul θ u) (A.mul η v)⟫ = ‖θ‖ ^ 2 * ⟪u, A.mul η v⟫ := by
    rw [real_inner_comm, A.inner_star, A.mul_conj_mul, real_inner_smul_left]
  have i5 : ⟪A.one, A.star (A.mul θ u) (A.mul η v)⟫ = ⟪A.mul θ u, A.mul η v⟫ := by
    rw [real_inner_comm, A.inner_star_one]
  have n1 : ‖A.star (A.mul θ u) (A.mul η v)‖ ^ 2 =
      ‖θ‖ ^ 2 * ‖u‖ ^ 2 * (‖η‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [A.norm_star, A.norm_mul, A.norm_mul]
    ring
  have s1 : ∀ w : V, A.mul (A.one - θ) w = w - A.mul θ w := fun w => by
    rw [map_sub]
    change A.mul A.one w - A.mul θ w = _
    rw [A.one_mul]
  have s2 : ∀ w : V, A.mul (A.one - η) w = w - A.mul η w := fun w => by
    rw [map_sub]
    change A.mul A.one w - A.mul η w = _
    rw [A.one_mul]
  rw [norm_sq_four]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, A.norm_conj_sq, A.norm_one,
    real_inner_smul_left, real_inner_smul_right, i1, i2, i3, i4, i5, n1, ballKer, form, s1, s2,
    inner_sub_left, inner_sub_right, norm_sub_sq_real, A.inner_one_one,
    real_inner_comm η A.one, real_inner_comm θ A.one, real_inner_comm η θ]
  ring

/-- The kernel of the ball is the kernel of the Siegel domain, up to factors in one variable. -/
theorem ker_cay {p q : W × V} (hp : A.one - p.1 ≠ 0) (hq : A.one - q.1 ≠ 0) :
    ‖A.one - p.1‖ ^ 2 * ‖A.one - q.1‖ ^ 2 * A.ker (A.cay p) (A.cay q) = 4 * A.ballKer q p := by
  obtain ⟨k, v⟩ := p
  obtain ⟨l, u⟩ := q
  obtain ⟨η, rfl⟩ : ∃ η, k = A.one - η := ⟨A.one - k, (sub_sub_cancel _ _).symm⟩
  obtain ⟨θ, rfl⟩ : ∃ θ, l = A.one - θ := ⟨A.one - l, (sub_sub_cancel _ _).symm⟩
  simp only [sub_sub_cancel] at hp hq ⊢
  have h1 : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  have h2 : ‖θ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hq)
  have key := A.norm_sq_cay η θ v u
  have e : (A.cay (A.one - η, v)).1 + A.conj (A.cay (A.one - θ, u)).1 - (2 : ℝ) • A.one -
      (2 : ℝ) • A.star (A.cay (A.one - θ, u)).2 (A.cay (A.one - η, v)).2 =
      (2 * (‖η‖ ^ 2 * ‖θ‖ ^ 2)⁻¹) • (‖θ‖ ^ 2 • η + ‖η‖ ^ 2 • A.conj θ -
        (‖η‖ ^ 2 * ‖θ‖ ^ 2) • A.one - A.star (A.mul θ u) (A.mul η v)) := by
    have e1 : A.star ((‖θ‖ ^ 2)⁻¹ • A.mul θ u) ((‖η‖ ^ 2)⁻¹ • A.mul η v) =
        ((‖θ‖ ^ 2)⁻¹ * (‖η‖ ^ 2)⁻¹) • A.star (A.mul θ u) (A.mul η v) := by
      rw [map_smul, A.star_smul_fst, mul_comm, mul_smul]
    simp only [cay, sub_sub_cancel, ivs, A.conj_smul, e1]
    generalize ‖η‖ ^ 2 = c at h1 ⊢
    generalize ‖θ‖ ^ 2 = d at h2 ⊢
    match_scalars <;> field_simp
  have hi : (‖η‖ ^ 2 * ‖θ‖ ^ 2)⁻¹ * (‖η‖ ^ 2 * ‖θ‖ ^ 2) = 1 := inv_mul_cancel₀ (mul_ne_zero h1 h2)
  rw [ker, e, norm_smul, mul_pow, key, Real.norm_eq_abs, sq_abs]
  linear_combination (4 * A.ballKer (A.one - θ, u) (A.one - η, v) *
    ((‖η‖ ^ 2 * ‖θ‖ ^ 2)⁻¹ * (‖η‖ ^ 2 * ‖θ‖ ^ 2) + 1)) * hi

theorem ballKer_comm (p q : W × V) : A.ballKer p q = A.ballKer q p := by
  rw [ballKer, ballKer, form, form, real_inner_comm q.1 p.1, real_inner_comm q.2 p.2,
    real_inner_comm (A.mul q.1 q.2)]
  ring

/-! ### The affine motions -/

/-- The affine map that takes `(2, 0)` to `w`. -/
noncomputable def tr (w p : W × V) : W × V :=
  (A.height w • (p.1 - A.one) + w.1 - A.height w • A.one +
      (2 * √(A.height w)) • A.star w.2 p.2,
    w.2 + √(A.height w) • p.2)

/-- The inverse map of `tr w`. -/
noncomputable def trInv (w p : W × V) : W × V :=
  ((A.height w)⁻¹ • (p.1 - w.1 + A.height w • A.one - (2 : ℝ) • A.star w.2 (p.2 - w.2)) + A.one,
    (√(A.height w))⁻¹ • (p.2 - w.2))

theorem exists_sq {a : ℝ} (ha : 0 < a) : ∃ t, 0 < t ∧ √a = t ∧ a = t ^ 2 :=
  ⟨√a, Real.sqrt_pos.2 ha, rfl, (Real.sq_sqrt ha.le).symm⟩

theorem height_tr {w : W × V} (hw : 0 < A.height w) (p : W × V) :
    A.height (A.tr w p) = A.height w * A.height p := by
  obtain ⟨t, -, ht, ht2⟩ := exists_sq hw
  have h1 : ⟪w.1, A.one⟫ = A.height w + 1 + ‖w.2‖ ^ 2 := by
    rw [height]
    ring
  have h2 : A.height (A.tr w p) = ⟪(A.tr w p).1, A.one⟫ - 1 - ‖(A.tr w p).2‖ ^ 2 := rfl
  have h3 : A.height p = ⟪p.1, A.one⟫ - 1 - ‖p.2‖ ^ 2 := rfl
  rw [h2, h3]
  simp only [tr, ht, inner_add_left, inner_sub_left, real_inner_smul_left, A.inner_one_one,
    A.inner_star_one, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, h1]
  rw [← ht2]
  ring

theorem tr_trInv {w : W × V} (hw : 0 < A.height w) (p : W × V) :
    A.tr w (A.trInv w p) = p := by
  obtain ⟨t, ht0, ht, ht2⟩ := exists_sq hw
  have h0 : t ≠ 0 := ht0.ne'
  obtain ⟨z, x⟩ := w
  obtain ⟨k, v⟩ := p
  simp only [tr, trInv, ht]
  rw [ht2]
  refine Prod.ext ?_ ?_
  · simp only [map_smul, map_sub]
    match_scalars <;> field_simp <;> ring
  · change x + t • t⁻¹ • (v - x) = v
    rw [smul_smul, mul_inv_cancel₀ h0, one_smul, add_sub_cancel]

theorem trInv_tr {w : W × V} (hw : 0 < A.height w) (p : W × V) :
    A.trInv w (A.tr w p) = p := by
  obtain ⟨t, ht0, ht, ht2⟩ := exists_sq hw
  have h0 : t ≠ 0 := ht0.ne'
  obtain ⟨z, x⟩ := w
  obtain ⟨k, v⟩ := p
  simp only [tr, trInv, ht]
  rw [ht2]
  refine Prod.ext ?_ ?_
  · simp only [add_sub_cancel_left, map_smul]
    match_scalars <;> field_simp <;> ring
  · change t⁻¹ • (x + t • v - x) = v
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The motions form a group that acts simply transitively. -/
theorem tr_tr {w p : W × V} (hw : 0 < A.height w) (hp : 0 < A.height p) (r : W × V) :
    A.tr (A.tr w p) r = A.tr w (A.tr p r) := by
  have h1 := A.height_tr hw p
  have h2 : √(A.height (A.tr w p)) = √(A.height w) * √(A.height p) := by
    rw [h1, Real.sqrt_mul hw.le]
  obtain ⟨t, -, ht, ht2⟩ := exists_sq hw
  obtain ⟨s, -, hs, hs2⟩ := exists_sq hp
  have h3 : A.tr (A.tr w p) r = (A.height (A.tr w p) • (r.1 - A.one) + (A.tr w p).1 -
      A.height (A.tr w p) • A.one + (2 * √(A.height (A.tr w p))) • A.star (A.tr w p).2 r.2,
      (A.tr w p).2 + √(A.height (A.tr w p)) • r.2) := rfl
  rw [h3, h2, h1]
  obtain ⟨z, x⟩ := w
  obtain ⟨k, v⟩ := p
  obtain ⟨l, u⟩ := r
  simp only [tr, ht, hs]
  rw [ht2, hs2]
  refine Prod.ext ?_ ?_
  · have e : A.star (x + t • v) u = A.star x u + t • A.star v u := by
      rw [A.star_add_fst, A.star_smul_fst]
    simp only [e]
    simp only [map_add, map_smul]
    module
  · change x + t • v + (t * s) • u = x + t • (v + s • u)
    module

theorem trInv_trInv {w p : W × V} (hw : 0 < A.height w) (hp : 0 < A.height p) (r : W × V) :
    A.trInv (A.trInv w p) (A.trInv w r) = A.trInv p r := by
  have h1 := A.height_tr hw (A.trInv w p)
  rw [A.tr_trInv hw] at h1
  have h2 : 0 < A.height (A.trInv w p) := by
    rw [h1] at hp
    exact (mul_pos_iff_of_pos_left hw).1 hp
  have h3 := A.tr_tr hw h2 (A.trInv p r)
  rw [A.tr_trInv hw, A.tr_trInv hp] at h3
  have h4 := congrArg (fun q => A.trInv (A.trInv w p) (A.trInv w q)) h3
  simp only [A.trInv_tr hw, A.trInv_tr h2] at h4
  exact h4

/-- The kernel is multiplied by a constant. -/
theorem ker_tr {w : W × V} (hw : 0 < A.height w) (p q : W × V) :
    A.ker (A.tr w p) (A.tr w q) = A.height w ^ 2 * A.ker p q := by
  obtain ⟨t, -, ht, ht2⟩ := exists_sq hw
  have h1 : A.conj w.1 = (2 * (A.height w + 1 + ‖w.2‖ ^ 2)) • A.one - w.1 := by
    have h : ⟪w.1, A.one⟫ = A.height w + 1 + ‖w.2‖ ^ 2 := by
      rw [height]
      ring
    rw [conj, h]
  have e : (A.tr w p).1 + A.conj (A.tr w q).1 - (2 : ℝ) • A.one -
      (2 : ℝ) • A.star (A.tr w q).2 (A.tr w p).2 = A.height w •
        (p.1 + A.conj q.1 - (2 : ℝ) • A.one - (2 : ℝ) • A.star q.2 p.2) := by
    have e1 : A.star (w.2 + t • q.2) (w.2 + t • p.2) = ‖w.2‖ ^ 2 • A.one + t • A.star w.2 p.2 +
        t • A.star q.2 w.2 + (t * t) • A.star q.2 p.2 := by
      have e2 : ∀ y, A.star (w.2 + t • q.2) y = A.star w.2 y + t • A.star q.2 y := fun y => by
        rw [A.star_add_fst, A.star_smul_fst]
      rw [e2, map_add, map_add, map_smul, map_smul, A.star_self]
      module
    simp only [tr, ht, A.conj_add, A.conj_sub, A.conj_smul, A.conj_one, A.conj_star, e1, h1]
    rw [ht2]
    module
  rw [ker, e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ker]

/-! ### The image of the centre -/

theorem cay_zero : A.cay 0 = ((2 : ℝ) • A.one, 0) := by
  simp [cay, ivs, A.norm_one]

theorem cayInv_two : A.cayInv ((2 : ℝ) • A.one, 0) = 0 := by
  rw [← A.cay_zero, A.cayInv_cay]
  rw [Prod.fst_zero, sub_zero, ← norm_ne_zero_iff, A.norm_one]
  exact one_ne_zero

theorem trInv_self {w : W × V} (hw : 0 < A.height w) : A.trInv w w = ((2 : ℝ) • A.one, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [trInv, sub_self, map_zero, smul_zero, sub_zero, zero_add]
    rw [smul_smul, inv_mul_cancel₀ hw.ne']
    module
  · simp only [trInv, sub_self, smul_zero]

theorem height_two : A.height ((2 : ℝ) • A.one, 0) = 1 := by
  simp only [height, real_inner_smul_left, A.inner_one_one, norm_zero]
  norm_num

theorem trInv_two (p : W × V) : A.trInv ((2 : ℝ) • A.one, 0) p = p := by
  refine Prod.ext ?_ ?_
  · simp only [trInv, A.height_two, map_zero, zero_apply]
    module
  · simp only [trInv, A.height_two, Real.sqrt_one, sub_zero, inv_one, one_smul]

/-- A point of the closed Siegel domain is not on `z = 0`. -/
theorem fst_ne_zero {w : W × V} (hw : 0 ≤ A.height w) : w.1 ≠ 0 := by
  intro h
  rw [height, h, inner_zero_left] at hw
  linarith [sq_nonneg ‖w.2‖]

end QuaternionicCayleyMERigidity.Lib.Taut.Plane.Comp
