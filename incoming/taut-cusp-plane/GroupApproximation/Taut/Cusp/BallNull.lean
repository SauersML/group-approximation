import GroupApproximation.Taut.Boundary.Axis
import GroupApproximation.Taut.Lattice.Proper
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The horospheres of hyperbolic space, in terms of the form

Let `ξ` be a point at infinity of the hyperbolic space of dimension `n` over the real or complex
numbers or the quaternions, and let `p = (1, ξ)` and `q = (1, -ξ)`. These are null vectors of the
form with `⟨p, q⟩ = 2`. For `g` in the group of the form let

* `lev ξ g = -log ‖λ‖`, if `g p = p λ`;
* `gau ξ g = √‖⟨q, g q⟩‖`.

If `g` and `h` keep the horospheres of `ξ`, then `gau ξ (g h) ≤ gau ξ g + gau ξ h` (`gau_mul_le`).
This is an inequality for null vectors (`sqrt_form_le`): it follows from the inequality of Cauchy
and Schwarz for the components orthogonal to `p` and `q`. For the Heisenberg groups the inequality
is due to J. Cygan (1981).
-/

open Filter Topology
open scoped Matrix RealInnerProductSpace

namespace GroupApproximation.Taut.Cusp.Ball

open Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-! ### The part orthogonal to two null vectors -/

/-- The part of a vector that is orthogonal to `(1, ξ)` and `(1, -ξ)`. -/
noncomputable def mid (ξ : Bdry K n) (X : Fin (n + 1) → K) : Fin (n + 1) → K :=
  X - (2⁻¹ : ℝ) • colMul (lift (ξ : V K n)) (form (lift (anti ξ : V K n)) X) -
    (2⁻¹ : ℝ) • colMul (lift (anti ξ : V K n)) (form (lift (ξ : V K n)) X)

theorem form_mid (ξ : Bdry K n) (X : Fin (n + 1) → K) : form (lift (ξ : V K n)) (mid ξ X) = 0 := by
  rw [mid, form_sub_right, form_sub_right, form_smul_right, form_smul_right, form_colMul_right,
    form_colMul_right, form_lift_self, form_lift_anti, zero_mul, smul_zero, sub_zero,
    smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, sub_self]

theorem form_anti_mid (ξ : Bdry K n) (X : Fin (n + 1) → K) :
    form (lift (anti ξ : V K n)) (mid ξ X) = 0 := by
  rw [mid, form_sub_right, form_sub_right, form_smul_right, form_smul_right, form_colMul_right,
    form_colMul_right, form_lift_self, form_anti_lift, zero_mul, smul_zero, sub_zero,
    smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul, sub_self]

theorem eq_add_mid (ξ : Bdry K n) (X : Fin (n + 1) → K) :
    X = (2⁻¹ : ℝ) • colMul (lift (ξ : V K n)) (form (lift (anti ξ : V K n)) X) + mid ξ X +
      (2⁻¹ : ℝ) • colMul (lift (anti ξ : V K n)) (form (lift (ξ : V K n)) X) := by
  rw [mid]
  abel

theorem form_eq_mid (ξ : Bdry K n) (X Y : Fin (n + 1) → K) :
    form X Y = (2⁻¹ : ℝ) • (star (form (lift (anti ξ : V K n)) X) * form (lift (ξ : V K n)) Y +
      star (form (lift (ξ : V K n)) X) * form (lift (anti ξ : V K n)) Y) +
        form (mid ξ X) (mid ξ Y) := by
  obtain ⟨M, hM⟩ : ∃ M, M = mid ξ X := ⟨_, rfl⟩
  have h1 : form M (lift (ξ : V K n)) = 0 := by rw [hM, ← star_form, form_mid, star_zero]
  have h2 : form M (lift (anti ξ : V K n)) = 0 := by
    rw [hM, ← star_form, form_anti_mid, star_zero]
  have h3 : form M (mid ξ Y) = form M Y := by
    rw [mid, form_sub_right, form_sub_right, form_smul_right, form_smul_right, form_colMul_right,
      form_colMul_right, h1, h2, zero_mul, zero_mul, smul_zero, sub_zero, sub_zero]
  have h4 : form M Y = form X Y -
      (2⁻¹ : ℝ) • (star (form (lift (anti ξ : V K n)) X) * form (lift (ξ : V K n)) Y) -
        (2⁻¹ : ℝ) • (star (form (lift (ξ : V K n)) X) * form (lift (anti ξ : V K n)) Y) := by
    rw [hM, mid, form_sub_left, form_sub_left, form_smul_left, form_smul_left, form_colMul_left,
      form_colMul_left]
  rw [← hM, h3, h4, smul_add]
  abel

/-- On the vectors orthogonal to `(1, ξ)` and `(1, -ξ)` the form is definite. -/
theorem form_perp {ξ : Bdry K n} {X : Fin (n + 1) → K} (h1 : form (lift (ξ : V K n)) X = 0)
    (h2 : form (lift (anti ξ : V K n)) X = 0) (Y : Fin (n + 1) → K) :
    form X Y = -hdot (tl X) (tl Y) := by
  rw [form_eq, (perp_of_form h1 h2).1, star_zero, zero_mul, zero_sub]

theorem norm_form_mid_le (ξ : Bdry K n) (X Y : Fin (n + 1) → K) :
    ‖form (mid ξ X) (mid ξ Y)‖ ≤ ‖tl (mid ξ X)‖ * ‖tl (mid ξ Y)‖ := by
  rw [form_perp (form_mid ξ X) (form_anti_mid ξ X), norm_neg]
  exact norm_hdot_le _ _

/-- The part of a null vector that is orthogonal to `(1, ξ)` and `(1, -ξ)`. -/
theorem sq_norm_mid_le (ξ : Bdry K n) {X : Fin (n + 1) → K} (h : form X X = 0) :
    ‖tl (mid ξ X)‖ ^ 2 ≤ ‖form (lift (anti ξ : V K n)) X‖ * ‖form (lift (ξ : V K n)) X‖ := by
  have h1 := form_eq_mid ξ X X
  rw [h, star_mul_add_star_mul, form_perp (form_mid ξ X) (form_anti_mid ξ X), hdot_self, smul_smul,
    ← sub_eq_add_neg, ← sub_smul] at h1
  have h2 : 2⁻¹ * (2 * ⟪form (lift (anti ξ : V K n)) X, form (lift (ξ : V K n)) X⟫) -
      ‖tl (mid ξ X)‖ ^ 2 = 0 := (smul_eq_zero.1 h1.symm).resolve_right one_ne_zero
  have h3 := real_inner_le_norm (form (lift (anti ξ : V K n)) X) (form (lift (ξ : V K n)) X)
  linarith

/-- **The inequality of Cygan for null vectors.** -/
theorem sqrt_form_le (ξ : Bdry K n) {X Y : Fin (n + 1) → K} (hX : form X X = 0)
    (hY : form Y Y = 0) (hX2 : ‖form (lift (ξ : V K n)) X‖ = 2)
    (hY2 : ‖form (lift (ξ : V K n)) Y‖ = 2) :
    √‖form X Y‖ ≤ √‖form (lift (anti ξ : V K n)) X‖ + √‖form (lift (anti ξ : V K n)) Y‖ := by
  obtain ⟨s, hs⟩ : ∃ s, s = √‖form (lift (anti ξ : V K n)) X‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = √‖form (lift (anti ξ : V K n)) Y‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have hs2 : ‖form (lift (anti ξ : V K n)) X‖ = s ^ 2 := by rw [hs, Real.sq_sqrt (norm_nonneg _)]
  have ht2 : ‖form (lift (anti ξ : V K n)) Y‖ = t ^ 2 := by rw [ht, Real.sq_sqrt (norm_nonneg _)]
  have h1 := sq_norm_mid_le ξ hX
  have h2 := sq_norm_mid_le ξ hY
  rw [hX2, hs2] at h1
  rw [hY2, ht2] at h2
  have h3 : ‖tl (mid ξ X)‖ * ‖tl (mid ξ Y)‖ ≤ 2 * (s * t) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (‖tl (mid ξ X)‖ * ‖tl (mid ξ Y)‖) ^ 2 = ‖tl (mid ξ X)‖ ^ 2 * ‖tl (mid ξ Y)‖ ^ 2 := by ring
      _ ≤ s ^ 2 * 2 * (t ^ 2 * 2) := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      _ = (2 * (s * t)) ^ 2 := by ring
  have h4 : ‖form X Y‖ ≤ (s + t) ^ 2 := by
    rw [form_eq_mid ξ X Y]
    refine (norm_add_le _ _).trans ((add_le_add ?_ ((norm_form_mid_le ξ X Y).trans h3)).trans_eq
      (by ring : s ^ 2 + t ^ 2 + 2 * (s * t) = (s + t) ^ 2))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h5 := norm_add_le
      (star (form (lift (anti ξ : V K n)) X) * form (lift (ξ : V K n)) Y)
      (star (form (lift (ξ : V K n)) X) * form (lift (anti ξ : V K n)) Y)
    rw [norm_mul, norm_mul, norm_star_eq, norm_star_eq, hX2, hY2, hs2, ht2] at h5
    linarith
  rw [← hs, ← ht]
  exact Real.sqrt_le_iff.2 ⟨add_nonneg hs0 ht0, h4⟩

/-! ### The level and the gauge -/

theorem mul_mulVec (g h : hypGroup K n) (X : Fin (n + 1) → K) :
    (g * h).1.1 *ᵥ X = g.1.1 *ᵥ (h.1.1 *ᵥ X) := by
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem one_mulVec (X : Fin (n + 1) → K) : (1 : hypGroup K n).1.1 *ᵥ X = X := Matrix.one_mulVec X

theorem ext_mulVec {g h : hypGroup K n} (H : ∀ X, g.1.1 *ᵥ X = h.1.1 *ᵥ X) : g = h :=
  Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun _ => H _))

/-- An element that fixes `ξ` multiplies `(1, ξ)` by a scalar. -/
theorem mulVec_of_fix {g : hypGroup K n} {ξ : Bdry K n} (h : g • ξ = ξ) :
    g.1.1 *ᵥ lift (ξ : V K n) = colMul (lift (ξ : V K n)) (den g (ξ : V K n)) := by
  have h1 := mulVec_lift g ξ.norm_eq.le
  rwa [← Bdry.val_smul, h] at h1

theorem den_pos (g : hypGroup K n) (ξ : Bdry K n) : 0 < ‖den g (ξ : V K n)‖ :=
  norm_pos_iff.2 (den_ne_zero g ξ.norm_eq.le)

/-- The level: minus the logarithm of the factor of `(1, ξ)`. -/
noncomputable def lev (ξ : Bdry K n) (g : hypGroup K n) : ℝ := -Real.log ‖den g (ξ : V K n)‖

theorem lev_mul {ξ : Bdry K n} (g : hypGroup K n) {h : hypGroup K n} (hh : h • ξ = ξ) :
    lev ξ (g * h) = lev ξ g + lev ξ h := by
  have h1 := den_mul g h ξ.norm_eq.le
  rw [← Bdry.val_smul, hh] at h1
  rw [lev, h1, norm_mul, Real.log_mul (den_pos g ξ).ne' (den_pos h ξ).ne', lev, lev, neg_add]

theorem continuous_lev (ξ : Bdry K n) : Continuous (lev ξ) :=
  ((continuous_den_uncurry.comp (continuous_id.prodMk continuous_const)).norm.log
    fun g => (den_pos g ξ).ne').neg

theorem norm_den_of_lev {ξ : Bdry K n} {g : hypGroup K n} (h : lev ξ g = 0) :
    ‖den g (ξ : V K n)‖ = 1 :=
  Real.eq_one_of_pos_of_log_eq_zero (den_pos g ξ) (neg_eq_zero.1 h)

/-- The gauge: the square root of the norm of `⟨q, g q⟩`. -/
noncomputable def gau (ξ : Bdry K n) (g : hypGroup K n) : ℝ :=
  √‖form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n))‖

theorem gau_nonneg (ξ : Bdry K n) (g : hypGroup K n) : 0 ≤ gau ξ g := Real.sqrt_nonneg _

theorem sq_gau (ξ : Bdry K n) (g : hypGroup K n) :
    gau ξ g ^ 2 = ‖form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n))‖ :=
  Real.sq_sqrt (norm_nonneg _)

theorem gau_inv (ξ : Bdry K n) (g : hypGroup K n) : gau ξ g⁻¹ = gau ξ g := by
  rw [gau, gau, ← norm_star_eq, star_form, form_inv_mulVec]

theorem continuous_mulVec_const (X : Fin (n + 1) → K) :
    Continuous fun g : hypGroup K n => g.1.1 *ᵥ X :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_mulVec continuous_const

theorem continuous_form_right (X : Fin (n + 1) → K) : Continuous fun Y => form X Y := by
  have h : (fun Y => form X Y) = fun Y : Fin (n + 1) → K => ∑ j, row X j * Y j :=
    funext fun Y => (sum_row X Y).symm
  rw [h]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem continuous_gau (ξ : Bdry K n) : Continuous (gau ξ) :=
  ((continuous_form_right _).comp (continuous_mulVec_const _)).norm.sqrt

/-- An element that keeps the horospheres of `ξ` keeps the norm of the product with `(1, ξ)`. -/
theorem norm_form_mulVec {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) (h : lev ξ g = 0)
    (X : Fin (n + 1) → K) :
    ‖form (lift (ξ : V K n)) (g.1.1 *ᵥ X)‖ = ‖form (lift (ξ : V K n)) X‖ := by
  have h1 := form_mulVec g (lift (ξ : V K n)) X
  rw [mulVec_of_fix hg, form_colMul_left] at h1
  rw [← h1, norm_mul, norm_star_eq, norm_den_of_lev h, one_mul]

theorem norm_two_smul_one : ‖(2 : ℝ) • (1 : K)‖ = 2 := by
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]

theorem norm_form_mulVec_anti {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ)
    (h : lev ξ g = 0) : ‖form (lift (ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n))‖ = 2 := by
  rw [norm_form_mulVec hg h, form_lift_anti, norm_two_smul_one]

theorem lev_one (ξ : Bdry K n) : lev ξ (1 : hypGroup K n) = 0 := by
  rw [lev, den_one, norm_one, Real.log_one, neg_zero]

theorem lev_inv {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) (h : lev ξ g = 0) :
    lev ξ g⁻¹ = 0 := by
  have h1 := lev_mul g⁻¹ hg
  rwa [inv_mul_cancel, lev_one, h, add_zero, eq_comm] at h1

/-- **The gauge is subadditive.** -/
theorem gau_mul_le {ξ : Bdry K n} {g h : hypGroup K n} (hg : g • ξ = ξ) (hg0 : lev ξ g = 0)
    (hh : h • ξ = ξ) (hh0 : lev ξ h = 0) : gau ξ (g * h) ≤ gau ξ g + gau ξ h := by
  have hg' : g⁻¹ • ξ = ξ := inv_smul_eq_iff.2 hg.symm
  have h1 := sqrt_form_le ξ (X := g⁻¹.1.1 *ᵥ lift (anti ξ : V K n))
    (Y := h.1.1 *ᵥ lift (anti ξ : V K n)) (by rw [form_mulVec, form_lift_self])
    (by rw [form_mulVec, form_lift_self]) (norm_form_mulVec_anti hg' (lev_inv hg hg0))
    (norm_form_mulVec_anti hh hh0)
  rw [form_inv_mulVec, ← mul_mulVec] at h1
  rw [← gau_inv ξ g]
  exact h1

/-- The corner of the matrix of an element that keeps the horospheres. -/
theorem norm_corner_le {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) (h : lev ξ g = 0) :
    ‖g.1.1 0 0‖ ≤ 1 + gau ξ g ^ 2 := by
  have e : (Pi.single 0 1 : Fin (n + 1) → K) =
      (2⁻¹ : ℝ) • (lift (ξ : V K n) + lift (anti ξ : V K n)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Pi.single_eq_same, Pi.smul_apply, Pi.add_apply, lift_zero, lift_zero,
        ← two_smul ℝ (1 : K), smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]
    · rw [single_zero_succ, Pi.smul_apply, Pi.add_apply, lift_succ, lift_succ, anti_val,
        PiLp.neg_apply, add_neg_cancel, smul_zero]
  have h1 : g.1.1 0 0 = (2⁻¹ : ℝ) • (2⁻¹ : ℝ) •
      (form (lift (ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n)) +
        (form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (ξ : V K n)) +
          form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n)))) := by
    have h2 : g.1.1 0 0 = form (Pi.single 0 1) (g.1.1 *ᵥ Pi.single 0 1) := by
      rw [form_single_zero_left, mulVec_single_apply]
    have h3 : form (lift (ξ : V K n)) (g.1.1 *ᵥ lift (ξ : V K n)) = 0 := by
      rw [mulVec_of_fix hg, form_colMul_right, form_lift_self, zero_mul]
    rw [h2, e, Matrix.mulVec_smul, Matrix.mulVec_add, form_smul_left, form_smul_right,
      form_add_left, form_add_right, form_add_right, h3, zero_add]
  have h4 := norm_form_mulVec_anti hg h
  have h5 : ‖form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (ξ : V K n))‖ = 2 := by
    rw [mulVec_of_fix hg, form_colMul_right, form_anti_lift, norm_mul, norm_two_smul_one,
      norm_den_of_lev h, mul_one]
  have h6 := norm_add₃_le (a := form (lift (ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n)))
    (b := form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (ξ : V K n)))
    (c := form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n)))
  rw [h4, h5, ← sq_gau, add_assoc] at h6
  rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith [sq_nonneg (gau ξ g)]

theorem isClosed_fix (ξ : Bdry K n) : IsClosed {g : hypGroup K n | g • ξ = ξ} :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem isCompact_gau (ξ : Bdry K n) (R : ℝ) :
    IsCompact {g : hypGroup K n | (g • ξ = ξ ∧ lev ξ g = 0) ∧ gau ξ g ≤ R} := by
  refine (isCompact_setOf_norm_entry_le (1 + R ^ 2)).of_isClosed_subset
    (((isClosed_fix ξ).inter (isClosed_eq (continuous_lev ξ) continuous_const)).inter
      (isClosed_le (continuous_gau ξ) continuous_const)) fun g hg => ?_
  have h1 : gau ξ g ≤ R := hg.2
  exact (norm_corner_le hg.1.1 hg.1.2).trans
    (add_le_add le_rfl (pow_le_pow_left₀ (gau_nonneg ξ g) h1 2))

/-! ### The translations -/

/-- The translations along the line from `-ξ` to `ξ`, away from `ξ`. -/
noncomputable def trans (ξ : Bdry K n) (s : ℝ) : hypGroup K n := boost (geo ξ (-s))

theorem trans_lift (ξ : Bdry K n) (s : ℝ) :
    (trans ξ s).1.1 *ᵥ lift (ξ : V K n) = Real.exp (-s) • lift (ξ : V K n) := boost_geo_lift ξ (-s)

theorem trans_anti (ξ : Bdry K n) (s : ℝ) :
    (trans ξ s).1.1 *ᵥ lift (anti ξ : V K n) = Real.exp s • lift (anti ξ : V K n) := by
  rw [trans, boost_geo_anti, neg_neg]

theorem trans_perp {ξ : Bdry K n} (s : ℝ) {X : Fin (n + 1) → K}
    (h1 : form (lift (ξ : V K n)) X = 0) (h2 : form (lift (anti ξ : V K n)) X = 0) :
    (trans ξ s).1.1 *ᵥ X = X := boost_geo_perp (-s) h1 h2

/-- An element is determined by its values on `(1, ξ)`, `(1, -ξ)` and the vectors orthogonal to
both. -/
theorem ext_of_perp {ξ : Bdry K n} {g h : hypGroup K n}
    (h1 : g.1.1 *ᵥ lift (ξ : V K n) = h.1.1 *ᵥ lift (ξ : V K n))
    (h2 : g.1.1 *ᵥ lift (anti ξ : V K n) = h.1.1 *ᵥ lift (anti ξ : V K n))
    (h3 : ∀ X, form (lift (ξ : V K n)) X = 0 → form (lift (anti ξ : V K n)) X = 0 →
      g.1.1 *ᵥ X = h.1.1 *ᵥ X) : g = h := by
  refine ext_mulVec fun X => ?_
  rw [eq_add_mid ξ X]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_colMul, h1, h2,
    h3 _ (form_mid ξ X) (form_anti_mid ξ X)]

theorem trans_add (ξ : Bdry K n) (s t : ℝ) : trans ξ (s + t) = trans ξ s * trans ξ t := by
  refine ext_of_perp (ξ := ξ) ?_ ?_ fun X h1 h2 => ?_
  · rw [mul_mulVec, trans_lift, trans_lift, Matrix.mulVec_smul, trans_lift, smul_smul,
      ← Real.exp_add, neg_add_rev]
  · rw [mul_mulVec, trans_anti, trans_anti, Matrix.mulVec_smul, trans_anti, smul_smul,
      ← Real.exp_add, add_comm s t]
  · rw [mul_mulVec, trans_perp _ h1 h2, trans_perp _ h1 h2, trans_perp _ h1 h2]

theorem trans_zero (ξ : Bdry K n) : trans ξ 0 = 1 := by
  rw [trans, neg_zero, geo_zero, boost_zero]

theorem trans_neg (ξ : Bdry K n) (s : ℝ) : trans ξ (-s) = (trans ξ s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← trans_add, neg_add_cancel, trans_zero]

theorem trans_smul (ξ : Bdry K n) (s : ℝ) : trans ξ s • ξ = ξ :=
  Rep.smul_eq (rep_lift ξ) (by
    rw [trans_lift]
    exact rep_smul (Real.exp_pos _).ne' ξ)

theorem lev_trans (ξ : Bdry K n) (s : ℝ) : lev ξ (trans ξ s) = s := by
  rw [lev, den, trans_lift, Pi.smul_apply, lift_zero, norm_smul, norm_one, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg]

theorem continuous_trans (ξ : Bdry K n) : Continuous (trans ξ) := by
  have h1 : Continuous fun s : ℝ => (ξ, -s) := continuous_const.prodMk continuous_neg
  have h0 := (continuous_geo (K := K) (n := n)).comp h1
  have h2 : Continuous fun s : ℝ => geo ξ (-s) := h0
  have h3 : Continuous fun s : ℝ => boost (geo ξ (-s)) := continuous_boost.comp h2
  have h4 : trans ξ = fun s : ℝ => boost (geo ξ (-s)) := by
    funext s
    rw [trans]
  rw [h4]
  exact h3

theorem gau_conj (ξ : Bdry K n) (g : hypGroup K n) (s : ℝ) :
    gau ξ (trans ξ s * g * trans ξ (-s)) = Real.exp (-s) * gau ξ g := by
  have h1 : form (lift (anti ξ : V K n))
      ((trans ξ s * g * trans ξ (-s)).1.1 *ᵥ lift (anti ξ : V K n)) =
        (Real.exp (-s) * Real.exp (-s)) •
          form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (anti ξ : V K n)) := by
    rw [mul_mulVec, mul_mulVec, ← form_inv_mulVec, ← trans_neg, trans_anti, Matrix.mulVec_smul,
      form_smul_left, form_smul_right, smul_smul]
  rw [gau, h1, norm_smul, Real.norm_of_nonneg (mul_self_nonneg _),
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos _).le, gau]

end GroupApproximation.Taut.Cusp.Ball
