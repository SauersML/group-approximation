import GroupApproximation.Taut.Cusp.BallNull
import GroupApproximation.Taut.Frame.IsomBoundary

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The decompositions of the group of the hyperbolic form

Let `K₀` be the stabiliser of the centre and `P` the stabiliser of the point `ξ` at infinity.

* For `ξ` and `η` at infinity there is `k` in `K₀` that takes `ξ` to `η` and `-ξ` to `-η`
  (`exists_turn`).
* `G = P K₀` (`exists_iwasawa`), and `G = K₀ A K₀`, where `A` is the group of the translations along
  the line from `-ξ` to `ξ` (`exists_cartan`).
* An element that exchanges `ξ` and `-ξ` turns the translations around (`conj_trans_anti`), and an
  element that does not fix `ξ` is in `U w P`, where `U` is the group of the elements that keep the
  horospheres of `ξ` (`exists_bruhat`).

These are the classical decompositions of Iwasawa, Cartan and Bruhat.
-/

open Filter Topology
open scoped Matrix

namespace GroupApproximation.Taut.Cusp.Ball

open Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

theorem lift_add_anti (ξ : Bdry K n) :
    lift (ξ : V K n) + lift (anti ξ : V K n) = (2 : ℝ) • Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Pi.smul_apply, Pi.single_eq_same, Pi.add_apply, lift_zero, lift_zero, two_smul]
  · rw [Pi.smul_apply, single_zero_succ, Pi.add_apply, lift_succ, lift_succ, anti_val,
      PiLp.neg_apply, add_neg_cancel, smul_zero]

theorem colMul_smul (t : ℝ) (X : Fin (n + 1) → K) (c : K) : colMul (t • X) c = t • colMul X c :=
  funext fun i => smul_mul_assoc t (X i) c

theorem colMul_add (X Y : Fin (n + 1) → K) (c : K) :
    colMul (X + Y) c = colMul X c + colMul Y c := funext fun i => add_mul (X i) (Y i) c

/-- An element that multiplies the first basis vector by a scalar fixes the centre. -/
theorem smul_zero_of_mulVec {g : hypGroup K n} {c : K} (hc : c ≠ 0)
    (h : g.1.1 *ᵥ Pi.single 0 1 = colMul (Pi.single 0 1) c) : g • (0 : Hyp K n) = 0 := by
  refine Hyp.ext ?_
  have h1 : ((g • (0 : Hyp K n) : Hyp K n) : V K n) = frac g (0 : V K n) := rfl
  have h2 : ((0 : Hyp K n) : V K n) = (0 : V K n) := rfl
  rw [h1, h2, frac, lift_val_zero, h, proj_colMul _ hc, ← lift_val_zero, proj_lift]

/-- **The stabiliser of the centre moves the points at infinity, with their antipodes.** -/
theorem exists_turn [Infinite (Bdry K n)] (ξ η : Bdry K n) :
    ∃ k : hypGroup K n, k • (0 : Hyp K n) = 0 ∧ k • ξ = η ∧ k • anti ξ = anti η := by
  haveI := isPretransitive_bdry (K := K) (n := n)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (hypGroup K n) ξ η
  have hb : g • anti ξ ≠ η := fun h => ne_anti ξ (smul_left_cancel g (hg.trans h.symm))
  obtain ⟨u, hu, hu', -⟩ := exists_fix η hb (trans η 1) (t := Real.exp (-1)) abs_exp_neg_one_lt
    (trans_lift η 1) fun v h1 h2 => trans_perp 1 h1 h2
  obtain ⟨h, hh⟩ : ∃ h, h = u⁻¹ * g := ⟨_, rfl⟩
  have h1 : h • ξ = η := by rw [hh, mul_smul, hg, inv_smul_eq_iff, hu]
  have h2 : h • anti ξ = anti η := by rw [hh, mul_smul, inv_smul_eq_iff, hu']
  have e1 := mulVec_lift h ξ.norm_eq.le
  have e2 := mulVec_lift h (anti ξ).norm_eq.le
  rw [← Bdry.val_smul, h1] at e1
  rw [← Bdry.val_smul, h2] at e2
  obtain ⟨c, hc⟩ : ∃ c, c = den h (ξ : V K n) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = den h (anti ξ : V K n) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ den_ne_zero h ξ.norm_eq.le
  rw [← hc] at e1
  rw [← hd] at e2
  have h3 : star c * d = 1 := by
    have h4 := form_mulVec h (lift (ξ : V K n)) (lift (anti ξ : V K n))
    rw [e1, e2, form_colMul, form_lift_anti, form_lift_anti, mul_smul_comm, mul_one,
      smul_mul_assoc] at h4
    exact smul_right_injective K (two_ne_zero' ℝ) h4
  have h5 : d = (‖c‖ ^ 2)⁻¹ • c := by
    have h6 : star c * ((‖c‖ ^ 2)⁻¹ • c) = 1 := by
      rw [mul_smul_comm, IsHypScalar.star_mul_self_eq, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hc0)), one_smul]
    exact mul_left_cancel₀ (star_ne_zero.2 hc0) (h3.trans h6.symm)
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log ‖c‖ := ⟨_, rfl⟩
  have hes : Real.exp s = ‖c‖ := by rw [hs, Real.exp_log hpos]
  have hη : trans η s • anti η = anti η := Rep.smul_eq (rep_lift (anti η)) (by
    rw [trans_anti]
    exact rep_smul (Real.exp_pos _).ne' (anti η))
  refine ⟨trans η s * h, ?_, by rw [mul_smul, h1, trans_smul], by rw [mul_smul, h2, hη]⟩
  have h7 : ‖c‖⁻¹ • c ≠ 0 := smul_ne_zero (inv_ne_zero hpos.ne') hc0
  refine smul_zero_of_mulVec h7 (smul_right_injective (Fin (n + 1) → K) (two_ne_zero' ℝ) ?_)
  have hne : ‖c‖ ≠ 0 := hpos.ne'
  have h8 : ‖c‖ * (‖c‖ ^ 2)⁻¹ = ‖c‖⁻¹ := by
    field_simp
  change (2 : ℝ) • ((trans η s * h).1.1 *ᵥ Pi.single 0 1) =
    (2 : ℝ) • colMul (Pi.single 0 1) (‖c‖⁻¹ • c)
  rw [← Matrix.mulVec_smul, ← lift_add_anti ξ, ← colMul_smul, ← lift_add_anti η, mul_mulVec,
    Matrix.mulVec_add, e1, e2, Matrix.mulVec_add, mulVec_colMul, mulVec_colMul, trans_lift,
    trans_anti, colMul_add, Real.exp_neg, hes, h5]
  congr 1
  · funext i
    simp only [colMul_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm]
  · funext i
    rw [colMul_apply, colMul_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_smul, h8]

theorem trans_anti_eq (ξ : Bdry K n) (s : ℝ) : trans (anti ξ) s = trans ξ (-s) := by
  rw [trans, trans, geo_anti, neg_neg]

/-- An element that takes `ξ` to `η` and `-ξ` to `-η` takes the translations to each other. -/
theorem conj_trans {ξ η : Bdry K n} {k : hypGroup K n} (h1 : k • ξ = η)
    (h2 : k • anti ξ = anti η) (s : ℝ) : k * trans ξ s * k⁻¹ = trans η s := by
  have e : ∀ {X Y : Fin (n + 1) → K} {c : K} {t : ℝ}, c ≠ 0 → k.1.1 *ᵥ X = colMul Y c →
      (trans ξ s).1.1 *ᵥ X = t • X → (k * trans ξ s * k⁻¹).1.1 *ᵥ Y = t • Y := by
    intro X Y c t hc hX ht
    have h3 : Y = k.1.1 *ᵥ colMul X c⁻¹ := by
      rw [mulVec_colMul, hX]
      funext i
      rw [colMul_apply, colMul_apply, mul_inv_cancel_right₀ hc]
    have h4 : k⁻¹.1.1 *ᵥ Y = colMul X c⁻¹ := by
      rw [h3, ← mul_mulVec, inv_mul_cancel, one_mulVec]
    rw [mul_mulVec, mul_mulVec, h4, mulVec_colMul, ht, colMul_smul, Matrix.mulVec_smul, ← h3]
  have e1 := mulVec_lift k ξ.norm_eq.le
  have e2 := mulVec_lift k (anti ξ).norm_eq.le
  rw [← Bdry.val_smul, h1] at e1
  rw [← Bdry.val_smul, h2] at e2
  refine ext_of_perp (ξ := η) ?_ ?_ fun X hX1 hX2 => ?_
  · rw [e (den_ne_zero k ξ.norm_eq.le) e1 (trans_lift ξ s), trans_lift]
  · rw [e (den_ne_zero k (anti ξ).norm_eq.le) e2 (trans_anti ξ s), trans_anti]
  · have h3 : form (lift (ξ : V K n)) (k⁻¹.1.1 *ᵥ X) = 0 := by
      have h4 := form_inv_mulVec k⁻¹ (lift (ξ : V K n)) X
      rw [inv_inv, e1, form_colMul_left, hX1, mul_zero] at h4
      exact h4.symm
    have h5 : form (lift (anti ξ : V K n)) (k⁻¹.1.1 *ᵥ X) = 0 := by
      have h4 := form_inv_mulVec k⁻¹ (lift (anti ξ : V K n)) X
      rw [inv_inv, e2, form_colMul_left, hX2, mul_zero] at h4
      exact h4.symm
    rw [mul_mulVec, mul_mulVec, trans_perp s h3 h5, ← mul_mulVec, mul_inv_cancel, one_mulVec,
      trans_perp s hX1 hX2]

/-- An element that exchanges `ξ` and `-ξ` turns the translations around. -/
theorem conj_trans_anti {ξ : Bdry K n} {k : hypGroup K n} (h1 : k • ξ = anti ξ)
    (h2 : k • anti ξ = anti (anti ξ)) (s : ℝ) : k * trans ξ s * k⁻¹ = trans ξ (-s) := by
  rw [conj_trans h1 h2, trans_anti_eq]

/-- **The decomposition of Iwasawa.** -/
theorem exists_iwasawa [Infinite (Bdry K n)] (ξ : Bdry K n) (g : hypGroup K n) :
    ∃ p : hypGroup K n, p • ξ = ξ ∧ ∃ k : hypGroup K n, k • (0 : Hyp K n) = 0 ∧ g = p * k := by
  obtain ⟨k, hk, hk', -⟩ := exists_turn (g⁻¹ • ξ) ξ
  refine ⟨g * k⁻¹, ?_, k, hk, (inv_mul_cancel_right g k).symm⟩
  rw [mul_smul, ← hk', inv_smul_smul, hk', smul_inv_smul]

/-- **The decomposition of Cartan.** -/
theorem exists_cartan [Infinite (Bdry K n)] (ξ : Bdry K n) (g : hypGroup K n) :
    ∃ k : hypGroup K n, k • (0 : Hyp K n) = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧
      ∃ k' : hypGroup K n, k' • (0 : Hyp K n) = 0 ∧ g = k * trans ξ (-s) * k' := by
  haveI : Nontrivial (V K n) := Bdry.nontrivial ξ
  obtain ⟨η, hη⟩ := exists_geo (g • (0 : Hyp K n))
  obtain ⟨k, hk, h1, h2⟩ := exists_turn ξ η
  have hk' : k⁻¹ • (0 : Hyp K n) = 0 := inv_smul_eq_iff.2 hk.symm
  refine ⟨k, hk, _, dist_nonneg (x := (0 : Hyp K n)) (y := g • (0 : Hyp K n)),
    (k * trans ξ (-dist 0 (g • (0 : Hyp K n))))⁻¹ * g, ?_, by rw [mul_inv_cancel_left]⟩
  rw [mul_smul, inv_smul_eq_iff]
  have h3 : k * trans ξ (-dist 0 (g • (0 : Hyp K n))) =
      trans η (-dist 0 (g • (0 : Hyp K n))) * k := by
    rw [← conj_trans h1 h2, inv_mul_cancel_right]
  rw [h3, mul_smul, hk, trans, neg_neg, boost_smul_zero, hη]

/-- The elements in the unipotent part keep the horospheres. -/
theorem lev_eq_zero_of_tendsto {ξ : Bdry K n} {u : hypGroup K n} (hu : u • ξ = ξ)
    (h : Tendsto (fun k : ℕ => trans ξ 1 ^ k * u * (trans ξ 1 ^ k)⁻¹) atTop (𝓝 1)) :
    lev ξ u = 0 := by
  have hpow : ∀ k : ℕ, trans ξ 1 ^ k • ξ = ξ := fun k => by
    induction k with
    | zero => rw [pow_zero, one_smul]
    | succ k ih => rw [pow_succ, mul_smul, trans_smul, ih]
  have h1 : ∀ k : ℕ, lev ξ (trans ξ 1 ^ k * u * (trans ξ 1 ^ k)⁻¹) = lev ξ u := fun k => by
    have h2 : (trans ξ 1 ^ k)⁻¹ • ξ = ξ := inv_smul_eq_iff.2 (hpow k).symm
    have h3 := lev_mul (trans ξ 1 ^ k)⁻¹ (hpow k)
    rw [inv_mul_cancel, lev_one] at h3
    rw [lev_mul _ h2, lev_mul _ hu]
    linarith
  have h4 := ((continuous_lev ξ).tendsto 1).comp h
  rw [lev_one] at h4
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (h1 k).symm) h4

/-- For a point `b` other than `ξ` there is an element that keeps the horospheres of `ξ` and takes
`-ξ` to `b`. -/
theorem exists_flat (ξ : Bdry K n) {b : Bdry K n} (hb : b ≠ ξ) :
    ∃ u : hypGroup K n, (u • ξ = ξ ∧ lev ξ u = 0) ∧ u • anti ξ = b := by
  obtain ⟨u, hu, hu', h⟩ := exists_fix ξ hb (trans ξ 1) (t := Real.exp (-1)) abs_exp_neg_one_lt
    (trans_lift ξ 1) fun v h1 h2 => trans_perp 1 h1 h2
  exact ⟨u, ⟨hu, lev_eq_zero_of_tendsto hu h⟩, hu'⟩

/-- **The decomposition of Bruhat.** -/
theorem exists_bruhat {ξ : Bdry K n} {w : hypGroup K n} (hw : w • ξ = anti ξ) {g : hypGroup K n}
    (hg : g • ξ ≠ ξ) : ∃ u : hypGroup K n, u • ξ = ξ ∧ lev ξ u = 0 ∧
      ∃ p : hypGroup K n, p • ξ = ξ ∧ g = u * w * p := by
  obtain ⟨u, ⟨hu, hu0⟩, hu'⟩ := exists_flat ξ hg
  refine ⟨u, hu, hu0, (u * w)⁻¹ * g, ?_, (mul_inv_cancel_left (u * w) g).symm⟩
  rw [mul_smul, inv_smul_eq_iff, mul_smul, hw, hu']

end GroupApproximation.Taut.Cusp.Ball
