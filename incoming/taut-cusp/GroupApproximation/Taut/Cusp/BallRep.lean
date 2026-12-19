import GroupApproximation.Taut.Cusp.BallShear
import GroupApproximation.Taut.Cusp.RankOne
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The groups of the hyperbolic form have the data of `RankOne`

The group `O(n,1)`, `U(n,1)` or `Sp(n,1)` acts on the columns of length `n + 1`. For a point `ξ` at
infinity the translations along the line from `-ξ` to `ξ` multiply `(1, ξ)` by `exp (-s)` and
`(1, -ξ)` by `exp s`, and they fix the vectors orthogonal to both. So the weights are `1`, `0` and
`-1`, and `rankOne` collects the decompositions of the group and the properties of the gauge.
-/

open Filter Topology
open scoped Matrix

namespace GroupApproximation.Taut.Cusp.Ball

open Boundary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [InnerProductSpace ℝ K] [IsHypScalar K]
  {n : ℕ}

/-! ### The representation -/

/-- An element of the group as a linear map over the real numbers. -/
noncomputable def linFun (g : hypGroup K n) : (Fin (n + 1) → K) →ₗ[ℝ] (Fin (n + 1) → K) where
  toFun X := g.1.1 *ᵥ X
  map_add' X Y := Matrix.mulVec_add _ X Y
  map_smul' t X := Matrix.mulVec_smul _ t X

/-- The representation of the group on the columns, over the real numbers. -/
noncomputable def rep : hypGroup K n →* ((Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K)) where
  toFun g := LinearMap.toContinuousLinearMap (linFun g)
  map_one' := ContinuousLinearMap.ext fun X => one_mulVec X
  map_mul' g h := ContinuousLinearMap.ext fun X => mul_mulVec g h X

theorem rep_apply (g : hypGroup K n) (X : Fin (n + 1) → K) : rep g X = g.1.1 *ᵥ X := rfl

theorem continuous_rep : Continuous (rep : hypGroup K n → _) :=
  continuous_clm_apply.2 fun X => continuous_mulVec_const X

theorem injective_rep : Function.Injective (rep : hypGroup K n → _) := fun g h H =>
  ext_mulVec fun X => by rw [← rep_apply, H, rep_apply]

theorem isCompact_rep (R : ℝ) : IsCompact {g : hypGroup K n | ‖rep g‖ ≤ R} := by
  have hn : Continuous fun g : hypGroup K n => ‖rep g‖ :=
    (continuous_norm (E := (Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K))).comp continuous_rep
  refine (isCompact_setOf_norm_entry_le
    (R * ‖(Pi.single 0 1 : Fin (n + 1) → K)‖)).of_isClosed_subset
    (isClosed_le hn continuous_const) fun g hg => ?_
  have h1 : g.1.1 0 0 = rep g (Pi.single 0 1) 0 := (mulVec_single_apply _ _ _).symm
  change ‖g.1.1 0 0‖ ≤ _
  rw [h1]
  exact (norm_le_pi_norm _ _).trans (((rep g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))

/-! ### The projections -/

/-- The projection to the line of `(1, ξ)`, as a linear map. -/
noncomputable def halfFun (ξ : Bdry K n) : (Fin (n + 1) → K) →ₗ[ℝ] (Fin (n + 1) → K) where
  toFun X := (2⁻¹ : ℝ) • colMul (lift (ξ : V K n)) (form (lift (anti ξ : V K n)) X)
  map_add' X Y := by
    rw [form_add_right, ← smul_add]
    congr 1
    exact funext fun i => mul_add _ _ _
  map_smul' t X := by
    rw [form_smul_right, RingHom.id_apply, smul_comm t]
    congr 1
    exact funext fun i => mul_smul_comm t _ _

/-- The projection to the line of `(1, ξ)` along the vectors orthogonal to `(1, -ξ)`. -/
noncomputable def half (ξ : Bdry K n) : (Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K) :=
  LinearMap.toContinuousLinearMap (halfFun ξ)

theorem half_apply (ξ : Bdry K n) (X : Fin (n + 1) → K) :
    half ξ X = (2⁻¹ : ℝ) • colMul (lift (ξ : V K n)) (form (lift (anti ξ : V K n)) X) := rfl

theorem half_anti_apply (ξ : Bdry K n) (X : Fin (n + 1) → K) :
    half (anti ξ) X = (2⁻¹ : ℝ) • colMul (lift (anti ξ : V K n)) (form (lift (ξ : V K n)) X) := by
  rw [half_apply, anti_anti]

theorem half_colMul (ξ : Bdry K n) (c : K) :
    half ξ (colMul (lift (ξ : V K n)) c) = colMul (lift (ξ : V K n)) c := by
  rw [half_apply, form_colMul_right, form_anti_lift, smul_mul_assoc, one_mul]
  funext i
  rw [Pi.smul_apply, colMul_apply, colMul_apply, mul_smul_comm, smul_smul,
    inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul]

theorem half_half (ξ : Bdry K n) : half ξ * half ξ = half ξ := by
  refine ContinuousLinearMap.ext fun X => ?_
  change half ξ (half ξ X) = half ξ X
  have h : half ξ X = colMul (lift (ξ : V K n))
      ((2⁻¹ : ℝ) • form (lift (anti ξ : V K n)) X) := by
    rw [half_apply]
    exact funext fun i => (mul_smul_comm _ _ _).symm
  rw [h, half_colMul]

theorem half_mul_anti (ξ : Bdry K n) : half ξ * half (anti ξ) = 0 := by
  refine ContinuousLinearMap.ext fun X => ?_
  change half ξ (half (anti ξ) X) = 0
  rw [half_apply, half_anti_apply, form_smul_right, form_colMul_right, form_lift_self, zero_mul,
    smul_zero]
  funext i
  rw [Pi.smul_apply, colMul_apply, mul_zero, smul_zero, Pi.zero_apply]

theorem anti_mul_half (ξ : Bdry K n) : half (anti ξ) * half ξ = 0 := by
  have h := half_mul_anti (anti ξ)
  rwa [anti_anti] at h

/-- The projection to the vectors orthogonal to `(1, ξ)` and `(1, -ξ)`. -/
noncomputable def midL (ξ : Bdry K n) : (Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K) :=
  1 - half ξ - half (anti ξ)

theorem midL_apply (ξ : Bdry K n) (X : Fin (n + 1) → K) : midL ξ X = mid ξ X := by
  change X - half ξ X - half (anti ξ) X = _
  rw [half_apply, half_anti_apply, mid]

theorem midL_mul_half (ξ : Bdry K n) : midL ξ * half ξ = 0 := by
  rw [midL, sub_mul, sub_mul, one_mul, half_half, anti_mul_half, sub_self, sub_zero]

theorem half_mul_midL (ξ : Bdry K n) : half ξ * midL ξ = 0 := by
  rw [midL, mul_sub, mul_sub, mul_one, half_half, half_mul_anti, sub_self, sub_zero]

theorem midL_mul_anti (ξ : Bdry K n) : midL ξ * half (anti ξ) = 0 := by
  rw [midL, sub_mul, sub_mul, one_mul, half_half, half_mul_anti, sub_zero, sub_self]

theorem anti_mul_midL (ξ : Bdry K n) : half (anti ξ) * midL ξ = 0 := by
  rw [midL, mul_sub, mul_sub, mul_one, half_half, anti_mul_half, sub_zero, sub_self]

theorem midL_mul_midL (ξ : Bdry K n) : midL ξ * midL ξ = midL ξ := by
  have h : midL ξ * (1 - half ξ - half (anti ξ)) = midL ξ := by
    rw [mul_sub, mul_sub, mul_one, midL_mul_half, midL_mul_anti, sub_zero, sub_zero]
  exact h

theorem half_add (ξ : Bdry K n) : half ξ + midL ξ + half (anti ξ) = 1 := by
  rw [midL]
  abel

/-! ### The translations and the projections -/

theorem rep_trans_half (ξ : Bdry K n) (s : ℝ) :
    rep (trans ξ s) * half ξ = Real.exp (-s) • half ξ := by
  refine ContinuousLinearMap.ext fun X => ?_
  change (trans ξ s).1.1 *ᵥ (half ξ X) = Real.exp (-s) • half ξ X
  rw [half_apply, Matrix.mulVec_smul, mulVec_colMul, trans_lift, colMul_smul, smul_comm]

theorem half_rep_trans (ξ : Bdry K n) (s : ℝ) :
    half ξ * rep (trans ξ s) = Real.exp (-s) • half ξ := by
  refine ContinuousLinearMap.ext fun X => ?_
  change half ξ ((trans ξ s).1.1 *ᵥ X) = Real.exp (-s) • half ξ X
  rw [half_apply, half_apply, ← form_inv_mulVec, ← trans_neg, trans_anti, form_smul_left,
    smul_comm (Real.exp (-s))]
  congr 1
  exact funext fun i => mul_smul_comm _ _ _

theorem rep_trans_anti (ξ : Bdry K n) (s : ℝ) :
    rep (trans ξ s) * half (anti ξ) = Real.exp s • half (anti ξ) := by
  have h := rep_trans_half (anti ξ) (-s)
  rwa [trans_anti_eq, neg_neg] at h

theorem anti_rep_trans (ξ : Bdry K n) (s : ℝ) :
    half (anti ξ) * rep (trans ξ s) = Real.exp s • half (anti ξ) := by
  have h := half_rep_trans (anti ξ) (-s)
  rwa [trans_anti_eq, neg_neg] at h

theorem rep_trans_midL (ξ : Bdry K n) (s : ℝ) : rep (trans ξ s) * midL ξ = midL ξ := by
  refine ContinuousLinearMap.ext fun X => ?_
  change (trans ξ s).1.1 *ᵥ (midL ξ X) = midL ξ X
  rw [midL_apply, trans_perp s (form_mid ξ X) (form_anti_mid ξ X)]

theorem midL_rep_trans (ξ : Bdry K n) (s : ℝ) : midL ξ * rep (trans ξ s) = midL ξ := by
  have h : rep (trans ξ s) = Real.exp (-s) • half ξ + midL ξ + Real.exp s • half (anti ξ) := by
    rw [← rep_trans_half, ← rep_trans_anti, ← rep_trans_midL ξ s, ← mul_add, ← mul_add, half_add,
      mul_one]
  have h1 : ∀ (t : ℝ) (B : (Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K)), midL ξ * B = 0 →
      midL ξ * (t • B) = 0 := fun t B hB => ContinuousLinearMap.ext fun X => by
    have h2 : midL ξ (B X) = 0 := DFunLike.congr_fun hB X
    change midL ξ (t • B X) = 0
    rw [map_smul, h2, smul_zero]
  rw [h, mul_add, mul_add, h1 _ _ (midL_mul_half ξ), h1 _ _ (midL_mul_anti ξ), zero_add,
    add_zero, midL_mul_midL]

/-! ### The stabiliser of a point at infinity -/

theorem rep_half_of_fix {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) :
    rep g * half ξ = half ξ * (rep g * half ξ) := by
  refine ContinuousLinearMap.ext fun X => ?_
  change g.1.1 *ᵥ (half ξ X) = half ξ (g.1.1 *ᵥ (half ξ X))
  have h : ∃ c, g.1.1 *ᵥ (half ξ X) = colMul (lift (ξ : V K n)) c := by
    rw [half_apply, Matrix.mulVec_smul, mulVec_colMul, mulVec_of_fix hg]
    refine ⟨(2⁻¹ : ℝ) • (den g (ξ : V K n) * form (lift (anti ξ : V K n)) X), funext fun i => ?_⟩
    rw [Pi.smul_apply, colMul_apply, colMul_apply, colMul_apply, mul_assoc, mul_smul_comm]
  obtain ⟨c, hc⟩ := h
  rw [hc, half_colMul]

theorem fix_of_rep_half {ξ : Bdry K n} {g : hypGroup K n}
    (h : rep g * half ξ = half ξ * (rep g * half ξ)) : g • ξ = ξ := by
  have h1 : half ξ (lift (ξ : V K n)) = lift (ξ : V K n) := by
    have h2 := half_colMul ξ 1
    have h3 : colMul (lift (ξ : V K n)) 1 = lift (ξ : V K n) := funext fun i => mul_one _
    rwa [h3] at h2
  have h2 : g.1.1 *ᵥ (half ξ (lift (ξ : V K n))) =
      half ξ (g.1.1 *ᵥ (half ξ (lift (ξ : V K n)))) :=
    congrArg (fun T : (Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K) => T (lift (ξ : V K n))) h
  rw [h1] at h2
  refine Rep.smul_eq (rep_lift ξ)
    ⟨(2⁻¹ : ℝ) • form (lift (anti ξ : V K n)) (g.1.1 *ᵥ lift (ξ : V K n)), fun h0 => ?_, ?_⟩
  · refine mulVec_lift_ne_zero g (ξ : V K n) ?_
    have h3 := (smul_eq_zero.1 h0).resolve_left (inv_ne_zero (two_ne_zero' ℝ))
    rw [h2, half_apply, h3]
    funext i
    rw [Pi.smul_apply, colMul_apply, mul_zero, smul_zero, Pi.zero_apply]
  · conv_lhs => rw [h2, half_apply]
    exact funext fun i => (mul_smul_comm _ _ _).symm

theorem anti_rep_midL {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) :
    half (anti ξ) * rep g * midL ξ = 0 := by
  refine ContinuousLinearMap.ext fun X => ?_
  change half (anti ξ) (g.1.1 *ᵥ (midL ξ X)) = 0
  have hg' : g⁻¹ • ξ = ξ := inv_smul_eq_iff.2 hg.symm
  rw [half_anti_apply, midL_apply, ← form_inv_mulVec, mulVec_of_fix hg', form_colMul_left,
    form_mid, mul_zero]
  funext i
  rw [Pi.smul_apply, colMul_apply, mul_zero, smul_zero, Pi.zero_apply]

/-- The three projections. -/
noncomputable def prj (ξ : Bdry K n) : Fin 3 → ((Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K)) :=
  ![half ξ, midL ξ, half (anti ξ)]

/-- The weights `1`, `0` and `-1`. -/
noncomputable def weight : Fin 3 → ℝ := ![1, 0, -1]

theorem prj_mul (ξ : Bdry K n) (i j : Fin 3) (h : i ≠ j) : prj ξ i * prj ξ j = 0 :=
  match i, j, h with
  | 0, 0, h => absurd rfl h
  | 0, 1, _ => half_mul_midL ξ
  | 0, 2, _ => half_mul_anti ξ
  | 1, 0, _ => midL_mul_half ξ
  | 1, 1, h => absurd rfl h
  | 1, 2, _ => midL_mul_anti ξ
  | 2, 0, _ => anti_mul_half ξ
  | 2, 1, _ => anti_mul_midL ξ
  | 2, 2, h => absurd rfl h

theorem rep_trans_prj (ξ : Bdry K n) (s : ℝ) (i : Fin 3) :
    rep (trans ξ s) * prj ξ i = Real.exp (-(s * weight i)) • prj ξ i :=
  match i with
  | 0 => by
    change rep (trans ξ s) * half ξ = Real.exp (-(s * 1)) • half ξ
    rw [mul_one, rep_trans_half]
  | 1 => by
    change rep (trans ξ s) * midL ξ = Real.exp (-(s * 0)) • midL ξ
    rw [mul_zero, neg_zero, Real.exp_zero, one_smul, rep_trans_midL]
  | 2 => by
    change rep (trans ξ s) * half (anti ξ) = Real.exp (-(s * -1)) • half (anti ξ)
    rw [mul_neg, neg_neg, mul_one, rep_trans_anti]

theorem prj_rep_trans (ξ : Bdry K n) (s : ℝ) (i : Fin 3) :
    prj ξ i * rep (trans ξ s) = Real.exp (-(s * weight i)) • prj ξ i :=
  match i with
  | 0 => by
    change half ξ * rep (trans ξ s) = Real.exp (-(s * 1)) • half ξ
    rw [mul_one, half_rep_trans]
  | 1 => by
    change midL ξ * rep (trans ξ s) = Real.exp (-(s * 0)) • midL ξ
    rw [mul_zero, neg_zero, Real.exp_zero, one_smul, midL_rep_trans]
  | 2 => by
    change half (anti ξ) * rep (trans ξ s) = Real.exp (-(s * -1)) • half (anti ξ)
    rw [mul_neg, neg_neg, mul_one, anti_rep_trans]

theorem weight_lt (i : Fin 3) (h : i ≠ 0) : weight i < weight 0 :=
  match i, h with
  | 0, h => absurd rfl h
  | 1, _ => by
    change (0 : ℝ) < 1
    norm_num
  | 2, _ => by
    change (-1 : ℝ) < 1
    norm_num

theorem prj_block {ξ : Bdry K n} {g : hypGroup K n} (hg : g • ξ = ξ) (i j : Fin 3)
    (h : weight i < weight j) : prj ξ i * rep g * prj ξ j = 0 :=
  match i, j, h with
  | 0, 0, h => absurd h (lt_irrefl _)
  | 0, 1, h => absurd (show (1 : ℝ) < 0 from h) (by norm_num)
  | 0, 2, h => absurd (show (1 : ℝ) < -1 from h) (by norm_num)
  | 1, 0, _ => by
    change midL ξ * rep g * half ξ = 0
    rw [mul_assoc, rep_half_of_fix hg, ← mul_assoc, midL_mul_half, zero_mul]
  | 1, 1, h => absurd h (lt_irrefl _)
  | 1, 2, h => absurd (show (0 : ℝ) < -1 from h) (by norm_num)
  | 2, 0, _ => by
    change half (anti ξ) * rep g * half ξ = 0
    rw [mul_assoc, rep_half_of_fix hg, ← mul_assoc, anti_mul_half, zero_mul]
  | 2, 1, _ => anti_rep_midL hg
  | 2, 2, h => absurd h (lt_irrefl _)

theorem isCompact_centre : IsCompact {k : hypGroup K n | k • (0 : Hyp K n) = 0} := by
  refine (isCompact_setOf_norm_entry_le 1).of_isClosed_subset
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const) fun k hk => ?_
  change ‖k.1.1 0 0‖ ≤ 1
  rw [norm_entry_zero_zero, show k • (0 : Hyp K n) = 0 from hk, dist_self, Real.cosh_zero]

/-- **The data for the group of the hyperbolic form,** for a point `ξ` at infinity and a unit vector
`e` orthogonal to `(1, ξ)` and `(1, -ξ)`. -/
noncomputable def rankOne [Infinite (Bdry K n)] (ξ : Bdry K n) {e : Fin (n + 1) → K}
    (he : Perp ξ e) (he1 : ‖tl e‖ = 1) :
    RankOne (hypGroup K n) ((Fin (n + 1) → K) →L[ℝ] (Fin (n + 1) → K)) (Fin 3) where
  P := MulAction.stabilizer (hypGroup K n) ξ
  K := {k | k • (0 : Hyp K n) = 0}
  a := trans ξ
  lev := lev ξ
  gauge := gau ξ
  isClosed_P := isClosed_fix ξ
  isCompact_K := isCompact_centre
  exists_mul := exists_iwasawa ξ
  continuous_a := continuous_trans ξ
  a_add := trans_add ξ
  a_mem := trans_smul ξ
  lev_a := lev_trans ξ
  lev_mul p _ _ hq := lev_mul p hq
  continuousOn_lev := (continuous_lev ξ).continuousOn
  gauge_nonneg := gau_nonneg ξ
  gauge_mul _ hu hu0 _ hv hv0 := gau_mul_le hu hu0 hv hv0
  gauge_inv u _ _ := gau_inv ξ u
  gauge_conj u _ _ s := gau_conj ξ u s
  isCompact_gauge := isCompact_gau ξ
  exists_gauge_le C hC := by
    obtain ⟨R, hR⟩ := hC.bddAbove_image (continuous_gau ξ).continuousOn
    exact ⟨R, fun u hu _ _ => hR (Set.mem_image_of_mem _ hu)⟩
  exists_list := ⟨6, by norm_num, fun u hu hu0 => by
    obtain ⟨N, hN, l, hl, hlB, hlp⟩ := exists_chain he he1 hu hu0
    exact ⟨l, (Nat.cast_le.2 hl).trans hN, hlB, hlp⟩⟩
  ρ := rep
  proj := prj ξ
  wt := weight
  top := 0
  weyl := (exists_turn ξ (anti ξ)).choose
  path s := hor ξ (s • e)
  continuous_ρ := continuous_rep
  injective_ρ := injective_rep
  isCompact_ρ := isCompact_rep
  sum_proj := by
    rw [Fin.sum_univ_three]
    exact half_add ξ
  proj_mul := prj_mul ξ
  a_mul_proj := rep_trans_prj ξ
  proj_mul_a := prj_rep_trans ξ
  wt_lt := weight_lt
  mem_P _ h := fix_of_rep_half h
  block _ hp := prj_block hp
  cartan := exists_cartan ξ
  weyl_conj := conj_trans_anti (exists_turn ξ (anti ξ)).choose_spec.2.1
    (exists_turn ξ (anti ξ)).choose_spec.2.2
  bruhat _ hg := exists_bruhat (exists_turn ξ (anti ξ)).choose_spec.2.1 hg
  continuous_path := continuous_hor he
  path_mem s := ⟨hor_smul (he.smul s), lev_hor (he.smul s)⟩
  path_gauge _ _ h := eq_of_gau_hor he he1 h

end GroupApproximation.Taut.Cusp.Ball
