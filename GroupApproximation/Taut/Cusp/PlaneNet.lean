import GroupApproximation.Taut.Cusp.Packing
import GroupApproximation.Taut.Cusp.PlaneRep
import GroupApproximation.Taut.Frame.PlaneAllGroups
import GroupApproximation.Taut.Plane.Lattice
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The volume of the cusps of the Cayley hyperbolic plane

The elements that keep the horospheres of the pole contain the group of the `shr v η`, where `v` is
an octonion and `η` a purely imaginary octonion. Those with integral coordinates have mutual
distance at least 1, and there are at least `N ^ 22` of them with gauge at most `4 N`: the eight
coordinates of `v` go up to `N`, the seven of `η` up to `N ^ 2` (`hasNet_plane`). So the volume of
the cusps decreases like `exp (-22 t)` (`hasDecay_plane`).
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Cusp.Siegel

open Plane Plane.Model Plane.Comp Plane.Herm Cayley.Octo

section General

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V} [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
  [Nontrivial V]

theorem isThin_rankOne {e : V} (he : ‖e‖ = 1) : (rankOne M he).toCuspFrame.IsThin := by
  intro k hk k' hk' _
  have h1 : act k 0 = (0 : E) := hk
  have h2 : act k' 0 = (0 : E) := hk'
  have h3 : act (k' * k⁻¹) 0 = (0 : E) := by
    have h4 := act_inv_act k (0 : E)
    rw [h1] at h4
    rw [act_mul, h4, h2]
  exact ⟨lev_eq_zero_of_fix h3, gau_eq_zero h3⟩

theorem sq_norm_le_sq_gau (v : V) (η : W) : ‖v‖ ^ 2 ≤ gau (shr M v η) ^ 2 := by
  rw [sq_gau_shr]
  refine (pow_le_pow_iff_left₀ (sq_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_smul_add_sq]
  linarith [sq_nonneg ‖im M η‖]

/-- The quotient of two elements with the same first coordinate. -/
theorem sq_gau_inv_mul_same (v : V) (η η' : W) :
    gau ((shr M v η)⁻¹ * shr M v η') ^ 2 = ‖im M (η' - η)‖ := by
  rw [inv_mul_shr, sq_gau_shr, sub_self, norm_zero, zero_pow two_ne_zero, zero_smul, zero_add,
    M.star_self, smul_smul, im_sub, im_one, sub_zero]

end General

/-! ### The integral octonions -/

theorem sq_norm_octVec (f : Fin 8 → ℝ) : ‖octVec f‖ ^ 2 = ∑ i, f i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_octVec]
  exact Finset.sum_congr rfl fun i _ => (sq (f i)).symm

theorem octOne_eq : octOne = octVec ![1, 0, 0, 0, 0, 0, 0, 0] :=
  oext (Quaternion.ext _ _ rfl rfl rfl rfl) (Quaternion.ext _ _ rfl rfl rfl rfl)

theorem inner_octVec_one (f : Fin 8 → ℝ) : ⟪octVec f, octOne⟫ = f 0 := by
  rw [octOne_eq, inner_octVec, Fin.sum_univ_eight]
  change f 0 * 1 + f 1 * 0 + f 2 * 0 + f 3 * 0 + f 4 * 0 + f 5 * 0 + f 6 * 0 + f 7 * 0 = f 0
  ring

variable {N : ℕ}

/-- The octonion with natural coordinates. -/
noncomputable def vec (x : Fin 8 → Fin (N + 1)) : Octonion := octVec fun i => ((x i : ℕ) : ℝ)

/-- The coordinates of a purely imaginary octonion. -/
noncomputable def coords (y : Fin 7 → Fin (N ^ 2 + 1)) : Fin 8 → ℝ :=
  Fin.cons 0 fun i => ((y i : ℕ) : ℝ)

theorem coords_zero (y : Fin 7 → Fin (N ^ 2 + 1)) : coords y 0 = 0 := rfl

theorem coords_succ (y : Fin 7 → Fin (N ^ 2 + 1)) (i : Fin 7) :
    coords y i.succ = ((y i : ℕ) : ℝ) := rfl

/-- The purely imaginary octonion with natural coordinates. -/
noncomputable def ima (y : Fin 7 → Fin (N ^ 2 + 1)) : Octonion := octVec (coords y)

theorem one_le_sq_sub {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (1 : ℝ) ≤ (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)) ^ 2 := by
  have h1 : ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) ≠ 0 := fun h2 =>
    h (Fin.ext (Int.ofNat_inj.1 (sub_eq_zero.1 h2)))
  have h2 : (1 : ℤ) ≤ (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 := by
    have h3 : 0 < (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 := sq_pos_iff.2 h1
    linarith [Int.add_one_le_iff.2 h3]
  exact_mod_cast h2

theorem one_le_octVec_sub {f g : Fin 8 → ℝ} (i : Fin 8) (h : 1 ≤ (g i - f i) ^ 2) :
    1 ≤ ‖octVec g - octVec f‖ ^ 2 := by
  rw [← map_sub, sq_norm_octVec]
  exact h.trans (Finset.single_le_sum (f := fun j => (g - f) j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem one_le_vec_sub {x x' : Fin 8 → Fin (N + 1)} (h : x ≠ x') : 1 ≤ ‖vec x' - vec x‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact one_le_octVec_sub i (one_le_sq_sub (Ne.symm hi))

theorem one_le_ima_sub {y y' : Fin 7 → Fin (N ^ 2 + 1)} (h : y ≠ y') :
    1 ≤ ‖ima y' - ima y‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine one_le_octVec_sub i.succ ?_
  rw [coords_succ, coords_succ]
  exact one_le_sq_sub (Ne.symm hi)

theorem sq_coe_le {n : ℕ} (a : Fin (n + 1)) : ((a : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
  pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.lt_succ_iff.1 a.2)) 2

theorem sq_norm_vec_le (x : Fin 8 → Fin (N + 1)) : ‖vec x‖ ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
  rw [vec, sq_norm_octVec]
  refine (Finset.sum_le_sum fun i _ => sq_coe_le (x i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem norm_ima_le (y : Fin 7 → Fin (N ^ 2 + 1)) : ‖ima y‖ ≤ 3 * (N : ℝ) ^ 2 := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [ima, sq_norm_octVec, Fin.sum_univ_succ, coords_zero]
  have h1 : ∑ i : Fin 7, coords y i.succ ^ 2 ≤ ∑ _i : Fin 7, ((N ^ 2 : ℕ) : ℝ) ^ 2 :=
    Finset.sum_le_sum fun i _ => sq_coe_le (y i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h1
  have h2 : (0 : ℝ) ≤ ((N : ℝ) ^ 2) ^ 2 := sq_nonneg _
  have h3 : (3 * (N : ℝ) ^ 2) ^ 2 = 9 * ((N : ℝ) ^ 2) ^ 2 := by ring
  have h4 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  rw [h4] at h1
  rw [h3, zero_pow two_ne_zero, zero_add]
  linarith

theorem im_octVec {f : Fin 8 → ℝ} (h : f 0 = 0) : im cayleyModel (octVec f) = octVec f :=
  im_of_inner (M := cayleyModel) ((inner_octVec_one f).trans h)

theorem im_ima (y : Fin 7 → Fin (N ^ 2 + 1)) : im cayleyModel (ima y) = ima y :=
  im_octVec (coords_zero y)

/-- The integral points. -/
noncomputable def point (z : (Fin 8 → Fin (N + 1)) × (Fin 7 → Fin (N ^ 2 + 1))) : CayleyIsom :=
  shr cayleyModel (vec z.1) (ima z.2)

/-- **The integral points have mutual distance at least 1.** -/
theorem one_le_gau_point {z z' : (Fin 8 → Fin (N + 1)) × (Fin 7 → Fin (N ^ 2 + 1))}
    (h : z ≠ z') : 1 ≤ gau ((point z)⁻¹ * point z') := by
  obtain ⟨x, y⟩ := z
  obtain ⟨x', y'⟩ := z'
  refine (pow_le_pow_iff_left₀ zero_le_one (gau_nonneg _) two_ne_zero).1 ?_
  rw [one_pow]
  by_cases hx : x = x'
  · have hy : y ≠ y' := fun hy => h (by rw [hx, hy])
    have h1 : gau ((point (x, y))⁻¹ * point (x', y')) ^ 2 = ‖ima y' - ima y‖ := by
      rw [← hx]
      refine (sq_gau_inv_mul_same (M := cayleyModel) (vec x) (ima y) (ima y')).trans ?_
      rw [im_sub, im_ima, im_ima]
    rw [h1]
    refine (pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero).1 ?_
    rw [one_pow]
    exact one_le_ima_sub hy
  · refine (one_le_vec_sub hx).trans ?_
    have h1 : (point (x, y))⁻¹ * point (x', y') = shr cayleyModel (vec x' - vec x)
        (ima y' - ima y - (2 : ℝ) • cayleyModel.star (vec x) (vec x')) :=
      inv_mul_shr (M := cayleyModel) (vec x) (vec x') (ima y) (ima y')
    rw [h1]
    exact sq_norm_le_sq_gau _ _

/-- The gauge of the integral points. -/
theorem gau_point_le (z : (Fin 8 → Fin (N + 1)) × (Fin 7 → Fin (N ^ 2 + 1))) :
    gau (point z) ≤ 4 * (N : ℝ) := by
  refine (pow_le_pow_iff_left₀ (gau_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : gau (point z) ^ 2 = ‖‖vec z.1‖ ^ 2 • cayleyModel.one + im cayleyModel (ima z.2)‖ :=
    sq_gau_shr (M := cayleyModel) (vec z.1) (ima z.2)
  rw [h1, im_ima]
  have h2 : ‖‖vec z.1‖ ^ 2 • cayleyModel.one‖ = ‖vec z.1‖ ^ 2 := by
    rw [norm_smul, cayleyModel.norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
  have h3 := norm_add_le (‖vec z.1‖ ^ 2 • cayleyModel.one) (ima z.2)
  have h4 : (4 * (N : ℝ)) ^ 2 = 16 * (N : ℝ) ^ 2 := by ring
  rw [h2] at h3
  rw [h4]
  linarith [sq_norm_vec_le z.1, norm_ima_le z.2, sq_nonneg (N : ℝ)]

theorem card_points :
    N ^ 22 ≤ Fintype.card ((Fin 8 → Fin (N + 1)) × (Fin 7 → Fin (N ^ 2 + 1))) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  simp only [Fintype.card_fin]
  calc N ^ 22 = N ^ 8 * (N ^ 2) ^ 7 := by ring
    _ ≤ (N + 1) ^ 8 * (N ^ 2 + 1) ^ 7 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ N) 8)
          (Nat.pow_le_pow_left (Nat.le_succ _) 7)

/-! ### The frame for the octonions -/

/-- **The data for the cusps in the isometry group of the Cayley hyperbolic plane.** -/
noncomputable def planeFrame : CuspFrame CayleyIsom :=
  (rankOne cayleyModel (e := octOne) norm_octOne).toCuspFrame

/-- **The count of the integral points.** -/
theorem hasNet_plane : planeFrame.HasNet 22 := by
  classical
  refine ⟨4, fun N _ => ⟨Finset.univ.image
    (point : (Fin 8 → Fin (N + 1)) × (Fin 7 → Fin (N ^ 2 + 1)) → _), ?_, ?_, ?_⟩⟩
  · intro g hg
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨⟨shr_smul_pole _ _, lev_shr _ _⟩, gau_point_le z⟩
  · intro g hg g' hg' h
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hg'
    exact one_le_gau_point fun h1 => h (by rw [h1])
  · rw [Finset.card_image_of_injective, Finset.card_univ]
    · exact card_points
    · intro z z' h
      by_contra h1
      have h2 := one_le_gau_point h1
      rw [h, inv_mul_cancel, gau_eq_zero (act_one (M := cayleyModel) 0)] at h2
      exact absurd h2 (not_le.2 zero_lt_one)

/-- **The volume of the cusps in the isometry group of the Cayley hyperbolic plane** decreases like
`exp (-22 t)`. -/
theorem hasDecay_plane (μ : Measure CayleyIsom) [μ.IsHaarMeasure] :
    planeFrame.HasDecay μ (22 : ℕ) :=
  CuspFrame.hasDecay_of_hasNet (isThin_rankOne norm_octOne) hasNet_plane (by norm_num)

end GroupApproximation.Taut.Cusp.Siegel
