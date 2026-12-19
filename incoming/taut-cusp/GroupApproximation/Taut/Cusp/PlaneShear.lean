import GroupApproximation.Taut.Cusp.Chain
import GroupApproximation.Taut.Cusp.PlaneHoro
import GroupApproximation.Taut.Plane.Hermitian

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The unipotent elements of a hyperbolic plane

`shr M v η` is the affine motion of the Siegel domain that takes the centre `(2, 0)` to
`(2 + ‖v‖² + im η, v)`, where `im η` is the part of `η` orthogonal to 1. These elements form a
nilpotent group with the law

  `shr v η * shr v' η' = shr (v + v') (η + η' + 2 v* v')`

(`shr_mul_shr`), a group of type H of A. Kaplan. Its gauge is given by
`gau ^ 2 = ‖‖v‖² + im η‖` (`sq_gau_shr`).

An element that keeps the horospheres is a unipotent element after an element that fixes the centre.
So it is a product of at most `6 (1 + gau)` elements of gauge at most 1 (`exists_chain`): the
elements `shr (s v) 0` are a one-parameter group, and their commutators give all `shr 0 η`.
-/

open Set Topology
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Cusp.Siegel

open Plane Plane.Model Plane.Comp

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-! ### The part orthogonal to 1 -/

variable (M) in
/-- The part of `η` orthogonal to 1. -/
noncomputable def im (η : W) : W := η - ⟪η, M.one⟫ • M.one

theorem inner_im (η : W) : ⟪im M η, M.one⟫ = 0 := by
  rw [im, inner_sub_left, real_inner_smul_left, M.inner_one_one]
  ring

theorem im_of_inner {η : W} (h : ⟪η, M.one⟫ = 0) : im M η = η := by
  rw [im, h, zero_smul, sub_zero]

theorem im_add (η η' : W) : im M (η + η') = im M η + im M η' := by
  simp only [im, inner_add_left]
  module

theorem im_sub (η η' : W) : im M (η - η') = im M η - im M η' := by
  simp only [im, inner_sub_left]
  module

theorem im_smul (t : ℝ) (η : W) : im M (t • η) = t • im M η := by
  simp only [im, real_inner_smul_left]
  module

theorem im_one (t : ℝ) : im M (t • M.one) = 0 := by
  rw [im, real_inner_smul_left, M.inner_one_one, mul_one, sub_self]

theorem im_zero : im M (0 : W) = 0 := by rw [im, inner_zero_left, zero_smul, sub_zero]

theorem norm_smul_add_sq (t : ℝ) (η : W) :
    ‖t • M.one + im M η‖ ^ 2 = t ^ 2 + ‖im M η‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm, inner_im, norm_smul, M.norm_one,
    mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-! ### The unipotent elements -/

variable (M) in
/-- The coordinates of the image of the centre. -/
noncomputable def shp (v : V) (η : W) : W × V := ((2 + ‖v‖ ^ 2) • M.one + im M η, v)

theorem height_shp (v : V) (η : W) : M.height (shp M v η) = 1 := by
  change ⟪(2 + ‖v‖ ^ 2) • M.one + im M η, M.one⟫ - 1 - ‖v‖ ^ 2 = 1
  rw [inner_add_left, real_inner_smul_left, M.inner_one_one, inner_im]
  ring

theorem height_shp_pos (v : V) (η : W) : 0 < M.height (shp M v η) := by
  rw [height_shp]
  exact one_pos

variable (M) in
/-- The unipotent elements. -/
noncomputable def shr (v : V) (η : W) : M.Isom := M.tra (pnt M (shp M v η))

theorem siegel_shr_zero (v : V) (η : W) : M.siegel (act (shr M v η) 0) = shp M v η := by
  rw [shr, act_tra_zero, siegel_pnt (height_shp_pos v η)]

theorem lev_shr (v : V) (η : W) : lev (shr M v η) = 0 :=
  lev_of_height (by rw [siegel_shr_zero, height_shp])

/-- An affine motion of level 0 is a unipotent element. -/
theorem tra_eq_shr {x : E} (h : M.height (M.siegel x) = 1) :
    M.tra x = shr M (M.siegel x).2 (M.siegel x).1 := by
  rw [shr]
  congr 1
  refine siegel_injective (M := M) ?_
  rw [siegel_pnt (height_shp_pos _ _)]
  refine Prod.ext ?_ rfl
  change (M.siegel x).1 = (2 + ‖(M.siegel x).2‖ ^ 2) • M.one + im M (M.siegel x).1
  have h1 : ⟪(M.siegel x).1, M.one⟫ = 2 + ‖(M.siegel x).2‖ ^ 2 := by
    rw [Comp.height] at h
    linarith
  rw [im, h1, add_sub_cancel]

theorem shr_congr {v : V} {η η' : W} (h : im M η = im M η') : shr M v η = shr M v η' := by
  rw [shr, shr, shp, shp, h]

/-- **The group law.** -/
theorem shr_mul_shr (v v' : V) (η η' : W) :
    shr M v η * shr M v' η' = shr M (v + v') (η + η' + (2 : ℝ) • M.star v v') := by
  have h : M.siegel (act (shr M v η) (pnt M (shp M v' η'))) =
      shp M (v + v') (η + η' + (2 : ℝ) • M.star v v') := by
    rw [shr, siegel_tra, siegel_pnt (height_shp_pos v η), siegel_pnt (height_shp_pos v' η')]
    refine Prod.ext ?_ ?_
    · rw [tr_fst (height_shp v η)]
      change (2 + ‖v‖ ^ 2) • M.one + im M η - (2 : ℝ) • M.one +
        ((2 + ‖v'‖ ^ 2) • M.one + im M η' - (2 : ℝ) • M.one) + (2 : ℝ) • M.star v v' +
          (2 : ℝ) • M.one = (2 + ‖v + v'‖ ^ 2) • M.one + im M (η + η' + (2 : ℝ) • M.star v v')
      rw [im_add, im_add, im_smul, norm_add_sq_real, ← M.inner_star_one v v']
      have h3 : im M (M.star v v') = M.star v v' - ⟪M.star v v', M.one⟫ • M.one := rfl
      rw [h3]
      module
    · change v + √(M.height (shp M v η)) • v' = v + v'
      rw [height_shp, Real.sqrt_one, one_smul]
  have h5 : act (shr M v η) (pnt M (shp M v' η')) =
      pnt M (shp M (v + v') (η + η' + (2 : ℝ) • M.star v v')) :=
    siegel_injective (M := M) (h.trans (siegel_pnt (height_shp_pos _ _)).symm)
  change M.tra (pnt M (shp M v η)) * M.tra (pnt M (shp M v' η')) = M.tra _
  rw [tra_mul_tra]
  exact congrArg M.tra h5

theorem shr_zero_zero : shr M (0 : V) (0 : W) = 1 := by
  have h := shr_mul_shr (M := M) 0 0 0 0
  have h0 : M.star (0 : V) (0 : V) = 0 := map_zero _
  rw [h0, smul_zero, add_zero, add_zero, add_zero] at h
  exact mul_eq_left.1 h

theorem sq_gau_shr (v : V) (η : W) : gau (shr M v η) ^ 2 = ‖‖v‖ ^ 2 • M.one + im M η‖ := by
  rw [sq_gau, siegel_shr_zero]
  congr 1
  change (2 + ‖v‖ ^ 2) • M.one + im M η - (2 : ℝ) • M.one = _
  module

/-- The gauge of a quotient of two unipotent elements. -/
theorem inv_mul_shr (v v' : V) (η η' : W) :
    (shr M v η)⁻¹ * shr M v' η' = shr M (v' - v) (η' - η - (2 : ℝ) • M.star v v') := by
  rw [inv_mul_eq_iff_eq_mul, shr_mul_shr, add_sub_cancel]
  refine shr_congr ?_
  have h : M.star v (v' - v) = M.star v v' - ‖v‖ ^ 2 • M.one := by rw [map_sub, M.star_self]
  have h1 : (2 : ℝ) • M.star v (v' - v) =
      (2 : ℝ) • M.star v v' - (2 * ‖v‖ ^ 2) • M.one := by
    rw [h]
    module
  rw [h1, im_add, im_add, im_sub, im_sub, im_sub, im_one]
  abel

/-- The elements that keep the horospheres and have gauge at most 1. -/
def unitBall (M : Model E W V) [FiniteDimensional ℝ E] : Set M.Isom :=
  {u | (u • M.pole = M.pole ∧ lev u = 0) ∧ gau u ≤ 1}

variable [FiniteDimensional ℝ E]

theorem shr_smul_pole (v : V) (η : W) : shr M v η • M.pole = M.pole := tra_smul_pole _

/-! ### One-parameter groups -/

theorem shr_add_smul (v : V) (s t : ℝ) :
    shr M ((s + t) • v) 0 = shr M (s • v) 0 * shr M (t • v) 0 := by
  rw [shr_mul_shr, ← add_smul]
  refine shr_congr ?_
  have h : M.star (s • v) (t • v) = (s * t * ‖v‖ ^ 2) • M.one := by
    rw [map_smul, M.star_smul_fst, M.star_self]
    module
  rw [h, zero_add, zero_add, smul_smul, im_one, im_zero]

theorem gau_shr_zero (v : V) : gau (shr M v 0) = ‖v‖ := by
  refine (pow_left_inj₀ (gau_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq_gau_shr, im_zero, add_zero, norm_smul, M.norm_one, mul_one,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem chain_hor (v : V) : IsChain (unitBall M) ⌈‖v‖⌉₊ (shr M v 0) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ‖v‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]
    exact norm_nonneg v
  have h1 : v = r • r⁻¹ • v := by
    rcases eq_or_ne r 0 with h | h
    · rw [h, zero_smul]
      exact norm_eq_zero.1 (hr.symm.trans h)
    · rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  have h2 : ‖r⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0, ← hr]
    exact inv_mul_le_one
  have h4 := IsChain.path (B := unitBall M) (h := fun s => shr M (s • r⁻¹ • v) 0)
    (by rw [zero_smul, shr_zero_zero]) (fun s t => shr_add_smul _ s t) (fun s hs => by
      refine ⟨⟨shr_smul_pole _ _, lev_shr _ _⟩, ?_⟩
      rw [gau_shr_zero, norm_smul, Real.norm_eq_abs]
      exact mul_le_one₀ hs (norm_nonneg _) h2) r
  simp only [← h1] at h4
  rwa [abs_of_nonneg hr0, hr] at h4

/-! ### The commutators -/

/-- **A commutator of horizontal elements is vertical.** -/
theorem commutator_shr (v w : V) :
    shr M v 0 * shr M w 0 * (shr M (-v) 0 * shr M (-w) 0) = shr M 0 ((4 : ℝ) • M.star v w) := by
  rw [shr_mul_shr, shr_mul_shr, shr_mul_shr]
  have h1 : v + w + (-v + -w) = 0 := by abel
  have h2 : -v + -w = -(v + w) := by abel
  rw [h1]
  refine shr_congr ?_
  have h3 : M.star (-v) (-w) = M.star v w := by
    have h := M.star_smul_fst (-1) v (-w)
    rw [neg_one_smul, neg_one_smul] at h
    rw [h, map_neg, neg_neg]
  have h4 : (2 : ℝ) • M.star (v + w) (-v + -w) = (-(2 * ‖v + w‖ ^ 2)) • M.one := by
    rw [h2, map_neg, M.star_self]
    module
  rw [h3, h4, im_add, im_one, add_zero]
  congr 1
  module

/-- A vertical element is a product of few elements of gauge at most 1. -/
theorem chain_vert [Nontrivial V] (η : W) :
    IsChain (unitBall M) (4 * ⌈√‖im M η‖⌉₊) (shr M (0 : V) η) := by
  obtain ⟨e, he⟩ := exists_norm_one V
  rcases eq_or_ne (im M η) 0 with h0 | h0
  · have h1 : shr M (0 : V) η = 1 := by
      rw [← shr_zero_zero (M := M)]
      refine shr_congr ?_
      rw [h0, im_zero]
    rw [h1, h0, norm_zero, Real.sqrt_zero, Nat.ceil_zero, mul_zero]
    exact ⟨[], le_rfl, fun v hv => by simp at hv, List.prod_nil⟩
  obtain ⟨n, hn⟩ : ∃ n, n = √‖im M η‖ := ⟨_, rfl⟩
  have hpos : 0 < n := by
    rw [hn]
    exact Real.sqrt_pos.2 (norm_pos_iff.2 h0)
  have hn2 : n ^ 2 = ‖im M η‖ := by rw [hn, Real.sq_sqrt (norm_nonneg _)]
  obtain ⟨v, hv⟩ : ∃ v : V, v = (n / 2) • e := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V, w = (2 * n)⁻¹ • M.mul (im M η) e := ⟨_, rfl⟩
  have nv : ‖v‖ ≤ n := by
    rw [hv, norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have nw : ‖w‖ ≤ n := by
    rw [hw, norm_smul, M.norm_mul, he, mul_one, ← hn2, Real.norm_of_nonneg (by positivity)]
    have h1 : (2 * n)⁻¹ * n ^ 2 = (2 * n)⁻¹ * (2 * n) * (n / 2) := by ring
    rw [h1, inv_mul_cancel₀ (by positivity), _root_.one_mul]
    linarith
  have hs : (4 : ℝ) • M.star v w = im M η := by
    have h1 : M.star e (M.mul (im M η) e) = im M η := by
      rw [M.star_mul_same, he, one_pow, one_smul]
    rw [hv, hw, map_smul, M.star_smul_fst, h1, smul_smul, smul_smul]
    have h2 : 4 * (2 * n)⁻¹ * (n / 2) = (2 * n)⁻¹ * (2 * n) := by ring
    rw [h2, inv_mul_cancel₀ (by positivity), one_smul]
  have h5 := ((chain_hor (M := M) v).mul (chain_hor w)).mul
    ((chain_hor (-v)).mul (chain_hor (-w)))
  rw [commutator_shr, hs, norm_neg, norm_neg] at h5
  have h6 : shr M (0 : V) (im M η) = shr M 0 η := shr_congr (im_of_inner (inner_im η))
  rw [h6] at h5
  obtain ⟨l, hl, hlB, hlp⟩ := h5
  refine ⟨l, hl.trans ?_, hlB, hlp⟩
  rw [← hn]
  have c1 := Nat.ceil_le_ceil nv
  have c2 := Nat.ceil_le_ceil nw
  omega

/-! ### All elements that keep the horospheres -/

/-- An element that keeps the horospheres is a unipotent element after an element that fixes the
centre and the pole. -/
theorem exists_shr_mul {u : M.Isom} (hu : u • M.pole = M.pole) (hu0 : lev u = 0) :
    ∃ k, Turns k ∧ u = shr M (M.siegel (act u 0)).2 (M.siegel (act u 0)).1 * k := by
  obtain ⟨k, hk, h⟩ := exists_turns hu
  exact ⟨k, hk, by rwa [← tra_eq_shr (lev_eq_zero hu0)]⟩

/-- **An element that keeps the horospheres is a product of few elements of gauge at most 1.** -/
theorem exists_chain [Nontrivial V] {u : M.Isom} (hu : u • M.pole = M.pole) (hu0 : lev u = 0) :
    ∃ N : ℕ, (N : ℝ) ≤ 6 * (1 + gau u) ∧ IsChain (unitBall M) N u := by
  obtain ⟨k, hk, h⟩ := exists_shr_mul hu hu0
  obtain ⟨w, hw⟩ : ∃ w, w = M.siegel (act u 0) := ⟨_, rfl⟩
  have hw1 : M.height w = 1 := by
    rw [hw]
    exact lev_eq_zero hu0
  have hg : gau u ^ 2 = ‖w.1 - (2 : ℝ) • M.one‖ := by rw [sq_gau, hw]
  rw [← hw] at h
  have hT := gau_nonneg u
  have n1 : ‖w.2‖ ≤ gau u := by
    have h1 := abs_le_of_sq_le_sq ((sq_snd_le hw1).trans_eq hg.symm) hT
    rwa [abs_norm] at h1
  have n2 : ‖im M w.1‖ ≤ gau u ^ 2 := by
    have h1 := norm_smul_add_sq (M := M) (‖w.2‖ ^ 2) w.1
    have h2 : ‖w.2‖ ^ 2 • M.one + im M w.1 = w.1 - (2 : ℝ) • M.one := by
      have h3 : ⟪w.1, M.one⟫ = 2 + ‖w.2‖ ^ 2 := by
        rw [Comp.height] at hw1
        linarith
      rw [im, h3]
      module
    rw [h2, ← hg] at h1
    have h4 : ‖im M w.1‖ ^ 2 ≤ (gau u ^ 2) ^ 2 := by
      rw [h1]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h5 := abs_le_of_sq_le_sq h4 (sq_nonneg _)
    rwa [abs_norm] at h5
  have n3 : √‖im M w.1‖ ≤ gau u := Real.sqrt_le_iff.2 ⟨hT, n2⟩
  have e1 : shr M w.2 w.1 = shr M w.2 0 * shr M 0 w.1 := by
    have h0 : M.star w.2 (0 : V) = 0 := map_zero _
    rw [shr_mul_shr, add_zero, zero_add, h0, smul_zero, add_zero]
  have c1 := Nat.ceil_lt_add_one (norm_nonneg w.2)
  have c2 := Nat.ceil_lt_add_one (Real.sqrt_nonneg ‖im M w.1‖)
  have c3 : k ∈ unitBall M := ⟨⟨hk.2, lev_eq_zero_of_fix hk.1⟩, by
    rw [gau_eq_zero hk.1]
    exact zero_le_one⟩
  refine ⟨_, ?_, by
    rw [h, e1]
    exact ((chain_hor w.2).mul (chain_vert w.1)).mul (IsChain.of_mem c3)⟩
  push_cast
  linarith

/-! ### A curve in the horosphere -/

theorem continuous_shr (v : V) : Continuous fun s : ℝ => shr M (s • v) 0 := by
  have h1 : Continuous fun s : ℝ => shp M (s • v) 0 :=
    (((continuous_const.add ((continuous_id.smul continuous_const).norm.pow 2)).smul
      continuous_const).add continuous_const).prodMk (continuous_id.smul continuous_const)
  have h2 : Continuous fun s : ℝ => pnt M (shp M (s • v) 0) :=
    continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := pnt M)
      (f := fun s : ℝ => shp M (s • v) 0) (continuousAt_pnt (height_shp_pos _ _))
        h1.continuousAt
  have h3 : Continuous fun s : ℝ => M.tra (pnt M (shp M (s • v) 0)) :=
    (continuous_tra (M := M)).comp h2
  have h4 : (fun s : ℝ => shr M (s • v) 0) = fun s : ℝ => M.tra (pnt M (shp M (s • v) 0)) := by
    funext s
    rw [shr]
  rw [h4]
  exact h3

theorem eq_of_gau_shr {v : V} (hv : ‖v‖ = 1) {s t : ℝ}
    (h : gau ((shr M (s • v) 0)⁻¹ * shr M (t • v) 0) = 0) : s = t := by
  have h2 : (shr M (s • v) 0)⁻¹ * shr M (t • v) 0 = shr M ((t - s) • v) 0 := by
    rw [inv_mul_eq_iff_eq_mul, ← shr_add_smul, add_sub_cancel]
  rw [h2, gau_shr_zero, norm_smul, hv, mul_one, norm_eq_zero] at h
  exact (sub_eq_zero.1 h).symm

end GroupApproximation.Taut.Cusp.Siegel
