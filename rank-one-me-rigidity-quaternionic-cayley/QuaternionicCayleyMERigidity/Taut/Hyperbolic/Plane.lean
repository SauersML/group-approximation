/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Hyperbolic.Space
public import QuaternionicCayleyMERigidity.Taut.Lattice.Statement
public import QuaternionicCayleyMERigidity.Taut.Plane.Space

set_option autoImplicit false

/-!
# The hyperbolic plane of a product that multiplies the norms: four points, and groups that act

`Model E W V` is a hyperbolic plane over a product that multiplies the norms, in particular the
Cayley hyperbolic plane, with the distance `dst`. It has Gromov's four-point condition
(`fourPoint_dst`), and any two points lie on a geodesic line (`exists_line`). So a group that acts
on it by isometries, freely, properly and with compact quotient, is a hyperbolic group
(`isHyperbolicGroup_of_isUniformAction`). For the Cayley plane this is a case of a theorem of
M. Gromov, since the plane has negative curvature.

The product of the octonions is not associative, so there is no hyperbolic form as over the
quaternions. But on the Siegel domain the kernel is the square of the norm of a vector
`K(x, y) = kerVec x y` in `W` that depends in an affine way on each of the two points, and

  `K(x, z) = K(x, y) + K(y, z) - K(y, y) - 2 star (z₂ - y₂) (x₂ - y₂)`.

The real part of `K(x, y)` is the sum of the heights and of `‖x₂ - y₂‖²`. So
`‖K(x, z)‖ ≤ 6 max ‖K(x, y)‖ ‖K(y, z)‖`. A symmetric function with values `≥ 0` and this property
satisfies `k(w,x) k(y,z) ≤ 36 max (k(w,y) k(x,z)) (k(w,z) k(x,y))`, and `2 cosh (dst x y)` is
`‖K(x, y)‖` up to a factor for each point. This gives the condition for four points.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

/-- The step from three points to four. Here `A`, `B` are the values of a function on two opposite
sides of a quadrangle, `p`, `q` and `r`, `s` those on the other two pairs. -/
theorem mul_le_sq_mul {A B C p q r s t : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (a1 : A ≤ C * max p s) (a2 : A ≤ C * max r q)
    (b1 : B ≤ C * max p r) (b2 : B ≤ C * max s q) (h1 : p * q ≤ t) (h2 : r * s ≤ t) :
    A * B ≤ C ^ 2 * t := by
  have key : ∀ u v : ℝ, A ≤ C * u → B ≤ C * v → 0 ≤ u → u * v ≤ t → A * B ≤ C ^ 2 * t := by
    intro u v hu hv h0 h
    calc A * B ≤ C * u * (C * v) := mul_le_mul hu hv hB (mul_nonneg hC h0)
      _ = C ^ 2 * (u * v) := by ring
      _ ≤ C ^ 2 * t := mul_le_mul_of_nonneg_left h (sq_nonneg C)
  rcases le_total p s with k1 | k1
  · rw [max_eq_right k1] at a1
    rcases le_total p r with k2 | k2
    · rw [max_eq_right k2] at b1
      exact key s r a1 b1 hs ((mul_comm s r).le.trans h2)
    · rw [max_eq_left k2] at b1
      rcases le_total r q with k3 | k3
      · rw [max_eq_right k3] at a2
        exact key q p a2 b1 hq ((mul_comm q p).le.trans h1)
      · rw [max_eq_left k3] at a2
        rw [max_eq_left (k3.trans (k2.trans k1))] at b2
        exact key r s a2 b2 hr h2
  · rw [max_eq_left k1] at a1
    rcases le_total s q with k2 | k2
    · rw [max_eq_right k2] at b2
      exact key p q a1 b2 hp h1
    · rw [max_eq_left k2] at b2
      rcases le_total q r with k3 | k3
      · rw [max_eq_left k3] at a2
        exact key r s a2 b2 hr h2
      · rw [max_eq_right k3] at a2
        rw [max_eq_left (k3.trans (k2.trans k1))] at b1
        exact key q p a2 b1 hq ((mul_comm q p).le.trans h1)

/-! ### The kernel of the Siegel domain -/

namespace Comp

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : Comp W V)

/-- The vector whose norm, squared, is the kernel `ker` of the Siegel domain. -/
noncomputable def kerVec (w w' : W × V) : W :=
  w.1 + A.conj w'.1 - (2 : ℝ) • A.one - (2 : ℝ) • A.star w'.2 w.2

theorem ker_eq (w w' : W × V) : A.ker w w' = ‖A.kerVec w w'‖ ^ 2 := rfl

theorem conj_kerVec (w w' : W × V) : A.conj (A.kerVec w w') = A.kerVec w' w := by
  simp only [kerVec, A.conj_add, A.conj_sub, A.conj_smul, A.conj_one, A.conj_star, A.conj_conj]
  module

theorem norm_kerVec_comm (w w' : W × V) : ‖A.kerVec w w'‖ = ‖A.kerVec w' w‖ := by
  have h := A.norm_conj_sq (A.kerVec w w')
  rw [A.conj_kerVec] at h
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h).symm

theorem kerVec_self (w : W × V) : A.kerVec w w = (2 * A.height w) • A.one := by
  rw [kerVec, conj, A.star_self, height]
  module

/-- The real part. -/
theorem inner_kerVec_one (w w' : W × V) :
    ⟪A.kerVec w w', A.one⟫ = A.height w + A.height w' + ‖w.2 - w'.2‖ ^ 2 := by
  simp only [kerVec, height, inner_sub_left, inner_add_left, real_inner_smul_left,
    A.inner_conj_one, A.inner_one_one, A.inner_star_one, norm_sub_sq_real,
    real_inner_comm w.2 w'.2]
  ring

theorem inner_one_le (k : W) : ⟪k, A.one⟫ ≤ ‖k‖ := by
  have h := real_inner_le_norm k A.one
  rwa [A.norm_one, mul_one] at h

theorem kerVec_eq (x y z : W × V) : A.kerVec x z =
    A.kerVec x y + A.kerVec y z - A.kerVec y y - (2 : ℝ) • A.star (z.2 - y.2) (x.2 - y.2) := by
  have h1 : ∀ v, A.star (z.2 - y.2) v = A.star z.2 v - A.star y.2 v := fun v =>
    congrArg (fun f : V →L[ℝ] W => f v) (map_sub A.star z.2 y.2)
  rw [h1, map_sub, map_sub]
  simp only [kerVec]
  module

/-- The norm of the kernel satisfies the inequality of an ultrametric, up to a factor. -/
theorem norm_kerVec_le {x y z : W × V} (hx : 0 ≤ A.height x) (hy : 0 ≤ A.height y)
    (hz : 0 ≤ A.height z) :
    ‖A.kerVec x z‖ ≤ 6 * max ‖A.kerVec x y‖ ‖A.kerVec y z‖ := by
  obtain ⟨m, hm⟩ : ∃ m, m = max ‖A.kerVec x y‖ ‖A.kerVec y z‖ := ⟨_, rfl⟩
  have h1 : ‖A.kerVec x y‖ ≤ m := hm ▸ le_max_left _ _
  have h2 : ‖A.kerVec y z‖ ≤ m := hm ▸ le_max_right _ _
  have i1 := A.inner_one_le (A.kerVec x y)
  have i2 := A.inner_one_le (A.kerVec y z)
  rw [A.inner_kerVec_one] at i1 i2
  have h3 : ‖A.kerVec y y‖ ≤ 2 * m := by
    have h0 : 0 ≤ 2 * A.height y := mul_nonneg zero_le_two hy
    rw [A.kerVec_self, norm_smul, A.norm_one, mul_one, Real.norm_of_nonneg h0]
    linarith [sq_nonneg ‖x.2 - y.2‖]
  have h4 : ‖A.star (z.2 - y.2) (x.2 - y.2)‖ ≤ m := by
    rw [A.norm_star, norm_sub_rev z.2 y.2]
    nlinarith [sq_nonneg (‖x.2 - y.2‖ - ‖y.2 - z.2‖)]
  have h5 : ‖(2 : ℝ) • A.star (z.2 - y.2) (x.2 - y.2)‖ =
      2 * ‖A.star (z.2 - y.2) (x.2 - y.2)‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  have h6 := norm_sub_le (A.kerVec x y + A.kerVec y z - A.kerVec y y)
    ((2 : ℝ) • A.star (z.2 - y.2) (x.2 - y.2))
  have h7 := norm_sub_le (A.kerVec x y + A.kerVec y z) (A.kerVec y y)
  have h8 := norm_add_le (A.kerVec x y) (A.kerVec y z)
  rw [← hm, A.kerVec_eq x y z]
  linarith

end Comp

namespace Model

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-! ### Four points -/

variable (M) in
/-- The point of the Siegel domain that belongs to `y`. -/
noncomputable def sie (y : E) : W × V := M.cay (M.φ (pt y))

theorem height_sie_pos (y : E) : 0 < M.height (M.sie y) := M.height_pos (norm_pt_lt y)

/-- The distance in terms of the kernel of the Siegel domain. -/
theorem norm_kerVec_sie (y z : E) : ‖M.kerVec (M.sie y) (M.sie z)‖ =
    2 * Real.cosh (M.dst y z) * (√(M.height (M.sie y)) * √(M.height (M.sie z))) := by
  have hy := M.reg_of_lt (norm_pt_lt y)
  have hz := M.reg_of_lt (norm_pt_lt z)
  have h1 := M.ker_cay hy hz
  have h2 := cosh_sq_dst (M := M) y z
  have h3 := M.height_cay hy
  have h4 := M.height_cay hz
  rw [← M.norm_sq_eq] at h3 h4
  have h5 : M.ballKer (M.φ (pt z)) (M.φ (pt y)) = M.q (pt y) (pt z) := M.ballKer_comm _ _
  rw [h5, ← h2, ← h3, ← h4] at h1
  have hc : ‖M.one - (M.φ (pt y)).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have hd : ‖M.one - (M.φ (pt z)).1‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h6 : M.ker (M.sie y) (M.sie z) =
      4 * Real.cosh (M.dst y z) ^ 2 * (M.height (M.sie y) * M.height (M.sie z)) := by
    refine mul_left_cancel₀ (mul_ne_zero hc hd) ?_
    rw [sie, sie]
    linear_combination h1
  have h7 : ‖M.kerVec (M.sie y) (M.sie z)‖ ^ 2 =
      (2 * Real.cosh (M.dst y z) * (√(M.height (M.sie y)) * √(M.height (M.sie z)))) ^ 2 := by
    rw [← M.ker_eq, h6, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (height_sie_pos y).le,
      Real.sq_sqrt (height_sie_pos z).le]
    ring
  have h8 : 0 ≤ 2 * Real.cosh (M.dst y z) *
      (√(M.height (M.sie y)) * √(M.height (M.sie z))) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.cosh_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact (pow_left_inj₀ (norm_nonneg _) h8 two_ne_zero).1 h7

/-- **Gromov's four-point condition.** -/
theorem fourPoint_dst (w x y z : E) : M.dst w x + M.dst y z ≤
    max (M.dst w y + M.dst x z) (M.dst w z + M.dst x y) + 2 * Real.log 12 := by
  obtain ⟨m, hm⟩ : ∃ m, m = max (M.dst w y + M.dst x z) (M.dst w z + M.dst x y) := ⟨_, rfl⟩
  have hs : ∀ a b : E, ‖M.kerVec (M.sie a) (M.sie b)‖ = ‖M.kerVec (M.sie b) (M.sie a)‖ :=
    fun a b => M.norm_kerVec_comm _ _
  have hk : ∀ a b c : E, ‖M.kerVec (M.sie a) (M.sie c)‖ ≤
      6 * max ‖M.kerVec (M.sie a) (M.sie b)‖ ‖M.kerVec (M.sie b) (M.sie c)‖ :=
    fun a b c => M.norm_kerVec_le (height_sie_pos a).le (height_sie_pos b).le (height_sie_pos c).le
  have hc : ∀ a b c d : E, M.dst a b + M.dst c d ≤ m →
      Real.cosh (M.dst a b) * Real.cosh (M.dst c d) ≤ Real.exp m := by
    intro a b c d h
    refine le_trans ?_ (Real.exp_le_exp.2 h)
    rw [Real.exp_add]
    exact mul_le_mul (cosh_le_exp_of_nonneg (dst_nonneg _ _))
      (cosh_le_exp_of_nonneg (dst_nonneg _ _)) (Real.cosh_pos _).le (Real.exp_pos _).le
  have hsq : ∀ a : E, 0 < √(M.height (M.sie a)) := fun a => Real.sqrt_pos.2 (height_sie_pos a)
  obtain ⟨R, hR⟩ : ∃ R, R = √(M.height (M.sie w)) * √(M.height (M.sie x)) *
      (√(M.height (M.sie y)) * √(M.height (M.sie z))) := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    exact mul_pos (mul_pos (hsq w) (hsq x)) (mul_pos (hsq y) (hsq z))
  have h1 : ‖M.kerVec (M.sie w) (M.sie y)‖ * ‖M.kerVec (M.sie x) (M.sie z)‖ ≤
      4 * (Real.exp m * R) := by
    have h := mul_le_mul_of_nonneg_right (hc w y x z (hm ▸ le_max_left _ _)) hR0.le
    rw [norm_kerVec_sie, norm_kerVec_sie]
    rw [hR] at h ⊢
    linarith
  have h2 : ‖M.kerVec (M.sie w) (M.sie z)‖ * ‖M.kerVec (M.sie x) (M.sie y)‖ ≤
      4 * (Real.exp m * R) := by
    have h := mul_le_mul_of_nonneg_right (hc w z x y (hm ▸ le_max_right _ _)) hR0.le
    rw [norm_kerVec_sie, norm_kerVec_sie]
    rw [hR] at h ⊢
    linarith
  have h3 : ‖M.kerVec (M.sie w) (M.sie x)‖ * ‖M.kerVec (M.sie y) (M.sie z)‖ ≤
      6 ^ 2 * (4 * (Real.exp m * R)) := by
    refine mul_le_sq_mul (by norm_num) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) ?_ ?_ ?_ ?_ h1 h2
    · rw [hs x y]
      exact hk w y x
    · rw [hs x z]
      exact hk w z x
    · rw [hs w y]
      exact hk y w z
    · rw [hs x y]
      exact hk y x z
  have h4 : Real.cosh (M.dst w x) * Real.cosh (M.dst y z) ≤ 36 * Real.exp m := by
    refine le_of_mul_le_mul_right ?_ hR0
    rw [norm_kerVec_sie, norm_kerVec_sie] at h3
    rw [hR] at h3 ⊢
    linarith
  have h5 : Real.exp (M.dst w x + M.dst y z) ≤ Real.exp (m + 2 * Real.log 12) := by
    have e : Real.exp (2 * Real.log 12) = 144 := by
      rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
      norm_num
    have h6 : Real.exp (M.dst w x) * Real.exp (M.dst y z) ≤
        2 * Real.cosh (M.dst w x) * (2 * Real.cosh (M.dst y z)) :=
      mul_le_mul (exp_le_two_mul_cosh _) (exp_le_two_mul_cosh _) (Real.exp_pos _).le
        (mul_nonneg zero_le_two (Real.cosh_pos _).le)
    rw [Real.exp_add, Real.exp_add, e]
    linarith
  rw [← hm]
  exact Real.exp_le_exp.1 h5

/-! ### Geodesic lines -/

theorem norm_tanh_smul_lt (ξ : Bary.Boundary E) (c : ℝ) : ‖Real.tanh c • (ξ : E)‖ < 1 := by
  rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs]
  exact Real.abs_tanh_lt_one c

/-- A line through the centre. -/
theorem dst_tanh (ξ : Bary.Boundary E) (a b : ℝ) :
    M.dst (ofPt (Real.tanh a • (ξ : E))) (ofPt (Real.tanh b • (ξ : E))) = |a - b| := by
  have hself : ⟪(ξ : E), (ξ : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ξ, one_pow]
  have hn : ∀ c : ℝ, ‖Real.tanh c • (ξ : E)‖ ^ 2 = Real.tanh c ^ 2 := fun c => by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_eq_abs, sq_abs]
  have hq : M.q (Real.tanh a • (ξ : E)) (Real.tanh b • (ξ : E)) =
      (1 - Real.tanh a * Real.tanh b) ^ 2 := by
    rw [M.q_eq, M.form_smul_unit, map_smul, M.lines.self, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hself]
    ring
  have h1 := cosh_sq_dst (M := M) (ofPt (Real.tanh a • (ξ : E))) (ofPt (Real.tanh b • (ξ : E)))
  have h0 := dst_nonneg (M := M) (ofPt (Real.tanh a • (ξ : E))) (ofPt (Real.tanh b • (ξ : E)))
  rw [pt_ofPt (norm_tanh_smul_lt ξ a), pt_ofPt (norm_tanh_smul_lt ξ b), hq, hn, hn] at h1
  generalize M.dst (ofPt (Real.tanh a • (ξ : E))) (ofPt (Real.tanh b • (ξ : E))) = d at h0 h1 ⊢
  have hc : ∀ c : ℝ, (1 - Real.tanh c ^ 2) * Real.cosh c ^ 2 = 1 := fun c => by
    have h3 := Real.cosh_sq_sub_sinh_sq c
    have h4 := tanh_mul_cosh c
    linear_combination h3 - (Real.tanh c * Real.cosh c + Real.sinh c) * h4
  have h2 : Real.cosh (a - b) =
      Real.cosh a * Real.cosh b * (1 - Real.tanh a * Real.tanh b) := by
    rw [Real.cosh_sub, ← tanh_mul_cosh a, ← tanh_mul_cosh b]
    ring
  have h3 : Real.cosh d ^ 2 = Real.cosh (a - b) ^ 2 := by
    rw [h2]
    linear_combination (Real.cosh a ^ 2 * Real.cosh b ^ 2) * h1 -
      (Real.cosh d ^ 2 * ((1 - Real.tanh b ^ 2) * Real.cosh b ^ 2)) * hc a -
      Real.cosh d ^ 2 * hc b
  have h4 : Real.cosh d = Real.cosh (a - b) :=
    (pow_left_inj₀ (Real.cosh_pos _).le (Real.cosh_pos _).le two_ne_zero).1 h3
  have h5 : |d| = |a - b| :=
    le_antisymm (Real.cosh_le_cosh.1 h4.le) (Real.cosh_le_cosh.1 h4.ge)
  rwa [abs_of_nonneg h0] at h5

/-- Any two points lie on a geodesic line. -/
theorem exists_line [Nontrivial E] (y z : E) : ∃ c : ℝ → E, c 0 = y ∧ c (M.dst y z) = z ∧
    ∀ a b, M.dst (c a) (c b) = |a - b| := by
  have hp := tanh_dst (M := M) y z
  have hy := norm_pt_lt y
  have hy' := norm_mot_zero (M := M) hy
  obtain ⟨ξ, hξ⟩ := exists_eq_norm_smul (M.mot (pt y) (pt z))
  rw [← hp] at hξ
  have hl := norm_tanh_smul_lt ξ
  obtain ⟨c, hc⟩ : ∃ c : ℝ → E, ∀ t, c t =
      ofPt (M.mot (M.mot (pt y) 0) (Real.tanh t • (ξ : E))) :=
    ⟨fun t => ofPt (M.mot (M.mot (pt y) 0) (Real.tanh t • (ξ : E))), fun _ => rfl⟩
  refine ⟨c, ?_, ?_, fun a b => ?_⟩
  · rw [hc, Real.tanh_zero, zero_smul, mot_inv_zero hy, ofPt_pt]
  · rw [hc, ← hξ, mot_inv_mot hy (norm_pt_lt z).le, ofPt_pt]
  · rw [← dst_tanh (M := M) ξ a b, dst, dst, hc, hc, pt_ofPt (norm_mot_lt hy' (hl a)),
      pt_ofPt (norm_mot_lt hy' (hl b)), mot_mot hy' (hl a) (hl b).le, pt_ofPt (hl a),
      pt_ofPt (hl b)]

/-! ### Groups that act on the plane -/

/-- **A group is hyperbolic if it acts on the plane by isometries, freely, properly and with compact
quotient.** That the action is free is part of `IsUniformAction`; the proof doesn't need it. -/
theorem isHyperbolicGroup_of_isUniformAction [Nontrivial E] [FiniteDimensional ℝ E] {Γ : Type*}
    [Group Γ] [MulAction Γ E] (hiso : ∀ (g : Γ) (y z : E), M.dst (g • y) (g • z) = M.dst y z)
    (hΓ : IsUniformAction Γ E) : Hyperbolic.IsHyperbolicGroup Γ := by
  obtain ⟨K, hK, hcov⟩ := hΓ.cocompact
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_dst (M := M) 0).continuousOn
  have hfin : ∀ r : ℝ, {g : Γ | M.dst (g • (0 : E)) 0 ≤ r}.Finite := fun r => by
    refine (hΓ.finite_inter {0} {z | M.dst 0 z ≤ r} isCompact_singleton
      (isCompact_dst_le 0 r)).subset fun g hg => ?_
    exact ⟨0, rfl, (dst_comm 0 (g • (0 : E))).le.trans hg⟩
  have horb : ∀ y : E, ∃ g : Γ, M.dst (g • (0 : E)) y ≤ R := fun y => by
    obtain ⟨g, hg⟩ := hcov y
    refine ⟨g⁻¹, ?_⟩
    rw [← hiso g, smul_inv_smul]
    exact hR (Set.mem_image_of_mem _ hg)
  have hlog : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have htri : ∀ x y z : E, M.dst x z ≤ M.dst x y + M.dst y z := fun x y z => by
    obtain ⟨b, hb⟩ := exists_busemann_sub_eq (M := M) x z
    have h1 := busemann_sub_le (M := M) b x y
    have h2 := busemann_sub_le (M := M) b y z
    linarith
  letI : PseudoMetricSpace E :=
    { dist := M.dst
      dist_self := dst_self
      dist_comm := dst_comm
      dist_triangle := htri }
  refine isHyperbolicGroup_of_action (X := E) hiso (o := 0) hfin horb (fun y z => ?_) hlog
    (fourPoint_dst (M := M))
  obtain ⟨c, h0, h1, h⟩ := exists_line (M := M) y z
  exact ⟨c, h0, h1, h⟩

end Model

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
