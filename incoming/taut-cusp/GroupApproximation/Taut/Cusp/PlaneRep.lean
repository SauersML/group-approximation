import GroupApproximation.Taut.Cusp.Kernel
import GroupApproximation.Taut.Cusp.PlaneShear
import GroupApproximation.Taut.Cusp.RankOne
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The representation of the isometry group of a hyperbolic plane

The kernel `4 cosh² (dist y z)` is a bilinear form in the vectors

  `kap y = h⁻¹ (1, x, ζ, ‖x‖², ζ* x, ‖ζ‖²)`,

where `(ζ + 1, x)` is the point `y` in the Siegel domain and `h` its height (`frm_kap`). So the
isometry group has a linear representation on the space `Vec W V` of these vectors (`exists_rep`).
For the Cayley plane its dimension is 27. The translation `trl s` is diagonal: it multiplies the
parts by `exp (2 s)`, `exp s`, 1, `exp (-s)` and `exp (-2 s)` (`rep_trl`).

`rankOne` puts together the data of the group. An isometry fixes the pole exactly if it keeps the
line of the last coordinate, since this line determines the heights (`fix_of_rep`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace GroupApproximation.Taut.Cusp.Siegel

open Plane Plane.Model Plane.Comp

variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Model E W V}

/-! ### The vectors and the form -/

/-- The space of the vectors. -/
abbrev Vec (W V : Type*) := ℝ × V × (W × ℝ) × V × ℝ

variable (M) in
/-- The bilinear form. -/
noncomputable def frm : Vec W V →ₗ[ℝ] Vec W V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun (u v : Vec W V) =>
      u.1 * v.2.2.2.2 + u.2.2.2.2 * v.1 + 4 * (u.2.2.1.2 * v.2.2.1.2) +
      2 * ⟪u.2.2.1.1, M.conj v.2.2.1.1⟫ - 4 * ⟪v.2.1, u.2.2.2.1⟫ - 4 * ⟪v.2.2.2.1, u.2.1⟫)
    (fun u u' v => by
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
      ring)
    (fun t u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, real_inner_smul_right,
        smul_eq_mul]
      ring)
    (fun u v v' => by
      simp only [Prod.fst_add, Prod.snd_add, M.conj_add, inner_add_left, inner_add_right]
      ring)
    (fun t u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, M.conj_smul, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]
      ring)

theorem frm_apply (u v : Vec W V) : frm M u v =
    u.1 * v.2.2.2.2 + u.2.2.2.2 * v.1 + 4 * (u.2.2.1.2 * v.2.2.1.2) +
      2 * ⟪u.2.2.1.1, M.conj v.2.2.1.1⟫ - 4 * ⟪v.2.1, u.2.2.2.1⟫ - 4 * ⟪v.2.2.2.1, u.2.1⟫ := rfl

variable (M) in
/-- The vector of a point of the Siegel domain. -/
noncomputable def ver (w : W × V) : Vec W V :=
  (1, w.2, (w.1 - M.one, ‖w.2‖ ^ 2), M.mul (M.conj (w.1 - M.one)) w.2, ‖w.1 - M.one‖ ^ 2)

theorem frm_ver (w w' : W × V) : frm M (ver M w) (ver M w') = M.ker w w' := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = w.1 - M.one := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = w'.1 - M.one := ⟨_, rfl⟩
  have e : w.1 + M.conj w'.1 - (2 : ℝ) • M.one - (2 : ℝ) • M.star w'.2 w.2 =
      ζ + M.conj ξ - (2 : ℝ) • M.star w'.2 w.2 := by
    rw [hζ, hξ, M.conj_sub, M.conj_one]
    module
  have i1 : ⟪ζ, M.star w'.2 w.2⟫ = ⟪w'.2, M.mul (M.conj ζ) w.2⟫ := by
    rw [real_inner_comm, M.inner_star, M.inner_mul_conj]
  have i2 : ⟪M.conj ξ, M.star w'.2 w.2⟫ = ⟪M.mul (M.conj ξ) w'.2, w.2⟫ := by
    rw [real_inner_comm, M.inner_star]
  rw [frm_apply, Comp.ker, e, norm_sub_sq_real, norm_add_sq_real, inner_add_left,
    real_inner_smul_right, real_inner_smul_right, i1, i2, norm_smul, M.norm_star, mul_pow,
    M.norm_conj_sq, Real.norm_of_nonneg zero_le_two]
  simp only [ver, ← hζ, ← hξ]
  ring

variable (M) in
/-- The vector of a point of the plane. -/
noncomputable def kap (y : E) : Vec W V := (M.height (M.siegel y))⁻¹ • ver M (M.siegel y)

/-- **The kernel is a bilinear form.** -/
theorem frm_kap (y z : E) : frm M (kap M y) (kap M z) = 4 * Real.cosh (M.dst y z) ^ 2 := by
  have h1 := (height_siegel_pos (M := M) y).ne'
  have h2 := (height_siegel_pos (M := M) z).ne'
  rw [kap, kap, map_smul, map_smul, LinearMap.smul_apply, frm_ver, ← cosh_sq_siegel, smul_eq_mul,
    smul_eq_mul]
  generalize M.height (M.siegel y) = a at h1 ⊢
  generalize M.height (M.siegel z) = b at h2 ⊢
  calc b⁻¹ * (a⁻¹ * (4 * Real.cosh (M.dst y z) ^ 2 * (a * b))) =
        (b⁻¹ * b) * (a⁻¹ * a) * (4 * Real.cosh (M.dst y z) ^ 2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h1, inv_mul_cancel₀ h2, _root_.one_mul, _root_.one_mul]

theorem frm_act (g : M.Isom) (y z : E) :
    frm M (kap M (act g y)) (kap M (act g z)) = frm M (kap M y) (kap M z) := by
  rw [frm_kap, frm_kap, dst_act]

/-- **Only `0` is orthogonal to all these vectors.** -/
theorem frm_nondeg [Nontrivial V] (u : Vec W V) (h : ∀ y, frm M u (kap M y) = 0) : u = 0 := by
  obtain ⟨a, v, ⟨z, b⟩, y, c⟩ := u
  have h1 : ∀ (ζ : W) (x : V), ‖x‖ ^ 2 < ⟪ζ, M.one⟫ → a * ‖ζ‖ ^ 2 + c + 4 * (b * ‖x‖ ^ 2) +
      2 * ⟪z, M.conj ζ⟫ - 4 * ⟪x, y⟫ - 4 * ⟪M.mul (M.conj ζ) x, v⟫ = 0 := fun ζ x hx => by
    have hw : 0 < M.height (ζ + M.one, x) := by
      change 0 < ⟪ζ + M.one, M.one⟫ - 1 - ‖x‖ ^ 2
      rw [inner_add_left, M.inner_one_one]
      linarith
    have h2 := h (pnt M (ζ + M.one, x))
    rw [kap, siegel_pnt hw, map_smul, smul_eq_mul] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hw.ne')
    have h4 : frm M (a, v, (z, b), y, c) (ver M (ζ + M.one, x)) =
        a * ‖ζ + M.one - M.one‖ ^ 2 + c * 1 + 4 * (b * ‖x‖ ^ 2) +
          2 * ⟪z, M.conj (ζ + M.one - M.one)⟫ - 4 * ⟪x, y⟫ -
            4 * ⟪M.mul (M.conj (ζ + M.one - M.one)) x, v⟫ := rfl
    rw [h4, add_sub_cancel_right, mul_one] at h3
    exact h3
  have h2 : ∀ (ζ : W), 0 < ⟪ζ, M.one⟫ → a * ‖ζ‖ ^ 2 + c + 2 * ⟪z, M.conj ζ⟫ = 0 := fun ζ hζ => by
    have h3 := h1 ζ 0 (by rwa [norm_zero, zero_pow two_ne_zero])
    rw [norm_zero, zero_pow two_ne_zero, inner_zero_left, map_zero, inner_zero_left] at h3
    linarith
  have hs : ∀ t : ℝ, 0 < t → a * t ^ 2 + c + 2 * (t * ⟪z, M.one⟫) = 0 := fun t ht => by
    have h3 := h2 (t • M.one) (by rwa [real_inner_smul_left, M.inner_one_one, mul_one])
    rwa [norm_smul, M.norm_one, mul_one, Real.norm_of_nonneg ht.le, M.conj_smul, M.conj_one,
      real_inner_smul_right] at h3
  have s1 := hs 1 one_pos
  have s2 := hs 2 two_pos
  have s3 := hs 3 three_pos
  have ha : a = 0 := by linarith
  have hz1 : ⟪z, M.one⟫ = 0 := by linarith
  have hc : c = 0 := by linarith
  have hz : z = 0 := by
    have h3 := h2 (M.one + M.conj z) (by
      rw [inner_add_left, M.inner_one_one, M.inner_conj_one, hz1, add_zero]
      exact one_pos)
    rw [ha, hc, M.conj_add, M.conj_one, M.conj_conj, inner_add_right, hz1,
      real_inner_self_eq_norm_sq] at h3
    have h4 : ‖z‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h4)
  have h5 : ∀ (x : V) (t : ℝ), ‖x‖ ^ 2 < t → b * ‖x‖ ^ 2 - ⟪x, y⟫ - t * ⟪x, v⟫ = 0 :=
    fun x t ht => by
      have h3 := h1 (t • M.one) x (by rwa [real_inner_smul_left, M.inner_one_one, mul_one])
      rw [ha, hc, hz, inner_zero_left, M.conj_smul, M.conj_one, M.mul_smul_fst, M.one_mul,
        real_inner_smul_left] at h3
      linarith
  have h6 : ∀ x : V, ⟪x, v⟫ = 0 := fun x => by
    have h7 := h5 x (‖x‖ ^ 2 + 1) (by linarith)
    have h8 := h5 x (‖x‖ ^ 2 + 2) (by linarith)
    linarith
  have h7 : ∀ x : V, b * ‖x‖ ^ 2 - ⟪x, y⟫ = 0 := fun x => by
    have h8 := h5 x (‖x‖ ^ 2 + 1) (by linarith)
    rw [h6, mul_zero, sub_zero] at h8
    exact h8
  have hv : v = 0 := by
    have h8 := h6 v
    rwa [inner_self_eq_zero] at h8
  have h8 : ∀ x : V, ⟪x, y⟫ = 0 := fun x => by
    have h9 := h7 (-x)
    rw [norm_neg, inner_neg_left] at h9
    linarith [h7 x]
  have hy : y = 0 := by
    have h9 := h8 y
    rwa [inner_self_eq_zero] at h9
  have hb : b = 0 := by
    obtain ⟨e, he⟩ := exists_norm_one V
    have h9 := h7 e
    rw [h8, he] at h9
    linarith
  exact Prod.ext ha (Prod.ext hv (Prod.ext (Prod.ext hz hb) (Prod.ext hy hc)))

/-! ### Continuity -/

theorem continuous_conj : Continuous (M.conj : W → W) := by
  change Continuous fun k : W => (2 * ⟪k, M.one⟫) • M.one - k
  exact ((continuous_const.mul (continuous_id.inner continuous_const)).smul continuous_const).sub
    continuous_id

theorem continuous_ver : Continuous (ver M) := by
  have h1 : Continuous fun w : W × V => w.1 - M.one := continuous_fst.sub continuous_const
  have h2 : Continuous fun w : W × V => M.mul (M.conj (w.1 - M.one)) w.2 :=
    (M.mul.continuous.comp (continuous_conj.comp h1)).clm_apply continuous_snd
  change Continuous fun w : W × V => ((1 : ℝ), w.2, (w.1 - M.one, ‖w.2‖ ^ 2),
    M.mul (M.conj (w.1 - M.one)) w.2, ‖w.1 - M.one‖ ^ 2)
  exact continuous_const.prodMk (continuous_snd.prodMk
    ((h1.prodMk (continuous_snd.norm.pow 2)).prodMk (h2.prodMk (h1.norm.pow 2))))

theorem continuous_kap : Continuous (kap M) := by
  have h1 : Continuous fun y : E => M.height (M.siegel y) :=
    (continuous_height (M := M)).comp (continuous_siegel (M := M))
  have h2 : Continuous fun y : E => ver M (M.siegel y) :=
    (continuous_ver (M := M)).comp (continuous_siegel (M := M))
  change Continuous fun y : E => (M.height (M.siegel y))⁻¹ • ver M (M.siegel y)
  exact (h1.inv₀ fun y => (height_siegel_pos (M := M) y).ne').smul h2

theorem kap_injective : Function.Injective (kap M) := fun y z h => by
  have h1 := (height_siegel_pos (M := M) y).ne'
  have e1 : (M.height (M.siegel y))⁻¹ * 1 = (M.height (M.siegel z))⁻¹ * 1 := congrArg Prod.fst h
  rw [mul_one, mul_one] at e1
  have e2 : (M.height (M.siegel y))⁻¹ • (M.siegel y).2 =
      (M.height (M.siegel z))⁻¹ • (M.siegel z).2 := congrArg (fun u : Vec W V => u.2.1) h
  have e3 : (M.height (M.siegel y))⁻¹ • ((M.siegel y).1 - M.one) =
      (M.height (M.siegel z))⁻¹ • ((M.siegel z).1 - M.one) :=
    congrArg (fun u : Vec W V => u.2.2.1.1) h
  rw [← e1] at e2 e3
  have h2 := inv_ne_zero h1
  exact siegel_injective (M := M) (Prod.ext
    (sub_left_injective (smul_right_injective W h2 e3)) (smul_right_injective V h2 e2))

/-! ### The diagonal maps -/

section Diagonal

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]

/-- The map that multiplies the five parts by numbers. -/
noncomputable def cutFun (c : Fin 5 → ℝ) : Vec W V →ₗ[ℝ] Vec W V where
  toFun u := (c 0 * u.1, c 1 • u.2.1, (c 2 • u.2.2.1.1, c 2 * u.2.2.1.2), c 3 • u.2.2.2.1,
    c 4 * u.2.2.2.2)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, Prod.mk_add_mk]
  map_smul' t u := Prod.ext (show c 0 * (t * u.1) = t * (c 0 * u.1) from mul_left_comm _ _ _)
    (Prod.ext (show c 1 • t • u.2.1 = t • c 1 • u.2.1 from smul_comm _ _ _)
      (Prod.ext (Prod.ext (show c 2 • t • u.2.2.1.1 = t • c 2 • u.2.2.1.1 from smul_comm _ _ _)
        (show c 2 * (t * u.2.2.1.2) = t * (c 2 * u.2.2.1.2) from mul_left_comm _ _ _))
          (Prod.ext (show c 3 • t • u.2.2.2.1 = t • c 3 • u.2.2.2.1 from smul_comm _ _ _)
            (show c 4 * (t * u.2.2.2.2) = t * (c 4 * u.2.2.2.2) from mul_left_comm _ _ _))))

/-- The map that multiplies the five parts by numbers. -/
noncomputable def cut (c : Fin 5 → ℝ) : Vec W V →L[ℝ] Vec W V :=
  LinearMap.toContinuousLinearMap (cutFun c)

theorem cut_apply (c : Fin 5 → ℝ) (u : Vec W V) : cut c u =
    (c 0 * u.1, c 1 • u.2.1, (c 2 • u.2.2.1.1, c 2 * u.2.2.1.2), c 3 • u.2.2.2.1,
      c 4 * u.2.2.2.2) := rfl

theorem cut_mul (c d : Fin 5 → ℝ) : (cut c * cut d : Vec W V →L[ℝ] Vec W V) = cut (c * d) := by
  refine ContinuousLinearMap.ext fun u => ?_
  change cut c (cut d u) = cut (c * d) u
  simp only [cut_apply, Pi.mul_apply, mul_assoc, mul_smul]

theorem cut_one : (cut 1 : Vec W V →L[ℝ] Vec W V) = 1 := by
  refine ContinuousLinearMap.ext fun u => ?_
  exact Prod.ext (_root_.one_mul u.1) (Prod.ext (one_smul ℝ u.2.1) (Prod.ext
    (Prod.ext (one_smul ℝ u.2.2.1.1) (_root_.one_mul u.2.2.1.2))
      (Prod.ext (one_smul ℝ u.2.2.2.1) (_root_.one_mul u.2.2.2.2))))

theorem cut_add (c d : Fin 5 → ℝ) : (cut (c + d) : Vec W V →L[ℝ] Vec W V) = cut c + cut d := by
  refine ContinuousLinearMap.ext fun u => ?_
  change cut (c + d) u = cut c u + cut d u
  simp only [cut_apply, Pi.add_apply, add_mul, add_smul, Prod.mk_add_mk]

theorem cut_smul (t : ℝ) (c : Fin 5 → ℝ) :
    (cut (t • c) : Vec W V →L[ℝ] Vec W V) = t • cut c := by
  refine ContinuousLinearMap.ext fun u => ?_
  change cut (t • c) u = t • cut c u
  simp only [cut_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_smul, Prod.smul_mk]

/-- The projections. -/
noncomputable def prj (i : Fin 5) : Vec W V →L[ℝ] Vec W V := cut (Pi.single i 1)

theorem sum_prj : ∑ i, (prj i : Vec W V →L[ℝ] Vec W V) = 1 := by
  have h : (Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 + Pi.single 4 1 :
      Fin 5 → ℝ) = 1 := by
    have h1 := Finset.univ_sum_single (1 : Fin 5 → ℝ)
    rw [Fin.sum_univ_five] at h1
    exact h1
  rw [Fin.sum_univ_five]
  simp only [prj]
  rw [← cut_add, ← cut_add, ← cut_add, ← cut_add, h, cut_one]

theorem mul_single (c : Fin 5 → ℝ) (i : Fin 5) :
    c * Pi.single i 1 = c i • (Pi.single i 1 : Fin 5 → ℝ) := by
  funext j
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with h | h
  · rw [h]
  · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem cut_mul_prj (c : Fin 5 → ℝ) (i : Fin 5) :
    (cut c * prj i : Vec W V →L[ℝ] Vec W V) = c i • prj i := by
  rw [prj, cut_mul, mul_single, cut_smul]

theorem prj_mul_cut (c : Fin 5 → ℝ) (i : Fin 5) :
    (prj i * cut c : Vec W V →L[ℝ] Vec W V) = c i • prj i := by
  rw [prj, cut_mul, mul_comm, mul_single, cut_smul]

theorem prj_mul_prj {i j : Fin 5} (h : i ≠ j) :
    (prj i * prj j : Vec W V →L[ℝ] Vec W V) = 0 := by
  rw [prj, cut_mul_prj, Pi.single_eq_of_ne h.symm, zero_smul]

/-- The weights. -/
noncomputable def wgt : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]

theorem wgt_lt (i : Fin 5) (h : i ≠ 4) : wgt i < wgt 4 :=
  match i, h with
  | 0, _ => show (-2 : ℝ) < 2 by norm_num
  | 1, _ => show (-1 : ℝ) < 2 by norm_num
  | 2, _ => show (0 : ℝ) < 2 by norm_num
  | 3, _ => show (1 : ℝ) < 2 by norm_num
  | 4, h => absurd rfl h

/-- **The translations are diagonal.** -/
theorem kap_trl (s : ℝ) (y : E) :
    kap M (act (trl M s) y) = cut (fun i => Real.exp (-(s * wgt i))) (kap M y) := by
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (-s) := ⟨_, rfl⟩
  have he0 : e ≠ 0 := by
    rw [he]
    exact (Real.exp_pos _).ne'
  have hh : M.height (M.siegel (act (trl M s) y)) = e ^ 2 * M.height (M.siegel y) := by
    have h1 := height_siegel_tra (M := M) (ray M.pole (-s)) y
    rw [← act_trl_zero (M := M) s, height_trl, act_trl_zero] at h1
    rw [he]
    exact h1
  have w0 : Real.exp (-(s * wgt 0)) = (e ^ 2)⁻¹ := by
    change Real.exp (-(s * -2)) = _
    rw [he, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have w1 : Real.exp (-(s * wgt 1)) = (e ^ 2)⁻¹ * e := by
    change Real.exp (-(s * -1)) = _
    rw [he, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have w2 : Real.exp (-(s * wgt 2)) = (e ^ 2)⁻¹ * e ^ 2 := by
    change Real.exp (-(s * 0)) = _
    rw [inv_mul_cancel₀ (pow_ne_zero 2 he0), mul_zero, neg_zero, Real.exp_zero]
  have w3 : Real.exp (-(s * wgt 3)) = (e ^ 2)⁻¹ * e ^ 3 := by
    change Real.exp (-(s * 1)) = _
    rw [mul_one, ← he]
    calc e = (e ^ 2)⁻¹ * e ^ 2 * e := by rw [inv_mul_cancel₀ (pow_ne_zero 2 he0), _root_.one_mul]
      _ = (e ^ 2)⁻¹ * e ^ 3 := by ring
  have w4 : Real.exp (-(s * wgt 4)) = (e ^ 2)⁻¹ * e ^ 4 := by
    change Real.exp (-(s * 2)) = _
    have h1 : Real.exp (-(s * 2)) = e ^ 2 := by
      rw [he, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1]
    calc e ^ 2 = (e ^ 2)⁻¹ * e ^ 2 * e ^ 2 := by
          rw [inv_mul_cancel₀ (pow_ne_zero 2 he0), _root_.one_mul]
      _ = (e ^ 2)⁻¹ * e ^ 4 := by ring
  rw [cut_apply, w0, w1, w2, w3, w4, kap, kap, hh, siegel_trl, ← he, mul_inv]
  generalize (M.height (M.siegel y))⁻¹ = d
  generalize M.siegel y = w
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = w.1 - M.one := ⟨_, rfl⟩
  have e1 : ver M (e ^ 2 • (w.1 - M.one) + M.one, e • w.2) =
      (1, e • w.2, (e ^ 2 • ζ, e ^ 2 * ‖w.2‖ ^ 2), e ^ 3 • M.mul (M.conj ζ) w.2,
        e ^ 4 * ‖ζ‖ ^ 2) := by
    have e2 : (e ^ 2 • (w.1 - M.one) + M.one) - M.one = e ^ 2 • ζ := by
      rw [add_sub_cancel_right, hζ]
    rw [ver]
    simp only [e2]
    have e3 : ‖e • w.2‖ ^ 2 = e ^ 2 * ‖w.2‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e4 : M.mul (M.conj (e ^ 2 • ζ)) (e • w.2) = e ^ 3 • M.mul (M.conj ζ) w.2 := by
      rw [M.conj_smul, M.mul_smul_fst, map_smul, smul_smul]
      congr 1
    have e5 : ‖e ^ 2 • ζ‖ ^ 2 = e ^ 4 * ‖ζ‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg e)]
      ring
    rw [e3, e4, e5]
  rw [e1]
  have e6 : d • ver M w = (d * 1, d • w.2, (d • ζ, d * ‖w.2‖ ^ 2), d • M.mul (M.conj ζ) w.2,
      d * ‖ζ‖ ^ 2) := by
    simp only [ver, ← hζ, Prod.smul_mk, smul_eq_mul]
  rw [e6]
  have p1 : ((e ^ 2)⁻¹ * d) * 1 = (e ^ 2)⁻¹ * (d * 1) := by ring
  have p2 : ((e ^ 2)⁻¹ * d) • e • w.2 = ((e ^ 2)⁻¹ * e) • d • w.2 := by module
  have p3 : ((e ^ 2)⁻¹ * d) • e ^ 2 • ζ = ((e ^ 2)⁻¹ * e ^ 2) • d • ζ := by module
  have p4 : ((e ^ 2)⁻¹ * d) * (e ^ 2 * ‖w.2‖ ^ 2) = ((e ^ 2)⁻¹ * e ^ 2) * (d * ‖w.2‖ ^ 2) := by
    ring
  have p5 : ((e ^ 2)⁻¹ * d) • e ^ 3 • M.mul (M.conj ζ) w.2 =
      ((e ^ 2)⁻¹ * e ^ 3) • d • M.mul (M.conj ζ) w.2 := by module
  have p6 : ((e ^ 2)⁻¹ * d) * (e ^ 4 * ‖ζ‖ ^ 2) = ((e ^ 2)⁻¹ * e ^ 4) * (d * ‖ζ‖ ^ 2) := by ring
  exact Prod.ext p1 (Prod.ext p2 (Prod.ext (Prod.ext p3 p4) (Prod.ext p5 p6)))

end Diagonal

/-! ### The representation -/

section Representation

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [Nontrivial V]

variable (M) in
theorem exists_rep : ∃ ρ : M.Isom →* (Vec W V →L[ℝ] Vec W V),
    ∀ g y, ρ g (kap M y) = kap M (act g y) :=
  Kernel.exists_rep (op := act (M := M)) (κ := kap M) (B := frm M) (fun g h y => act_mul g h y)
    act_one frm_act frm_nondeg

variable (M) in
/-- **The representation of the isometry group.** -/
noncomputable def rep : M.Isom →* (Vec W V →L[ℝ] Vec W V) := (exists_rep M).choose

theorem rep_kap (g : M.Isom) (y : E) : rep M g (kap M y) = kap M (act g y) :=
  (exists_rep M).choose_spec g y

variable (M) in
theorem span_kap : Submodule.span ℝ (range (kap M)) = ⊤ :=
  Kernel.span_eq_top (B := frm M) frm_nondeg

theorem frm_rep (g : M.Isom) (u v : Vec W V) :
    frm M (rep M g u) (rep M g v) = frm M u v :=
  Kernel.rep_form (span_kap M) rep_kap frm_act g u v

variable (M) in
theorem continuous_rep : Continuous (rep M) :=
  Kernel.continuous_rep (span_kap M) rep_kap fun _ =>
    continuous_kap.comp (continuous_act.comp (continuous_id.prodMk continuous_const))

variable (M) in
theorem injective_rep : Function.Injective (rep M) := fun g h H =>
  isom_ext fun y => kap_injective (M := M) (by rw [← rep_kap, H, rep_kap])

variable (M) in
theorem isCompact_rep (R : ℝ) : IsCompact {g : M.Isom | ‖rep M g‖ ≤ R} := by
  obtain ⟨L, hL⟩ : ∃ L : Vec W V →L[ℝ] ℝ, ∀ u, L u = frm M u (kap M 0) :=
    ⟨LinearMap.toContinuousLinearMap ((frm M).flip (kap M 0)), fun _ => rfl⟩
  refine (isCompact_setOf_dst (M := M) (‖L‖ * (R * ‖kap M 0‖))).of_isClosed_subset
    (isClosed_le ((continuous_norm (E := Vec W V →L[ℝ] Vec W V)).comp (continuous_rep M))
      continuous_const) fun g hg => ?_
  have h1 : L (rep M g (kap M 0)) = 4 * Real.cosh (M.dst (act g 0) 0) ^ 2 := by
    rw [hL, rep_kap, frm_kap]
  have h2 : L (rep M g (kap M 0)) ≤ ‖L‖ * (R * ‖kap M 0‖) :=
    (Real.le_norm_self _).trans ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((rep M g).le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
        (norm_nonneg _)))
  have h3 := (Real.self_le_sinh_iff.2 (dst_nonneg (M := M) (act g 0) 0)).trans
    (Real.sinh_lt_cosh _).le
  have h4 := Real.one_le_cosh (M.dst (act g 0) 0)
  have h5 := le_self_pow₀ h4 two_ne_zero
  change M.dst (act g 0) 0 ≤ _
  linarith

theorem rep_trl (s : ℝ) : rep M (trl M s) = cut fun i => Real.exp (-(s * wgt i)) :=
  Kernel.clm_ext (span_kap M) fun y => by rw [rep_kap, kap_trl]

theorem trl_mul_prj (s : ℝ) (i : Fin 5) :
    rep M (trl M s) * prj i = Real.exp (-(s * wgt i)) • prj i := by rw [rep_trl, cut_mul_prj]

theorem prj_mul_trl (s : ℝ) (i : Fin 5) :
    prj i * rep M (trl M s) = Real.exp (-(s * wgt i)) • prj i := by rw [rep_trl, prj_mul_cut]

/-- An isometry that fixes the centre and does not change the heights fixes the pole. -/
theorem fix_of_height {k : M.Isom} (h0 : act k 0 = 0)
    (h : ∀ y, M.height (M.siegel (act k y)) = M.height (M.siegel y)) : k • M.pole = M.pole := by
  obtain ⟨A, h1, h2, -⟩ := exists_linear_of_fix k h0
  by_contra hne
  refine reg_of_ne_pole hne ?_
  obtain ⟨b, hb⟩ : ∃ b : Bary.Boundary E, b = k • M.pole := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.tanh 1 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ, Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)
  have hτ1 : τ < 1 := by
    rw [hτ]
    exact Real.tanh_lt_one 1
  have e : ∀ z : E, M.height (M.siegel z) * ‖M.one - (M.φ (pt z)).1‖ ^ 2 = 1 - ‖pt z‖ ^ 2 :=
    fun z => by
      rw [M.norm_sq_eq (pt z)]
      exact M.height_cay (M.reg_of_lt (norm_pt_lt z))
  have e1 : pt (act k (ray M.pole 1)) = τ • (b : E) := by
    rw [h1, pt_ray, map_smul, ← h2, hb, hτ]
  have e2 : pt (ray M.pole 1 : E) = τ • (M.pole : E) := by rw [pt_ray, hτ]
  have h3 := e (act k (ray M.pole 1))
  have h4 := e (ray M.pole 1)
  rw [h, e1, norm_smul, norm_eq_of_mem_sphere b] at h3
  rw [e2, norm_smul, norm_eq_of_mem_sphere M.pole, ← h3] at h4
  have h5 := mul_left_cancel₀ (height_siegel_pos (M := M) (ray M.pole 1)).ne' h4
  rw [map_smul, map_smul, φ_pole] at h5
  change ‖M.one - τ • M.one‖ ^ 2 = ‖M.one - τ • (M.φ b).1‖ ^ 2 at h5
  have h6 : ‖(M.φ b).1‖ ^ 2 ≤ 1 := by
    have h7 := M.norm_sq_eq (b : E)
    rw [norm_eq_of_mem_sphere b, one_pow] at h7
    linarith [sq_nonneg ‖(M.φ b).2‖]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, M.norm_one,
    real_inner_smul_right, real_inner_smul_right, M.inner_one_one,
    Real.norm_of_nonneg hτ0.le] at h5
  have h7 : ‖M.one - (M.φ b).1‖ ^ 2 = 1 - 2 * ⟪M.one, (M.φ b).1⟫ + ‖(M.φ b).1‖ ^ 2 := by
    rw [norm_sub_sq_real, M.norm_one, one_pow]
  generalize ⟪M.one, (M.φ b).1⟫ = c at h5 h7
  have h8 : ‖M.one - (M.φ b).1‖ ^ 2 ≤ 0 := by
    have h9 : τ * (2 * (1 - c) - τ * (1 - ‖(M.φ b).1‖ ^ 2)) = 0 := by
      linear_combination (-1 : ℝ) * h5
    have h10 := (mul_eq_zero.1 h9).resolve_left hτ0.ne'
    have h11 := mul_nonneg (sub_nonneg.2 hτ1.le) (sub_nonneg.2 h6)
    rw [h7]
    linarith
  rw [← hb]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h8 (sq_nonneg _)))

/-- **An isometry that keeps the line of the last coordinate fixes the pole.** -/
theorem fix_of_rep {g : M.Isom} (h : rep M g * prj 4 = prj 4 * (rep M g * prj 4)) :
    g • M.pole = M.pole := by
  obtain ⟨o, ho⟩ : ∃ o : Vec W V, o = (0, 0, (0, 0), 0, 1) := ⟨_, rfl⟩
  have p0 : ∀ u : Vec W V, prj 4 u = u.2.2.2.2 • o := fun u => by
    rw [prj, cut_apply, ho]
    have s0 : (Pi.single 4 1 : Fin 5 → ℝ) 0 = 0 := Pi.single_eq_of_ne (by decide) 1
    have s1 : (Pi.single 4 1 : Fin 5 → ℝ) 1 = 0 := Pi.single_eq_of_ne (by decide) 1
    have s2 : (Pi.single 4 1 : Fin 5 → ℝ) 2 = 0 := Pi.single_eq_of_ne (by decide) 1
    have s3 : (Pi.single 4 1 : Fin 5 → ℝ) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
    have s4 : (Pi.single 4 1 : Fin 5 → ℝ) 4 = 1 := Pi.single_eq_same 4 1
    simp only [s0, s1, s2, s3, s4, Prod.smul_mk, smul_eq_mul, zero_mul, zero_smul, mul_zero,
      smul_zero, _root_.one_mul, mul_one]
  have p1 : prj 4 o = o := by
    have h1 : o.2.2.2.2 = 1 := by rw [ho]
    rw [p0, h1, one_smul]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, rep M g o = c • o := by
    have h1 : rep M g (prj 4 o) = prj 4 (rep M g (prj 4 o)) :=
      congrArg (fun T : Vec W V →L[ℝ] Vec W V => T o) h
    rw [p1, p0] at h1
    exact ⟨_, h1⟩
  have p2 : ∀ y : E, frm M (kap M y) o = (M.height (M.siegel y))⁻¹ := fun y => by
    rw [ho, frm_apply, kap]
    change (M.height (M.siegel y))⁻¹ * 1 * 1 +
      (M.height (M.siegel y))⁻¹ * ‖(M.siegel y).1 - M.one‖ ^ 2 * 0 +
        4 * ((M.height (M.siegel y))⁻¹ * ‖(M.siegel y).2‖ ^ 2 * 0) +
        2 * ⟪(M.height (M.siegel y))⁻¹ • ((M.siegel y).1 - M.one), M.conj 0⟫ -
          4 * ⟪(0 : V), (M.height (M.siegel y))⁻¹ •
            M.mul (M.conj ((M.siegel y).1 - M.one)) (M.siegel y).2⟫ -
              4 * ⟪(0 : V), (M.height (M.siegel y))⁻¹ • (M.siegel y).2⟫ = _
    rw [M.conj_zero, inner_zero_right, inner_zero_left, inner_zero_left]
    ring
  have h2 : ∀ y : E, M.height (M.siegel (act g y)) = c * M.height (M.siegel y) := fun y => by
    have h3 := frm_rep g (kap M y) o
    rw [rep_kap, hc, map_smul, smul_eq_mul, p2, p2] at h3
    have h4 := (height_siegel_pos (M := M) y).ne'
    have h5 := (height_siegel_pos (M := M) (act g y)).ne'
    calc M.height (M.siegel (act g y)) = M.height (M.siegel (act g y)) *
          ((M.height (M.siegel y))⁻¹ * M.height (M.siegel y)) := by
            rw [inv_mul_cancel₀ h4, mul_one]
      _ = M.height (M.siegel (act g y)) *
          (c * (M.height (M.siegel (act g y)))⁻¹ * M.height (M.siegel y)) := by rw [h3]
      _ = (M.height (M.siegel (act g y)) * (M.height (M.siegel (act g y)))⁻¹) *
          (c * M.height (M.siegel y)) := by ring
      _ = c * M.height (M.siegel y) := by rw [mul_inv_cancel₀ h5, _root_.one_mul]
  obtain ⟨x, hx⟩ : ∃ x, x = act g 0 := ⟨_, rfl⟩
  have hcx : M.height (M.siegel x) = c := by
    rw [hx, h2, siegel_zero, height_two, mul_one]
  have h3 : ((M.tra x)⁻¹ * g) • M.pole = M.pole := by
    refine fix_of_height ?_ fun y => ?_
    · have h4 := act_inv_act (M.tra x) 0
      rwa [act_tra_zero, hx, ← act_mul, ← hx] at h4
    · have h4 := height_siegel_tra (M := M) x (act ((M.tra x)⁻¹ * g) y)
      rw [← act_mul, mul_inv_cancel_left, h2, hcx] at h4
      have h5 : c ≠ 0 := by
        rw [← hcx]
        exact (height_siegel_pos (M := M) x).ne'
      exact (mul_left_cancel₀ h5 h4).symm
  rw [mul_smul, inv_smul_eq_iff, tra_smul_pole] at h3
  exact h3

/-- A bound for one factor bounds a product of four. -/
theorem norm_sandwich_le {A : Type*} [NormedRing A] {a x y b : A} {C : ℝ} (hx : ‖x‖ ≤ C) :
    ‖a * (x * y) * b‖ ≤ ‖a‖ * (C * ‖y‖) * ‖b‖ := by
  have h1 := (norm_mul_le x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
  have h2 := (norm_mul_le a (x * y)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg a))
  exact (norm_mul_le (a * (x * y)) b).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))

/-- **The elements that fix the pole are in block form.** -/
theorem rep_block {p : M.Isom} (hp : p • M.pole = M.pole) (i j : Fin 5) (hij : wgt i < wgt j) :
    prj i * rep M p * prj j = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, u = p * trl M (-lev p) := ⟨_, rfl⟩
  have hu1 : u • M.pole = M.pole := by
    rw [hu, mul_smul, trl, tra_smul_pole, hp]
  have hu0 : lev u = 0 := by rw [hu, lev_mul hp, lev_trl, add_neg_cancel]
  have hpu : p = u * trl M (lev p) := by
    have h1 : trl M (-lev p) * trl M (lev p) = 1 := by
      rw [← trl_add, neg_add_cancel, trl, neg_zero, ray_zero, tra_zero]
    rw [hu, mul_assoc, h1, mul_one]
  have hn : Continuous fun g : M.Isom => ‖rep M g‖ :=
    (continuous_norm (E := Vec W V →L[ℝ] Vec W V)).comp (continuous_rep M)
  obtain ⟨C, hC⟩ := (isCompact_gau (M := M) (gau u)).bddAbove_image hn.continuousOn
  have hconj : ∀ s, 0 ≤ s → ‖rep M (trl M s * u * trl M (-s))‖ ≤ C := fun s hs => by
    refine hC (mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_⟩)
    · rw [mul_smul, mul_smul, trl, trl, tra_smul_pole, hu1, tra_smul_pole]
    · have h1 : (trl M s * u) • M.pole = M.pole := by rw [mul_smul, hu1, trl, tra_smul_pole]
      have h2 : trl M s • M.pole = M.pole := tra_smul_pole _
      rw [lev_mul h1, lev_mul h2, lev_trl, lev_trl, hu0]
      ring
    · rw [gau_conj hu1 hu0]
      exact mul_le_of_le_one_left (gau_nonneg u) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))
  refine Kernel.eq_zero_of_bounded (A := Vec W V →L[ℝ] Vec W V)
    (X := prj i * rep M p * prj j) (c := wgt j - wgt i)
    (C :=‖(prj i : Vec W V →L[ℝ] Vec W V)‖ * (C * ‖rep M (trl M (lev p))‖) *
      ‖(prj j : Vec W V →L[ℝ] Vec W V)‖) (sub_pos.2 hij) fun s hs => ?_
  have h1 : Real.exp (s * (wgt j - wgt i)) • (prj i * rep M p * prj j) =
      prj i * (rep M (trl M s * u * trl M (-s)) * rep M (trl M (lev p))) * prj j := by
    have h2 : trl M s * u * trl M (-s) * trl M (lev p) = trl M s * p * trl M (-s) := by
      have h3 : trl M (-s) * trl M (lev p) = trl M (lev p) * trl M (-s) := by
        rw [← trl_add, ← trl_add, add_comm]
      rw [mul_assoc, h3, ← mul_assoc, mul_assoc (trl M s), ← hpu]
    have h4 : prj i * rep M (trl M s * p * trl M (-s)) * prj j =
        (prj i * rep M (trl M s)) * rep M p * (rep M (trl M (-s)) * prj j) := by
      rw [map_mul, map_mul]
      simp only [mul_assoc]
    rw [← map_mul (rep M), h2, h4, rep_trl, rep_trl, prj_mul_cut, cut_mul_prj, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [h1]
  exact norm_sandwich_le (A := Vec W V →L[ℝ] Vec W V) (hconj s hs)

/-! ### All data -/

variable (M) in
/-- **The data for the isometry group of a hyperbolic plane,** with a unit vector `e` for the curve
in the horosphere. -/
noncomputable def rankOne {e : V} (he : ‖e‖ = 1) :
    RankOne M.Isom (Vec W V →L[ℝ] Vec W V) (Fin 5) where
  P := MulAction.stabilizer M.Isom M.pole
  K := {k | act k 0 = 0}
  a := trl M
  lev := lev
  gauge := gau
  isClosed_P := isClosed_fix
  isCompact_K := isCompact_centre
  exists_mul := exists_iwasawa
  continuous_a := continuous_trl
  a_add := trl_add
  a_mem _ := tra_smul_pole _
  lev_a := lev_trl
  lev_mul _ hp q _ := lev_mul hp q
  continuousOn_lev := continuous_lev.continuousOn
  gauge_nonneg := gau_nonneg
  gauge_mul _ hu hu0 _ _ hv0 := gau_mul_le hu hu0 hv0
  gauge_inv _ hu hu0 := gau_inv hu hu0
  gauge_conj _ hu hu0 s := gau_conj hu hu0 s
  isCompact_gauge := isCompact_gau
  exists_gauge_le C hC := by
    obtain ⟨R, hR⟩ := hC.bddAbove_image (continuous_gau (M := M)).continuousOn
    exact ⟨R, fun u hu _ _ => hR (mem_image_of_mem _ hu)⟩
  exists_list := ⟨6, by norm_num, fun u hu hu0 => by
    obtain ⟨N, hN, l, hl, hlB, hlp⟩ := exists_chain hu hu0
    exact ⟨l, (Nat.cast_le.2 hl).trans hN, hlB, hlp⟩⟩
  ρ := rep M
  proj := prj
  wt := wgt
  top := 4
  weyl := M.sym
  path s := shr M (s • e) 0
  continuous_ρ := continuous_rep M
  injective_ρ := injective_rep M
  isCompact_ρ := isCompact_rep M
  sum_proj := sum_prj
  proj_mul _ _ := prj_mul_prj
  a_mul_proj := trl_mul_prj
  proj_mul_a := prj_mul_trl
  wt_lt := wgt_lt
  mem_P _ h := fix_of_rep h
  block _ hp := rep_block hp
  cartan := exists_cartan
  weyl_conj := sym_conj
  bruhat _ hg := exists_bruhat hg
  continuous_path := continuous_shr e
  path_mem s := ⟨shr_smul_pole _ _, lev_shr _ _⟩
  path_gauge _ _ h := eq_of_gau_shr he h

end Representation

end GroupApproximation.Taut.Cusp.Siegel
