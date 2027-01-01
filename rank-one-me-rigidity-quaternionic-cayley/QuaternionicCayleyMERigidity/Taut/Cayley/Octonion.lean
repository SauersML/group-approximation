/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Cayley.OctoStatement
public import QuaternionicCayleyMERigidity.Taut.Cayley.Statement
public import QuaternionicCayleyMERigidity.Taut.Det.Lines
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.Module

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-!
# The projection to a Cayley line is quadratic

For octonions `x` and `q` one has `(x q) q* = |q|² x = (x q*) q`, and `⟨x q, y⟩ = ⟨x, y q*⟩` and
`⟨a e, b⟩ = ⟨e, a* b⟩`. So the maps `cliff e : (x, y) ↦ (y e*, x e)` of `𝕆²` are symmetric, and
`cliff e cliff f + cliff f cliff e = 2 ⟨e, f⟩`. With `mirror : (x, y) ↦ (x, -y)` and an orthonormal
basis of `𝕆` they give nine symmetric anticommuting involutions.

For a unit vector `w = (a, b)` the map

  `lineOp w = (1 + (|a|² - |b|²) mirror + 2 cliff (a* b)) / 2`

is the orthogonal projection to the Cayley line of `w`, and it is the projection that belongs to the
nine involutions.
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo

/-! ## Octonions -/

theorem oext {x y : Octonion} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (ℍ[ℝ] × ℍ[ℝ])).injective (Prod.ext h1 h2)

theorem text {x y : Tangent} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (Octonion × Octonion)).injective (Prod.ext h1 h2)

theorem mul_fst (x y : Octonion) :
    (mul x y).fst = x.fst * y.fst - y.snd * star x.snd := rfl

theorem mul_snd (x y : Octonion) :
    (mul x y).snd = star x.fst * y.snd + y.fst * x.snd := rfl

theorem conj_fst (x : Octonion) : (conj x).fst = star x.fst := rfl

theorem conj_snd (x : Octonion) : (conj x).snd = -x.snd := rfl

theorem inner_eq (x y : Octonion) : ⟪x, y⟫ =
    x.fst.re * y.fst.re + x.fst.imI * y.fst.imI + x.fst.imJ * y.fst.imJ + x.fst.imK * y.fst.imK +
    (x.snd.re * y.snd.re + x.snd.imI * y.snd.imI + x.snd.imJ * y.snd.imJ +
      x.snd.imK * y.snd.imK) := by
  rw [WithLp.prod_inner_apply]
  change ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ = _
  rw [Quaternion.inner_def, Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- Two octonions are equal if their eight real components are. -/
local macro "octo" : tactic => `(tactic|
  (refine oext (Quaternion.ext _ _ ?_ ?_ ?_ ?_) (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;>
    simp only [mul_fst, mul_snd, conj_fst, conj_snd, inner_eq, RingHom.id_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, WithLp.neg_fst, WithLp.neg_snd, WithLp.zero_fst, WithLp.zero_snd,
      Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;>
    ring))

theorem conj_conj (x : Octonion) : conj (conj x) = x := by octo

theorem mul_add_left (x y q : Octonion) : mul (x + y) q = mul x q + mul y q := by octo

theorem mul_smul_left (r : ℝ) (x q : Octonion) : mul (r • x) q = r • mul x q := by octo

theorem mul_smul_right (r : ℝ) (x q : Octonion) : mul x (r • q) = r • mul x q := by octo

theorem zero_mul' (q : Octonion) : mul 0 q = 0 := by octo

theorem mul_conj_zero (x : Octonion) : mul x (conj 0) = 0 := by octo

theorem conj_zero_mul (x : Octonion) : mul (conj 0) x = 0 := by octo

/-- `(x q) q* = |q|² x`. -/
theorem mul_mul_conj (x q : Octonion) : mul (mul x q) (conj q) = ⟪q, q⟫ • x := by octo

/-- `(x q*) q = |q|² x`. -/
theorem mul_conj_mul (x q : Octonion) : mul (mul x (conj q)) q = ⟪q, q⟫ • x := by octo

/-- `a (a* b) = |a|² b`. -/
theorem mul_mul_conj_left (a b : Octonion) : mul a (mul (conj a) b) = ⟪a, a⟫ • b := by octo

theorem mul_mul_conj_add (x e f : Octonion) :
    mul (mul x f) (conj e) + mul (mul x e) (conj f) = (2 * ⟪e, f⟫) • x := by octo

theorem mul_conj_mul_add (x e f : Octonion) :
    mul (mul x (conj f)) e + mul (mul x (conj e)) f = (2 * ⟪e, f⟫) • x := by octo

theorem inner_mul_right_eq (x q y : Octonion) : ⟪mul x q, y⟫ = ⟪x, mul y (conj q)⟫ := by
  simp only [inner_eq, mul_fst, mul_snd, conj_fst, conj_snd,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem inner_mul_left_eq (a e b : Octonion) : ⟪mul a e, b⟫ = ⟪e, mul (conj a) b⟫ := by
  simp only [inner_eq, mul_fst, mul_snd, conj_fst, conj_snd,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem inner_conj_self (a : Octonion) : ⟪conj a, conj a⟫ = ⟪a, a⟫ := by
  simp only [inner_eq, conj_fst, conj_snd, Quaternion.re_neg, Quaternion.imI_neg,
    Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The norm is multiplicative. -/
theorem inner_mul_self (x q : Octonion) : ⟪mul x q, mul x q⟫ = ⟪x, x⟫ * ⟪q, q⟫ := by
  rw [inner_mul_right_eq, mul_mul_conj, real_inner_smul_right, mul_comm]

/-! ## The involutions of `𝕆²` -/

theorem inner_tangent (v w : Tangent) : ⟪v, w⟫ = ⟪v.fst, w.fst⟫ + ⟪v.snd, w.snd⟫ :=
  WithLp.prod_inner_apply v w

/-- `(x, y) ↦ (y e*, x e)`. -/
noncomputable def cliff : Octonion →ₗ[ℝ] Tangent →ₗ[ℝ] Tangent :=
  LinearMap.mk₂ ℝ (fun e w => WithLp.toLp 2 (mul w.snd (conj e), mul w.fst e))
    (fun e f w => by apply text <;> octo) (fun r e w => by apply text <;> octo)
    (fun e v w => by apply text <;> octo) (fun r e w => by apply text <;> octo)

theorem cliff_fst (e : Octonion) (w : Tangent) : (cliff e w).fst = mul w.snd (conj e) := rfl

theorem cliff_snd (e : Octonion) (w : Tangent) : (cliff e w).snd = mul w.fst e := rfl

/-- `(x, y) ↦ (x, -y)`. -/
noncomputable def mirror : Tangent →ₗ[ℝ] Tangent where
  toFun w := WithLp.toLp 2 (w.fst, -w.snd)
  map_add' v w := by apply text <;> octo
  map_smul' r w := by apply text <;> octo

theorem mirror_fst (w : Tangent) : (mirror w).fst = w.fst := rfl

theorem mirror_snd (w : Tangent) : (mirror w).snd = -w.snd := rfl

theorem mirror_mirror (w : Tangent) : mirror (mirror w) = w :=
  text rfl (neg_neg w.snd)

theorem cliff_cliff (e : Octonion) (w : Tangent) : cliff e (cliff e w) = ⟪e, e⟫ • w :=
  text (mul_mul_conj w.fst e) (mul_conj_mul w.snd e)

theorem cliff_cliff_add (e f : Octonion) (w : Tangent) :
    cliff e (cliff f w) + cliff f (cliff e w) = (2 * ⟪e, f⟫) • w :=
  text (mul_mul_conj_add w.fst e f) (mul_conj_mul_add w.snd e f)

theorem mirror_cliff_add (e : Octonion) (w : Tangent) :
    mirror (cliff e w) + cliff e (mirror w) = 0 := by
  refine text ?_ ?_
  · change mul w.snd (conj e) + mul (-w.snd) (conj e) = 0
    octo
  · change -mul w.fst e + mul w.fst e = 0
    exact neg_add_cancel _

theorem inner_cliff (e : Octonion) (v w : Tangent) : ⟪cliff e v, w⟫ = ⟪v, cliff e w⟫ := by
  rw [inner_tangent, inner_tangent, cliff_fst, cliff_snd, cliff_fst, cliff_snd,
    inner_mul_right_eq, inner_mul_right_eq, conj_conj]
  exact add_comm _ _

theorem inner_mirror (v w : Tangent) : ⟪mirror v, w⟫ = ⟪v, mirror w⟫ := by
  rw [inner_tangent, inner_tangent, mirror_fst, mirror_snd, mirror_fst, mirror_snd,
    inner_neg_left, inner_neg_right]

theorem inner_self_cliff (e : Octonion) (w : Tangent) :
    ⟪w, cliff e w⟫ = 2 * ⟪e, mul (conj w.fst) w.snd⟫ := by
  have h1 := inner_mul_right_eq w.fst e w.snd
  have h2 := inner_mul_left_eq w.fst e w.snd
  have h3 := real_inner_comm w.snd (mul w.fst e)
  rw [inner_tangent, cliff_fst, cliff_snd]
  linarith

theorem inner_self_mirror (w : Tangent) :
    ⟪w, mirror w⟫ = ⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫ := by
  rw [inner_tangent, mirror_fst, mirror_snd, inner_neg_right, sub_eq_add_neg]

/-! ## The projection to the Cayley line -/

/-- The projection to the Cayley line of a unit vector. -/
noncomputable def lineOp (w : Tangent) : Tangent →ₗ[ℝ] Tangent :=
  (1 / 2 : ℝ) • (LinearMap.id + (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • mirror +
    (2 : ℝ) • cliff (mul (conj w.fst) w.snd))

theorem half_add {M : Type*} [AddCommGroup M] [Module ℝ M] {α β : ℝ} (h : α + β = 1) (x y : M) :
    (1 / 2 : ℝ) • (x + (α - β) • x + (2 : ℝ) • y) = α • x + y := by
  obtain rfl : β = 1 - α := by linarith
  module

theorem half_sub {M : Type*} [AddCommGroup M] [Module ℝ M] {α β : ℝ} (h : α + β = 1) (x y : M) :
    (1 / 2 : ℝ) • (x + (α - β) • -x + (2 : ℝ) • y) = β • x + y := by
  obtain rfl : β = 1 - α := by linarith
  module

theorem inner_fst_add_inner_snd {w : Tangent} (hw : ‖w‖ = 1) :
    ⟪w.fst, w.fst⟫ + ⟪w.snd, w.snd⟫ = 1 := by
  rw [← inner_tangent, real_inner_self_eq_norm_sq, hw, one_pow]

theorem lineOp_fst {w : Tangent} (hw : ‖w‖ = 1) (v : Tangent) : (lineOp w v).fst =
    ⟪w.fst, w.fst⟫ • v.fst + mul v.snd (conj (mul (conj w.fst) w.snd)) :=
  half_add (inner_fst_add_inner_snd hw) v.fst (mul v.snd (conj (mul (conj w.fst) w.snd)))

theorem lineOp_snd {w : Tangent} (hw : ‖w‖ = 1) (v : Tangent) : (lineOp w v).snd =
    ⟪w.snd, w.snd⟫ • v.snd + mul v.fst (mul (conj w.fst) w.snd) :=
  half_sub (inner_fst_add_inner_snd hw) v.snd (mul v.fst (mul (conj w.fst) w.snd))

theorem inner_lineOp (w u v : Tangent) : ⟪lineOp w u, v⟫ = ⟪u, lineOp w v⟫ := by
  simp only [lineOp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_cliff, inner_mirror]

/-- `c (a⁻¹ b) = |a|⁻² c (a* b)`. -/
theorem mul_slope (a b c : Octonion) :
    mul c (mul (inv a) b) = (⟪a, a⟫)⁻¹ • mul c (mul (conj a) b) := by
  rw [inv, mul_smul_left, mul_smul_right, real_inner_self_eq_norm_sq]

theorem inner_slope (a b : Octonion) :
    ⟪mul (conj a) b, mul (conj a) b⟫ = ⟪a, a⟫ * ⟪b, b⟫ := by
  rw [inner_mul_self, inner_conj_self]

theorem lineOp_mem {w : Tangent} (hw : ‖w‖ = 1) (v : Tangent) : lineOp w v ∈ cayleyLine w := by
  rcases eq_or_ne w.fst 0 with h | h
  · rw [cayleyLine, if_pos h]
    refine Submodule.subset_span ⟨(lineOp w v).snd, text ?_ rfl⟩
    change (lineOp w v).fst = 0
    rw [lineOp_fst hw, h, inner_zero_left, zero_smul, conj_zero_mul, mul_conj_zero, add_zero]
  · have h0 : ⟪w.fst, w.fst⟫ ≠ 0 := inner_self_ne_zero.2 h
    rw [cayleyLine, if_neg h]
    refine Submodule.subset_span ⟨(lineOp w v).fst, text rfl ?_⟩
    change (lineOp w v).snd = mul (lineOp w v).fst (mul (inv w.fst) w.snd)
    rw [mul_slope, lineOp_fst hw, lineOp_snd hw, mul_add_left, mul_smul_left, mul_conj_mul,
      inner_slope, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h0, one_smul,
      inv_mul_cancel_left₀ h0]
    exact add_comm _ _

theorem lineOp_of_mem {w : Tangent} (hw : ‖w‖ = 1) {u : Tangent} (hu : u ∈ cayleyLine w) :
    lineOp w u = u := by
  have h1 := inner_fst_add_inner_snd hw
  have h2 : cayleyLine w ≤ LinearMap.eqLocus (lineOp w) LinearMap.id := by
    rcases eq_or_ne w.fst 0 with h | h
    · rw [cayleyLine, if_pos h]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      rw [h, inner_zero_left, zero_add] at h1
      refine text ((lineOp_fst hw _).trans ?_) ((lineOp_snd hw _).trans ?_)
      · change ⟪w.fst, w.fst⟫ • (0 : Octonion) + mul c (conj (mul (conj w.fst) w.snd)) = 0
        rw [h, conj_zero_mul, mul_conj_zero, smul_zero, add_zero]
      · change ⟪w.snd, w.snd⟫ • c + mul 0 (mul (conj w.fst) w.snd) = c
        rw [h1, one_smul, zero_mul', add_zero]
    · have h0 : ⟪w.fst, w.fst⟫ ≠ 0 := inner_self_ne_zero.2 h
      rw [cayleyLine, if_neg h]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, rfl⟩
      rw [mul_slope]
      refine text ((lineOp_fst hw _).trans ?_) ((lineOp_snd hw _).trans ?_)
      · change ⟪w.fst, w.fst⟫ • c + mul ((⟪w.fst, w.fst⟫)⁻¹ • mul c (mul (conj w.fst) w.snd))
          (conj (mul (conj w.fst) w.snd)) = c
        rw [mul_smul_left, mul_mul_conj, inner_slope, smul_smul, inv_mul_cancel_left₀ h0,
          ← add_smul, h1, one_smul]
      · change ⟪w.snd, w.snd⟫ • (⟪w.fst, w.fst⟫)⁻¹ • mul c (mul (conj w.fst) w.snd) +
          mul c (mul (conj w.fst) w.snd) = (⟪w.fst, w.fst⟫)⁻¹ • mul c (mul (conj w.fst) w.snd)
        have h3 : ⟪w.snd, w.snd⟫ * (⟪w.fst, w.fst⟫)⁻¹ + 1 = (⟪w.fst, w.fst⟫)⁻¹ := by
          rw [← mul_inv_cancel₀ h0, ← add_mul, add_comm, h1, one_mul]
        conv_rhs => rw [← h3]
        rw [add_smul, one_smul, smul_smul]
  exact h2 hu

/-- **`lineOp w` is the orthogonal projection to the Cayley line of `w`.** -/
theorem starProjection_cayleyLine {w : Tangent} (hw : ‖w‖ = 1) (v : Tangent) :
    (cayleyLine w).starProjection v = lineOp w v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (lineOp_mem hw v) fun u hu => ?_
  rw [inner_sub_left, inner_lineOp, lineOp_of_mem hw hu, sub_self]

/-! ## Matrices -/

section Matrices

open Matrix

variable {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]
  (b : OrthonormalBasis κ ℝ Octonion) (B : OrthonormalBasis ν ℝ Tangent)

/-- The involutions: `mirror`, and `cliff e` for the vectors `e` of an orthonormal basis. -/
noncomputable def gen : Option κ → Tangent →ₗ[ℝ] Tangent
  | none => mirror
  | some i => cliff (b i)

theorem inner_gen (i : Option κ) (v w : Tangent) : ⟪gen b i v, w⟫ = ⟪v, gen b i w⟫ := by
  cases i with
  | none => exact inner_mirror v w
  | some i => exact inner_cliff (b i) v w

theorem gen_mul_self (i : Option κ) : gen b i * gen b i = 1 := by
  refine LinearMap.ext fun w => ?_
  cases i with
  | none => exact mirror_mirror w
  | some i =>
    refine (cliff_cliff (b i) w).trans ?_
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_smul]
    rfl

theorem gen_anti {i j : Option κ} (h : i ≠ j) : gen b i * gen b j + gen b j * gen b i = 0 := by
  refine LinearMap.ext fun w => ?_
  match i, j, h with
  | none, none, h => exact absurd rfl h
  | none, some j, _ => exact mirror_cliff_add (b j) w
  | some i, none, _ => exact (add_comm _ _).trans (mirror_cliff_add (b i) w)
  | some i, some j, h =>
    have h1 : ⟪b i, b j⟫ = 0 := b.orthonormal.2 fun h2 => h (congrArg some h2)
    refine (cliff_cliff_add (b i) (b j) w).trans ?_
    rw [h1, mul_zero, zero_smul]
    rfl

/-- The matrices of the involutions in an orthonormal basis of `𝕆²`. -/
noncomputable def genMatrix (i : Option κ) : Matrix ν ν ℝ :=
  LinearMap.toMatrix B.toBasis B.toBasis (gen b i)

theorem isSymmSystem_genMatrix : IsSymmSystem (genMatrix b B) where
  symm i := by
    ext k l
    rw [transpose_apply, genMatrix, Det.toMatrix_entry, Det.toMatrix_entry]
    exact (real_inner_comm _ _).trans (inner_gen b i _ _)
  sq i := by
    rw [genMatrix, ← LinearMap.toMatrix_mul, gen_mul_self, LinearMap.toMatrix_one]
  anti i j h := by
    rw [genMatrix, genMatrix, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_add,
      gen_anti b h, map_zero]

omit [DecidableEq ν] in
theorem coords_dotProduct (v w : Tangent) :
    Det.coords B v ⬝ᵥ Det.coords B w = ⟪v, w⟫ := by
  rw [← B.sum_inner_mul_inner v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (B i) v]
  rfl

/-- The projection that belongs to the nine matrices is the projection to the Cayley line. -/
theorem lineProj_genMatrix (w : Tangent) :
    lineProj (genMatrix b B) (Det.coords B w) =
      LinearMap.toMatrix B.toBasis B.toBasis (lineOp w) := by
  have h1 : ∀ i, Det.coords B w ⬝ᵥ genMatrix b B i *ᵥ Det.coords B w = ⟪w, gen b i w⟫ := by
    intro i
    rw [genMatrix, Det.toMatrix_mulVec_coords, coords_dotProduct]
  have h2 : (2 : ℝ) • cliff (mul (conj w.fst) w.snd) =
      ∑ i, ⟪w, gen b (some i) w⟫ • gen b (some i) := by
    conv_lhs => rw [← b.sum_repr' (mul (conj w.fst) w.snd)]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, gen, inner_self_cliff]
  rw [lineProj, moment, lineOp, h2, ← inner_self_mirror, map_smul, map_add, map_add, map_sum,
    LinearMap.toMatrix_id, map_smul, Fintype.sum_option, add_assoc]
  simp only [h1, map_smul]
  rfl

end Matrices

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo
