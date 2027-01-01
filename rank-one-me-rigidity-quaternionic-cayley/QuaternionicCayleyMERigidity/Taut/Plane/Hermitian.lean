/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Plane.Algebra
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# The Hermitian matrices of order 3 over a product that multiplies the norms

Let `A : Comp W V` be a product with `‖k v‖ = ‖k‖ ‖v‖`; for octonions `W = V = ℝ⁸`. An element
`(x₀, s, t, x₁, x₂, z)` of `Herm W V` stands for the Hermitian matrix with the diagonal `x₀, s, t`
and the entries `x₁, x₂, z`. It carries three forms.

* `tr X = x₀ - s - t`,
* `bil`, the symmetric form with
  `bil X X = x₀² + s² + t² - 2 ‖x₁‖² - 2 ‖x₂‖² + 2 ‖z‖²`,
* `cub X = x₀ s t - x₀ ‖z‖² - s ‖x₂‖² - t ‖x₁‖² + 2 ⟪x₁ x₂, z⟫`, the determinant.

A point `p = (p₁, p₂)` of the hyperbolic plane, in the chart `W × V`, gives the vector `lift p` of
rank one with `tr (lift p) = 1`, and `bil (lift p) (lift r)` is `cosh²` of the distance. `IsAut h`
says that the linear map `h` keeps the three forms. Then `h` permutes the vectors `lift p`:

* `exists_aut_lift`: every `lift p` can be moved to `lift 0`. Two kinds of maps are enough, `turn`
  and `boost`. The first makes `p₂` zero, the second moves `(p₁, 0)` to `0`.
* `one_le_fst`: the first entry of `h (lift p)` is at least 1. So `h (lift p) = lift r` for a point
  `r` (`lift_drop_map`).
* `exists_norm_le`: if `h` moves a point of a compact set into a compact set, then `h` is bounded.

No product of Hermitian matrices is used. For octonions the maps `h` are the automorphisms of an
Albert algebra, and they form a group of type `F₄` (C. Chevalley and R. D. Schafer, The exceptional
simple Lie algebras F₄ and E₆, 1950). This is neither used nor proved here.
-/

open Set
open scoped RealInnerProductSpace

@[expose] public section

namespace QuaternionicCayleyMERigidity.Lib.Taut.Plane

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### More rules for the product -/

namespace Comp

variable (A : Comp W V)

theorem mul_add_snd (k : W) (v v' : V) : A.mul k (v + v') = A.mul k v + A.mul k v' :=
  map_add _ _ _

theorem mul_smul_snd (r : ℝ) (k : W) (v : V) : A.mul k (r • v) = r • A.mul k v :=
  map_smul _ _ _

theorem mul_zero_snd (k : W) : A.mul k 0 = 0 := map_zero _

theorem mul_zero_fst (v : V) : A.mul 0 v = 0 := by
  have h := A.mul_smul_fst 0 0 v
  rwa [zero_smul, zero_smul] at h

theorem mul_sub_snd (k : W) (v v' : V) : A.mul k (v - v') = A.mul k v - A.mul k v' :=
  map_sub _ _ _

theorem mul_sub_fst (k k' : W) (v : V) : A.mul (k - k') v = A.mul k v - A.mul k' v := by
  have h := A.mul_add_fst (k - k') k' v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem star_add_snd (x y y' : V) : A.star x (y + y') = A.star x y + A.star x y' :=
  map_add _ _ _

theorem star_smul_snd (r : ℝ) (x y : V) : A.star x (r • y) = r • A.star x y :=
  map_smul _ _ _

theorem conj_zero : A.conj 0 = 0 := by
  have h := A.conj_smul 0 0
  rwa [zero_smul, zero_smul] at h

theorem inner_conj_conj (k k' : W) : ⟪A.conj k, A.conj k'⟫ = ⟪k, k'⟫ := by
  rw [A.inner_conj_left, A.conj_conj]

theorem inner_star_star (x y y' : V) : ⟪A.star x y, A.star x y'⟫ = ‖x‖ ^ 2 * ⟪y, y'⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (A.star x y),
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two y,
    ← A.star_add_snd, A.norm_star, A.norm_star, A.norm_star]
  ring

/-- `(x* y) x = |x|² y`, with the adjoint product. -/
theorem mul_star_self (x y : V) : A.mul (A.star x y) x = ‖x‖ ^ 2 • y := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← A.inner_star x v, A.inner_star_star, real_inner_smul_left, real_inner_comm y v]

theorem star_mul_same (k : W) (x : V) : A.star x (A.mul k x) = ‖x‖ ^ 2 • k := by
  refine ext_inner_right ℝ fun l => ?_
  rw [A.inner_star, A.inner_mul_right, real_inner_smul_left, real_inner_comm k l]
  ring

theorem mul_conj_add (k l : W) (v : V) :
    A.mul k (A.mul (A.conj l) v) + A.mul l (A.mul (A.conj k) v) = (2 * ⟪k, l⟫) • v := by
  refine ext_inner_right ℝ fun u => ?_
  have h := A.inner_mul_add (A.conj l) (A.conj k) v u
  rw [A.inner_conj_conj, real_inner_comm k l] at h
  rw [inner_add_left, A.inner_mul_conj k (A.mul (A.conj l) v) u,
    A.inner_mul_conj l (A.mul (A.conj k) v) u, real_inner_smul_left]
  exact h

theorem inner_mul_conj' (k : W) (v v' : V) : ⟪A.mul (A.conj k) v, v'⟫ = ⟪A.mul k v', v⟫ := by
  rw [A.inner_mul_conj, A.conj_conj]
  exact real_inner_comm _ _

end Comp

theorem norm_inv_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖(‖x‖⁻¹) • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem exists_norm_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ e : E, ‖e‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨‖x‖⁻¹ • x, norm_inv_smul_self hx⟩

/-- Let `σ p` be a function on a finite-dimensional space for every `p`, homogeneous of degree 2,
positive away from 0 and continuous in both variables. If `σ r Z = σ p Y` and `p`, `r` stay in
compact sets, then `Z` is bounded. -/
theorem exists_norm_le_of_sq {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {σ : P → F → ℝ}
    (hc : Continuous fun q : P × F => σ q.1 q.2) (hpos : ∀ p Y, Y ≠ 0 → 0 < σ p Y)
    (hsq : ∀ p (c : ℝ) Y, σ p (c • Y) = c ^ 2 * σ p Y) {K L : Set P} (hK : IsCompact K)
    (hL : IsCompact L) (Y : F) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ r ∈ L, ∀ Z, σ r Z = σ p Y → ‖Z‖ ≤ C := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  have hS : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  obtain ⟨ε, hε, h1⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ L ×ˢ Metric.sphere (0 : F) 1, ε ≤ σ q.1 q.2 :=
    (hL.prod hS).exists_forall_le' hc.continuousOn fun q hq =>
      hpos q.1 q.2 (Metric.ne_of_mem_sphere hq.2 one_ne_zero)
  have hc' : Continuous fun p => σ p Y := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc'.continuousOn
  refine ⟨√(B / ε), fun p hp r hr Z hZ => ?_⟩
  have h2 : σ r Z ≤ B := by
    rw [hZ]
    exact (Real.le_norm_self _).trans (hB p hp)
  rcases eq_or_ne Z 0 with h0 | h0
  · rw [h0, norm_zero]
    exact Real.sqrt_nonneg _
  · have h3 : 0 < ‖Z‖ := norm_pos_iff.2 h0
    have h4 : ε ≤ σ r (‖Z‖⁻¹ • Z) :=
      h1 (r, ‖Z‖⁻¹ • Z) ⟨hr, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self h0)⟩
    rw [hsq] at h4
    have h5 : ‖Z‖ ^ 2 ≤ B / ε := by
      rw [le_div_iff₀ hε]
      calc ‖Z‖ ^ 2 * ε ≤ ‖Z‖ ^ 2 * (‖Z‖⁻¹ ^ 2 * σ r Z) :=
            mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = σ r Z := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ h3.ne', one_pow, one_mul]
        _ ≤ B := h2
    exact (le_abs_self _).trans (Real.abs_le_sqrt h5)

/-! ### The space and its forms -/

/-- The Hermitian matrices, `(x₀, s, t, x₁, x₂, z)`. -/
abbrev Herm (W V : Type*) := ℝ × ℝ × ℝ × W × V × V

namespace Herm

/-- The linear form. -/
noncomputable def tr (X : Herm W V) : ℝ := X.1 - X.2.1 - X.2.2.1

/-- The symmetric bilinear form. -/
noncomputable def bil (X Y : Herm W V) : ℝ :=
  X.1 * Y.1 + X.2.1 * Y.2.1 + X.2.2.1 * Y.2.2.1 - 2 * ⟪X.2.2.2.1, Y.2.2.2.1⟫ -
    2 * ⟪X.2.2.2.2.1, Y.2.2.2.2.1⟫ + 2 * ⟪X.2.2.2.2.2, Y.2.2.2.2.2⟫

/-- The cubic form, the determinant. -/
noncomputable def cub (A : Comp W V) (X : Herm W V) : ℝ :=
  X.1 * X.2.1 * X.2.2.1 - X.1 * ‖X.2.2.2.2.2‖ ^ 2 - X.2.1 * ‖X.2.2.2.2.1‖ ^ 2 -
    X.2.2.1 * ‖X.2.2.2.1‖ ^ 2 + 2 * ⟪A.mul X.2.2.2.1 X.2.2.2.2.1, X.2.2.2.2.2⟫

/-- The symmetric trilinear form with `pol X X X = 6 cub X`. -/
noncomputable def pol (A : Comp W V) (X Y Z : Herm W V) : ℝ :=
  cub A (X + Y + Z) - cub A (X + Y) - cub A (X + Z) - cub A (Y + Z) + cub A X + cub A Y + cub A Z

section Forms

variable (A : Comp W V)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] in
theorem tr_mk (x₀ s t : ℝ) (x₁ : W) (x₂ z : V) : tr (x₀, s, t, x₁, x₂, z) = x₀ - s - t := rfl

theorem bil_mk (x₀ s t y₀ s' t' : ℝ) (x₁ y₁ : W) (x₂ z y₂ z' : V) :
    bil (x₀, s, t, x₁, x₂, z) (y₀, s', t', y₁, y₂, z') =
      x₀ * y₀ + s * s' + t * t' - 2 * ⟪x₁, y₁⟫ - 2 * ⟪x₂, y₂⟫ + 2 * ⟪z, z'⟫ := rfl

theorem bil_self (x₀ s t : ℝ) (x₁ : W) (x₂ z : V) :
    bil (x₀, s, t, x₁, x₂, z) (x₀, s, t, x₁, x₂, z) =
      x₀ ^ 2 + s ^ 2 + t ^ 2 - 2 * ‖x₁‖ ^ 2 - 2 * ‖x₂‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  rw [bil_mk, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem cub_mk (x₀ s t : ℝ) (x₁ : W) (x₂ z : V) : cub A (x₀, s, t, x₁, x₂, z) =
    x₀ * s * t - x₀ * ‖z‖ ^ 2 - s * ‖x₂‖ ^ 2 - t * ‖x₁‖ ^ 2 + 2 * ⟪A.mul x₁ x₂, z⟫ := rfl

theorem bil_eq (X Y : Herm W V) : bil X Y = (bil (X + Y) (X + Y) - bil X X - bil Y Y) / 2 := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨y₀, s', t', y₁, y₂, z'⟩ := Y
  simp only [Prod.mk_add_mk, bil_mk, inner_add_left, inner_add_right]
  rw [real_inner_comm x₁ y₁, real_inner_comm x₂ y₂, real_inner_comm z z']
  ring

theorem bil_comm (X Y : Herm W V) : bil X Y = bil Y X := by
  rw [bil_eq X Y, bil_eq Y X, add_comm Y X]
  ring

theorem bil_smul_smul (r : ℝ) (X Y : Herm W V) : bil (r • X) (r • Y) = r ^ 2 * bil X Y := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨y₀, s', t', y₁, y₂, z'⟩ := Y
  simp only [Prod.smul_mk, bil_mk, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

theorem bil_smul_right (r : ℝ) (X Y : Herm W V) : bil X (r • Y) = r * bil X Y := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨y₀, s', t', y₁, y₂, z'⟩ := Y
  simp only [Prod.smul_mk, bil_mk, real_inner_smul_right, smul_eq_mul]
  ring

theorem tr_smul (r : ℝ) (X : Herm W V) : tr (r • X) = r * tr X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  simp only [Prod.smul_mk, tr_mk, smul_eq_mul]
  ring

theorem bil_zero_left (Y : Herm W V) : bil 0 Y = 0 := by
  obtain ⟨y₀, s', t', y₁, y₂, z'⟩ := Y
  change bil (0, 0, 0, 0, 0, 0) (y₀, s', t', y₁, y₂, z') = 0
  rw [bil_mk, inner_zero_left, inner_zero_left, inner_zero_left]
  ring

/-- The form `bil` is nondegenerate. -/
theorem eq_zero_of_bil {X : Herm W V} (h : ∀ Y, bil X Y = 0) : X = 0 := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  have h1 := h (x₀, s, t, -x₁, -x₂, z)
  rw [bil_mk, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  have a1 := mul_self_nonneg x₀
  have a2 := mul_self_nonneg s
  have a3 := mul_self_nonneg t
  have a4 := sq_nonneg ‖x₁‖
  have a5 := sq_nonneg ‖x₂‖
  have a6 := sq_nonneg ‖z‖
  have b1 : x₀ = 0 := mul_self_eq_zero.1 (by linarith)
  have b2 : s = 0 := mul_self_eq_zero.1 (by linarith)
  have b3 : t = 0 := mul_self_eq_zero.1 (by linarith)
  have b4 : x₁ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have b5 : x₂ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have b6 : z = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  exact Prod.ext b1 (Prod.ext b2 (Prod.ext b3 (Prod.ext b4 (Prod.ext b5 b6))))

theorem pol_mk (a s t b s' t' c s'' t'' : ℝ) (a₁ b₁ c₁ : W) (a₂ a₃ b₂ b₃ c₂ c₃ : V) :
    pol A (a, s, t, a₁, a₂, a₃) (b, s', t', b₁, b₂, b₃) (c, s'', t'', c₁, c₂, c₃) =
      a * (s' * t'' + s'' * t') + b * (s * t'' + s'' * t) + c * (s * t' + s' * t) -
        2 * (a * ⟪b₃, c₃⟫ + b * ⟪a₃, c₃⟫ + c * ⟪a₃, b₃⟫) -
        2 * (s * ⟪b₂, c₂⟫ + s' * ⟪a₂, c₂⟫ + s'' * ⟪a₂, b₂⟫) -
        2 * (t * ⟪b₁, c₁⟫ + t' * ⟪a₁, c₁⟫ + t'' * ⟪a₁, b₁⟫) +
        2 * (⟪A.mul a₁ b₂, c₃⟫ + ⟪A.mul b₁ a₂, c₃⟫ + ⟪A.mul a₁ c₂, b₃⟫ + ⟪A.mul c₁ a₂, b₃⟫ +
          ⟪A.mul b₁ c₂, a₃⟫ + ⟪A.mul c₁ b₂, a₃⟫) := by
  simp only [pol, Prod.mk_add_mk, cub_mk, norm_add_sq_real, A.mul_add_fst, A.mul_add_snd,
    inner_add_left, inner_add_right]
  ring

theorem pol_comm (X Y Z : Herm W V) : pol A X Y Z = pol A Y X Z := by
  rw [pol, pol, add_comm Y X]
  ring

theorem pol_comm' (X Y Z : Herm W V) : pol A X Y Z = pol A X Z Y := by
  rw [pol, pol, add_right_comm X Z Y, add_comm Z Y]
  ring

theorem pol_add (X Y Z Z' : Herm W V) : pol A X Y (Z + Z') = pol A X Y Z + pol A X Y Z' := by
  obtain ⟨a, s, t, a₁, a₂, a₃⟩ := X
  obtain ⟨b, s', t', b₁, b₂, b₃⟩ := Y
  obtain ⟨c, s'', t'', c₁, c₂, c₃⟩ := Z
  obtain ⟨d, u, v, d₁, d₂, d₃⟩ := Z'
  simp only [Prod.mk_add_mk, pol_mk, A.mul_add_fst, A.mul_add_snd, inner_add_left, inner_add_right]
  ring

theorem pol_smul (r : ℝ) (X Y Z : Herm W V) : pol A X Y (r • Z) = r * pol A X Y Z := by
  obtain ⟨a, s, t, a₁, a₂, a₃⟩ := X
  obtain ⟨b, s', t', b₁, b₂, b₃⟩ := Y
  obtain ⟨c, s'', t'', c₁, c₂, c₃⟩ := Z
  simp only [Prod.smul_mk, pol_mk, A.mul_smul_fst, A.mul_smul_snd, real_inner_smul_left,
    real_inner_smul_right, smul_eq_mul]
  ring

theorem pol_self (X : Herm W V) : pol A X X X = 6 * cub A X := by
  obtain ⟨a, s, t, a₁, a₂, a₃⟩ := X
  simp only [pol_mk, cub_mk, real_inner_self_eq_norm_sq]
  ring

/-- The trilinear form, pulled back along a linear map. -/
noncomputable def polar {U : Type*} [AddCommGroup U] [Module ℝ U] (E : U →ₗ[ℝ] Herm W V) :
    U →ₗ[ℝ] U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y =>
      { toFun := fun z => pol A (E x) (E y) (E z)
        map_add' := fun z z' => by
          change pol A (E x) (E y) (E (z + z')) = pol A (E x) (E y) (E z) + pol A (E x) (E y) (E z')
          rw [map_add, pol_add]
        map_smul' := fun r z => by
          change pol A (E x) (E y) (E (r • z)) = r * pol A (E x) (E y) (E z)
          rw [map_smul, pol_smul] })
    (fun x x' y => LinearMap.ext fun z => by
      change pol A (E (x + x')) (E y) (E z) = pol A (E x) (E y) (E z) + pol A (E x') (E y) (E z)
      rw [map_add, pol_comm A _ (E y), pol_comm' A (E y) _ (E z), pol_add, pol_comm' A (E y) (E z),
        pol_comm' A (E y) (E z), pol_comm A (E y) (E x), pol_comm A (E y) (E x')])
    (fun r x y => LinearMap.ext fun z => by
      change pol A (E (r • x)) (E y) (E z) = r * pol A (E x) (E y) (E z)
      rw [map_smul, pol_comm A _ (E y), pol_comm' A (E y) _ (E z), pol_smul,
        pol_comm' A (E y) (E z), pol_comm A (E y) (E x)])
    (fun x y y' => LinearMap.ext fun z => by
      change pol A (E x) (E (y + y')) (E z) = pol A (E x) (E y) (E z) + pol A (E x) (E y') (E z)
      rw [map_add, pol_comm' A (E x) _ (E z), pol_add, pol_comm' A (E x) (E z),
        pol_comm' A (E x) (E z)])
    fun r x y => LinearMap.ext fun z => by
      change pol A (E x) (E (r • y)) (E z) = r * pol A (E x) (E y) (E z)
      rw [map_smul, pol_comm' A (E x) _ (E z), pol_smul, pol_comm' A (E x) (E z)]

theorem polar_apply {U : Type*} [AddCommGroup U] [Module ℝ U] (E : U →ₗ[ℝ] Herm W V) (x y z : U) :
    polar A E x y z = pol A (E x) (E y) (E z) := rfl

end Forms

/-! ### Linear maps that keep the forms -/

/-- The linear map keeps the three forms. -/
structure IsAut (A : Comp W V) (h : Herm W V ≃ₗ[ℝ] Herm W V) : Prop where
  keep_tr : ∀ X, tr (h X) = tr X
  keep_bil : ∀ X Y, bil (h X) (h Y) = bil X Y
  keep_cub : ∀ X, cub A (h X) = cub A X

namespace IsAut

variable {A : Comp W V} {h k : Herm W V ≃ₗ[ℝ] Herm W V}

theorem symm (hh : IsAut A h) : IsAut A h.symm where
  keep_tr X := by
    have h1 := hh.keep_tr (h.symm X)
    rw [h.apply_symm_apply] at h1
    exact h1.symm
  keep_bil X Y := by
    have h1 := hh.keep_bil (h.symm X) (h.symm Y)
    rw [h.apply_symm_apply, h.apply_symm_apply] at h1
    exact h1.symm
  keep_cub X := by
    have h1 := hh.keep_cub (h.symm X)
    rw [h.apply_symm_apply] at h1
    exact h1.symm

theorem trans (hh : IsAut A h) (hk : IsAut A k) : IsAut A (h.trans k) where
  keep_tr X := (hk.keep_tr (h X)).trans (hh.keep_tr X)
  keep_bil X Y := (hk.keep_bil (h X) (h Y)).trans (hh.keep_bil X Y)
  keep_cub X := (hk.keep_cub (h X)).trans (hh.keep_cub X)

theorem keep_pol (hh : IsAut A h) (X Y Z : Herm W V) : pol A (h X) (h Y) (h Z) = pol A X Y Z := by
  rw [pol, pol, ← map_add h X Y, ← map_add h (X + Y) Z, ← map_add h X Z, ← map_add h Y Z,
    hh.keep_cub, hh.keep_cub, hh.keep_cub, hh.keep_cub, hh.keep_cub, hh.keep_cub, hh.keep_cub]

end IsAut

/-- A linear map that keeps `tr`, `cub` and the quadratic form of `bil` is invertible and keeps
`bil`. -/
theorem exists_isAut {A : Comp W V} [FiniteDimensional ℝ W] [FiniteDimensional ℝ V]
    (f : Herm W V →ₗ[ℝ] Herm W V) (h1 : ∀ X, tr (f X) = tr X) (h2 : ∀ X, bil (f X) (f X) = bil X X)
    (h3 : ∀ X, cub A (f X) = cub A X) :
    ∃ h : Herm W V ≃ₗ[ℝ] Herm W V, IsAut A h ∧ ∀ X, h X = f X := by
  have h4 : ∀ X Y, bil (f X) (f Y) = bil X Y := fun X Y => by
    rw [bil_eq, bil_eq X Y, ← map_add f X Y, h2, h2, h2]
  have h5 : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun X hX => eq_zero_of_bil fun Y => ?_
    rw [← h4, hX, bil_zero_left]
  exact ⟨LinearEquiv.ofInjectiveEndo f h5, ⟨h1, h4, h3⟩, fun _ => rfl⟩

/-! ### Vectors of rank one -/

/-- The vectors of rank one: the zeros of the derivative of the cubic form. -/
def Cone (A : Comp W V) (X : Herm W V) : Prop := ∀ Y, pol A X X Y = 0

theorem Cone.map {A : Comp W V} {h : Herm W V ≃ₗ[ℝ] Herm W V} (hh : IsAut A h) {X : Herm W V}
    (hX : Cone A X) : Cone A (h X) := fun Y => by
  have h1 := hh.keep_pol X X (h.symm Y)
  rw [h.apply_symm_apply] at h1
  exact h1.trans (hX _)

section Cone

variable {A : Comp W V} {x₀ s t : ℝ} {x₁ : W} {x₂ z : V}

variable (A x₀ s t x₁ x₂ z) in
theorem pol_self_mk (y₀ s' t' : ℝ) (y₁ : W) (y₂ z' : V) :
    pol A (x₀, s, t, x₁, x₂, z) (x₀, s, t, x₁, x₂, z) (y₀, s', t', y₁, y₂, z') =
      2 * (y₀ * (s * t - ‖z‖ ^ 2) + s' * (x₀ * t - ‖x₂‖ ^ 2) + t' * (x₀ * s - ‖x₁‖ ^ 2)) +
        4 * (⟪A.mul x₁ x₂ - x₀ • z, z'⟫ + ⟪A.star x₂ z - t • x₁, y₁⟫ +
          ⟪A.mul (A.conj x₁) z - s • x₂, y₂⟫) := by
  rw [pol_mk]
  simp only [inner_sub_left, real_inner_smul_left, A.inner_star, A.inner_mul_conj',
    real_inner_self_eq_norm_sq]
  ring

theorem cone_mk (h1 : s * t = ‖z‖ ^ 2) (h2 : x₀ * t = ‖x₂‖ ^ 2) (h3 : x₀ * s = ‖x₁‖ ^ 2)
    (h4 : A.mul x₁ x₂ = x₀ • z) (h5 : A.star x₂ z = t • x₁)
    (h6 : A.mul (A.conj x₁) z = s • x₂) : Cone A (x₀, s, t, x₁, x₂, z) := by
  rintro ⟨y₀, s', t', y₁, y₂, z'⟩
  rw [pol_self_mk, h1, h2, h3, h4, h5, h6, sub_self, sub_self, sub_self, sub_self, sub_self,
    sub_self, inner_zero_left, inner_zero_left, inner_zero_left]
  ring

theorem Cone.eqs (h : Cone A (x₀, s, t, x₁, x₂, z)) : s * t = ‖z‖ ^ 2 ∧ x₀ * t = ‖x₂‖ ^ 2 ∧
    x₀ * s = ‖x₁‖ ^ 2 ∧ A.mul x₁ x₂ = x₀ • z := by
  have h1 := h (1, 0, 0, 0, 0, 0)
  have h2 := h (0, 1, 0, 0, 0, 0)
  have h3 := h (0, 0, 1, 0, 0, 0)
  have h4 := h (0, 0, 0, 0, 0, A.mul x₁ x₂ - x₀ • z)
  rw [pol_self_mk, inner_zero_right, inner_zero_right, inner_zero_right] at h1 h2 h3
  rw [pol_self_mk, inner_zero_right, inner_zero_right, real_inner_self_eq_norm_sq] at h4
  refine ⟨by linarith, by linarith, by linarith, sub_eq_zero.1 (norm_eq_zero.1 ?_)⟩
  exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- On the cone, `tr X ≤ x₀` if `x₀ > 0`. -/
theorem Cone.tr_le {X : Herm W V} (h : Cone A X) (h0 : 0 < X.1) : tr X ≤ X.1 := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨-, h2, h3, -⟩ := h.eqs
  have h0' : 0 < x₀ := h0
  have hs : 0 ≤ s := (mul_nonneg_iff_of_pos_left h0').1 (by rw [h3]; positivity)
  have ht : 0 ≤ t := (mul_nonneg_iff_of_pos_left h0').1 (by rw [h2]; positivity)
  change x₀ - s - t ≤ x₀
  linarith

end Cone

/-! ### The points of the plane as vectors of rank one -/

section Lift

variable (A : Comp W V)

/-- The vector of rank one that belongs to a point of the plane, in the chart `W × V`. -/
noncomputable def lift (p : W × V) : Herm W V :=
  (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2, ‖p.1‖ ^ 2, ‖p.2‖ ^ 2, √(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) • p.1,
    √(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) • p.2, A.mul p.1 p.2)

/-- The point that belongs to a vector of rank one. -/
noncomputable def drop (X : Herm W V) : W × V :=
  ((√X.1)⁻¹ • X.2.2.2.1, (√X.1)⁻¹ • X.2.2.2.2.1)

theorem lift_fst (p : W × V) : (lift A p).1 = 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := rfl

theorem one_le_lift_fst (p : W × V) : 1 ≤ (lift A p).1 := by
  rw [lift_fst]
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

theorem tr_lift (p : W × V) : tr (lift A p) = 1 := by
  rw [lift, tr_mk]
  ring

theorem drop_lift (p : W × V) : drop (lift A p) = p := by
  have h : √(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  refine Prod.ext ?_ ?_
  · exact inv_smul_smul₀ h p.1
  · exact inv_smul_smul₀ h p.2

theorem lift_injective : Function.Injective (lift A) :=
  Function.LeftInverse.injective (g := drop) (drop_lift A)

theorem lift_zero : lift A 0 = (1, 0, 0, 0, 0, 0) := by
  rw [lift, Prod.fst_zero, Prod.snd_zero, A.mul_zero_snd, smul_zero, smul_zero, norm_zero,
    norm_zero, zero_pow two_ne_zero, add_zero, add_zero]

theorem bil_lift_zero (X : Herm W V) : bil (lift A 0) X = X.1 := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  rw [lift_zero, bil_mk, inner_zero_left, inner_zero_left, inner_zero_left]
  change _ = x₀
  ring

theorem cone_lift (p : W × V) : Cone A (lift A p) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨R, hR⟩ : ∃ R, R = √(1 + ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = 1 + ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 := by
    rw [hR]
    exact Real.sq_sqrt (by positivity)
  have h : lift A (p₁, p₂) = (R ^ 2, ‖p₁‖ ^ 2, ‖p₂‖ ^ 2, R • p₁, R • p₂, A.mul p₁ p₂) := by
    rw [hR2, hR]
    rfl
  have hn : ‖R‖ ^ 2 = R ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [h]
  refine cone_mk ?_ ?_ ?_ ?_ ?_ ?_
  · rw [A.norm_mul, mul_pow]
  · rw [norm_smul, mul_pow, hn]
  · rw [norm_smul, mul_pow, hn]
  · rw [A.mul_smul_fst, A.mul_smul_snd, smul_smul, sq]
  · rw [A.star_smul_fst, A.star_mul_same, smul_comm]
  · rw [A.conj_smul, A.mul_smul_fst, A.mul_conj_mul, smul_comm]

theorem norm_inv_smul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r a b : ℝ}
    (hr : 0 < r) (h : r ^ 2 = a) (hb : a * b = ‖x‖ ^ 2) : ‖r⁻¹ • x‖ ^ 2 = b := by
  have ha : a ≠ 0 := by
    rw [← h]
    exact (pow_pos hr 2).ne'
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, mul_pow, inv_pow, h, ← hb,
    inv_mul_cancel_left₀ ha]

variable {A}

/-- A vector of rank one with `tr X = 1` and `x₀ > 0` belongs to a point. -/
theorem lift_drop {X : Herm W V} (hX : Cone A X) (h1 : tr X = 1) (h0 : 0 < X.1) :
    lift A (drop X) = X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨-, e2, e3, e4⟩ := hX.eqs
  have h0' : 0 < x₀ := h0
  have h1' : x₀ - s - t = 1 := h1
  obtain ⟨r, hr⟩ : ∃ r, r = √x₀ := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 h0'
  have hr2 : r ^ 2 = x₀ := by
    rw [hr]
    exact Real.sq_sqrt h0'.le
  have n1 : ‖r⁻¹ • x₁‖ ^ 2 = s := norm_inv_smul_sq hr0 hr2 e3
  have n2 : ‖r⁻¹ • x₂‖ ^ 2 = t := norm_inv_smul_sq hr0 hr2 e2
  have n3 : 1 + s + t = x₀ := by linarith
  have n4 : A.mul (r⁻¹ • x₁) (r⁻¹ • x₂) = z := by
    have h : r⁻¹ * r⁻¹ * x₀ = 1 := by
      rw [← mul_inv, ← sq, hr2, inv_mul_cancel₀ h0'.ne']
    rw [A.mul_smul_fst, A.mul_smul_snd, e4, smul_smul, smul_smul, h, one_smul]
  have h2 : drop (x₀, s, t, x₁, x₂, z) = (r⁻¹ • x₁, r⁻¹ • x₂) := by
    rw [hr]
    rfl
  have h3 : lift A (r⁻¹ • x₁, r⁻¹ • x₂) = (1 + ‖r⁻¹ • x₁‖ ^ 2 + ‖r⁻¹ • x₂‖ ^ 2, ‖r⁻¹ • x₁‖ ^ 2,
      ‖r⁻¹ • x₂‖ ^ 2, √(1 + ‖r⁻¹ • x₁‖ ^ 2 + ‖r⁻¹ • x₂‖ ^ 2) • r⁻¹ • x₁,
      √(1 + ‖r⁻¹ • x₁‖ ^ 2 + ‖r⁻¹ • x₂‖ ^ 2) • r⁻¹ • x₂, A.mul (r⁻¹ • x₁) (r⁻¹ • x₂)) := rfl
  rw [h2, h3, n1, n2, n3, n4, ← hr, smul_inv_smul₀ hr0.ne', smul_inv_smul₀ hr0.ne']

end Lift

/-! ### The first kind of maps: turns -/

section Turn

variable (A : Comp W V)

/-- The number `c (t - s) - 2 ⟪w, z⟫`. -/
noncomputable def turnKey (c : ℝ) (w : V) (X : Herm W V) : ℝ :=
  c * (X.2.2.1 - X.2.1) - 2 * ⟪w, X.2.2.2.2.2⟫

omit [InnerProductSpace ℝ W] in
theorem turnKey_add (c : ℝ) (w : V) (X Y : Herm W V) :
    turnKey c w (X + Y) = turnKey c w X + turnKey c w Y := by
  change c * (X.2.2.1 + Y.2.2.1 - (X.2.1 + Y.2.1)) - 2 * ⟪w, X.2.2.2.2.2 + Y.2.2.2.2.2⟫ =
    c * (X.2.2.1 - X.2.1) - 2 * ⟪w, X.2.2.2.2.2⟫ + (c * (Y.2.2.1 - Y.2.1) - 2 * ⟪w, Y.2.2.2.2.2⟫)
  rw [inner_add_right]
  ring

theorem turnKey_smul (c : ℝ) (w : V) (r : ℝ) (X : Herm W V) :
    turnKey c w (r • X) = r * turnKey c w X := by
  change c * (r * X.2.2.1 - r * X.2.1) - 2 * ⟪w, r • X.2.2.2.2.2⟫ =
    r * (c * (X.2.2.1 - X.2.1) - 2 * ⟪w, X.2.2.2.2.2⟫)
  rw [real_inner_smul_right]
  ring

/-- The reflection that belongs to the vector `(c, w)` of `ℝ × V`. -/
noncomputable def turn (c : ℝ) (w : V) : Herm W V →ₗ[ℝ] Herm W V where
  toFun X := (X.1, X.2.2.1 - turnKey c w X * c, X.2.1 + turnKey c w X * c,
    c • X.2.2.2.1 + A.star X.2.2.2.2.1 w, A.mul (A.conj X.2.2.2.1) w - c • X.2.2.2.2.1,
    -(turnKey c w X • w) - X.2.2.2.2.2)
  map_add' X Y := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · change X.2.2.1 + Y.2.2.1 - turnKey c w (X + Y) * c =
        X.2.2.1 - turnKey c w X * c + (Y.2.2.1 - turnKey c w Y * c)
      rw [turnKey_add]
      ring
    · change X.2.1 + Y.2.1 + turnKey c w (X + Y) * c =
        X.2.1 + turnKey c w X * c + (Y.2.1 + turnKey c w Y * c)
      rw [turnKey_add]
      ring
    · change c • (X.2.2.2.1 + Y.2.2.2.1) + A.star (X.2.2.2.2.1 + Y.2.2.2.2.1) w =
        c • X.2.2.2.1 + A.star X.2.2.2.2.1 w + (c • Y.2.2.2.1 + A.star Y.2.2.2.2.1 w)
      rw [A.star_add_fst, smul_add]
      abel
    · change A.mul (A.conj (X.2.2.2.1 + Y.2.2.2.1)) w - c • (X.2.2.2.2.1 + Y.2.2.2.2.1) =
        A.mul (A.conj X.2.2.2.1) w - c • X.2.2.2.2.1 +
          (A.mul (A.conj Y.2.2.2.1) w - c • Y.2.2.2.2.1)
      rw [A.conj_add, A.mul_add_fst, smul_add]
      abel
    · change -(turnKey c w (X + Y) • w) - (X.2.2.2.2.2 + Y.2.2.2.2.2) =
        -(turnKey c w X • w) - X.2.2.2.2.2 + (-(turnKey c w Y • w) - Y.2.2.2.2.2)
      rw [turnKey_add, add_smul]
      abel
  map_smul' r X := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · change r * X.2.2.1 - turnKey c w (r • X) * c = r * (X.2.2.1 - turnKey c w X * c)
      rw [turnKey_smul]
      ring
    · change r * X.2.1 + turnKey c w (r • X) * c = r * (X.2.1 + turnKey c w X * c)
      rw [turnKey_smul]
      ring
    · change c • r • X.2.2.2.1 + A.star (r • X.2.2.2.2.1) w =
        r • (c • X.2.2.2.1 + A.star X.2.2.2.2.1 w)
      rw [A.star_smul_fst, smul_add, smul_comm c r]
    · change A.mul (A.conj (r • X.2.2.2.1)) w - c • r • X.2.2.2.2.1 =
        r • (A.mul (A.conj X.2.2.2.1) w - c • X.2.2.2.2.1)
      rw [A.conj_smul, A.mul_smul_fst, smul_sub, smul_comm c r]
    · change -(turnKey c w (r • X) • w) - r • X.2.2.2.2.2 =
        r • (-(turnKey c w X • w) - X.2.2.2.2.2)
      rw [turnKey_smul, smul_sub, smul_neg, smul_smul]

variable {x₀ s t c k : ℝ} {x₁ : W} {x₂ z w : V}

theorem turn_mk (hk : k = c * (t - s) - 2 * ⟪w, z⟫) : turn A c w (x₀, s, t, x₁, x₂, z) =
    (x₀, t - k * c, s + k * c, c • x₁ + A.star x₂ w, A.mul (A.conj x₁) w - c • x₂,
      -(k • w) - z) := by
  rw [hk]
  rfl

theorem norm_turn_fst : ‖c • x₁ + A.star x₂ w‖ ^ 2 =
    c ^ 2 * ‖x₁‖ ^ 2 + 2 * c * ⟪A.mul x₁ x₂, w⟫ + ‖x₂‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm (A.star x₂ w) x₁, A.inner_star,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, A.norm_star, mul_pow]
  ring

theorem norm_turn_snd : ‖A.mul (A.conj x₁) w - c • x₂‖ ^ 2 =
    ‖x₁‖ ^ 2 * ‖w‖ ^ 2 - 2 * c * ⟪A.mul x₁ x₂, w⟫ + c ^ 2 * ‖x₂‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, A.inner_mul_conj', norm_smul, A.norm_mul, mul_pow,
    mul_pow, A.norm_conj_sq, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_turn_thd : ‖-(k • w) - z‖ ^ 2 = k ^ 2 * ‖w‖ ^ 2 + 2 * k * ⟪w, z⟫ + ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_neg, inner_neg_left, real_inner_smul_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

theorem mul_turn (hw : ‖w‖ ^ 2 = 1 - c ^ 2) :
    A.mul (c • x₁ + A.star x₂ w) (A.mul (A.conj x₁) w - c • x₂) =
      (c * (‖x₁‖ ^ 2 - ‖x₂‖ ^ 2) + 2 * ⟪A.mul x₁ x₂, w⟫) • w - A.mul x₁ x₂ := by
  have q : A.mul (A.star x₂ w) (A.mul (A.conj x₁) w) =
      (2 * ⟪A.mul x₁ x₂, w⟫) • w - ‖w‖ ^ 2 • A.mul x₁ x₂ := by
    have h := A.mul_conj_add (A.star x₂ w) x₁ w
    rw [A.conj_star, A.mul_star_self, A.mul_smul_snd, A.inner_star] at h
    exact eq_sub_of_add_eq h
  rw [A.mul_add_fst, A.mul_sub_snd, A.mul_sub_snd, q, A.mul_smul_fst, A.mul_smul_fst,
    A.mul_smul_snd, A.mul_smul_snd, A.mul_mul_conj, A.mul_star_self, hw]
  module

theorem tr_turn (X : Herm W V) : tr (turn A c w X) = tr X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  rw [turn_mk A rfl, tr_mk, tr_mk]
  ring

theorem bil_turn (hw : ‖w‖ ^ 2 = 1 - c ^ 2) (X : Herm W V) :
    bil (turn A c w X) (turn A c w X) = bil X X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨k, hk⟩ : ∃ k, k = c * (t - s) - 2 * ⟪w, z⟫ := ⟨_, rfl⟩
  rw [turn_mk A hk, bil_self, bil_self, norm_turn_fst, norm_turn_snd, norm_turn_thd, hw, hk]
  ring

theorem cub_turn (hw : ‖w‖ ^ 2 = 1 - c ^ 2) (X : Herm W V) :
    cub A (turn A c w X) = cub A X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨k, hk⟩ : ∃ k, k = c * (t - s) - 2 * ⟪w, z⟫ := ⟨_, rfl⟩
  rw [turn_mk A hk, cub_mk, cub_mk, norm_turn_fst, norm_turn_snd, norm_turn_thd, mul_turn A hw]
  simp only [inner_sub_left, inner_sub_right, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hw, hk]
  ring

end Turn

/-! ### The second kind of maps: boosts -/

section Boost

variable (A : Comp W V)

/-- The number `m (x₀ + s) - 2 ⟪k, x₁⟫`. -/
noncomputable def boostKey (m : ℝ) (k : W) (X : Herm W V) : ℝ :=
  m * (X.1 + X.2.1) - 2 * ⟪k, X.2.2.2.1⟫

omit [InnerProductSpace ℝ V] in
theorem boostKey_add (m : ℝ) (k : W) (X Y : Herm W V) :
    boostKey m k (X + Y) = boostKey m k X + boostKey m k Y := by
  change m * (X.1 + Y.1 + (X.2.1 + Y.2.1)) - 2 * ⟪k, X.2.2.2.1 + Y.2.2.2.1⟫ =
    m * (X.1 + X.2.1) - 2 * ⟪k, X.2.2.2.1⟫ + (m * (Y.1 + Y.2.1) - 2 * ⟪k, Y.2.2.2.1⟫)
  rw [inner_add_right]
  ring

theorem boostKey_smul (m : ℝ) (k : W) (r : ℝ) (X : Herm W V) :
    boostKey m k (r • X) = r * boostKey m k X := by
  change m * (r * X.1 + r * X.2.1) - 2 * ⟪k, r • X.2.2.2.1⟫ =
    r * (m * (X.1 + X.2.1) - 2 * ⟪k, X.2.2.2.1⟫)
  rw [real_inner_smul_right]
  ring

/-- The reflection that belongs to the vector `(m, k)` of the Lorentz space `ℝ × W`. -/
noncomputable def boost (m : ℝ) (k : W) : Herm W V →ₗ[ℝ] Herm W V where
  toFun X := (boostKey m k X * m - X.2.1, boostKey m k X * m - X.1, X.2.2.1,
    boostKey m k X • k - X.2.2.2.1, A.mul (A.conj k) X.2.2.2.2.2 - m • X.2.2.2.2.1,
    m • X.2.2.2.2.2 - A.mul k X.2.2.2.2.1)
  map_add' X Y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · change boostKey m k (X + Y) * m - (X.2.1 + Y.2.1) =
        boostKey m k X * m - X.2.1 + (boostKey m k Y * m - Y.2.1)
      rw [boostKey_add]
      ring
    · change boostKey m k (X + Y) * m - (X.1 + Y.1) =
        boostKey m k X * m - X.1 + (boostKey m k Y * m - Y.1)
      rw [boostKey_add]
      ring
    · change boostKey m k (X + Y) • k - (X.2.2.2.1 + Y.2.2.2.1) =
        boostKey m k X • k - X.2.2.2.1 + (boostKey m k Y • k - Y.2.2.2.1)
      rw [boostKey_add, add_smul]
      abel
    · change A.mul (A.conj k) (X.2.2.2.2.2 + Y.2.2.2.2.2) - m • (X.2.2.2.2.1 + Y.2.2.2.2.1) =
        A.mul (A.conj k) X.2.2.2.2.2 - m • X.2.2.2.2.1 +
          (A.mul (A.conj k) Y.2.2.2.2.2 - m • Y.2.2.2.2.1)
      rw [A.mul_add_snd, smul_add]
      abel
    · change m • (X.2.2.2.2.2 + Y.2.2.2.2.2) - A.mul k (X.2.2.2.2.1 + Y.2.2.2.2.1) =
        m • X.2.2.2.2.2 - A.mul k X.2.2.2.2.1 + (m • Y.2.2.2.2.2 - A.mul k Y.2.2.2.2.1)
      rw [A.mul_add_snd, smul_add]
      abel
  map_smul' r X := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · change boostKey m k (r • X) * m - r * X.2.1 = r * (boostKey m k X * m - X.2.1)
      rw [boostKey_smul]
      ring
    · change boostKey m k (r • X) * m - r * X.1 = r * (boostKey m k X * m - X.1)
      rw [boostKey_smul]
      ring
    · change boostKey m k (r • X) • k - r • X.2.2.2.1 = r • (boostKey m k X • k - X.2.2.2.1)
      rw [boostKey_smul, smul_sub, smul_smul]
    · change A.mul (A.conj k) (r • X.2.2.2.2.2) - m • r • X.2.2.2.2.1 =
        r • (A.mul (A.conj k) X.2.2.2.2.2 - m • X.2.2.2.2.1)
      rw [A.mul_smul_snd, smul_sub, smul_comm m r]
    · change m • r • X.2.2.2.2.2 - A.mul k (r • X.2.2.2.2.1) =
        r • (m • X.2.2.2.2.2 - A.mul k X.2.2.2.2.1)
      rw [A.mul_smul_snd, smul_sub, smul_comm m r]

variable {x₀ s t m l : ℝ} {k x₁ : W} {x₂ z : V}

theorem boost_mk (hl : l = m * (x₀ + s) - 2 * ⟪k, x₁⟫) : boost A m k (x₀, s, t, x₁, x₂, z) =
    (l * m - s, l * m - x₀, t, l • k - x₁, A.mul (A.conj k) z - m • x₂, m • z - A.mul k x₂) := by
  rw [hl]
  rfl

theorem norm_boost_fst : ‖l • k - x₁‖ ^ 2 =
    l ^ 2 * ‖k‖ ^ 2 - 2 * l * ⟪k, x₁⟫ + ‖x₁‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_boost_snd : ‖A.mul (A.conj k) z - m • x₂‖ ^ 2 =
    ‖k‖ ^ 2 * ‖z‖ ^ 2 - 2 * m * ⟪A.mul k x₂, z⟫ + m ^ 2 * ‖x₂‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, A.inner_mul_conj', norm_smul, A.norm_mul, mul_pow,
    mul_pow, A.norm_conj_sq, Real.norm_eq_abs, sq_abs]
  ring

theorem norm_boost_thd : ‖m • z - A.mul k x₂‖ ^ 2 =
    m ^ 2 * ‖z‖ ^ 2 - 2 * m * ⟪A.mul k x₂, z⟫ + ‖k‖ ^ 2 * ‖x₂‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm (A.mul k x₂) z, norm_smul,
    A.norm_mul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem inner_mul_boost :
    ⟪A.mul (l • k - x₁) (A.mul (A.conj k) z - m • x₂), m • z - A.mul k x₂⟫ =
      l * ‖k‖ ^ 2 * (m * ‖z‖ ^ 2 - ⟪A.mul k x₂, z⟫) -
        l * m * (m * ⟪A.mul k x₂, z⟫ - ‖k‖ ^ 2 * ‖x₂‖ ^ 2) -
        (m * ⟪k, x₁⟫ * ‖z‖ ^ 2 - 2 * ⟪k, x₁⟫ * ⟪A.mul k x₂, z⟫ + ‖k‖ ^ 2 * ⟪A.mul x₁ x₂, z⟫) +
        m * (m * ⟪A.mul x₁ x₂, z⟫ - ⟪k, x₁⟫ * ‖x₂‖ ^ 2) := by
  have p1 : A.mul (l • k - x₁) (A.mul (A.conj k) z - m • x₂) =
      (l * ‖k‖ ^ 2) • z - (l * m) • A.mul k x₂ - A.mul x₁ (A.mul (A.conj k) z) +
        m • A.mul x₁ x₂ := by
    rw [A.mul_sub_fst, A.mul_sub_snd, A.mul_sub_snd, A.mul_smul_fst, A.mul_smul_fst,
      A.mul_smul_snd, A.mul_smul_snd, A.mul_mul_conj]
    module
  have p2 : ⟪A.mul x₁ (A.mul (A.conj k) z), z⟫ = ⟪k, x₁⟫ * ‖z‖ ^ 2 := by
    rw [A.inner_mul_conj x₁, A.inner_mul_right, A.inner_conj_conj]
  have p3 : ⟪A.mul x₁ (A.mul (A.conj k) z), A.mul k x₂⟫ =
      2 * ⟪k, x₁⟫ * ⟪A.mul k x₂, z⟫ - ‖k‖ ^ 2 * ⟪A.mul x₁ x₂, z⟫ := by
    have h : A.mul x₁ (A.mul (A.conj k) z) =
        (2 * ⟪k, x₁⟫) • z - A.mul k (A.mul (A.conj x₁) z) := by
      rw [← A.mul_conj_add k x₁ z]
      abel
    rw [h, inner_sub_left, real_inner_smul_left, A.inner_mul_left,
      A.inner_mul_conj', real_inner_comm (A.mul k x₂) z]
  have p4 : ⟪A.mul x₁ x₂, A.mul k x₂⟫ = ⟪k, x₁⟫ * ‖x₂‖ ^ 2 := by
    rw [A.inner_mul_right, real_inner_comm k x₁]
  rw [p1]
  simp only [inner_add_left, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, p2, p3, p4, real_inner_comm (A.mul k x₂) z, real_inner_self_eq_norm_sq,
    A.norm_mul, mul_pow]
  ring

theorem tr_boost (X : Herm W V) : tr (boost A m k X) = tr X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  rw [boost_mk A rfl, tr_mk, tr_mk]
  ring

theorem bil_boost (hk : ‖k‖ ^ 2 = m ^ 2 - 1) (X : Herm W V) :
    bil (boost A m k X) (boost A m k X) = bil X X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨l, hl⟩ : ∃ l, l = m * (x₀ + s) - 2 * ⟪k, x₁⟫ := ⟨_, rfl⟩
  rw [boost_mk A hl, bil_self, bil_self, norm_boost_fst (k := k) (x₁ := x₁),
    norm_boost_snd, norm_boost_thd, hk, hl]
  ring

theorem cub_boost (hk : ‖k‖ ^ 2 = m ^ 2 - 1) (X : Herm W V) :
    cub A (boost A m k X) = cub A X := by
  obtain ⟨x₀, s, t, x₁, x₂, z⟩ := X
  obtain ⟨l, hl⟩ : ∃ l, l = m * (x₀ + s) - 2 * ⟪k, x₁⟫ := ⟨_, rfl⟩
  rw [boost_mk A hl, cub_mk, cub_mk, norm_boost_fst (k := k) (x₁ := x₁),
    norm_boost_snd, norm_boost_thd, inner_mul_boost, hk, hl]
  ring

end Boost

/-! ### Every point can be moved to the centre -/

section Transitive

variable (A : Comp W V)

theorem exists_turn [Nontrivial V] (p₁ : W) (p₂ : V) : ∃ (c : ℝ) (w : V), ‖w‖ ^ 2 = 1 - c ^ 2 ∧
    A.mul (A.conj p₁) w = c • p₂ := by
  rcases eq_or_ne p₁ 0 with h | h
  · obtain ⟨e, he⟩ := exists_norm_one V
    refine ⟨0, e, ?_, ?_⟩
    · rw [he]
      norm_num
    · rw [h, A.conj_zero, A.mul_zero_fst, zero_smul]
  · have ha : 0 < ‖p₁‖ := norm_pos_iff.2 h
    obtain ⟨R, hR⟩ : ∃ R, R = √(‖p₁‖ ^ 2 + ‖p₂‖ ^ 2) := ⟨_, rfl⟩
    have hR0 : 0 < R := by
      rw [hR]
      exact Real.sqrt_pos.2 (by positivity)
    have hR2 : R ^ 2 = ‖p₁‖ ^ 2 + ‖p₂‖ ^ 2 := by
      rw [hR]
      exact Real.sq_sqrt (by positivity)
    have ha' : ‖p₁‖ ≠ 0 := ha.ne'
    have hR' : R ≠ 0 := hR0.ne'
    refine ⟨‖p₁‖ / R, (1 / (‖p₁‖ * R)) • A.mul p₁ p₂, ?_, ?_⟩
    · rw [norm_smul, A.norm_mul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp
      linarith
    · rw [A.mul_smul_snd, A.mul_conj_mul, smul_smul]
      congr 1
      field_simp

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [Nontrivial V]

/-- The second part of a point can be made zero. -/
theorem exists_aut_snd (p : W × V) : ∃ h : Herm W V ≃ₗ[ℝ] Herm W V, IsAut A h ∧
    ∃ k : W, h (lift A p) = lift A (k, 0) := by
  obtain ⟨c, w, hw, hcw⟩ := exists_turn A p.1 p.2
  obtain ⟨h, hh, hf⟩ := exists_isAut (A := A) (turn A c w) (tr_turn A) (bil_turn A hw)
    (cub_turn A hw)
  have h1 : (h (lift A p)).1 = (lift A p).1 := by
    rw [hf]
    rfl
  have h2 : (h (lift A p)).2.2.2.2.1 = 0 := by
    rw [hf]
    change A.mul (A.conj (√(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) • p.1)) w -
      c • √(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) • p.2 = 0
    rw [A.conj_smul, A.mul_smul_fst, hcw,
      smul_comm c (√(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) p.2, sub_self]
  have h3 := lift_drop ((cone_lift A p).map hh) ((hh.keep_tr _).trans (tr_lift A p))
    (by rw [h1]; exact zero_lt_one.trans_le (one_le_lift_fst A p))
  refine ⟨h, hh, (drop (h (lift A p))).1, h3.symm.trans (congrArg (lift A) (Prod.ext rfl ?_))⟩
  change (√(h (lift A p)).1)⁻¹ • (h (lift A p)).2.2.2.2.1 = 0
  rw [h2, smul_zero]

omit [Nontrivial V] in
/-- A point with second part zero can be moved to the centre. -/
theorem exists_aut_fst (k : W) : ∃ h : Herm W V ≃ₗ[ℝ] Herm W V, IsAut A h ∧
    h (lift A (k, 0)) = lift A 0 := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(1 + ‖k‖ ^ 2) := ⟨_, rfl⟩
  have hR2 : R ^ 2 = 1 + ‖k‖ ^ 2 := by
    rw [hR]
    exact Real.sq_sqrt (by positivity)
  have hk : ‖k‖ ^ 2 = R ^ 2 - 1 := by linarith
  obtain ⟨h, hh, hf⟩ := exists_isAut (A := A) (boost A R k) (tr_boost A) (bil_boost A hk)
    (cub_boost A hk)
  refine ⟨h, hh, ?_⟩
  have h1 : lift A (k, 0) = (1 + ‖k‖ ^ 2, ‖k‖ ^ 2, 0, R • k, 0, 0) := by
    have h2 : lift A (k, 0) = (1 + ‖k‖ ^ 2 + ‖(0 : V)‖ ^ 2, ‖k‖ ^ 2, ‖(0 : V)‖ ^ 2,
        √(1 + ‖k‖ ^ 2 + ‖(0 : V)‖ ^ 2) • k, √(1 + ‖k‖ ^ 2 + ‖(0 : V)‖ ^ 2) • (0 : V),
        A.mul k 0) := rfl
    rw [h2, norm_zero, zero_pow two_ne_zero, add_zero, ← hR, smul_zero, A.mul_zero_snd]
  have h3 : R = R * (1 + ‖k‖ ^ 2 + ‖k‖ ^ 2) - 2 * ⟪k, R • k⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [hf, h1, boost_mk A h3, lift_zero]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · change R * R - ‖k‖ ^ 2 = 1
    linarith
  · change R * R - (1 + ‖k‖ ^ 2) = 0
    linarith
  · exact sub_self (R • k)
  · change A.mul (A.conj k) 0 - R • (0 : V) = 0
    rw [A.mul_zero_snd, smul_zero, sub_self]
  · change R • (0 : V) - A.mul k 0 = 0
    rw [A.mul_zero_snd, smul_zero, sub_self]

/-- **Every point can be moved to the centre.** -/
theorem exists_aut_lift (p : W × V) : ∃ h : Herm W V ≃ₗ[ℝ] Herm W V, IsAut A h ∧
    h (lift A p) = lift A 0 := by
  obtain ⟨h, hh, k, hk⟩ := exists_aut_snd A p
  obtain ⟨h', hh', hk'⟩ := exists_aut_fst A k
  refine ⟨h.trans h', hh.trans hh', ?_⟩
  change h' (h (lift A p)) = lift A 0
  rw [hk, hk']

end Transitive

/-! ### The plane is mapped to itself -/

section Kept

variable {A : Comp W V} {h : Herm W V ≃ₗ[ℝ] Herm W V}

/-- A vector `Y` of rank one with `tr Y = 1` and `y₀ < 1` has a partner `Z` of rank one with
`tr Z > bil Y Z > 0`. -/
theorem exists_partner [Nontrivial V] {Y : Herm W V} (hY : Cone A Y) (h1 : tr Y = 1)
    (h0 : Y.1 < 1) : ∃ Z, Cone A Z ∧ 0 < bil Y Z ∧ bil Y Z < tr Z := by
  obtain ⟨y₀, s, t, y₁, y₂, z⟩ := Y
  obtain ⟨e1, -, -, -⟩ := hY.eqs
  have h1' : y₀ - s - t = 1 := h1
  have h0' : y₀ < 1 := h0
  obtain ⟨e, he, hz⟩ : ∃ e : V, ‖e‖ = 1 ∧ z = ‖z‖ • e := by
    rcases eq_or_ne z 0 with h | h
    · obtain ⟨e, he⟩ := exists_norm_one V
      exact ⟨e, he, by rw [h, norm_zero, zero_smul]⟩
    · exact ⟨‖z‖⁻¹ • z, norm_inv_smul_self h, (smul_inv_smul₀ (norm_ne_zero_iff.2 h) z).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ‖z‖ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = -(s + t) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    linarith
  rw [← hr] at e1 hz
  obtain ⟨f, hf⟩ : ∃ f, f = (1 - m ^ 2) * r + m * (t - s) := ⟨_, rfl⟩
  have hze : ⟪z, f • e⟫ = r * f := by
    rw [hz, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  have b1 : bil (y₀, s, t, y₁, y₂, z)
      (0, s + 2 * m * r + m ^ 2 * t, t - 2 * m * r + m ^ 2 * s, 0, 0, f • e) = m ^ 2 := by
    rw [bil_mk, inner_zero_right, inner_zero_right, hze, hf]
    linear_combination (2 * m ^ 2 - 2) * e1 + (s + t - m) * hm
  refine ⟨(0, s + 2 * m * r + m ^ 2 * t, t - 2 * m * r + m ^ 2 * s, 0, 0, f • e),
    cone_mk ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
  · rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hf]
    linear_combination (1 + m ^ 2) ^ 2 * e1
  · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
  · rw [zero_mul, norm_zero, zero_pow two_ne_zero]
  · rw [A.mul_zero_snd, zero_smul]
  · have h2 := A.star_smul_fst 0 0 (f • e)
    rw [zero_smul, zero_smul] at h2
    rw [h2, smul_zero]
  · rw [A.conj_zero, A.mul_zero_fst, smul_zero]
  · rw [b1]
    positivity
  · rw [b1, tr_mk]
    have h2 : 0 < m * ((m - 1 / 2) ^ 2 + 3 / 4) := by positivity
    have h3 : 0 - (s + 2 * m * r + m ^ 2 * t) - (t - 2 * m * r + m ^ 2 * s) = m + m ^ 3 := by
      linear_combination (-1 - m ^ 2) * hm
    rw [h3]
    nlinarith [h2]

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [Nontrivial V]

/-- A map that keeps the forms does not carry a point outside of the plane. -/
theorem one_le_fst (hh : IsAut A h) (p : W × V) : 1 ≤ (h (lift A p)).1 := by
  obtain ⟨k, hk, hkp⟩ := exists_aut_lift A p
  by_contra hlt
  obtain ⟨Z, hZ, h1, h2⟩ := exists_partner ((cone_lift A p).map hh)
    ((hh.keep_tr _).trans (tr_lift A p)) (not_le.1 hlt)
  have h3 : bil (lift A p) (h.symm Z) = bil (h (lift A p)) Z := by
    rw [← hh.keep_bil, h.apply_symm_apply]
  have h4 : (k (h.symm Z)).1 = bil (h (lift A p)) Z := by
    rw [← bil_lift_zero A, ← hkp, hk.keep_bil, h3]
  have h5 := ((hZ.map hh.symm).map hk).tr_le (by rw [h4]; exact h1)
  rw [h4, hk.keep_tr, hh.symm.keep_tr] at h5
  exact absurd h2 (not_lt.2 h5)

/-- **A map that keeps the forms permutes the points of the plane.** -/
theorem lift_drop_map (hh : IsAut A h) (p : W × V) :
    lift A (drop (h (lift A p))) = h (lift A p) :=
  lift_drop ((cone_lift A p).map hh) ((hh.keep_tr _).trans (tr_lift A p))
    (zero_lt_one.trans_le (one_le_fst hh p))

end Kept

/-! ### A bounded motion is a bounded map -/

section Bounded

variable (A : Comp W V)

/-- A quadratic form in `Y` that depends on `Z`; for `Z = lift 0` it is the sum of the squares. -/
noncomputable def size (Z Y : Herm W V) : ℝ :=
  2 * bil Z Y ^ 2 + 2 * (bil Z Y - tr Y) ^ 2 - 2 * pol A Y Y Z - bil Y Y

theorem size_map {A : Comp W V} {h : Herm W V ≃ₗ[ℝ] Herm W V} (hh : IsAut A h) (Z Y : Herm W V) :
    size A (h Z) (h Y) = size A Z Y := by
  rw [size, size, hh.keep_bil, hh.keep_bil, hh.keep_tr, hh.keep_pol]

theorem size_smul (r : ℝ) (Z Y : Herm W V) : size A Z (r • Y) = r ^ 2 * size A Z Y := by
  have h1 : pol A (r • Y) (r • Y) Z = r ^ 2 * pol A Y Y Z :=
    calc pol A (r • Y) (r • Y) Z = pol A (r • Y) Z (r • Y) := pol_comm' A _ _ _
      _ = r * pol A (r • Y) Z Y := pol_smul A _ _ _ _
      _ = r * pol A Z Y (r • Y) := by rw [pol_comm A (r • Y) Z Y, pol_comm' A Z (r • Y) Y]
      _ = r * (r * pol A Z Y Y) := by rw [pol_smul]
      _ = r ^ 2 * pol A Y Y Z := by
        rw [pol_comm A Z Y Y, pol_comm' A Y Z Y]
        ring
  rw [size, size, bil_smul_right, bil_smul_smul, tr_smul, h1]
  ring

theorem size_lift_zero (y₀ s t : ℝ) (y₁ : W) (y₂ z : V) :
    size A (lift A 0) (y₀, s, t, y₁, y₂, z) =
      y₀ ^ 2 + s ^ 2 + t ^ 2 + 2 * ‖y₁‖ ^ 2 + 2 * ‖y₂‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  have h1 : bil (lift A 0) ((y₀, s, t, y₁, y₂, z) : Herm W V) = y₀ := bil_lift_zero A _
  rw [size, h1, lift_zero, pol_self_mk, inner_zero_right, inner_zero_right, inner_zero_right,
    bil_self, tr_mk]
  ring

theorem size_pos [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [Nontrivial V] (p : W × V)
    {Y : Herm W V} (hY : Y ≠ 0) : 0 < size A (lift A p) Y := by
  obtain ⟨h, hh, hp⟩ := exists_aut_lift A p
  rw [← size_map hh, hp]
  have h1 : h Y ≠ 0 := fun h0 => hY (h.map_eq_zero_iff.1 h0)
  obtain ⟨⟨y₀, s, t, y₁, y₂, z⟩, hX⟩ : ∃ X, X = h Y := ⟨_, rfl⟩
  rw [← hX] at h1 ⊢
  rw [size_lift_zero]
  by_contra hle
  rw [not_lt] at hle
  have a1 := sq_nonneg y₀
  have a2 := sq_nonneg s
  have a3 := sq_nonneg t
  have a4 := sq_nonneg ‖y₁‖
  have a5 := sq_nonneg ‖y₂‖
  have a6 := sq_nonneg ‖z‖
  have b1 : y₀ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b2 : s = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b3 : t = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have b4 : y₁ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have b5 : y₂ = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have b6 : z = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  exact h1 (Prod.ext b1 (Prod.ext b2 (Prod.ext b3 (Prod.ext b4 (Prod.ext b5 b6)))))

theorem continuous_lift : Continuous (lift A) := by
  have h1 : Continuous fun p : W × V => 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    (continuous_const.add (continuous_fst.norm.pow 2)).add (continuous_snd.norm.pow 2)
  have h2 : Continuous fun p : W × V => A.mul p.1 p.2 :=
    (A.mul.continuous.comp continuous_fst).clm_apply continuous_snd
  exact h1.prodMk ((continuous_fst.norm.pow 2).prodMk ((continuous_snd.norm.pow 2).prodMk
    ((h1.sqrt.smul continuous_fst).prodMk ((h1.sqrt.smul continuous_snd).prodMk h2))))

theorem continuous_bil : Continuous fun q : Herm W V × Herm W V => bil q.1 q.2 := by
  have h1 : Continuous fun X : Herm W V => X.2.2.2.1 := by fun_prop
  have h2 : Continuous fun X : Herm W V => X.2.2.2.2.1 := by fun_prop
  have h3 : Continuous fun X : Herm W V => X.2.2.2.2.2 := by fun_prop
  have h4 : Continuous fun q : Herm W V × Herm W V =>
      q.1.1 * q.2.1 + q.1.2.1 * q.2.2.1 + q.1.2.2.1 * q.2.2.2.1 := by fun_prop
  exact ((h4.sub (continuous_const.mul
    ((h1.comp continuous_fst).inner (𝕜 := ℝ) (h1.comp continuous_snd)))).sub (continuous_const.mul
    ((h2.comp continuous_fst).inner (𝕜 := ℝ) (h2.comp continuous_snd)))).add (continuous_const.mul
    ((h3.comp continuous_fst).inner (𝕜 := ℝ) (h3.comp continuous_snd)))

omit [InnerProductSpace ℝ W] [InnerProductSpace ℝ V] in
theorem continuous_tr : Continuous (tr : Herm W V → ℝ) := by
  unfold tr
  fun_prop

theorem continuous_cub : Continuous (cub A) := by
  have h1 : Continuous fun X : Herm W V => X.2.2.2.1 := by fun_prop
  have h2 : Continuous fun X : Herm W V => X.2.2.2.2.1 := by fun_prop
  have h3 : Continuous fun X : Herm W V => X.2.2.2.2.2 := by fun_prop
  have h4 : Continuous fun X : Herm W V => ⟪A.mul X.2.2.2.1 X.2.2.2.2.1, X.2.2.2.2.2⟫ :=
    ((A.mul.continuous.comp h1).clm_apply h2).inner (𝕜 := ℝ) h3
  have h5 : Continuous fun X : Herm W V => X.1 * X.2.1 * X.2.2.1 - X.1 * ‖X.2.2.2.2.2‖ ^ 2 -
      X.2.1 * ‖X.2.2.2.2.1‖ ^ 2 - X.2.2.1 * ‖X.2.2.2.1‖ ^ 2 := by fun_prop
  exact h5.add (continuous_const.mul h4)

theorem continuous_size : Continuous fun q : Herm W V × Herm W V => size A q.1 q.2 := by
  have h1 : ∀ f : Herm W V × Herm W V → Herm W V, Continuous f → Continuous fun q => cub A (f q) :=
    fun f hf => (continuous_cub A).comp hf
  have h2 : Continuous fun q : Herm W V × Herm W V => pol A q.2 q.2 q.1 :=
    (((((((h1 _ ((continuous_snd.add continuous_snd).add continuous_fst)).sub
      (h1 _ (continuous_snd.add continuous_snd))).sub
      (h1 _ (continuous_snd.add continuous_fst))).sub
      (h1 _ (continuous_snd.add continuous_fst))).add (h1 _ continuous_snd)).add
      (h1 _ continuous_snd)).add (h1 _ continuous_fst))
  have h3 : Continuous fun q : Herm W V × Herm W V => bil q.2 q.2 :=
    continuous_bil.comp (continuous_snd.prodMk continuous_snd)
  have h4 : Continuous fun q : Herm W V × Herm W V => tr q.2 := continuous_tr.comp continuous_snd
  exact (((continuous_const.mul (continuous_bil.pow 2)).add
    (continuous_const.mul ((continuous_bil.sub h4).pow 2))).sub (continuous_const.mul h2)).sub h3

/-- **A map that moves a point of a compact set into a compact set is bounded.** -/
theorem exists_norm_le [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [Nontrivial V]
    {K L : Set (W × V)} (hK : IsCompact K) (hL : IsCompact L) (Y : Herm W V) :
    ∃ C : ℝ, ∀ h : Herm W V ≃ₗ[ℝ] Herm W V, IsAut A h → ∀ p ∈ K, ∀ r ∈ L,
      h (lift A p) = lift A r → ‖h Y‖ ≤ C := by
  have h1 : Continuous fun q : (W × V) × Herm W V => (lift A q.1, q.2) :=
    ((continuous_lift A).comp continuous_fst).prodMk continuous_snd
  have h2 := (continuous_size A).comp h1
  have hc : Continuous fun q : (W × V) × Herm W V => size A (lift A q.1) q.2 := h2
  obtain ⟨C, hC⟩ := exists_norm_le_of_sq (σ := fun p Z => size A (lift A p) Z) hc
    (fun p _ hZ => size_pos A p hZ) (fun p c Z => size_smul A c (lift A p) Z) hK hL Y
  refine ⟨C, fun h hh p hp r hr hpr => hC p hp r hr (h Y) ?_⟩
  rw [← hpr, size_map hh]

end Bounded

end Herm

end QuaternionicCayleyMERigidity.Lib.Taut.Plane
