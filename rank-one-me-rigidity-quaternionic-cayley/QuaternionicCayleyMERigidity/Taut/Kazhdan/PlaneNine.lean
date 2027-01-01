/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Cayley.OctoLine
public import QuaternionicCayleyMERigidity.Taut.Cayley.Octonion
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# Nine operators and the curvature of the Cayley hyperbolic plane

On the plane `𝕆² = ℝ¹⁶` there are nine symmetric anticommuting involutions `S i`: the map
`(x, y) ↦ (x, -y)` and the maps `(x, y) ↦ (y e*, x e)` for an orthonormal basis of the octonions
(`Cayley.Octo.gen`). Besides these rules they satisfy

  `∑ i, ⟪S i v, v⟫ • S i v = ‖v‖² • v`,

which says that `v` lies on its own Cayley line (`isNine_gen`). `IsNine S` collects the four rules.
Nothing else about the octonions is used for property (T).

The last rule is cubic in `v`. `fierz₃` is the same rule for three vectors. The curvature tensor of
the plane, with values between `-4` and `-1`, is `curv S`. Its traces are in `sum_curv_self`, the
Ricci curvature `-36`, and in `sum_curv_turned`, the trace against one of the nine operators, `-20`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan

/-- Symmetric anticommuting involutions with `∑ i, ⟪S i v, v⟫ • S i v = ‖v‖² • v`. -/
structure IsNine {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : ι → E →ₗ[ℝ] E) : Prop where
  symm : ∀ i v w, ⟪S i v, w⟫ = ⟪v, S i w⟫
  sq : ∀ i v, S i (S i v) = v
  anti : ∀ i j, i ≠ j → ∀ v, S i (S j v) + S j (S i v) = 0
  moment : ∀ v, ∑ i, ⟪S i v, v⟫ • S i v = ‖v‖ ^ 2 • v

/-! ### The octonions -/

section Octonions

open Cayley.Octo

variable {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ Octonion)

theorem sum_gen_some (v : Tangent) :
    ∑ i, ⟪gen b (some i) v, v⟫ • gen b (some i) v =
      (2 : ℝ) • cliff (mul (conj v.fst) v.snd) v := by
  conv_rhs => rw [← b.sum_repr' (mul (conj v.fst) v.snd), map_sum, LinearMap.sum_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_smul, ← inner_self_cliff]
  exact congrArg (fun r : ℝ => r • cliff (b i) v) (real_inner_comm _ _)

theorem moment_gen_of_norm {w : Tangent} (hw : ‖w‖ = 1) :
    ∑ i, ⟪gen b i w, w⟫ • gen b i w = w := by
  have h1 : (1 / 2 : ℝ) • (w + (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • mirror w +
      (2 : ℝ) • cliff (mul (conj w.fst) w.snd) w) = w := lineOp_of_mem hw (mem_cayleyLine w)
  have h2 : ⟪gen b none w, w⟫ • gen b none w =
      (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • mirror w :=
    congrArg (fun r : ℝ => r • mirror w) ((real_inner_comm _ _).trans (inner_self_mirror w))
  rw [Fintype.sum_option, sum_gen_some, h2]
  generalize (⟪w.fst, w.fst⟫ - ⟪w.snd, w.snd⟫) • mirror w = X at h1 ⊢
  generalize (2 : ℝ) • cliff (mul (conj w.fst) w.snd) w = Y at h1 ⊢
  calc X + Y = (2 : ℝ) • ((1 / 2 : ℝ) • (w + X + Y)) - w := by module
    _ = w := by
      rw [h1]
      module

/-- **The nine operators of the Cayley plane.** -/
theorem isNine_gen : IsNine (gen b) where
  symm := inner_gen b
  sq i v := congrArg (fun f : Tangent →ₗ[ℝ] Tangent => f v) (gen_mul_self b i)
  anti _ _ h v := congrArg (fun f : Tangent →ₗ[ℝ] Tangent => f v) (gen_anti b h)
  moment v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h0 := norm_ne_zero_iff.2 hv
      obtain ⟨w, r, hw, rfl⟩ : ∃ (w : Tangent) (r : ℝ), ‖w‖ = 1 ∧ v = r • w := by
        refine ⟨‖v‖⁻¹ • v, ‖v‖, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
        · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      have h1 : ∑ i, ⟪gen b i (r • w), r • w⟫ • gen b i (r • w) =
          r ^ 3 • ∑ i, ⟪gen b i w, w⟫ • gen b i w := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]
        module
      rw [h1, moment_gen_of_norm b hw, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
      module

end Octonions

/-! ### The rule for three vectors -/

namespace IsNine

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : ι → E →ₗ[ℝ] E} (hS : IsNine S)

include hS

theorem inner_swap (i : ι) (v w : E) : ⟪S i w, v⟫ = ⟪S i v, w⟫ := by
  rw [hS.symm, real_inner_comm]

/-- The derivative of the last rule in the direction `u`. -/
theorem fierz (v u : E) : (2 : ℝ) • ∑ i, ⟪S i v, u⟫ • S i v + ∑ i, ⟪S i v, v⟫ • S i u =
    (2 * ⟪v, u⟫) • v + ‖v‖ ^ 2 • u := by
  have h1 : ∀ i, ⟪S i (v + u), v + u⟫ • S i (v + u) - ⟪S i (v - u), v - u⟫ • S i (v - u) -
      (2 : ℝ) • ⟪S i u, u⟫ • S i u =
      (2 : ℝ) • ((2 : ℝ) • ⟪S i v, u⟫ • S i v + ⟪S i v, v⟫ • S i u) := fun i => by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hS.inner_swap i v u]
    module
  have h2 : (2 : ℝ) • ((2 : ℝ) • ∑ i, ⟪S i v, u⟫ • S i v + ∑ i, ⟪S i v, v⟫ • S i u) =
      ‖v + u‖ ^ 2 • (v + u) - ‖v - u‖ ^ 2 • (v - u) - (2 : ℝ) • ‖u‖ ^ 2 • u := by
    rw [← hS.moment (v + u), ← hS.moment (v - u), ← hS.moment u]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := h1 i
    simp only [smul_add] at h3 ⊢
    exact h3.symm
  rw [norm_add_sq_real, norm_sub_sq_real] at h2
  refine smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0) (h2.trans ?_)
  change _ = (2 : ℝ) • ((2 * ⟪v, u⟫) • v + ‖v‖ ^ 2 • u)
  module

/-- **The last rule for three vectors.** -/
theorem fierz₃ (u v w : E) :
    ∑ i, ⟪S i u, w⟫ • S i v + ∑ i, ⟪S i v, w⟫ • S i u + ∑ i, ⟪S i u, v⟫ • S i w =
      ⟪u, w⟫ • v + ⟪v, w⟫ • u + ⟪u, v⟫ • w := by
  have h1 := hS.fierz (u + v) w
  have h2 := hS.fierz u w
  have h3 := hS.fierz v w
  have e1 : ∑ i, ⟪S i (u + v), w⟫ • S i (u + v) = ∑ i, ⟪S i u, w⟫ • S i u +
      (∑ i, ⟪S i u, w⟫ • S i v + ∑ i, ⟪S i v, w⟫ • S i u) + ∑ i, ⟪S i v, w⟫ • S i v := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, inner_add_left]
    module
  have e2 : ∑ i, ⟪S i (u + v), u + v⟫ • S i w = ∑ i, ⟪S i u, u⟫ • S i w +
      (2 : ℝ) • ∑ i, ⟪S i u, v⟫ • S i w + ∑ i, ⟪S i v, v⟫ • S i w := by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hS.inner_swap i u v]
    module
  rw [e1, e2, norm_add_sq_real, inner_add_left] at h1
  generalize ∑ i, ⟪S i u, w⟫ • S i u = A at h1 h2
  generalize ∑ i, ⟪S i v, w⟫ • S i v = B at h1 h3
  generalize ∑ i, ⟪S i u, u⟫ • S i w = C at h1 h2
  generalize ∑ i, ⟪S i v, v⟫ • S i w = D at h1 h3
  generalize ∑ i, ⟪S i u, w⟫ • S i v + ∑ i, ⟪S i v, w⟫ • S i u = P at h1 ⊢
  generalize ∑ i, ⟪S i u, v⟫ • S i w = Q at h1 ⊢
  refine smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  change (2 : ℝ) • (P + Q) = (2 : ℝ) • (⟪u, w⟫ • v + ⟪v, w⟫ • u + ⟪u, v⟫ • w)
  calc (2 : ℝ) • (P + Q)
      = ((2 : ℝ) • (A + P + B) + (C + (2 : ℝ) • Q + D)) - ((2 : ℝ) • A + C) -
          ((2 : ℝ) • B + D) := by module
    _ = (2 : ℝ) • (⟪u, w⟫ • v + ⟪v, w⟫ • u + ⟪u, v⟫ • w) := by
      rw [h1, h2, h3]
      module

end IsNine

/-! ### Curvature -/

section Curvature

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The curvature tensor of the plane: the double bracket of three translations. -/
def curv (S : ι → E →ₗ[ℝ] E) (u v w : E) : E :=
  (3 * ⟪v, w⟫) • u - (3 * ⟪u, w⟫) • v +
    ∑ i, (⟪S i v, w⟫ • S i u - ⟪S i u, w⟫ • S i v)

variable {α : Type*} [Fintype α] (e : OrthonormalBasis α ℝ E)

/-- The trace of the curvature tensor against a symmetric operator. -/
theorem sum_curv (S : ι → E →ₗ[ℝ] E) {R : E →ₗ[ℝ] E} (hR : ∀ v w, ⟪R v, w⟫ = ⟪v, R w⟫) (c : E) :
    ∑ a, curv S (e a) c (R (e a)) = (3 : ℝ) • R c - (3 * ∑ a, ⟪R (e a), e a⟫) • c +
      ∑ i, (S i (R (S i c)) - (∑ a, ⟪S i (e a), R (e a)⟫) • S i c) := by
  have k : ∀ (L : E →ₗ[ℝ] E) (w : E), ∑ a, ⟪w, R (e a)⟫ • L (e a) = L (R w) := fun L w => by
    conv_rhs => rw [← e.sum_repr' (R w), map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, ← hR w (e a), real_inner_comm]
  have h1 : ∑ a, (3 * ⟪c, R (e a)⟫) • e a = (3 : ℝ) • R c := by
    simp only [mul_smul, ← Finset.smul_sum]
    exact congrArg (fun w : E => (3 : ℝ) • w) (k LinearMap.id c)
  have h2 : ∑ a, (3 * ⟪e a, R (e a)⟫) • c = (3 * ∑ a, ⟪R (e a), e a⟫) • c := by
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    simp only [hR]
  have h3 : ∀ i, ∑ a, (⟪S i c, R (e a)⟫ • S i (e a) - ⟪S i (e a), R (e a)⟫ • S i c) =
      S i (R (S i c)) - (∑ a, ⟪S i (e a), R (e a)⟫) • S i c := fun i => by
    rw [Finset.sum_sub_distrib, k (S i) (S i c), ← Finset.sum_smul]
  simp only [curv]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => h3 i]

end Curvature

namespace IsNine

variable {ι E α : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype α]
  {S : ι → E →ₗ[ℝ] E} (hS : IsNine S) (e : OrthonormalBasis α ℝ E)

include hS

/-- The operators have trace 0. -/
theorem sum_inner_self [Nontrivial ι] (i : ι) : ∑ a, ⟪S i (e a), e a⟫ = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have h1 : S j * S i * S j = -S i := LinearMap.ext fun v => by
    change S j (S i (S j v)) = -S i v
    rw [eq_neg_of_add_eq_zero_left (hS.anti i j hj.symm v), map_neg, hS.sq]
  have h2 : LinearMap.trace ℝ E (S j * S i * S j) = LinearMap.trace ℝ E (S i) := by
    have h3 : S j * S j = 1 := LinearMap.ext fun v => hS.sq j v
    rw [LinearMap.trace_mul_comm, ← mul_assoc, h3, one_mul]
  rw [h1, map_neg] at h2
  have h4 := LinearMap.trace_eq_sum_inner (S i) e
  have h5 : LinearMap.trace ℝ E (S i) = 0 := by linarith
  rw [h5] at h4
  exact (Finset.sum_congr rfl fun a _ => real_inner_comm _ _).trans h4.symm

theorem inner_apply_self (i : ι) (v w : E) : ⟪S i v, S i w⟫ = ⟪v, w⟫ := by
  rw [hS.symm, hS.sq]

theorem inner_apply_of_ne {i j : ι} (h : i ≠ j) (v : E) : ⟪S i v, S j v⟫ = 0 := by
  have h1 : ⟪v, S i (S j v) + S j (S i v)⟫ = 0 := by rw [hS.anti i j h v, inner_zero_right]
  rw [inner_add_right, ← hS.symm i v (S j v), ← hS.symm j v (S i v),
    real_inner_comm (S i v) (S j v)] at h1
  linarith

/-- The Ricci curvature. -/
theorem sum_curv_self [Nontrivial ι] (c : E) :
    ∑ a, curv S (e a) c ((LinearMap.id : E →ₗ[ℝ] E) (e a)) =
      -((3 * Fintype.card α - 3 - Fintype.card ι : ℝ) • (LinearMap.id : E →ₗ[ℝ] E) c) := by
  have h1 : ∑ a, ⟪(LinearMap.id : E →ₗ[ℝ] E) (e a), e a⟫ = Fintype.card α := by
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h2 : ∀ i, S i ((LinearMap.id : E →ₗ[ℝ] E) (S i c)) -
      (∑ a, ⟪S i (e a), (LinearMap.id : E →ₗ[ℝ] E) (e a)⟫) • S i c = c := fun i => by
    simp only [LinearMap.id_apply]
    rw [hS.sq, hS.sum_inner_self e i, zero_smul, sub_zero]
  rw [sum_curv e S (R := LinearMap.id) (fun _ _ => rfl) c, h1,
    Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.id_apply]
  module

/-- The trace of the curvature tensor against one of the operators. -/
theorem sum_curv_turned [Nontrivial ι] (i : ι) (c : E) : ∑ a, curv S (e a) c (S i (e a)) =
    -((Fintype.card α + Fintype.card ι - 5 : ℝ) • S i c) := by
  classical
  have h1 : ∀ j, S j (S i (S j c)) - (∑ a, ⟪S j (e a), S i (e a)⟫) • S j c =
      -S i c + if j = i then (2 - Fintype.card α : ℝ) • S i c else 0 := fun j => by
    split_ifs with h
    · have h2 : ∑ a, ⟪S i (e a), S i (e a)⟫ = Fintype.card α := by
        simp only [hS.inner_apply_self, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [h, h2, hS.sq]
      module
    · have h2 : ∑ a, ⟪S j (e a), S i (e a)⟫ = 0 :=
        Finset.sum_eq_zero fun a _ => hS.inner_apply_of_ne h (e a)
      rw [h2, eq_neg_of_add_eq_zero_left (hS.anti i j (Ne.symm h) c), map_neg, hS.sq, zero_smul,
        sub_zero, add_zero]
  rw [sum_curv e S (hS.symm i) c, hS.sum_inner_self e i, Finset.sum_congr rfl fun j _ => h1 j,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_ite_eq' Finset.univ i,
    if_pos (Finset.mem_univ i), ← Nat.cast_smul_eq_nsmul ℝ]
  module

end IsNine

end QuaternionicCayleyMERigidity.Lib.Taut.Kazhdan
