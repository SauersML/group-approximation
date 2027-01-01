/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Cayley.Average

set_option autoImplicit false

/-!
# Cayley lines

The Cayley line of a vector `v` of `𝕆²` contains `v` and has real dimension 8. The product of the
octonions is not associative, and so for `v = (a, b)` the line is the set of the `(c, c (a⁻¹ b))`
and not of the `(c a, c b)`.
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace

namespace QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo

/-- `c ↦ (c, c m)`. -/
noncomputable def graph (m : Octonion) : Octonion →ₗ[ℝ] Tangent where
  toFun c := WithLp.toLp 2 (c, mul c m)
  map_add' c d := text rfl (mul_add_left c d m)
  map_smul' r c := text rfl (mul_smul_left r c m)

/-- `c ↦ (0, c)`. -/
noncomputable def vertical : Octonion →ₗ[ℝ] Tangent where
  toFun c := WithLp.toLp 2 (0, c)
  map_add' _ _ := text (add_zero 0).symm rfl
  map_smul' r _ := text (smul_zero r).symm rfl

theorem graph_injective (m : Octonion) : Function.Injective (graph m) :=
  fun _ _ h => congrArg (fun x : Tangent => x.fst) h

theorem vertical_injective : Function.Injective vertical :=
  fun _ _ h => congrArg (fun x : Tangent => x.snd) h

theorem cayleyLine_of_fst_ne_zero {v : Tangent} (h : v.fst ≠ 0) :
    cayleyLine v = LinearMap.range (graph (mul (inv v.fst) v.snd)) := by
  have h1 : {x : Tangent | ∃ c : Octonion,
      x = WithLp.toLp 2 (c, mul c (mul (inv v.fst) v.snd))} =
      (LinearMap.range (graph (mul (inv v.fst) v.snd)) : Set Tangent) :=
    Set.ext fun x => ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  rw [cayleyLine, if_neg h, h1, Submodule.span_eq]

theorem cayleyLine_of_fst_eq_zero {v : Tangent} (h : v.fst = 0) :
    cayleyLine v = LinearMap.range vertical := by
  have h1 : {x : Tangent | ∃ c : Octonion, x = WithLp.toLp 2 (0, c)} =
      (LinearMap.range vertical : Set Tangent) :=
    Set.ext fun x => ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  rw [cayleyLine, if_pos h, h1, Submodule.span_eq]

/-- A Cayley line has real dimension 8. -/
theorem finrank_cayleyLine (v : Tangent) : Module.finrank ℝ (cayleyLine v) = 8 := by
  rcases eq_or_ne v.fst 0 with h | h
  · rw [cayleyLine_of_fst_eq_zero h, LinearMap.finrank_range_of_inj vertical_injective,
      finrank_octonion]
  · rw [cayleyLine_of_fst_ne_zero h, LinearMap.finrank_range_of_inj (graph_injective _),
      finrank_octonion]

/-- A vector lies on its Cayley line. -/
theorem mem_cayleyLine (v : Tangent) : v ∈ cayleyLine v := by
  rcases eq_or_ne v.fst 0 with h | h
  · rw [cayleyLine_of_fst_eq_zero h]
    exact ⟨v.snd, text h.symm rfl⟩
  · rw [cayleyLine_of_fst_ne_zero h]
    refine ⟨v.fst, text rfl ?_⟩
    change mul v.fst (mul (inv v.fst) v.snd) = v.snd
    rw [mul_slope, mul_mul_conj_left, smul_smul, inv_mul_cancel₀ (inner_self_ne_zero.2 h), one_smul]

/-- The product of the octonions is not associative. -/
theorem exists_mul_mul_ne : ∃ x y z : Octonion, mul (mul x y) z ≠ mul x (mul y z) := by
  refine ⟨WithLp.toLp 2 (⟨0, 1, 0, 0⟩, 0), WithLp.toLp 2 (⟨0, 0, 1, 0⟩, 0), WithLp.toLp 2 (0, 1),
    fun h => ?_⟩
  have h1 := congrArg (fun x : Octonion => x.snd.imK) h
  norm_num [mul] at h1

end QuaternionicCayleyMERigidity.Lib.Taut.Cayley.Octo
