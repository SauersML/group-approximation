import GroupApproximation.LochNess.Projections
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Basic

/-!
# Counting a pattern modulo 2

A pattern is a line `B` with two possible projections `σ` and `τ` on it. A line `W` carries the
pattern on the way from `X` to `Y`, if some element of the group moves `B` to `W` and the pair
`σ, τ` to the two projections of `X` and `Y`, in one of the two orders. `parityOf` counts these
lines modulo 2. It is additive, up to the bad lines of a triangle.

**What this is.** This file belongs to the algebraic half of the index two theorem for the mapping
class group of the Loch Ness monster surface. It is about abstract groups and is not yet a proof
about the surface. The four geometric inputs are assumptions of the final theorem
`exists_index_two_quotient` in `Descent.lean`: the projections with their axioms, the lines with the
elements that move along them, the infinite products over disjoint rings, and the kernel of the map
that forgets the point.
-/

namespace GroupApproximation.LochNess

section Hit

variable (H : Type*) {Ω S : Type*} [Group H] [MulAction H Ω] [MulAction H S]

/-- The line `W` with the two places `s`, `t` is a copy of the line `B` with `σ`, `τ`. -/
def Hit (B : Ω) (σ τ : S) (W : Ω) (s t : S) : Prop :=
  ∃ g : H, W = g • B ∧ (s = g • σ ∧ t = g • τ ∨ s = g • τ ∧ t = g • σ)

variable {H} {B : Ω} {σ τ : S} {W : Ω} {s t : S}

theorem Hit.comm (h : Hit H B σ τ W s t) : Hit H B σ τ W t s := by
  obtain ⟨g, hW, h⟩ := h
  exact ⟨g, hW, h.symm.imp And.symm And.symm⟩

theorem Hit.smul (h : Hit H B σ τ W s t) (k : H) : Hit H B σ τ (k • W) (k • s) (k • t) := by
  obtain ⟨g, hW, h⟩ := h
  refine ⟨k * g, by rw [mul_smul, ← hW], ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [mul_smul, ← h1], by rw [mul_smul, ← h2]⟩
  · exact Or.inr ⟨by rw [mul_smul, ← h1], by rw [mul_smul, ← h2]⟩

variable (H) in
open Classical in
/-- `1` if `W` with `s`, `t` is a copy of the pattern, and `0` otherwise. -/
noncomputable def bit (B : Ω) (σ τ : S) (W : Ω) (s t : S) : ZMod 2 :=
  if Hit H B σ τ W s t then 1 else 0

theorem bit_of_hit (h : Hit H B σ τ W s t) : bit H B σ τ W s t = 1 := by
  unfold bit
  exact if_pos h

theorem bit_of_not (h : ¬ Hit H B σ τ W s t) : bit H B σ τ W s t = 0 := by
  unfold bit
  exact if_neg h

variable (H B σ τ W s t) in
theorem bit_comm : bit H B σ τ W s t = bit H B σ τ W t s := by
  by_cases h : Hit H B σ τ W s t
  · rw [bit_of_hit h, bit_of_hit h.comm]
  · rw [bit_of_not h, bit_of_not fun h' => h h'.comm]

variable (B σ τ W s t) in
theorem bit_smul (k : H) : bit H B σ τ (k • W) (k • s) (k • t) = bit H B σ τ W s t := by
  by_cases h : Hit H B σ τ W s t
  · rw [bit_of_hit h, bit_of_hit (h.smul k)]
  · rw [bit_of_not h, bit_of_not]
    intro h'
    have h2 := h'.smul k⁻¹
    rw [inv_smul_smul, inv_smul_smul, inv_smul_smul] at h2
    exact h h2

end Hit

namespace ProjectionSystem

variable {H Ω S : Type*} [Group H] [MulAction H Ω] [MulAction H S]
  (P : ProjectionSystem H Ω S)

theorem dist_of_hit {B : Ω} {σ τ : S} {W : Ω} {s t : S} (h : Hit H B σ τ W s t) :
    P.dist s t = P.dist σ τ := by
  obtain ⟨g, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [h1, h2, P.dist_smul]
  · rw [h1, h2, P.dist_smul, P.dist_comm]

/-- The number modulo 2 of copies of the pattern `B, σ, τ` on the way from `X` to `Y`. The sum also
runs over `W = X` and `W = Y`, and it is `0` by definition if infinitely many terms are not `0`.
Both are excluded by the assumptions of `finite_bit`. -/
noncomputable def parityOf (B : Ω) (σ τ : S) (X Y : Ω) : ZMod 2 :=
  ∑ᶠ W, bit H B σ τ W (P.proj W X) (P.proj W Y)

theorem parityOf_smul (B : Ω) (σ τ : S) (g : H) (X Y : Ω) :
    P.parityOf B σ τ (g • X) (g • Y) = P.parityOf B σ τ X Y := by
  unfold parityOf
  refine (finsum_comp_equiv (MulAction.toPerm g)
    (f := fun W => bit H B σ τ W (P.proj W (g • X)) (P.proj W (g • Y)))).symm.trans ?_
  refine finsum_congr fun W => ?_
  change bit H B σ τ (g • W) (P.proj (g • W) (g • X)) (P.proj (g • W) (g • Y)) = _
  rw [P.proj_smul, P.proj_smul, bit_smul]

variable {B : Ω} {σ τ : S} {X Y Z : Ω}

/-- Only finitely many lines carry the pattern. -/
theorem finite_bit (hL : P.bound < P.dist σ τ) (hX : ∀ g : H, g • B ≠ X)
    (hY : ∀ g : H, g • B ≠ Y) :
    Function.HasFiniteSupport fun W => bit H B σ τ W (P.proj W X) (P.proj W Y) := by
  change (Function.support _).Finite
  refine (P.finite_far X Y).subset fun W hW => ?_
  have h : Hit H B σ τ W (P.proj W X) (P.proj W Y) := by
    by_contra h
    exact Function.mem_support.1 hW (bit_of_not h)
  have hd := P.dist_of_hit h
  obtain ⟨g, hg, -⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hg]
    exact hX g
  · rw [hg]
    exact hY g
  · rw [hd]
    exact hL

/-- The count is additive in a triangle, if no copy of `B` is bad for it. -/
theorem parityOf_add (hL : 2 * P.bound < P.dist σ τ) (h0 : 0 ≤ P.bound)
    (hX : ∀ g : H, g • B ≠ X) (hY : ∀ g : H, g • B ≠ Y) (hZ : ∀ g : H, g • B ≠ Z)
    (hbad : ∀ g : H, ¬ P.Bad X Y Z (g • B)) :
    P.parityOf B σ τ X Z = P.parityOf B σ τ X Y + P.parityOf B σ τ Y Z := by
  have hL' : P.bound < P.dist σ τ := by linarith
  unfold parityOf
  rw [← finsum_add_distrib (P.finite_bit hL' hX hY) (P.finite_bit hL' hY hZ)]
  refine finsum_congr fun W => ?_
  change bit H B σ τ W (P.proj W X) (P.proj W Z) =
    bit H B σ τ W (P.proj W X) (P.proj W Y) + bit H B σ τ W (P.proj W Y) (P.proj W Z)
  have hself : ∀ V, (∀ g : H, g • B ≠ V) → bit H B σ τ W (P.proj W V) (P.proj W V) = 0 := by
    intro V hV
    refine bit_of_not fun h => ?_
    have hd := P.dist_of_hit h
    obtain ⟨g, hg, -⟩ := h
    have hWV : W ≠ V := by
      rw [hg]
      exact hV g
    have h1 := P.dist_self_le W V hWV
    linarith
  by_cases hxy : P.proj W X = P.proj W Y
  · rw [hxy, hself Y hY, zero_add]
  by_cases hyz : P.proj W Y = P.proj W Z
  · rw [← hyz, hself Y hY, add_zero]
  by_cases hxz : P.proj W X = P.proj W Z
  · rw [← hxz, hself X hX, bit_comm H B σ τ W (P.proj W Y) (P.proj W X),
      CharTwo.add_self_eq_zero]
  have hnone : ∀ s t, (2 * P.bound < P.dist s t → 2 * P.bound < P.far W X Y ∨
      2 * P.bound < P.far W Y Z ∨ 2 * P.bound < P.far W X Z) → bit H B σ τ W s t = 0 := by
    intro s t hst
    refine bit_of_not fun h => ?_
    have hd := P.dist_of_hit h
    obtain ⟨g, hg, -⟩ := h
    have hf := hst (by rw [hd]; exact hL)
    refine hbad g ?_
    have h1 := hX g
    have h2 := hY g
    have h3 := hZ g
    rw [← hg] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3, hxy, hyz, hxz, hf⟩
  rw [hnone (P.proj W X) (P.proj W Z) fun h => Or.inr (Or.inr h),
    hnone (P.proj W X) (P.proj W Y) fun h => Or.inl h,
    hnone (P.proj W Y) (P.proj W Z) fun h => Or.inr (Or.inl h), add_zero]

end ProjectionSystem

end GroupApproximation.LochNess
