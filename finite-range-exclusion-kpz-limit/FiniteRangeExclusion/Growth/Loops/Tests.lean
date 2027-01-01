/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.WindowForm
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Tests of the definitions

* `exclusion_single_one`: the exclusion process with jumps by one to the right at rate one is the
  process of heights in which every local minimum rises by two at rate one.
* `exclusion_single_neg_one`: with jumps to the left, every local maximum falls by two at rate one.
* `exclusion_indicator`: `rate` is the rate of `exclusion`, seen on the indicator of one height function.
* `rate_nonneg`: the exclusion process with law `p`, run at drift one, has nonnegative rates.
* `symmIrreducible_iff`: the symmetrised law of `p` is irreducible exactly if the numbers `v` with
  `p v ≠ 0` generate the group of the integers.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

section Heights

variable {N : ℕ}

theorem hop_one (i : ZMod N) (h : ZMod N → ℤ) :
    hop i 1 h = Function.update h (i + 1) (h (i + 1) + 2) := by
  funext j
  have h1 : (∃ k ∈ range (1 : ℤ).toNat, j = i + 1 + (k : ZMod N)) ↔ j = i + 1 := by
    constructor
    · rintro ⟨k, hk, hj⟩
      have hk' : k < 1 := mem_range.1 hk
      have hk0 : k = 0 := by omega
      rw [hj, hk0, Nat.cast_zero, add_zero]
    · intro hj
      exact ⟨0, mem_range.2 Nat.one_pos, by rw [Nat.cast_zero, add_zero, hj]⟩
  have h2 : ¬ ∃ k ∈ range (-(1 : ℤ)).toNat, j = i - (k : ZMod N) := by
    rintro ⟨k, hk, -⟩
    have hk' : k < 0 := mem_range.1 hk
    omega
  rw [hop_apply, if_congr h1 rfl rfl, if_neg h2, sub_zero, Function.update_apply]
  by_cases hj : j = i + 1
  · rw [if_pos hj, if_pos hj, hj]
  · rw [if_neg hj, if_neg hj, add_zero]

theorem hop_neg_one (i : ZMod N) (h : ZMod N → ℤ) :
    hop i (-1) h = Function.update h i (h i - 2) := by
  funext j
  have h1 : ¬ ∃ k ∈ range (-1 : ℤ).toNat, j = i + 1 + (k : ZMod N) := by
    rintro ⟨k, hk, -⟩
    have hk' : k < 0 := mem_range.1 hk
    omega
  have h2 : (∃ k ∈ range (-(-1 : ℤ)).toNat, j = i - (k : ZMod N)) ↔ j = i := by
    constructor
    · rintro ⟨k, hk, hj⟩
      have hk' : k < 1 := mem_range.1 hk
      have hk0 : k = 0 := by omega
      rw [hj, hk0, Nat.cast_zero, sub_zero]
    · intro hj
      exact ⟨0, mem_range.2 Nat.one_pos, by rw [Nat.cast_zero, sub_zero, hj]⟩
  rw [hop_apply, if_neg h1, if_congr h2 rfl rfl, add_zero, Function.update_apply]
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj, hj]
  · rw [if_neg hj, if_neg hj, sub_zero]

variable [NeZero N] {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem exclusion_single_one (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    exclusion (Finsupp.single 1 1) F h =
      ∑ y, if h (y - 1) = h y + 1 ∧ h (y + 1) = h y + 1 then
        F (Function.update h y (h y + 2)) - F h else 0 := by
  rw [exclusion_eq, Finsupp.linearCombination_single, one_smul]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun i ↦ ?_
  change (if Down h i ∧ Up h (i + ((1 : ℤ) : ZMod N)) then F (hop i 1 h) - F h else 0) =
    if h (i + 1 - 1) = h (i + 1) + 1 ∧ h (i + 1 + 1) = h (i + 1) + 1 then
      F (Function.update h (i + 1) (h (i + 1) + 2)) - F h else 0
  rw [hop_one, Int.cast_one, add_sub_cancel_right]
  refine if_congr (and_congr_left fun _ ↦ ?_) rfl rfl
  constructor <;> intro e
  · have e' : h (i + 1) = h i - 1 := e
    omega
  · change h (i + 1) = h i - 1
    omega

theorem exclusion_single_neg_one (F : (ZMod N → ℤ) → E) (h : ZMod N → ℤ) :
    exclusion (Finsupp.single (-1) 1) F h =
      ∑ y, if h (y - 1) = h y - 1 ∧ h (y + 1) = h y - 1 then
        F (Function.update h y (h y - 2)) - F h else 0 := by
  rw [exclusion_eq, Finsupp.linearCombination_single, one_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  change (if Down h i ∧ Up h (i + ((-1 : ℤ) : ZMod N)) then F (hop i (-1) h) - F h else 0) = _
  have e : i + ((-1 : ℤ) : ZMod N) = i - 1 := by
    push_cast
    ring
  rw [hop_neg_one, e]
  refine if_congr ?_ rfl rfl
  have e1 : h (i - 1 + 1) = h i := by rw [sub_add_cancel]
  constructor
  · rintro ⟨a, b⟩
    have a' : h (i + 1) = h i - 1 := a
    have b' : h (i - 1 + 1) = h (i - 1) + 1 := b
    exact ⟨by omega, a'⟩
  · rintro ⟨a, b⟩
    refine ⟨b, ?_⟩
    change h (i - 1 + 1) = h (i - 1) + 1
    omega

theorem exclusion_indicator (q : ℤ →₀ ℝ) {h h' : ZMod N → ℤ} (hne : h ≠ h') :
    exclusion q (fun k ↦ if k = h' then (1 : ℝ) else 0) h = rate q h h' := by
  have h0 : ∀ (i : ZMod N) (v : ℤ),
      q v • jump i v (fun k ↦ if k = h' then (1 : ℝ) else 0) h =
        if Down h i ∧ Up h (i + (v : ZMod N)) ∧ hop i v h = h' then q v else 0 := by
    intro i v
    change q v • (if Down h i ∧ Up h (i + (v : ZMod N)) then
      (if hop i v h = h' then (1 : ℝ) else 0) - (if h = h' then (1 : ℝ) else 0) else 0) = _
    rw [if_neg hne, sub_zero, smul_eq_mul]
    by_cases a : Down h i ∧ Up h (i + (v : ZMod N))
    · rw [if_pos a]
      by_cases b : hop i v h = h'
      · rw [if_pos b, if_pos ⟨a.1, a.2, b⟩, mul_one]
      · rw [if_neg b, if_neg fun c ↦ b c.2.2, mul_zero]
    · rw [if_neg a, if_neg fun c ↦ a ⟨c.1, c.2.1⟩, mul_zero]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun v _ ↦ h0 i v

theorem rate_nonneg {p : ℤ →₀ ℝ} (hp : ∀ v, 0 ≤ p v) (hd : 0 < drift p) (h h' : ZMod N → ℤ) :
    0 ≤ rate ((drift p)⁻¹ • p) h h' := by
  have h0 : ∀ (i : ZMod N) (v : ℤ),
      0 ≤ if Down h i ∧ Up h (i + (v : ZMod N)) ∧ hop i v h = h' then ((drift p)⁻¹ • p) v else 0 := by
    intro i v
    split_ifs
    · rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hd.le) (hp v)
    · exact le_rfl
  exact sum_nonneg fun i _ ↦ sum_nonneg fun v _ ↦ h0 i v

end Heights

theorem symmIrreducible_iff (p : ℤ →₀ ℝ) (hp : ∀ v, 0 ≤ p v) :
    SymmIrreducible p ↔ AddSubgroup.closure {v : ℤ | p v ≠ 0} = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro b _
    have key : ∀ c : ℤ, Relation.ReflTransGen (fun a b ↦ 0 < p (b - a) + p (a - b)) 0 c →
        c ∈ AddSubgroup.closure {v : ℤ | p v ≠ 0} := by
      intro c hc
      induction hc with
      | refl => exact zero_mem _
      | @tail x y _hx hxy' ih =>
        have hxy : 0 < p (y - x) + p (x - y) := hxy'
        by_cases h1 : p (y - x) = 0
        · have h2 : p (x - y) ≠ 0 := by
            intro h3
            rw [h1, h3, add_zero] at hxy
            exact lt_irrefl _ hxy
          have h4 := sub_mem ih (AddSubgroup.subset_closure (k := {v : ℤ | p v ≠ 0}) h2)
          rwa [sub_sub_cancel] at h4
        · have h4 := add_mem ih (AddSubgroup.subset_closure (k := {v : ℤ | p v ≠ 0}) h1)
          rwa [add_sub_cancel] at h4
    exact key b (h 0 b)
  · intro h a b
    have key : ∀ v ∈ AddSubgroup.closure {v : ℤ | p v ≠ 0}, ∀ a : ℤ,
        Relation.ReflTransGen (fun a b ↦ 0 < p (b - a) + p (a - b)) a (a + v) ∧
          Relation.ReflTransGen (fun a b ↦ 0 < p (b - a) + p (a - b)) (a + v) a := by
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        intro a
        have hx' : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
        constructor
        · refine Relation.ReflTransGen.single ?_
          rw [add_sub_cancel_left]
          exact add_pos_of_pos_of_nonneg hx' (hp _)
        · refine Relation.ReflTransGen.single ?_
          rw [add_sub_cancel_left]
          exact add_pos_of_nonneg_of_pos (hp _) hx'
      | zero =>
        intro a
        rw [add_zero]
        exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | add x y _ _ ihx ihy =>
        intro a
        rw [← add_assoc]
        exact ⟨(ihx a).1.trans (ihy (a + x)).1, (ihy (a + x)).2.trans (ihx a).2⟩
      | neg x _ ih =>
        intro a
        have h1 := ih (a + -x)
        rw [neg_add_cancel_right] at h1
        exact ⟨h1.2, h1.1⟩
    have h0 : b - a ∈ AddSubgroup.closure {v : ℤ | p v ≠ 0} := by
      rw [h]
      exact AddSubgroup.mem_top _
    have h1 := (key (b - a) h0 a).1
    rwa [add_sub_cancel] at h1

end FiniteRangeExclusion.Growth.Loops
