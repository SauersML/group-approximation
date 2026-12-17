/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import LochNessFiniteQuotients.SurfaceGroup.EvenWords

/-!
# The group of even words is free

Suppose that one letter `o` is an involution. Suppose also that there are at least two other letters
and that some point lies outside all regions. Then the elements `g o * g i`, for the other letters
`i`, are a basis of the group of even words. They play ping-pong with the regions `H i`, `i ≠ o`,
and the images of these regions under `g o`, which lie in `H o`.
-/

@[expose] public section

set_option autoImplicit false

namespace LochNessFiniteQuotients.PingPong

open Pointwise

universe u

variable {G ι : Type u} {X : Type*} [Group G] [MulAction G X] (L : Letters G X ι) (o : ι)

/-- The basis. -/
def pair (i : {i : ι // i ≠ o}) : G := L.g o * L.g i

variable {L o}

theorem lift_pair_injective (ho : L.inv o = o) [Nontrivial {i : ι // i ≠ o}] {x : X}
    (hx : ∀ i, x ∉ L.H i) : Function.Injective (FreeGroup.lift (pair L o)) := by
  have hne : ∀ i : {i : ι // i ≠ o}, L.inv i ≠ o := fun i h => i.2 (by rw [← L.inv_inv i, h, ho])
  have into : ∀ (i : {i : ι // i ≠ o}) (y : X), y ∈ L.H i → L.g o • y ∈ L.H o := fun i y hy =>
    L.maps o y fun h => i.2 ((L.disj _ _ _ hy h).trans ho)
  refine FreeGroup.injective_lift_of_ping_pong (pair L o) (fun i => L.g o • L.H i)
    (fun i => L.H (L.inv i)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact ⟨L.g o • L.g i • x, Set.smul_mem_smul_set (L.maps i x (hx _))⟩
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    have e' : y' = y := smul_left_cancel (L.g o) e
    rw [e'] at hy'
    exact hij (Subtype.ext (L.disj _ _ _ hy hy'))
  · intro i j hij
    refine Set.disjoint_left.2 fun y hy hy' => hij (Subtype.ext ?_)
    rw [← L.inv_inv i, L.disj _ _ _ hy hy', L.inv_inv]
  · intro i j
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact hne j (L.disj _ _ _ hy' (into i y hy))
  · rintro i _ ⟨y, hy, rfl⟩
    change (L.g o * L.g i) • y ∈ L.g o • L.H i
    rw [mul_smul]
    exact Set.smul_mem_smul_set (L.maps i y hy)
  · rintro i _ ⟨y, hy, rfl⟩
    change (L.g o * L.g i)⁻¹ • y ∈ L.H (L.inv i)
    rw [mul_inv_rev, mul_smul, ← L.g_inv i]
    refine L.maps _ _ fun h => hy ?_
    rw [L.inv_inv] at h
    exact ⟨(L.g o)⁻¹ • y, h, smul_inv_smul _ _⟩

theorem pair_mem (i : {i : ι // i ≠ o}) : pair L o i ∈ evenGroup L :=
  ⟨1, (word_letter L o).mul (word_letter L i)⟩

theorem range_lift_pair (ho : L.inv o = o) :
    (FreeGroup.lift (pair L o)).range = evenGroup L := by
  apply le_antisymm
  · let f : FreeGroup {i : ι // i ≠ o} →* evenGroup L :=
      FreeGroup.lift fun i => ⟨pair L o i, pair_mem i⟩
    have e : FreeGroup.lift (pair L o) = (evenGroup L).subtype.comp f := by
      ext i
      simp [f]
    rintro _ ⟨w, rfl⟩
    rw [e]
    exact (f w).2
  · have hoo : L.g o * L.g o = 1 := by
      have h := L.g_inv o
      rw [ho] at h
      exact mul_eq_one_iff_eq_inv.2 h
    have h1 : ∀ i, L.g o * L.g i ∈ (FreeGroup.lift (pair L o)).range := by
      intro i
      by_cases h : i = o
      · rw [h, hoo]
        exact Subgroup.one_mem _
      · exact ⟨FreeGroup.of ⟨i, h⟩, by simp [pair]⟩
    have h2 : ∀ i, L.g i * L.g o ∈ (FreeGroup.lift (pair L o)).range := by
      intro i
      have h := Subgroup.inv_mem _ (h1 (L.inv i))
      have e : (L.g o)⁻¹ = L.g o := by rw [← L.g_inv, ho]
      rwa [mul_inv_rev, ← L.g_inv, L.inv_inv, e] at h
    have h3 : ∀ n γ, Word L (n + n) γ → γ ∈ (FreeGroup.lift (pair L o)).range := by
      intro n
      induction n with
      | zero =>
        intro γ h
        have h' : Word L 0 γ := h
        cases h'
        exact Subgroup.one_mem _
      | succ n ih =>
        intro γ h
        rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega] at h
        cases h with
        | cons i _ δ h =>
          cases h with
          | cons j _ δ' h =>
            have e : L.g i * (L.g j * δ') = L.g i * L.g o * (L.g o * L.g j) * δ' := by
              rw [mul_assoc (L.g i), ← mul_assoc (L.g o) (L.g o), hoo, one_mul, mul_assoc]
            rw [e]
            exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (h2 i) (h1 j)) (ih δ' h)
    rintro γ ⟨n, h⟩
    exact h3 n γ h

/-- The group of even words is free. -/
theorem isFreeGroup_evenGroup (ho : L.inv o = o) [Nontrivial {i : ι // i ≠ o}] {x : X}
    (hx : ∀ i, x ∉ L.H i) : IsFreeGroup (evenGroup L) :=
  IsFreeGroup.ofMulEquiv
    ((MonoidHom.ofInjective (lift_pair_injective ho hx)).trans
      (MulEquiv.subgroupCongr (range_lift_pair ho)))

end LochNessFiniteQuotients.PingPong
