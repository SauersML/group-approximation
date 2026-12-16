/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import BltQuestion86.Defs

/-!
# The normalized Hamming distance and stability

Elementary facts on `permDist`; the values of a word depend on the generators in a Lipschitz way;
the regular action of a finite group moves every point; an action that satisfies the equations of a
presentation is a homomorphism from the group.
-/

@[expose] public section

set_option autoImplicit false

namespace BltQuestion86

section Dist

variable {n : ℕ}

theorem permDist_self (σ : Equiv.Perm (Fin n)) : permDist σ σ = 0 := by
  unfold permDist
  rw [Finset.filter_false_of_mem fun x _ h => h rfl, Finset.card_empty, Nat.cast_zero, zero_div]

theorem permDist_comm (σ τ : Equiv.Perm (Fin n)) : permDist σ τ = permDist τ σ := by
  unfold permDist
  congr 3
  exact Finset.filter_congr fun x _ => ne_comm

theorem permDist_nonneg (σ τ : Equiv.Perm (Fin n)) : 0 ≤ permDist σ τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem permDist_triangle (σ τ ρ : Equiv.Perm (Fin n)) :
    permDist σ ρ ≤ permDist σ τ + permDist τ ρ := by
  unfold permDist
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add, Nat.cast_le]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  have h := (Finset.mem_filter.1 hx).2
  by_cases h1 : σ x = τ x
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h2 => h ?_⟩)
    rw [h1, h2]
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)

theorem permDist_mul_left (ρ σ τ : Equiv.Perm (Fin n)) :
    permDist (ρ * σ) (ρ * τ) = permDist σ τ := by
  unfold permDist
  congr 3
  exact Finset.filter_congr fun x _ => not_congr ρ.injective.eq_iff

theorem permDist_mul_right (ρ σ τ : Equiv.Perm (Fin n)) :
    permDist (σ * ρ) (τ * ρ) = permDist σ τ := by
  unfold permDist
  congr 2
  refine Finset.card_equiv ρ fun x => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) Iff.rfl

theorem permDist_mul_le (σ σ' τ τ' : Equiv.Perm (Fin n)) :
    permDist (σ * τ) (σ' * τ') ≤ permDist σ σ' + permDist τ τ' := by
  have h := permDist_triangle (σ * τ) (σ' * τ) (σ' * τ')
  rwa [permDist_mul_right, permDist_mul_left] at h

theorem permDist_inv (σ τ : Equiv.Perm (Fin n)) : permDist σ⁻¹ τ⁻¹ = permDist σ τ := by
  have h := permDist_mul_left σ σ⁻¹ τ⁻¹
  rw [mul_inv_cancel] at h
  have h' := permDist_mul_right τ 1 (σ * τ⁻¹)
  rw [inv_mul_cancel_right, one_mul] at h'
  rw [← h, ← h', permDist_comm]

theorem permDist_conj_one (ρ σ : Equiv.Perm (Fin n)) :
    permDist (ρ * σ * ρ⁻¹) 1 = permDist σ 1 := by
  have h := permDist_mul_right ρ⁻¹ (ρ * σ) ρ
  rw [mul_inv_cancel] at h
  have h' := permDist_mul_left ρ σ 1
  rw [mul_one] at h'
  rw [h, h']

/-- The values of a word depend on the generators in a Lipschitz way, uniformly in `n`. -/
theorem exists_lipschitz {m : ℕ} (w : FreeGroup (Fin m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (σ τ : Fin m → Equiv.Perm (Fin n)),
      permDist (FreeGroup.lift σ w) (FreeGroup.lift τ w) ≤ C * ∑ i, permDist (σ i) (τ i) := by
  have hof : ∀ (i : Fin m) (n : ℕ) (σ τ : Fin m → Equiv.Perm (Fin n)),
      permDist (σ i) (τ i) ≤ 1 * ∑ i, permDist (σ i) (τ i) := fun i n σ τ => by
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => permDist (σ i) (τ i))
      (fun i _ => permDist_nonneg _ _) (Finset.mem_univ i)
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, le_rfl, fun n σ τ => by rw [map_one, map_one, permDist_self, zero_mul]⟩
  | of i =>
    refine ⟨1, zero_le_one, fun n σ τ => ?_⟩
    rw [FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hof i n σ τ
  | inv_of i _ =>
    refine ⟨1, zero_le_one, fun n σ τ => ?_⟩
    rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, permDist_inv]
    exact hof i n σ τ
  | mul x y hx hy =>
    obtain ⟨C, hC, h1⟩ := hx
    obtain ⟨C', hC', h2⟩ := hy
    refine ⟨C + C', add_nonneg hC hC', fun n σ τ => ?_⟩
    rw [map_mul, map_mul, add_mul]
    exact (permDist_mul_le _ _ _ _).trans (add_le_add (h1 n σ τ) (h2 n σ τ))

end Dist

/-- A finite group acts on a set with `n` points such that every element other than `1` moves every
point. -/
theorem exists_regular (S : Type) [Group S] [Finite S] :
    ∃ (n : ℕ) (ρ : S →* Equiv.Perm (Fin n)), ∀ s : S, s ≠ 1 → permDist (ρ s) 1 = 1 := by
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  let ρ : S →* Equiv.Perm (Fin (Nat.card S)) :=
    MonoidHom.mk' (fun s => (e.symm.trans (Equiv.mulLeft s)).trans e) fun s t =>
      Equiv.ext fun x => by
        change e (s * t * e.symm x) = e (s * e.symm (e (t * e.symm x)))
        rw [Equiv.symm_apply_apply, mul_assoc]
  refine ⟨Nat.card S, ρ, fun s hs => ?_⟩
  unfold permDist
  have h0 : ((Nat.card S : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin, div_self h0]
  intro x _ h
  change e (s * e.symm x) = x at h
  have h1 : s * e.symm x = 1 * e.symm x := by
    rw [one_mul]
    exact e.injective (by rw [h, Equiv.apply_symm_apply])
  exact hs (mul_right_cancel h1)

/-- A family of permutations that satisfies all relations of `Γ` comes from a homomorphism. -/
theorem exists_hom {m n : ℕ} {Γ : Type} [Group Γ] (π : FreeGroup (Fin m) →* Γ)
    (hπ : Function.Surjective π) (τ : Fin m → Equiv.Perm (Fin n))
    (hτ : ∀ w, π w = 1 → FreeGroup.lift τ w = 1) :
    ∃ ψ : Γ →* Equiv.Perm (Fin n), ∀ w, ψ (π w) = FreeGroup.lift τ w := by
  choose r hr using hπ
  have key : ∀ w w', π w = π w' → FreeGroup.lift τ w = FreeGroup.lift τ w' := by
    intro w w' h
    have h1 := hτ (w⁻¹ * w') (by rw [map_mul, map_inv, h, inv_mul_cancel])
    rw [map_mul, map_inv] at h1
    exact inv_mul_eq_one.1 h1
  refine ⟨MonoidHom.mk' (fun g => FreeGroup.lift τ (r g)) fun g h => ?_, fun w => key _ _ (hr _)⟩
  rw [← map_mul]
  exact key _ _ (by rw [hr, map_mul, hr, hr])

end BltQuestion86
