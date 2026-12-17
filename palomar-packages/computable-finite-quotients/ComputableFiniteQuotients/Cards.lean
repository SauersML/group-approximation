/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ComputableFiniteQuotients.Marking
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cards on a circle

Put three cards at each of `n` places on a circle.  Three permutations of the `3 n` cards:

* `flipAt 0` exchanges two of the three cards at place `0`;
* `step` turns the whole circle by one place;
* `rot (mark k)` turns the three cards at place `k`.

Conjugating the first by the `t`-th power of the second gives the exchange at place `t` modulo `n`
(`turn_flipAt`).  The turn at place `k` commutes with the exchange at place `i` exactly if `i ≠ k`
(`commute_rot_flipAt_iff`).  The permutations that turn the cards at every place, by any amounts,
form an abelian group `turns`, and all three permutations normalise it.

So for the list of `exists_marking` the choice given by these three permutations is a shadow exactly
if no `t` in `T` is `k` modulo `n` (`isShadow_cards_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace ComputableFiniteQuotients
namespace FiniteShadows
namespace Cards

variable {n : ℕ}

/-- The place `t` modulo `n`. -/
def place (n : ℕ) [NeZero n] (t : ℕ) : Fin n := ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩

/-- Exchange two of the three cards at place `i`. -/
def flipAt (i : Fin n) : Equiv.Perm (Fin n × Fin 3) :=
  Function.Involutive.toPerm (fun p ↦ (p.1, if p.1 = i then -p.2 else p.2)) (by
    rintro ⟨x, a⟩
    by_cases h : x = i <;> simp [h])

/-- Turn the circle by one place. -/
def step (n : ℕ) [NeZero n] : Equiv.Perm (Fin n × Fin 3) :=
  (Equiv.addRight (1 : Fin n)).prodCongr (Equiv.refl (Fin 3))

/-- Turn the three cards at every place `x` by the amount `v x`. -/
def rot (v : Fin n → Fin 3) : Equiv.Perm (Fin n × Fin 3) where
  toFun p := (p.1, p.2 + v p.1)
  invFun p := (p.1, p.2 - v p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 (v p.1))
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 (v p.1))

/-- The amount one at place `k`, and zero elsewhere. -/
def mark (k : Fin n) : Fin n → Fin 3 := fun x ↦ if x = k then 1 else 0

theorem mark_apply (k x : Fin n) : mark k x = if x = k then 1 else 0 := rfl

theorem flipAt_apply (i : Fin n) (p : Fin n × Fin 3) :
    flipAt i p = (p.1, if p.1 = i then -p.2 else p.2) := rfl

theorem step_apply [NeZero n] (p : Fin n × Fin 3) : step n p = (p.1 + 1, p.2) := rfl

theorem rot_apply (v : Fin n → Fin 3) (p : Fin n × Fin 3) : rot v p = (p.1, p.2 + v p.1) := rfl

/-! ## The exchange at place `t` -/

variable [NeZero n]

theorem val_zero : ((0 : Fin n) : ℕ) = 0 := Nat.zero_mod n

theorem place_zero : place n 0 = 0 := Fin.ext ((Nat.zero_mod n).trans val_zero.symm)

theorem place_succ (t : ℕ) : place n (t + 1) = place n t + 1 := by
  refine Fin.ext ?_
  rw [Fin.val_add, Fin.val_one']
  exact Nat.add_mod t 1 n

theorem step_pow_apply (t : ℕ) (p : Fin n × Fin 3) :
    (step n ^ t) p = (p.1 + place n t, p.2) := by
  induction t with
  | zero => rw [pow_zero, place_zero, add_zero, Equiv.Perm.one_apply]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, place_succ]
    change (p.1 + place n t + 1, p.2) = (p.1 + (place n t + 1), p.2)
    rw [add_assoc]

theorem turn_flipAt (t : ℕ) : turn (flipAt (0 : Fin n)) (step n) t = flipAt (place n t) := by
  rw [turn, mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun p ↦ ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, step_pow_apply, step_pow_apply, flipAt_apply,
    flipAt_apply]
  refine Prod.ext rfl ?_
  by_cases h : p.1 = 0
  · have h' : p.1 + place n t = place n t := by rw [h, zero_add]
    simp only [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ p.1 + place n t = place n t := fun e ↦
      h (add_right_cancel (e.trans (zero_add (place n t)).symm))
    simp only [ite_eq_right h, ite_eq_right h']

omit [NeZero n] in
/-- The turn at place `k` commutes with the exchange at place `i` exactly if the places
are different. -/
theorem commute_rot_flipAt_iff (k i : Fin n) :
    Commute (rot (mark k)) (flipAt i) ↔ i ≠ k := by
  constructor
  · intro h hik
    rw [hik] at h
    have h1 : (rot (mark k) (flipAt k (k, 0))).2 = (flipAt k (rot (mark k) (k, 0))).2 :=
      congrArg Prod.snd (DFunLike.congr_fun h.eq (k, (0 : Fin 3)))
    have h2 : (rot (mark k) (flipAt k (k, 0))).2 = 1 := by
      simp [rot_apply, flipAt_apply, mark_apply]
    have h3 : (flipAt k (rot (mark k) (k, 0))).2 = -1 := by
      simp [rot_apply, flipAt_apply, mark_apply]
    rw [h2, h3] at h1
    exact absurd h1 (by decide)
  · intro h
    rw [commute_iff_eq]
    refine Equiv.ext fun p ↦ ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, flipAt_apply, rot_apply, rot_apply,
      flipAt_apply]
    refine Prod.ext rfl ?_
    by_cases hp : p.1 = i
    · have hk : p.1 ≠ k := fun hk ↦ h (hp.symm.trans hk)
      simp only [mark, ite_eq_left hp, ite_eq_right hk, add_zero]
    · simp only [ite_eq_right hp]

/-! ## The abelian group of all turns -/

/-- The permutations that turn the three cards at every place. -/
def turns (n : ℕ) [NeZero n] : Subgroup (Equiv.Perm (Fin n × Fin 3)) where
  carrier := Set.range rot
  one_mem' := ⟨0, Equiv.ext fun p ↦ Prod.ext rfl (add_zero p.2)⟩
  mul_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨w + v, Equiv.ext fun p ↦ Prod.ext rfl (add_assoc p.2 (w p.1) (v p.1)).symm⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨-v, Equiv.ext fun p ↦ Prod.ext rfl (sub_eq_add_neg p.2 (v p.1)).symm⟩

theorem rot_mem_turns (v : Fin n → Fin 3) : rot v ∈ turns n := ⟨v, rfl⟩

theorem turns_comm : ∀ x ∈ turns n, ∀ y ∈ turns n, x * y = y * x := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  exact Equiv.ext fun p ↦ Prod.ext rfl (add_right_comm p.2 (w p.1) (v p.1))

/-- A test for normalising the group of all turns. -/
theorem mem_normalizer_turns (g : Equiv.Perm (Fin n × Fin 3))
    (f f' : (Fin n → Fin 3) → Fin n → Fin 3) (h : ∀ v, g * rot v = rot (f v) * g)
    (h' : ∀ v, rot v * g = g * rot (f' v)) : g ∈ Subgroup.normalizer (turns n) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨f v, (mul_inv_eq_iff_eq_mul.mpr (h v)).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨f' v, ?_⟩
    have h1 : rot v * g = g * x := by
      rw [hv, inv_mul_cancel_right]
    exact mul_left_cancel ((h' v).symm.trans h1)

theorem flipAt_mem (i : Fin n) : flipAt i ∈ Subgroup.normalizer (turns n) := by
  refine mem_normalizer_turns _ (fun v x ↦ if x = i then -v x else v x)
    (fun v x ↦ if x = i then -v x else v x) (fun v ↦ Equiv.ext fun p ↦ ?_)
    (fun v ↦ Equiv.ext fun p ↦ ?_)
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, flipAt_apply, flipAt_apply, rot_apply,
      rot_apply]
    refine Prod.ext rfl ?_
    by_cases h : p.1 = i
    · simp only [ite_eq_left h]
      exact neg_add p.2 (v p.1)
    · simp only [ite_eq_right h]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, flipAt_apply, flipAt_apply, rot_apply,
      rot_apply]
    refine Prod.ext rfl ?_
    by_cases h : p.1 = i
    · simp only [ite_eq_left h]
      rw [neg_add, neg_neg]
    · simp only [ite_eq_right h]

theorem step_mem : step n ∈ Subgroup.normalizer (turns n) := by
  refine mem_normalizer_turns _ (fun v x ↦ v (x - 1)) (fun v x ↦ v (x + 1))
    (fun v ↦ Equiv.ext fun p ↦ ?_) (fun v ↦ Equiv.ext fun p ↦ rfl)
  refine Prod.ext rfl ?_
  change p.2 + v p.1 = p.2 + v (p.1 + 1 - 1)
  rw [add_sub_cancel_right]

theorem rot_mem (v : Fin n → Fin 3) : rot v ∈ Subgroup.normalizer (turns n) :=
  Subgroup.le_normalizer (rot_mem_turns v)

/-! ## The question to the cards -/

/-- The three permutations, for the turn at place `k`. -/
def three (k : Fin n) : Fin 3 → Equiv.Perm (Fin n × Fin 3) :=
  ![flipAt 0, step n, rot (mark k)]

/-- For a list with the property of `exists_marking`, the choice given by the three permutations is
a shadow exactly if no `t` in `T` is the place `k` modulo `n`. -/
theorem isShadow_cards_iff {T : Set ℕ} {r : ℕ}
    (g : Fin r → FreeGroup (Fin 2) × FreeGroup (Fin 2)) (w : Fin r → FreeGroup (Fin 3))
    (h : ∀ (D : Type) [Group D] (τ σ ρ : D),
        ((∃ t ∈ T, ¬ Commute ρ (turn τ σ t)) →
          ¬ IsShadow g fun k ↦ FreeGroup.lift ![τ, σ, ρ] (w k)) ∧
        ((∀ t ∈ T, Commute ρ (turn τ σ t)) →
          (∃ V : Subgroup D, V.Normal ∧ (∀ x ∈ V, ∀ y ∈ V, x * y = y * x) ∧ ρ ∈ V) →
          IsShadow g fun k ↦ FreeGroup.lift ![τ, σ, ρ] (w k)))
    (k : Fin n) :
    IsShadow g (fun j ↦ FreeGroup.lift (three k) (w j)) ↔ ∀ t ∈ T, place n t ≠ k := by
  constructor
  · intro hs t ht hk
    refine (h _ (flipAt (0 : Fin n)) (step n) (rot (mark k))).1 ⟨t, ht, ?_⟩ hs
    rw [turn_flipAt, commute_rot_flipAt_iff]
    exact fun hne ↦ hne hk
  · intro hT
    let N := Subgroup.normalizer (turns n : Set (Equiv.Perm (Fin n × Fin 3)))
    let τ : N := ⟨flipAt 0, flipAt_mem 0⟩
    let σ : N := ⟨step n, step_mem⟩
    let ρ : N := ⟨rot (mark k), rot_mem _⟩
    have h1 : IsShadow g fun j ↦ FreeGroup.lift ![τ, σ, ρ] (w j) := by
      refine (h N τ σ ρ).2 (fun t ht ↦ ?_) ⟨(turns n).subgroupOf N,
        Subgroup.normal_in_normalizer, fun x hx y hy ↦ ?_, ?_⟩
      · have h2 : Commute (rot (mark k)) (turn (flipAt (0 : Fin n)) (step n) t) := by
          rw [turn_flipAt, commute_rot_flipAt_iff]
          exact hT t ht
        have h3 : N.subtype (turn τ σ t) = turn (flipAt (0 : Fin n)) (step n) t :=
          map_turn N.subtype τ σ t
        rw [← h3] at h2
        rw [commute_iff_eq]
        exact Subtype.ext h2.eq
      · exact Subtype.ext (turns_comm x.1 (Subgroup.mem_subgroupOf.mp hx) y.1
          (Subgroup.mem_subgroupOf.mp hy))
      · exact Subgroup.mem_subgroupOf.mpr (rot_mem_turns _)
    have h2 := (isShadow_map_right N.subtype N.subtype_injective).mpr h1
    have h3 : ∀ x : FreeGroup (Fin 3),
        N.subtype (FreeGroup.lift ![τ, σ, ρ] x) = FreeGroup.lift (three k) x := by
      intro x
      have h4 : N.subtype.comp (FreeGroup.lift ![τ, σ, ρ]) = FreeGroup.lift (three k) := by
        refine FreeGroup.ext_hom _ _ fun m ↦ ?_
        rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        match m with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      exact DFunLike.congr_fun h4 x
    simp only [h3] at h2
    exact h2

end Cards
end FiniteShadows
end ComputableFiniteQuotients
