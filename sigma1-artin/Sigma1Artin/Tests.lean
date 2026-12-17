/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Sigma1Artin.Basic

/-!
# Tests of the definition of `Σ¹`

The values are the well-known ones.

* For a finitely generated commutative group every class lies in `Σ¹`
  (`sigma1_eq_univ_of_commGroup`), in particular for `ℤ` and `ℤ × ℤ` (`sigma1_int`,
  `sigma1_int_prod`).
* For a free group of finite rank at least two no class lies in `Σ¹` (`sigma1_freeGroup`).
* In all three cases there are nonzero characters, so `univ` and `∅` are different sets
  (`nonempty_characterSphere_int`, `nonempty_characterSphere_int_prod`,
  `nonempty_characterSphere_freeGroup`).

## The proof for free groups

Let `a` be a generator with `χ a ≠ 0`. Exactly one edge of the tree with the letter `a` starts at a
given vertex `c`. Take it out: the tree falls into two parts, and `count a c` is a function that is
constant on every edge except this one, where it jumps by one. For `c = a⁻¹` (if `χ a > 0`) or
`c = 1` (if `χ a < 0`) this edge has an end with `χ < 0`. So `count a c` is constant on the
components of the upper part of the tree. For another generator `b` and a large `n` it has different
values on `1` and on `a⁻¹ * b * a ^ n`, or `a * b * a⁻¹ ^ n`, although `χ` is nonnegative on both.
-/

@[expose] public section

set_option autoImplicit false

namespace Sigma1Artin

/-! ### Commutative groups -/

/-- For a finitely generated commutative group, `Σ¹` is the whole character sphere. -/
theorem sigma1_eq_univ_of_commGroup {A : Type*} [CommGroup A] (hA : Group.FG A) :
    Sigma1 A = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  obtain ⟨χ, hχ, rfl⟩ := exists_characterClass_eq x
  have hker : (MonoidHom.id A).ker = ⊥ := MonoidHom.ker_id
  have hfg : (MonoidHom.id A).ker.FG := by
    rw [hker]
    exact Subgroup.FG.bot
  have hle : (MonoidHom.id A).ker ≤ χ.ker := by
    rw [hker]
    exact bot_le
  exact (characterClass_mem_Sigma1_iff χ hχ).mpr
    (inSigma1_of_ker_fg hA (MonoidHom.id A) hfg χ hle)

/-- The group `ℤ` is finitely generated: `1` generates it. -/
theorem fg_int : Group.FG (Multiplicative ℤ) := by
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
      Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) :=
    Subgroup.subset_closure (Set.mem_singleton _)
  have htop : Subgroup.closure ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h : Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd x = x := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
    rw [← h]
    exact Subgroup.zpow_mem _ h1 _
  exact Group.fg_iff.mpr ⟨_, htop, Set.finite_singleton _⟩

/-- The group `ℤ²` is finitely generated: `(1, 0)` and `(0, 1)` generate it. -/
theorem fg_int_prod : Group.FG (Multiplicative (ℤ × ℤ)) := by
  have hmem := Subgroup.subset_closure
    (k := {Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)})
  have h1 := hmem (Set.mem_insert _ _)
  have h2 := hmem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have htop : Subgroup.closure
      {Multiplicative.ofAdd ((1, 0) : ℤ × ℤ), Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h : Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ (Multiplicative.toAdd x).1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ (Multiplicative.toAdd x).2 = x := by
      apply Multiplicative.toAdd.injective
      ext <;> simp
    rw [← h]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ h1 _) (Subgroup.zpow_mem _ h2 _)
  exact Group.fg_iff.mpr ⟨_, htop, Set.toFinite _⟩

/-- `Σ¹(ℤ)` is the whole character sphere. -/
theorem sigma1_int : Sigma1 (Multiplicative ℤ) = Set.univ :=
  sigma1_eq_univ_of_commGroup fg_int

/-- `Σ¹(ℤ²)` is the whole character sphere. -/
theorem sigma1_int_prod : Sigma1 (Multiplicative (ℤ × ℤ)) = Set.univ :=
  sigma1_eq_univ_of_commGroup fg_int_prod

theorem nonempty_characterSphere_int : Nonempty (CharacterSphere (Multiplicative ℤ)) := by
  refine ⟨characterClass (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)) fun h => ?_⟩
  have h1 : ((1 : ℤ) : ℝ) = 0 := congrArg
    (fun χ : Multiplicative ℤ →* Multiplicative ℝ => value χ (Multiplicative.ofAdd 1)) h
  rw [Int.cast_one] at h1
  exact one_ne_zero h1

theorem nonempty_characterSphere_int_prod :
    Nonempty (CharacterSphere (Multiplicative (ℤ × ℤ))) := by
  refine ⟨characterClass (AddMonoidHom.toMultiplicative
    ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ))) fun h => ?_⟩
  have h1 : ((1 : ℤ) : ℝ) = 0 := congrArg
    (fun χ : Multiplicative (ℤ × ℤ) →* Multiplicative ℝ =>
      value χ (Multiplicative.ofAdd (1, 0))) h
  rw [Int.cast_one] at h1
  exact one_ne_zero h1

/-! ### Free groups -/

section FreeGroup

variable {α : Type*} (a : α) (c : FreeGroup α)

open Classical in
/-- `1` for the edge that starts at `c` and has the letter `a`, and `0` for all other edges. -/
noncomputable def jump (i : α) (g : FreeGroup α) : ℤ :=
  if i = a ∧ g = c then 1 else 0

theorem jump_self : jump a c a c = 1 := by
  simp [jump]

variable {a c} in
theorem jump_eq_zero {i : α} {g : FreeGroup α} (h : ¬ (i = a ∧ g = c)) : jump a c i g = 0 := by
  simpa [jump] using h

/-- Follow the edge with the letter `i`, and add up the jumps in the second coordinate. -/
noncomputable def shift (i : α) : Equiv.Perm (FreeGroup α × ℤ) where
  toFun p := (p.1 * FreeGroup.of i, p.2 + jump a c i p.1)
  invFun p := (p.1 * (FreeGroup.of i)⁻¹, p.2 - jump a c i (p.1 * (FreeGroup.of i)⁻¹))
  left_inv p := by
    apply Prod.ext
    · exact mul_inv_cancel_right _ _
    · change p.2 + jump a c i p.1 -
        jump a c i (p.1 * FreeGroup.of i * (FreeGroup.of i)⁻¹) = p.2
      rw [mul_inv_cancel_right, add_sub_cancel_right]
  right_inv p := by
    apply Prod.ext
    · exact inv_mul_cancel_right _ _
    · exact sub_add_cancel _ _

/-- The action of the free group on `FreeGroup α × ℤ` in which the inverse of a letter follows the
edge of the letter. -/
noncomputable def track : FreeGroup α →* Equiv.Perm (FreeGroup α × ℤ) :=
  FreeGroup.lift fun i => (shift a c i)⁻¹

theorem track_of (i : α) : track a c (FreeGroup.of i) = (shift a c i)⁻¹ :=
  FreeGroup.lift_apply_of

theorem track_of_inv (i : α) : track a c (FreeGroup.of i)⁻¹ = shift a c i := by
  rw [map_inv, track_of, inv_inv]

theorem track_fst (g : FreeGroup α) : ∀ p, (track a c g⁻¹ p).1 = p.1 * g := by
  induction g using FreeGroup.induction_on with
  | one =>
    intro p
    rw [inv_one, map_one, Equiv.Perm.one_apply, mul_one]
  | of i =>
    intro p
    exact congrArg (fun σ : Equiv.Perm (FreeGroup α × ℤ) => (σ p).1) (track_of_inv a c i)
  | inv_of i _ =>
    intro p
    have h : track a c (FreeGroup.of i)⁻¹⁻¹ = (shift a c i)⁻¹ := by
      rw [inv_inv, track_of]
    exact congrArg (fun σ : Equiv.Perm (FreeGroup α × ℤ) => (σ p).1) h
  | mul x y hx hy =>
    intro p
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hy, hx, mul_assoc]

/-- The sum of the jumps on the way from `1` to `g`. -/
noncomputable def count (g : FreeGroup α) : ℤ :=
  (track a c g⁻¹ (1, 0)).2

theorem count_one : count a c 1 = 0 := by
  have h : track a c 1⁻¹ = 1 := by
    rw [inv_one, map_one]
  exact congrArg (fun σ : Equiv.Perm (FreeGroup α × ℤ) => (σ (1, 0)).2) h

/-- `count` changes along an edge by the jump of the edge. -/
theorem count_mul_of (g : FreeGroup α) (i : α) :
    count a c (g * FreeGroup.of i) = count a c g + jump a c i g := by
  have h1 : (track a c g⁻¹ (1, 0)).1 = g := (track_fst a c g (1, 0)).trans (one_mul g)
  have h3 : track a c (g * FreeGroup.of i)⁻¹ = shift a c i * track a c g⁻¹ := by
    rw [mul_inv_rev, map_mul, track_of_inv]
  have h2 : count a c (g * FreeGroup.of i) =
      count a c g + jump a c i (track a c g⁻¹ (1, 0)).1 :=
    congrArg (fun σ : Equiv.Perm (FreeGroup α × ℤ) => (σ (1, 0)).2) h3
  rw [h2, h1]

variable {a c}

/-- A line in the direction of `a` that does not pass through `c` has no jump. -/
theorem count_mul_pow {M : Type*} [Monoid M] (β : FreeGroup α →* M) (hβ : β (FreeGroup.of a) = 1)
    {g : FreeGroup α} (hg : β g ≠ β c) (n : ℕ) :
    count a c (g * FreeGroup.of a ^ n) = count a c g := by
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ n ih =>
    have hne : ¬ (a = a ∧ g * FreeGroup.of a ^ n = c) := by
      rintro ⟨-, h⟩
      apply hg
      rw [← h, map_mul, map_pow, hβ, one_pow, mul_one]
    rw [pow_succ, ← mul_assoc, count_mul_of, jump_eq_zero hne, add_zero, ih]

/-- If the edge with the jump has an end with `χ < 0`, then `count` is constant on the components of
the upper part of the tree. -/
theorem count_eq_of_joined {χ : FreeGroup α →* Multiplicative ℝ}
    (hc : value χ c < 0 ∨ value χ (c * FreeGroup.of a) < 0) {g h : FreeGroup α}
    (hj : Joined (Set.range FreeGroup.of) χ 0 g h) : count a c h = count a c g := by
  have key : ∀ (k : FreeGroup α) (i : α), 0 ≤ value χ k → 0 ≤ value χ (k * FreeGroup.of i) →
      count a c (k * FreeGroup.of i) = count a c k := by
    intro k i h1 h2
    have hne : ¬ (i = a ∧ k = c) := by
      rintro ⟨hi, hk⟩
      rw [hk] at h1 h2
      rw [hi] at h2
      rcases hc with hc | hc
      · exact absurd h1 (not_le.mpr hc)
      · exact absurd h2 (not_le.mpr hc)
    rw [count_mul_of, jump_eq_zero hne, add_zero]
  induction hj with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨h1, h2, x, ⟨i, hi⟩, h3⟩ := hs
    rw [← ih]
    rcases h3 with h3 | h3
    · rw [← h3, ← hi] at h2 ⊢
      exact key _ i h1 h2
    · rw [h3, ← hi] at h1 ⊢
      exact (key _ i h2 h1).symm

/-- No nonzero character of a free group of finite rank at least two lies in `Σ¹`. -/
theorem not_inSigma1_freeGroup [Finite α] [Nontrivial α] (χ : FreeGroup α →* Multiplicative ℝ)
    (hχ : χ ≠ 1) : ¬ InSigma1 χ := by
  intro hS
  rw [inSigma1_iff hχ (Set.finite_range FreeGroup.of) (FreeGroup.closure_range_of α),
    connected_iff] at hS
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_value_ne_zero (FreeGroup.closure_range_of α) hχ
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨β, hβa, hβb⟩ : ∃ β : FreeGroup α →* Multiplicative ℤ,
      β (FreeGroup.of a) = 1 ∧ β (FreeGroup.of b) ≠ 1 := by
    classical
    refine ⟨FreeGroup.lift (Function.update 1 b (Multiplicative.ofAdd 1)), ?_, ?_⟩
    · rw [FreeGroup.lift_apply_of, Function.update_of_ne hb.symm, Pi.one_apply]
    · rw [FreeGroup.lift_apply_of, Function.update_self]
      intro h
      have h1 := congrArg Multiplicative.toAdd h
      have h2 : (1 : ℤ) = 0 := h1
      exact one_ne_zero h2
  have hjb : ∀ c g : FreeGroup α, jump a c b g = 0 := fun c g => jump_eq_zero fun h => hb h.1
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · obtain ⟨n, hn⟩ := exists_nat_ge
      (-(value χ (FreeGroup.of a) + value χ (FreeGroup.of b)) / -value χ (FreeGroup.of a))
    have hn' := (div_le_iff₀ (neg_pos.mpr hneg)).mp hn
    have h0 : 0 ≤ value χ (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ ^ n) := by
      rw [value_mul, value_mul, value_pow, value_inv]
      linarith
    have h1 : count a 1 (FreeGroup.of a) = 1 := by
      have h := count_mul_of a 1 1 a
      rwa [one_mul, count_one, jump_self, zero_add] at h
    have h2 : count a 1 (FreeGroup.of a * FreeGroup.of b) = 1 := by
      rw [count_mul_of, h1, hjb, add_zero]
    have h3 : β (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ ^ n) ≠ β 1 := by
      rw [map_mul, map_mul, map_pow, map_inv, hβa, inv_one, one_pow, one_mul, mul_one, map_one]
      exact hβb
    have h4 := count_mul_pow β hβa h3 n
    rw [inv_pow, inv_mul_cancel_right, h2, ← inv_pow] at h4
    have hc : value χ 1 < 0 ∨ value χ (1 * FreeGroup.of a) < 0 := by
      rw [one_mul]
      exact Or.inr hneg
    have h5 := count_eq_of_joined hc (hS _ h0)
    rw [← h4, count_one] at h5
    exact one_ne_zero h5
  · obtain ⟨n, hn⟩ := exists_nat_ge
      ((value χ (FreeGroup.of a) - value χ (FreeGroup.of b)) / value χ (FreeGroup.of a))
    have hn' := (div_le_iff₀ hpos).mp hn
    have h0 : 0 ≤ value χ ((FreeGroup.of a)⁻¹ * FreeGroup.of b * FreeGroup.of a ^ n) := by
      rw [value_mul, value_mul, value_pow, value_inv]
      linarith
    have h1 : count a (FreeGroup.of a)⁻¹ (FreeGroup.of a)⁻¹ + 1 = 0 := by
      have h := count_mul_of a (FreeGroup.of a)⁻¹ (FreeGroup.of a)⁻¹ a
      rw [inv_mul_cancel, count_one, jump_self] at h
      exact h.symm
    have h2 : count a (FreeGroup.of a)⁻¹ ((FreeGroup.of a)⁻¹ * FreeGroup.of b) =
        count a (FreeGroup.of a)⁻¹ (FreeGroup.of a)⁻¹ := by
      rw [count_mul_of, hjb, add_zero]
    have h3 : β ((FreeGroup.of a)⁻¹ * FreeGroup.of b) ≠ β (FreeGroup.of a)⁻¹ := by
      rw [map_mul, map_inv, hβa, inv_one, one_mul]
      exact hβb
    have hc : value χ (FreeGroup.of a)⁻¹ < 0 ∨
        value χ ((FreeGroup.of a)⁻¹ * FreeGroup.of a) < 0 := by
      rw [value_inv]
      exact Or.inl (by linarith)
    have h5 := count_eq_of_joined hc (hS _ h0)
    rw [count_mul_pow β hβa h3 n, h2, count_one] at h5
    rw [h5, zero_add] at h1
    exact one_ne_zero h1

/-- For a free group of finite rank at least two, `Σ¹` is empty. -/
theorem sigma1_freeGroup (α : Type*) [Finite α] [Nontrivial α] : Sigma1 (FreeGroup α) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨χ, hχ, -, h⟩
  exact not_inSigma1_freeGroup χ hχ h

theorem nonempty_characterSphere_freeGroup (α : Type*) [Nonempty α] :
    Nonempty (CharacterSphere (FreeGroup α)) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨characterClass (FreeGroup.lift fun _ => Multiplicative.ofAdd 1) fun h => ?_⟩
  have h1 := congrArg
    (fun χ : FreeGroup α →* Multiplicative ℝ => value χ (FreeGroup.of a)) h
  have h2 : value (FreeGroup.lift fun _ : α => Multiplicative.ofAdd (1 : ℝ)) (FreeGroup.of a) =
      1 := by
    rw [value, FreeGroup.lift_apply_of, toAdd_ofAdd]
  exact one_ne_zero (h2.symm.trans (h1.trans (value_one_character _)))

end FreeGroup

/-! ### Alternating products -/

/-- The relation of an edge with the label `3` is the braid relation. -/
theorem alternating_three {M : Type*} [Monoid M] (x y : M) : alternating 3 x y = x * y * x := by
  change x * (y * (x * 1)) = x * y * x
  rw [mul_one, mul_assoc]

end Sigma1Artin
