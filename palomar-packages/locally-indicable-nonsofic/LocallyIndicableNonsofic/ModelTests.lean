/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LocallyIndicableNonsofic.Solution
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the definitions

Each definition of the shared block is tried on objects where the answer is known, so that a definition that is accidentally
always true or always false is caught. A case where `IsSofic` and `IsHyperlinear` fail is the main theorem itself. Nothing here
is part of the compared statements.
-/

set_option autoImplicit false

namespace LocallyIndicableNonsofic

/-! ### Locally indicable -/

/-- The group `ℤ` is locally indicable. -/
example : IsLocallyIndicable (Multiplicative ℤ) := by
  intro H _ hH
  refine exists_surjective H.subtype fun h => hH ?_
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  exact DFunLike.congr_fun h ⟨x, hx⟩

/-- A finite group with more than one element is not locally indicable. -/
theorem not_isLocallyIndicable_of_finite (G : Type) [Group G] [Finite G] [Nontrivial G] : ¬ IsLocallyIndicable G := by
  intro h
  obtain ⟨χ, hχ⟩ := h ⊤ inferInstance top_ne_bot
  have := Infinite.of_surjective χ hχ
  exact not_finite (⊤ : Subgroup G)

/-- The group with two elements is not locally indicable. -/
example : ¬ IsLocallyIndicable (Multiplicative (ZMod 2)) := not_isLocallyIndicable_of_finite _

/-! ### Left-orderable -/

/-- The group `ℤ` is left-orderable. -/
example : IsLeftOrderable (Multiplicative ℤ) := Orders.tame_int.1

/-- A finite group with more than one element is not left-orderable: the largest element cannot be moved. -/
theorem not_isLeftOrderable_of_finite (G : Type) [Group G] [Finite G] [Nontrivial G] : ¬ IsLeftOrderable G := by
  rintro ⟨o, h⟩
  obtain ⟨m, hm⟩ : ∃ m : G, ∀ x, x ≤ m := Finite.exists_max (fun x : G => x)
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  have h1 : a⁻¹ * (a * m) ≤ a⁻¹ * m := h a⁻¹ (a * m) m (hm (a * m))
  rw [inv_mul_cancel_left] at h1
  have h2 : a⁻¹ * m = 1 * m := (le_antisymm (hm (a⁻¹ * m)) h1).trans (one_mul m).symm
  exact ha (inv_eq_one.1 (mul_right_cancel h2))

/-- The group with two elements is not left-orderable. -/
example : ¬ IsLeftOrderable (Multiplicative (ZMod 2)) := not_isLeftOrderable_of_finite _

/-! ### The two distances -/

/-- A permutation has distance `0` from itself. -/
theorem permDist_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : permDist σ σ = 0 := by
  simp [permDist]

/-- Two permutations of a nonempty set that differ everywhere have distance `1`. -/
theorem permDist_eq_one {n : ℕ} (hn : n ≠ 0) (σ τ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ τ i) : permDist σ τ = 1 := by
  have e : (Finset.univ.filter fun i => σ i ≠ τ i) = Finset.univ := Finset.filter_true_of_mem fun i _ => h i
  rw [permDist, e, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.2 hn)]

/-- The unitary matrices of two permutations that differ everywhere have distance `√2`. -/
example {n : ℕ} (hn : n ≠ 0) (σ τ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ τ i) : hsDist (permU σ) (permU τ) = √2 := by
  rw [hsDist_permU, permDist_eq_one hn σ τ h, mul_one]

/-! ### Sofic and hyperlinear -/

/-- Finite groups are sofic, by left translations. -/
theorem isSofic_of_finite (G : Type) [Group G] [Finite G] : IsSofic G := by
  have := Fintype.ofFinite G
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (G ≃ Fin n) := ⟨_, ⟨Fintype.equivFin G⟩⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : G → Equiv.Perm (Fin n), ∀ g i, θ g i = e (g * e.symm i) :=
    ⟨fun g => e.permCongr (Equiv.mulLeft g), fun _ _ => rfl⟩
  have hn : n ≠ 0 := by
    rintro rfl
    exact (e 1).elim0
  intro F ε hε
  refine ⟨n, θ, fun g _ h _ _ => ?_, fun _ => ?_, fun x _ y _ hxy => ?_⟩
  · have h1 : θ g * θ h = θ (g * h) := Equiv.ext fun i => by
      rw [Equiv.Perm.mul_apply, hθ, hθ, hθ, Equiv.symm_apply_apply, mul_assoc]
    rwa [h1, permDist_self]
  · have h1 : θ 1 = 1 := Equiv.ext fun i => by
      rw [hθ, one_mul, Equiv.apply_symm_apply, Equiv.Perm.one_apply]
    rwa [h1, permDist_self]
  · rw [permDist_eq_one hn]
    · norm_num
    · intro i h1
      rw [hθ, hθ] at h1
      exact hxy (mul_right_cancel (e.injective h1))

/-- The group with two elements is sofic and hyperlinear. -/
example : IsSofic (Multiplicative (ZMod 2)) ∧ IsHyperlinear (Multiplicative (ZMod 2)) :=
  ⟨isSofic_of_finite _, isHyperlinear_of_isSofic (isSofic_of_finite _)⟩

/-! ### The data of the test -/

/-- Every group has the data in which everything is trivial. Then the central element is `1`, so the test needs the hypothesis that
it is not. -/
example (G : Type) [Group G] : ∃ H : FreeCopies G, H.central = 1 := by
  have h1 : ∀ (x : G) (a : (⊥ : Subgroup G)), Commute x (a : G) := fun x a => by
    rw [Subgroup.mem_bot.1 a.2]
    exact Commute.one_right x
  have h2 : ∀ a : (⊥ : Subgroup G), a ∈ ⁅(⊤ : Subgroup (⊥ : Subgroup G)), (⊤ : Subgroup (⊥ : Subgroup G))⁆ := fun a => by
    rw [Subsingleton.elim a 1]
    exact Subgroup.one_mem _
  refine ⟨{
    A := ⊥
    finGen := (Subgroup.fg_iff _).2 ⟨∅, Subgroup.closure_empty, Set.finite_empty⟩
    P := (⊥ : Subgroup G)
    incl := MonoidHom.id _
    incl_mem := fun a => h2 _
    Room := ℕ
    copy := fun _ => MonoidHom.id _
    everywhere := MonoidHom.id _
    swap := 1
    carry := fun _ => 1
    switch := 1
    check := 1
    central := 1
    central_comm := fun g => Commute.one_left g
    swap_sq_comm := fun a => h1 _ a
    outside_comm := fun a _ => (h1 _ a).symm
    switch_comm := fun a => (h1 _ a).symm
    check_switch := by simp
    carry_copy := fun _ _ => by simp
    carry_comm := fun _ _ _ _ => h1 _ _
    copy_comm := fun _ _ _ _ _ => h1 _ _
    everywhere_comm := fun _ _ _ => h1 _ _ }, rfl⟩

/-- In a finite group the central element of such data is always `1`. -/
example (G : Type) [Group G] [Finite G] (H : FreeCopies G) : H.central = 1 := by
  by_contra h
  exact (not_isHyperlinear_of_freeCopies G H h).2 (isSofic_of_finite G)

/-- There are data with a central element that is not `1`. -/
example : ∃ (G : Type) (_ : Group G) (H : FreeCopies G), H.central ≠ 1 := by
  obtain ⟨G, inst, H, -, -, -, h⟩ := FirstGroup.exists_group
  exact ⟨G, inst, H, h⟩

/-! ### Other constants -/

/-- Many authors ask for permutations at distance more than `1 - ε` instead of at least `1 / 4`. A group with this property is
sofic in the sense used here, so the group of the main theorem does not have it. -/
example (G : Type) [Group G]
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Equiv.Perm (Fin n)),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → permDist (θ g * θ h) (θ (g * h)) < ε) ∧
        (1 ∈ F → permDist (θ 1) 1 < ε) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 - ε < permDist (θ x) (θ y)) :
    IsSofic G := by
  intro F ε hε
  obtain ⟨n, θ, h1, h2, h3⟩ := h F (min ε (3 / 4)) (lt_min hε (by norm_num))
  refine ⟨n, θ, fun g hg k hk hgk => (h1 g hg k hk hgk).trans_le (min_le_left _ _),
    fun h1F => (h2 h1F).trans_le (min_le_left _ _), fun x hx y hy hxy => ?_⟩
  have h4 := h3 x hx y hy hxy
  have h5 : min ε (3 / 4) ≤ 3 / 4 := min_le_right _ _
  linarith

/-- The same for unitary matrices, with distances more than `√2 - ε`. -/
example (G : Type) [Group G]
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (θ : G → Matrix.unitaryGroup (Fin n) ℂ),
      (∀ g ∈ F, ∀ h ∈ F, g * h ∈ F → hsDist (θ g * θ h) (θ (g * h)) < ε) ∧
        (1 ∈ F → hsDist (θ 1) 1 < ε) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → √2 - ε < hsDist (θ x) (θ y)) :
    IsHyperlinear G := by
  intro F ε hε
  obtain ⟨n, θ, h1, h2, h3⟩ := h F (min ε (3 / 4)) (lt_min hε (by norm_num))
  refine ⟨n, θ, fun g hg k hk hgk => (h1 g hg k hk hgk).trans_le (min_le_left _ _),
    fun h1F => (h2 h1F).trans_le (min_le_left _ _), fun x hx y hy hxy => ?_⟩
  have h4 := h3 x hx y hy hxy
  have h5 : min ε (3 / 4) ≤ 3 / 4 := min_le_right _ _
  have h6 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  linarith

end LocallyIndicableNonsofic
