/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Typical families of groups

An interface at low temperature is described by a random finite family of *groups* of walls.  Two
things are assumed about it, and neither is proved here for the Ising model:

* groups are rare (`IsRare`): the probability that given groups are all present is at most the
  product of their activities;
* from `Setting.mass_load_le` on, also `4 ≤ b` and that there are few groups near each cell
  (`Setting.FewGroups`).  The activity of `G` is then `exp (-(b * size G))`.

A family is *typical* (`Setting.IsTypical`) if each of its groups is small, if the groups around any
cell are small together, and if the *load* of certain sets `J` of cells is at most of the order of
`#J + s`.  The load is the amount of walls that is seen from `J`, where walls far away count less.

* `IsRare.sum_mul_exp_le`: exponential moments of a sum over the groups that are present.
* `IsRare.mass_ge_le`, `IsRare.mass_mem_ge_le`: such a sum is rarely large.
* `Setting.mass_load_le`: the load of `J` exceeds `c * (#J + s)` with probability at most
  `exp (-(b / 4 * (#J + 2 * s)))`.
* `Setting.IsTypical.mono`: a typical family stays typical if groups are taken away.
* `Setting.mass_not_typical_le`: a family is rarely not typical.

Probabilities are not normalised: `mass F p q` is the sum of the weights `p ω` over the outcomes `ω`
in the finite set `F` that have the property `q`, and it is compared with the sum of all weights.

The proofs are the usual ones: exponential moments and a union bound.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Typical

variable {Ω X C : Type*}

/-! ## The weight of an event -/

open scoped Classical in
/-- The sum of the weights of the outcomes with the property `q`. -/
noncomputable def mass (F : Finset Ω) (p : Ω → ℝ) (q : Ω → Prop) : ℝ :=
  ∑ ω ∈ F, if q ω then p ω else 0

section Mass

variable {F : Finset Ω} {p : Ω → ℝ}

theorem mass_mono (hp : ∀ ω ∈ F, 0 ≤ p ω) {q q' : Ω → Prop} (h : ∀ ω ∈ F, q ω → q' ω) :
    mass F p q ≤ mass F p q' := by
  refine sum_le_sum fun ω hω ↦ ?_
  by_cases h1 : q ω
  · rw [ite_eq_left h1, ite_eq_left (h ω hω h1)]
  · rw [ite_eq_right h1]
    split_ifs
    · exact hp ω hω
    · exact le_rfl

theorem mass_or_le (hp : ∀ ω ∈ F, 0 ≤ p ω) (q q' : Ω → Prop) :
    mass F p (fun ω ↦ q ω ∨ q' ω) ≤ mass F p q + mass F p q' := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω hω ↦ ?_
  have h0 := hp ω hω
  by_cases h1 : q ω
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1]
    split_ifs <;> linarith
  · by_cases h2 : q' ω
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
    · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, zero_add]

/-- The union bound. -/
theorem mass_exists_le (hp : ∀ ω ∈ F, 0 ≤ p ω) {A : Type*} (T : Finset A) (q : A → Ω → Prop) :
    mass F p (fun ω ↦ ∃ a ∈ T, q a ω) ≤ ∑ a ∈ T, mass F p (q a) := by
  classical
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun ω hω ↦ ?_
  have h0 : ∀ a ∈ T, (0 : ℝ) ≤ if q a ω then p ω else 0 := fun a _ ↦ by
    split_ifs
    · exact hp ω hω
    · exact le_rfl
  by_cases h : ∃ a ∈ T, q a ω
  · rw [ite_eq_left h]
    obtain ⟨a, ha, h1⟩ := h
    have h2 := single_le_sum h0 ha
    rwa [ite_eq_left h1] at h2
  · rw [ite_eq_right h]
    exact sum_nonneg h0

end Mass

/-! ## Rare groups -/

/-- The family `fam ω` of groups from `𝒳` is random, with the weights `p`, and **groups are rare**:
the probability that all groups of `S` are present is at most the product of their activities. -/
structure IsRare (F : Finset Ω) (p : Ω → ℝ) (fam : Ω → Finset X) (𝒳 : Finset X) (a : X → ℝ) :
    Prop where
  nonneg : ∀ ω ∈ F, 0 ≤ p ω
  subset : ∀ ω ∈ F, fam ω ⊆ 𝒳
  activity_nonneg : ∀ G ∈ 𝒳, 0 ≤ a G
  mass_le : ∀ S ⊆ 𝒳, mass F p (fun ω ↦ S ⊆ fam ω) ≤ (∏ G ∈ S, a G) * ∑ ω ∈ F, p ω

section Rare

variable {F : Finset Ω} {p : Ω → ℝ} {fam : Ω → Finset X} {𝒳 : Finset X} {a : X → ℝ}

theorem IsRare.total_nonneg (h : IsRare F p fam 𝒳 a) : 0 ≤ ∑ ω ∈ F, p ω :=
  sum_nonneg h.nonneg

/-- One given group is present. -/
theorem IsRare.mass_mem_le (h : IsRare F p fam 𝒳 a) {G : X} (hG : G ∈ 𝒳) :
    mass F p (fun ω ↦ G ∈ fam ω) ≤ a G * ∑ ω ∈ F, p ω := by
  have h1 := h.mass_le {G} (singleton_subset_iff.2 hG)
  rw [prod_singleton] at h1
  have h2 : mass F p (fun ω ↦ G ∈ fam ω) ≤ mass F p (fun ω ↦ {G} ⊆ fam ω) :=
    mass_mono h.nonneg fun ω _ hω ↦ singleton_subset_iff.2 hω
  exact h2.trans h1

/-- **Exponential moments** of a sum over the groups that are present. -/
theorem IsRare.sum_mul_exp_le (h : IsRare F p fam 𝒳 a) {t : X → ℝ} (ht : ∀ G ∈ 𝒳, 0 ≤ t G) :
    ∑ ω ∈ F, p ω * Real.exp (∑ G ∈ fam ω, t G) ≤
      Real.exp (∑ G ∈ 𝒳, (Real.exp (t G) - 1) * a G) * ∑ ω ∈ F, p ω := by
  classical
  have ht1 : ∀ G ∈ 𝒳, 0 ≤ Real.exp (t G) - 1 := fun G hG ↦ by
    have h1 := Real.one_le_exp (ht G hG)
    linarith
  -- multiply out
  have h1 : ∀ ω ∈ F, p ω * Real.exp (∑ G ∈ fam ω, t G) =
      ∑ S ∈ 𝒳.powerset, if S ⊆ fam ω then (∏ G ∈ S, (Real.exp (t G) - 1)) * p ω else 0 := by
    intro ω hω
    have h2 : Real.exp (∑ G ∈ fam ω, t G) =
        ∑ S ∈ (fam ω).powerset, ∏ G ∈ S, (Real.exp (t G) - 1) := by
      rw [Real.exp_sum, ← prod_add_one]
      exact prod_congr rfl fun G _ ↦ by ring
    have h3 : (𝒳.powerset.filter fun S ↦ S ⊆ fam ω) = (fam ω).powerset := by
      ext S
      rw [mem_filter, mem_powerset, mem_powerset]
      exact ⟨fun hS ↦ hS.2, fun hS ↦ ⟨hS.trans (h.subset ω hω), hS⟩⟩
    rw [h2, mul_comm, sum_mul, ← sum_filter, h3]
  calc ∑ ω ∈ F, p ω * Real.exp (∑ G ∈ fam ω, t G)
      = ∑ ω ∈ F, ∑ S ∈ 𝒳.powerset,
          if S ⊆ fam ω then (∏ G ∈ S, (Real.exp (t G) - 1)) * p ω else 0 := sum_congr rfl h1
    _ = ∑ S ∈ 𝒳.powerset, ∑ ω ∈ F,
          if S ⊆ fam ω then (∏ G ∈ S, (Real.exp (t G) - 1)) * p ω else 0 := sum_comm
    _ = ∑ S ∈ 𝒳.powerset,
          (∏ G ∈ S, (Real.exp (t G) - 1)) * mass F p (fun ω ↦ S ⊆ fam ω) := by
        refine sum_congr rfl fun S _ ↦ ?_
        rw [mass, mul_sum]
        refine sum_congr rfl fun ω _ ↦ ?_
        by_cases hS : S ⊆ fam ω
        · rw [ite_eq_left hS, ite_eq_left hS]
        · rw [ite_eq_right hS, ite_eq_right hS, mul_zero]
    _ ≤ ∑ S ∈ 𝒳.powerset,
          (∏ G ∈ S, (Real.exp (t G) - 1)) * ((∏ G ∈ S, a G) * ∑ ω ∈ F, p ω) := by
        refine sum_le_sum fun S hS ↦ ?_
        have hS1 : S ⊆ 𝒳 := mem_powerset.1 hS
        exact mul_le_mul_of_nonneg_left (h.mass_le S hS1)
          (prod_nonneg fun G hG ↦ ht1 G (hS1 hG))
    _ = (∏ G ∈ 𝒳, ((Real.exp (t G) - 1) * a G + 1)) * ∑ ω ∈ F, p ω := by
        rw [prod_add_one, sum_mul]
        refine sum_congr rfl fun S _ ↦ ?_
        rw [prod_mul_distrib, mul_assoc]
    _ ≤ Real.exp (∑ G ∈ 𝒳, (Real.exp (t G) - 1) * a G) * ∑ ω ∈ F, p ω := by
        refine mul_le_mul_of_nonneg_right ?_ h.total_nonneg
        rw [Real.exp_sum]
        exact prod_le_prod₀
          (fun G hG ↦ add_nonneg (mul_nonneg (ht1 G hG) (h.activity_nonneg G hG)) zero_le_one)
          fun G _ ↦ Real.add_one_le_exp _

/-- **A sum over the groups that are present is rarely large.** -/
theorem IsRare.mass_ge_le (h : IsRare F p fam 𝒳 a) {t : X → ℝ} (ht : ∀ G ∈ 𝒳, 0 ≤ t G) (s : ℝ) :
    mass F p (fun ω ↦ s ≤ ∑ G ∈ fam ω, t G) ≤
      Real.exp (∑ G ∈ 𝒳, (Real.exp (t G) - 1) * a G - s) * ∑ ω ∈ F, p ω := by
  have h1 : mass F p (fun ω ↦ s ≤ ∑ G ∈ fam ω, t G) ≤
      Real.exp (-s) * ∑ ω ∈ F, p ω * Real.exp (∑ G ∈ fam ω, t G) := by
    rw [mass, mul_sum]
    refine sum_le_sum fun ω hω ↦ ?_
    have h0 := h.nonneg ω hω
    split_ifs with hs
    · have h2 : 1 ≤ Real.exp (-s) * Real.exp (∑ G ∈ fam ω, t G) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc p ω = p ω * 1 := (mul_one _).symm
        _ ≤ p ω * (Real.exp (-s) * Real.exp (∑ G ∈ fam ω, t G)) :=
            mul_le_mul_of_nonneg_left h2 h0
        _ = Real.exp (-s) * (p ω * Real.exp (∑ G ∈ fam ω, t G)) := by ring
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg h0 (Real.exp_pos _).le)
  refine h1.trans ((mul_le_mul_of_nonneg_left (h.sum_mul_exp_le ht) (Real.exp_pos _).le).trans
    (le_of_eq ?_))
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The same bound together with the presence of one group `G₀`.  The number `r` can be chosen; it
is gained in the exponent as long as `exp (t G₀ + r) * a G₀` is not large. -/
theorem IsRare.mass_mem_ge_le (h : IsRare F p fam 𝒳 a) {t : X → ℝ} (ht : ∀ G ∈ 𝒳, 0 ≤ t G)
    {G₀ : X} (hG₀ : G₀ ∈ 𝒳) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    mass F p (fun ω ↦ G₀ ∈ fam ω ∧ s ≤ ∑ G ∈ fam ω, t G) ≤
      Real.exp (∑ G ∈ 𝒳, (Real.exp (t G) - 1) * a G + Real.exp (t G₀ + r) * a G₀ - (s + r)) *
        ∑ ω ∈ F, p ω := by
  classical
  have ht' : ∀ G ∈ 𝒳, 0 ≤ t G + if G = G₀ then r else 0 := fun G hG ↦ by
    have h1 := ht G hG
    split_ifs <;> linarith
  have h1 := h.mass_ge_le ht' (s + r)
  have h2 : mass F p (fun ω ↦ G₀ ∈ fam ω ∧ s ≤ ∑ G ∈ fam ω, t G) ≤
      mass F p (fun ω ↦ s + r ≤ ∑ G ∈ fam ω, (t G + if G = G₀ then r else 0)) := by
    refine mass_mono h.nonneg fun ω _ hω ↦ ?_
    have h3 : s + r ≤ ∑ G ∈ fam ω, (t G + if G = G₀ then r else 0) := by
      rw [sum_add_distrib, sum_ite_eq' (fam ω) G₀ fun _ ↦ r, ite_eq_left hω.1]
      linarith [hω.2]
    exact h3
  refine h2.trans (h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h.total_nonneg))
  have h3 : ∑ G ∈ 𝒳, (Real.exp (t G + if G = G₀ then r else 0) - 1) * a G ≤
      ∑ G ∈ 𝒳, ((Real.exp (t G) - 1) * a G +
        if G = G₀ then Real.exp (t G₀ + r) * a G₀ else 0) := by
    refine sum_le_sum fun G hG ↦ ?_
    by_cases hG' : G = G₀
    · rw [ite_eq_left hG', ite_eq_left hG', hG']
      have h4 := h.activity_nonneg G₀ hG₀
      have h5 := Real.one_le_exp (ht G₀ hG₀)
      have h6 := mul_nonneg (sub_nonneg.2 h5) h4
      linarith
    · rw [ite_eq_right hG', ite_eq_right hG', add_zero, add_zero]
  rw [sum_add_distrib, sum_ite_eq' 𝒳 G₀ fun _ ↦ Real.exp (t G₀ + r) * a G₀, ite_eq_left hG₀] at h3
  linarith

end Rare

/-! ## The setting: groups over cells -/

/-- Groups over cells, and what is known about each single group. -/
structure Setting (X C : Type*) where
  /-- all groups that can occur -/
  groups : Finset X
  /-- all cells over which there can be walls -/
  cells : Finset C
  /-- the size of a group -/
  size : X → ℕ
  /-- how much of the group `G` lies over the cell `v` or next to it -/
  amount : X → C → ℕ
  /-- the group `G` covers or surrounds the cell `u` -/
  around : C → X → Prop
  /-- how much a wall over `v` counts for the cell `u`, for instance `exp (-dist u v)` -/
  near : C → C → ℝ
  /-- a bound for the rows and the columns of `near` -/
  A : ℝ
  /-- a bound for `amount`, in terms of the size -/
  K : ℝ
  A_pos : 0 < A
  K_pos : 0 < K
  near_nonneg : ∀ u v, 0 ≤ near u v
  sum_near_le : ∀ (u : C) (U : Finset C), ∑ v ∈ U, near u v ≤ A
  sum_near_le' : ∀ (v : C) (U : Finset C), ∑ u ∈ U, near u v ≤ A
  sum_amount_le : ∀ G ∈ groups, ∑ v ∈ cells, (amount G v : ℝ) ≤ K * size G
  exists_amount : ∀ G ∈ groups, ∃ v ∈ cells, amount G v ≠ 0

namespace Setting

variable (S : Setting X C)

/-- The activity of a group. -/
noncomputable def activity (b : ℝ) (G : X) : ℝ :=
  Real.exp (-(b * S.size G))

open scoped Classical in
/-- **Few groups.**  With `b / 2` in place of `b`, the activities of all groups over or next to a
given cell add up to at most `1`, and so do those of all groups that cover or surround it. -/
structure FewGroups (b : ℝ) : Prop where
  over_le : ∀ v ∈ S.cells,
    ∑ G ∈ S.groups, (if S.amount G v = 0 then 0 else S.activity (b / 2) G) ≤ 1
  around_le : ∀ u ∈ S.cells,
    ∑ G ∈ S.groups, (if S.around u G then S.activity (b / 2) G else 0) ≤ 1

/-- What the group `G` adds to the load of `J`. -/
noncomputable def pull (J : Finset C) (G : X) : ℝ :=
  ∑ u ∈ J, ∑ v ∈ S.cells, (S.amount G v : ℝ) * S.near u v

/-- The *load* of the set `J` of cells: how much is seen from `J` if the groups in `𝒯` are present.
Each cell counts at least `1`. -/
noncomputable def load (𝒯 : Finset X) (J : Finset C) : ℝ :=
  ∑ u ∈ J, ∑ v ∈ S.cells, (1 + ∑ G ∈ 𝒯, (S.amount G v : ℝ)) * S.near u v

/-- The constant in front of the bound for the load. -/
noncomputable def c : ℝ :=
  S.A * (1 + 2 * S.K)

/-- The cells over which, or next to which, there are walls of `G`. -/
def support (G : X) : Finset C :=
  S.cells.filter fun v ↦ S.amount G v ≠ 0

open scoped Classical in
/-- **Typical families.**  All groups are small, the groups around each cell are small together, and
the load is not large for the sets in `𝒥` and for the support of each group. -/
structure IsTypical (M h s : ℝ) (𝒥 : Finset (Finset C)) (𝒯 : Finset X) : Prop where
  size_le : ∀ G ∈ 𝒯, (S.size G : ℝ) ≤ M
  around_le : ∀ u ∈ S.cells, ∑ G ∈ 𝒯, (if S.around u G then (S.size G : ℝ) else 0) ≤ h
  load_le : ∀ J ∈ 𝒥, S.load 𝒯 J ≤ S.c * (#J + s)
  load_support_le : ∀ G ∈ 𝒯, S.load 𝒯 (S.support G) ≤ S.c * (#(S.support G) + s)

/-! ## The load -/

theorem activity_pos (b : ℝ) (G : X) : 0 < S.activity b G :=
  Real.exp_pos _

theorem pull_nonneg (J : Finset C) (G : X) : 0 ≤ S.pull J G :=
  sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (S.near_nonneg u v)

theorem load_mono {𝒯 𝒯' : Finset X} (h : 𝒯' ⊆ 𝒯) (J : Finset C) : S.load 𝒯' J ≤ S.load 𝒯 J := by
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (S.near_nonneg u v)
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Nat.cast_nonneg _

/-- A typical family stays typical if groups are taken away. -/
theorem IsTypical.mono {S : Setting X C} {M h s : ℝ} {𝒥 : Finset (Finset C)} {𝒯 𝒯' : Finset X}
    (hT : S.IsTypical M h s 𝒥 𝒯) (hsub : 𝒯' ⊆ 𝒯) : S.IsTypical M h s 𝒥 𝒯' where
  size_le G hG := hT.size_le G (hsub hG)
  around_le u hu := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun G _ _ ↦ ?_).trans (hT.around_le u hu)
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  load_le J hJ := (S.load_mono hsub J).trans (hT.load_le J hJ)
  load_support_le G hG := (S.load_mono hsub _).trans (hT.load_support_le G (hsub hG))

theorem load_le_add (𝒯 : Finset X) (J : Finset C) :
    S.load 𝒯 J ≤ S.A * #J + ∑ G ∈ 𝒯, S.pull J G := by
  have h1 : S.load 𝒯 J = ∑ u ∈ J, ∑ v ∈ S.cells, S.near u v + ∑ G ∈ 𝒯, S.pull J G := by
    have h2 : ∑ G ∈ 𝒯, S.pull J G =
        ∑ u ∈ J, ∑ v ∈ S.cells, (∑ G ∈ 𝒯, (S.amount G v : ℝ)) * S.near u v := by
      simp only [pull, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun u _ ↦ sum_comm
    rw [h2, ← sum_add_distrib, load]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by ring
  have h3 : ∑ u ∈ J, ∑ v ∈ S.cells, S.near u v ≤ S.A * #J := by
    refine (sum_le_sum fun u _ ↦ S.sum_near_le u S.cells).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  linarith

theorem amount_le_size {G : X} (hG : G ∈ S.groups) {v : C} (hv : v ∈ S.cells) :
    (S.amount G v : ℝ) ≤ S.K * S.size G :=
  (single_le_sum (f := fun v ↦ (S.amount G v : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hv).trans
    (S.sum_amount_le G hG)

theorem pull_le {G : X} (hG : G ∈ S.groups) (J : Finset C) :
    S.pull J G ≤ S.A * S.K * S.size G := by
  have h1 : S.pull J G = ∑ v ∈ S.cells, (S.amount G v : ℝ) * ∑ u ∈ J, S.near u v := by
    simp only [pull, mul_sum]
    exact sum_comm
  have h2 : ∑ v ∈ S.cells, (S.amount G v : ℝ) * ∑ u ∈ J, S.near u v ≤
      ∑ v ∈ S.cells, (S.amount G v : ℝ) * S.A :=
    sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (S.sum_near_le' v J) (Nat.cast_nonneg _)
  have h3 : (∑ v ∈ S.cells, (S.amount G v : ℝ)) * S.A ≤ S.K * S.size G * S.A :=
    mul_le_mul_of_nonneg_right (S.sum_amount_le G hG) S.A_pos.le
  rw [← sum_mul] at h2
  rw [h1]
  linarith

/-- The walls over one cell, in the mean. -/
theorem sum_amount_mul_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b) {v : C} (hv : v ∈ S.cells) :
    ∑ G ∈ S.groups, (S.amount G v : ℝ) * S.activity (3 * b / 4) G ≤ S.K := by
  have h1 : ∀ G ∈ S.groups, (S.amount G v : ℝ) * S.activity (3 * b / 4) G ≤
      S.K * if S.amount G v = 0 then 0 else S.activity (b / 2) G := by
    intro G hG
    split_ifs with h0
    · rw [h0, Nat.cast_zero, zero_mul, mul_zero]
    · have h2 : (S.size G : ℝ) * Real.exp (-(b / 4 * S.size G)) ≤ 1 := by
        have h3 : (S.size G : ℝ) ≤ Real.exp (b / 4 * S.size G) := by
          have h4 := Real.add_one_le_exp (b / 4 * (S.size G : ℝ))
          have h5 : (0 : ℝ) ≤ S.size G := Nat.cast_nonneg _
          have h6 : 1 * (S.size G : ℝ) ≤ b / 4 * S.size G :=
            mul_le_mul_of_nonneg_right (by linarith) h5
          linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h3
      have h3 : S.activity (3 * b / 4) G =
          Real.exp (-(b / 4 * S.size G)) * S.activity (b / 2) G := by
        rw [activity, activity, ← Real.exp_add]
        congr 1
        ring
      have h4 := S.activity_pos (b / 2) G
      calc (S.amount G v : ℝ) * S.activity (3 * b / 4) G
          ≤ S.K * S.size G * S.activity (3 * b / 4) G :=
            mul_le_mul_of_nonneg_right (S.amount_le_size hG hv) (S.activity_pos _ G).le
        _ = S.K * (S.size G * Real.exp (-(b / 4 * S.size G))) * S.activity (b / 2) G := by
            rw [h3]
            ring
        _ ≤ S.K * 1 * S.activity (b / 2) G :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 S.K_pos.le) h4.le
        _ = S.K * S.activity (b / 2) G := by rw [mul_one]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right S.K_pos.le (hS.over_le v hv)

/-- What is added to the load of `J`, in the mean. -/
theorem sum_pull_mul_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b) (J : Finset C) :
    ∑ G ∈ S.groups, S.pull J G * S.activity (3 * b / 4) G ≤ S.A * S.K * #J := by
  have h1 : ∑ G ∈ S.groups, S.pull J G * S.activity (3 * b / 4) G =
      ∑ u ∈ J, ∑ v ∈ S.cells,
        S.near u v * ∑ G ∈ S.groups, (S.amount G v : ℝ) * S.activity (3 * b / 4) G := by
    simp only [pull, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ ↦ sum_congr rfl fun G _ ↦ by ring
  have h2 : ∀ u ∈ J, ∑ v ∈ S.cells,
      S.near u v * ∑ G ∈ S.groups, (S.amount G v : ℝ) * S.activity (3 * b / 4) G ≤ S.A * S.K := by
    intro u _
    have h3 : ∑ v ∈ S.cells,
        S.near u v * ∑ G ∈ S.groups, (S.amount G v : ℝ) * S.activity (3 * b / 4) G ≤
          ∑ v ∈ S.cells, S.near u v * S.K :=
      sum_le_sum fun v hv ↦
        mul_le_mul_of_nonneg_left (S.sum_amount_mul_le hb hS hv) (S.near_nonneg u v)
    rw [← sum_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (S.sum_near_le u S.cells) S.K_pos.le)
  rw [h1]
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ## The load is rarely large -/

/-- `exp t - 1 ≤ t * exp t`. -/
theorem exp_sub_one_le (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  linarith

/-- The exponent with which the groups are weighted. -/
noncomputable def tilt (b : ℝ) (J : Finset C) (G : X) : ℝ :=
  b / (4 * (S.A * S.K)) * S.pull J G

theorem tilt_const (b x : ℝ) :
    b / (4 * (S.A * S.K)) * (S.A * S.K * x) = b / 4 * x := by
  have h1 : 4 * (S.A * S.K) ≠ 0 :=
    (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos S.A_pos S.K_pos)).ne'
  rw [div_mul_eq_mul_div, div_eq_iff h1]
  ring

theorem tilt_nonneg {b : ℝ} (hb : 4 ≤ b) (J : Finset C) (G : X) : 0 ≤ S.tilt b J G := by
  have h1 := mul_pos S.A_pos S.K_pos
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (S.pull_nonneg J G)

theorem tilt_le {b : ℝ} (hb : 4 ≤ b) {G : X} (hG : G ∈ S.groups) (J : Finset C) :
    S.tilt b J G ≤ b / 4 * S.size G := by
  have h1 := mul_pos S.A_pos S.K_pos
  rw [← S.tilt_const b (S.size G)]
  exact mul_le_mul_of_nonneg_left (S.pull_le hG J) (div_nonneg (by linarith) (by linarith))

theorem sum_exp_tilt_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b) (J : Finset C) :
    ∑ G ∈ S.groups, (Real.exp (S.tilt b J G) - 1) * S.activity b G ≤ b / 4 * #J := by
  have h1 := mul_pos S.A_pos S.K_pos
  have h2 : ∀ G ∈ S.groups, (Real.exp (S.tilt b J G) - 1) * S.activity b G ≤
      b / (4 * (S.A * S.K)) * (S.pull J G * S.activity (3 * b / 4) G) := by
    intro G hG
    have h3 := S.tilt_nonneg hb J G
    have h4 : Real.exp (S.tilt b J G) * S.activity b G ≤ S.activity (3 * b / 4) G := by
      rw [activity, activity, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h5 := S.tilt_le hb hG J
      linarith
    calc (Real.exp (S.tilt b J G) - 1) * S.activity b G
        ≤ S.tilt b J G * Real.exp (S.tilt b J G) * S.activity b G :=
          mul_le_mul_of_nonneg_right (exp_sub_one_le _) (S.activity_pos b G).le
      _ = S.tilt b J G * (Real.exp (S.tilt b J G) * S.activity b G) := mul_assoc _ _ _
      _ ≤ S.tilt b J G * S.activity (3 * b / 4) G := mul_le_mul_of_nonneg_left h4 h3
      _ = b / (4 * (S.A * S.K)) * (S.pull J G * S.activity (3 * b / 4) G) := by
          rw [tilt, mul_assoc]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  rw [← S.tilt_const b #J]
  exact mul_le_mul_of_nonneg_left (S.sum_pull_mul_le hb hS J)
    (div_nonneg (by linarith) (by linarith))

/-- If the load is large, then so is the sum of the exponents. -/
theorem le_sum_tilt {b : ℝ} (hb : 4 ≤ b) {𝒯 : Finset X} {J : Finset C} {s : ℝ} (hs : 0 ≤ s)
    (h : S.c * (#J + s) < S.load 𝒯 J) : b / 2 * (#J + s) ≤ ∑ G ∈ 𝒯, S.tilt b J G := by
  have h1 := mul_pos S.A_pos S.K_pos
  have h2 := S.load_le_add 𝒯 J
  have h3 := mul_nonneg S.A_pos.le hs
  have h4 : 2 * (S.A * S.K) * (#J + s) ≤ ∑ G ∈ 𝒯, S.pull J G := by
    rw [c] at h
    linarith
  have h5 : b / 2 * (#J + s) = b / (4 * (S.A * S.K)) * (2 * (S.A * S.K) * (#J + s)) := by
    calc b / 2 * (#J + s) = b / 4 * (2 * (#J + s)) := by ring
      _ = b / (4 * (S.A * S.K)) * (S.A * S.K * (2 * (#J + s))) := (S.tilt_const b _).symm
      _ = b / (4 * (S.A * S.K)) * (2 * (S.A * S.K) * (#J + s)) := by ring
  have h6 : ∑ G ∈ 𝒯, S.tilt b J G = b / (4 * (S.A * S.K)) * ∑ G ∈ 𝒯, S.pull J G := by
    rw [mul_sum]
    rfl
  rw [h5, h6]
  exact mul_le_mul_of_nonneg_left h4 (div_nonneg (by linarith) (by linarith))

section Law

variable {F : Finset Ω} {p : Ω → ℝ} {fam : Ω → Finset X}

/-- **The load is rarely large.** -/
theorem mass_load_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b)
    (h : IsRare F p fam S.groups (S.activity b)) (J : Finset C) {s : ℝ} (hs : 0 ≤ s) :
    mass F p (fun ω ↦ S.c * (#J + s) < S.load (fam ω) J) ≤
      Real.exp (-(b / 4 * (#J + 2 * s))) * ∑ ω ∈ F, p ω := by
  have h0 : mass F p (fun ω ↦ S.c * (#J + s) < S.load (fam ω) J) ≤
      mass F p (fun ω ↦ b / 2 * (#J + s) ≤ ∑ G ∈ fam ω, S.tilt b J G) :=
    mass_mono h.nonneg fun ω _ hω ↦ S.le_sum_tilt hb hs hω
  refine h0.trans ((h.mass_ge_le (fun G _ ↦ S.tilt_nonneg hb J G) _).trans ?_)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h.total_nonneg
  have h1 := S.sum_exp_tilt_le hb hS J
  linarith

/-- The same bound together with the presence of one group. -/
theorem mass_mem_load_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b)
    (h : IsRare F p fam S.groups (S.activity b)) {G : X} (hG : G ∈ S.groups) (J : Finset C)
    {s : ℝ} (hs : 0 ≤ s) :
    mass F p (fun ω ↦ G ∈ fam ω ∧ S.c * (#J + s) < S.load (fam ω) J) ≤
      Real.exp (1 - b / 2 * s) * S.activity (b / 2) G * ∑ ω ∈ F, p ω := by
  have h0 : (0 : ℝ) ≤ S.size G := Nat.cast_nonneg _
  have hr : 0 ≤ b / 2 * (S.size G : ℝ) := mul_nonneg (by linarith) h0
  have h6 : mass F p (fun ω ↦ G ∈ fam ω ∧ S.c * (#J + s) < S.load (fam ω) J) ≤
      mass F p (fun ω ↦ G ∈ fam ω ∧ b / 2 * (#J + s) ≤ ∑ G ∈ fam ω, S.tilt b J G) :=
    mass_mono h.nonneg fun ω _ hω ↦ ⟨hω.1, S.le_sum_tilt hb hs hω.2⟩
  refine h6.trans ((h.mass_mem_ge_le (fun G _ ↦ S.tilt_nonneg hb J G) hG hr _).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ h.total_nonneg
  have h1 := S.sum_exp_tilt_le hb hS J
  have h2 : Real.exp (S.tilt b J G + b / 2 * S.size G) * S.activity b G ≤ 1 := by
    rw [activity, ← Real.exp_add]
    refine Real.exp_le_one_iff.2 ?_
    have h3 := S.tilt_le hb hG J
    have h4 : 0 ≤ b / 4 * (S.size G : ℝ) := mul_nonneg (by linarith) h0
    linarith
  have h5 : 0 ≤ b / 4 * (#J : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h7 : Real.exp (1 - b / 2 * s) * S.activity (b / 2) G =
      Real.exp (1 - b / 2 * s - b / 2 * S.size G) := by
    rw [activity, ← Real.exp_add, ← sub_eq_add_neg]
  rw [h7]
  refine Real.exp_le_exp.2 ?_
  linarith

open scoped Classical in
/-- **The groups around a cell are rarely large together.** -/
theorem mass_around_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b)
    (h : IsRare F p fam S.groups (S.activity b)) {u : C} (hu : u ∈ S.cells) (r : ℝ) :
    mass F p (fun ω ↦ r < ∑ G ∈ fam ω, if S.around u G then (S.size G : ℝ) else 0) ≤
      Real.exp (1 - b / 4 * r) * ∑ ω ∈ F, p ω := by
  obtain ⟨t, ht⟩ : ∃ t : X → ℝ, ∀ G, t G =
      b / 4 * if S.around u G then (S.size G : ℝ) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hb0 : 0 ≤ b / 4 := by linarith
  have ht0 : ∀ G ∈ S.groups, 0 ≤ t G := fun G _ ↦ by
    rw [ht]
    refine mul_nonneg hb0 ?_
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  have h1 : mass F p (fun ω ↦ r < ∑ G ∈ fam ω, if S.around u G then (S.size G : ℝ) else 0) ≤
      mass F p (fun ω ↦ b / 4 * r ≤ ∑ G ∈ fam ω, t G) := by
    refine mass_mono h.nonneg fun ω _ hω ↦ ?_
    simp only [ht]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hω.le hb0
  refine h1.trans ((h.mass_ge_le ht0 _).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h.total_nonneg))
  have h2 : ∑ G ∈ S.groups, (Real.exp (t G) - 1) * S.activity b G ≤
      ∑ G ∈ S.groups, (if S.around u G then S.activity (b / 2) G else 0) := by
    refine sum_le_sum fun G _ ↦ ?_
    rw [ht]
    split_ifs
    · have h3 := S.activity_pos b G
      have h4 : Real.exp (b / 4 * S.size G) * S.activity b G ≤ S.activity (b / 2) G := by
        rw [activity, activity, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 : 0 ≤ b / 4 * (S.size G : ℝ) := mul_nonneg hb0 (Nat.cast_nonneg _)
        linarith
      linarith
    · rw [mul_zero, Real.exp_zero, sub_self, zero_mul]
  have h3 := hS.around_le u hu
  linarith

/-- The activities of all groups together, with `b / 2` in place of `b`. -/
theorem sum_activity_le {b : ℝ} (hS : S.FewGroups b) :
    ∑ G ∈ S.groups, S.activity (b / 2) G ≤ #S.cells := by
  have h0 : ∀ G v, (0 : ℝ) ≤ if S.amount G v = 0 then 0 else S.activity (b / 2) G := by
    intro G v
    split_ifs
    · exact le_rfl
    · exact (S.activity_pos _ G).le
  have h1 : ∑ G ∈ S.groups, S.activity (b / 2) G ≤
      ∑ G ∈ S.groups, ∑ v ∈ S.cells, if S.amount G v = 0 then 0 else S.activity (b / 2) G := by
    refine sum_le_sum fun G hG ↦ ?_
    obtain ⟨v, hv, h2⟩ := S.exists_amount G hG
    have h3 := single_le_sum (fun v _ ↦ h0 G v) hv
    rwa [ite_eq_right h2] at h3
  rw [sum_comm] at h1
  refine h1.trans ((sum_le_sum fun v hv ↦ hS.over_le v hv).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul, mul_one]

/-- **A large group is rare.** -/
theorem mass_large_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b)
    (h : IsRare F p fam S.groups (S.activity b)) (M : ℝ) :
    mass F p (fun ω ↦ ∃ G ∈ S.groups, G ∈ fam ω ∧ M < S.size G) ≤
      #S.cells * Real.exp (-(b / 2 * M)) * ∑ ω ∈ F, p ω := by
  have h1 : ∀ G ∈ S.groups, mass F p (fun ω ↦ G ∈ fam ω ∧ M < S.size G) ≤
      S.activity (b / 2) G * (Real.exp (-(b / 2 * M)) * ∑ ω ∈ F, p ω) := by
    intro G hG
    have h0 := h.total_nonneg
    by_cases hM : M < S.size G
    · have h3 : mass F p (fun ω ↦ G ∈ fam ω ∧ M < S.size G) ≤
          mass F p (fun ω ↦ G ∈ fam ω) :=
        mass_mono h.nonneg fun ω _ hω ↦ hω.1
      refine h3.trans ((h.mass_mem_le hG).trans ?_)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h0
      rw [activity, activity, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h2 := mul_le_mul_of_nonneg_left hM.le (by linarith : 0 ≤ b / 2)
      linarith
    · have h2 : mass F p (fun ω ↦ G ∈ fam ω ∧ M < S.size G) = 0 :=
        sum_eq_zero fun ω _ ↦ ite_eq_right fun hω ↦ hM hω.2
      rw [h2]
      exact mul_nonneg (S.activity_pos _ G).le (mul_nonneg (Real.exp_pos _).le h0)
  refine (mass_exists_le h.nonneg S.groups fun G ω ↦ G ∈ fam ω ∧ M < S.size G).trans
    ((sum_le_sum h1).trans ?_)
  rw [← sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (S.sum_activity_le hS)
    (mul_nonneg (Real.exp_pos _).le h.total_nonneg)

/-- **A family is rarely not typical.** -/
theorem mass_not_typical_le {b : ℝ} (hb : 4 ≤ b) (hS : S.FewGroups b)
    (h : IsRare F p fam S.groups (S.activity b)) (M r : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (𝒥 : Finset (Finset C)) :
    mass F p (fun ω ↦ ¬S.IsTypical M r s 𝒥 (fam ω)) ≤
      (#S.cells * Real.exp (-(b / 2 * M)) + #S.cells * Real.exp (1 - b / 4 * r) +
        #𝒥 * Real.exp (-(b / 2 * s)) + #S.cells * Real.exp (1 - b / 2 * s)) *
          ∑ ω ∈ F, p ω := by
  classical
  have h0 := h.total_nonneg
  -- the four ways to fail
  have h1 := S.mass_large_le hb hS h M
  have h2 : mass F p (fun ω ↦ ∃ u ∈ S.cells,
      r < ∑ G ∈ fam ω, if S.around u G then (S.size G : ℝ) else 0) ≤
        #S.cells * Real.exp (1 - b / 4 * r) * ∑ ω ∈ F, p ω := by
    refine (mass_exists_le h.nonneg _ _).trans
      ((sum_le_sum fun u hu ↦ S.mass_around_le hb hS h hu r).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  have h3 : mass F p (fun ω ↦ ∃ J ∈ 𝒥, S.c * (#J + s) < S.load (fam ω) J) ≤
      #𝒥 * Real.exp (-(b / 2 * s)) * ∑ ω ∈ F, p ω := by
    have h4 : ∀ J ∈ 𝒥, mass F p (fun ω ↦ S.c * (#J + s) < S.load (fam ω) J) ≤
        Real.exp (-(b / 2 * s)) * ∑ ω ∈ F, p ω := by
      intro J _
      refine (S.mass_load_le hb hS h J hs).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h0)
      have h5 : 0 ≤ b / 4 * (#J : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    refine (mass_exists_le h.nonneg _ _).trans ((sum_le_sum h4).trans (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, mul_assoc]
  have h4 : mass F p (fun ω ↦ ∃ G ∈ S.groups, G ∈ fam ω ∧
      S.c * (#(S.support G) + s) < S.load (fam ω) (S.support G)) ≤
        #S.cells * Real.exp (1 - b / 2 * s) * ∑ ω ∈ F, p ω := by
    refine (mass_exists_le h.nonneg _ _).trans
      ((sum_le_sum fun G hG ↦ S.mass_mem_load_le hb hS h hG (S.support G) hs).trans ?_)
    rw [← sum_mul, ← mul_sum, mul_comm (#S.cells : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (S.sum_activity_le hS) (Real.exp_pos _).le) h0
  -- one of them happens
  have h5 : mass F p (fun ω ↦ ¬S.IsTypical M r s 𝒥 (fam ω)) ≤
      mass F p (fun ω ↦ ((∃ G ∈ S.groups, G ∈ fam ω ∧ M < S.size G) ∨
        ∃ u ∈ S.cells, r < ∑ G ∈ fam ω, if S.around u G then (S.size G : ℝ) else 0) ∨
        ((∃ J ∈ 𝒥, S.c * (#J + s) < S.load (fam ω) J) ∨
        ∃ G ∈ S.groups, G ∈ fam ω ∧
          S.c * (#(S.support G) + s) < S.load (fam ω) (S.support G))) := by
    refine mass_mono h.nonneg fun ω hω hT ↦ ?_
    by_contra hno
    obtain ⟨h12, h34⟩ := not_or.1 hno
    obtain ⟨hn1, hn2⟩ := not_or.1 h12
    obtain ⟨hn3, hn4⟩ := not_or.1 h34
    exact hT
      { size_le := fun G hG ↦ not_lt.1 fun h6 ↦ hn1 ⟨G, h.subset ω hω hG, hG, h6⟩
        around_le := fun u hu ↦ not_lt.1 fun h6 ↦ hn2 ⟨u, hu, h6⟩
        load_le := fun J hJ ↦ not_lt.1 fun h6 ↦ hn3 ⟨J, hJ, h6⟩
        load_support_le := fun G hG ↦ not_lt.1 fun h6 ↦ hn4 ⟨G, h.subset ω hω hG, hG, h6⟩ }
  have h6 := h5.trans ((mass_or_le h.nonneg _ _).trans
    (add_le_add (mass_or_le h.nonneg _ _) (mass_or_le h.nonneg _ _)))
  linarith

end Law

end Setting

end ColdIsing.Typical
