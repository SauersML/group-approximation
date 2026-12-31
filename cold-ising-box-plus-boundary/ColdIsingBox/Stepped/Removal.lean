/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Clusters
public import ColdIsingBox.Ising.InterfaceWeight

/-!
# The weight of a stepped interface: removing standard groups

The energy of a stepped interface is `β` times its number of additional plaquettes, plus the sum of
the weights of the clusters of contours that touch it.

* `stepRemoval`: removing a standard group changes the weight by nearly `exp (β * m)`, where `m` is
  the excess of the group.
* `stepInfluence`: two standard groups hardly influence each other.

So the weight splits into the weight of the special group and a gas of standard groups, whose
interactions with each other and with the special group are summable.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site Bond bd spins cost contours mem_contours NoBubble Escapes)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder InSlab nearness nearness_eq)
open ColdIsing.InterfaceWeight (nearSum)

variable {k H : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {U : Finset (Site (k + 1))}
  {G G' : Finset (Cell k → Col)} {β : ℝ}

/-- The energy of an interface together with the influence of the contours around it. -/
noncomputable def stepEnergy (g : Cell k → ℤ) (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  β * ((cost (ground g) Λ U : ℝ) - cost (ground g) Λ ∅) +
    nearSum β Λ n (bd (spins (ground g) U))

/-- The weight of a stepped interface in the long cylinder over `Q`. -/
noncomputable def stepWeight (g : Cell k → ℤ) (β : ℝ) (Q : Finset (Site k)) (H : ℕ)
    (U : Finset (Site (k + 1))) : ℝ :=
  Real.exp (-stepEnergy g β (cylinder Q H H) (H / 4) U)

/-- The ground state is a staircase: heights `0` and `1`, finitely many finite walls, and from
each cell outside the base `Q` a line leads to infinity outside, along which the height does not
change.  The cylinder is high enough. -/
structure StepData (g : Cell k → ℤ) (Q : Finset (Site k)) (H : ℕ) : Prop where
  tame : Tame g
  zero_or_one : ∀ x, g x = 0 ∨ g x = 1
  out : Escapes (fun x ↦ (g x : ZMod 2)) Q
  high : 8 ≤ H

open scoped Classical in
/-- The sum over the clusters is the sum in `Ising/GroupGas`. -/
theorem nearSum_eq_cutSum (β : ℝ) (Λ : Finset (Site (k + 1))) (n : ℕ)
    (τ : Site (k + 1) → ZMod 2) :
    nearSum β Λ n (bd τ) = cutSum β (contours Λ) n τ fun _ ↦ True := by
  unfold nearSum cutSum
  refine Finset.sum_congr (Finset.ext fun K ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter, mem_cut]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have h := Compare.not_sees_iff (τ := τ) (K := K)
  constructor
  · rintro ⟨Γ, hΓ, hfar⟩
    refine ⟨?_, trivial⟩
    by_contra hcon
    exact hfar (h.1 hcon Γ hΓ)
  · rintro ⟨hs, -⟩
    by_contra hcon
    refine h.2 (fun Γ hΓ ↦ ?_) hs
    by_contra hf
    exact hcon ⟨Γ, hΓ, hf⟩

/-- The plaquettes of an interface in the slab. -/
theorem low_of_slab (hD : StepData g Q H) (hs : InSlab ((H : ℝ) / 2 + 1) U) (b : Bond (k + 1))
    (hb : bd (spins (ground g) U) b ≠ 0) :
    -(((H / 2 : ℕ) : ℤ) + 1 + 1) ≤ b.1 0 ∧ b.1 0 + 1 ≤ ((H / 2 : ℕ) : ℤ) + 1 + 1 := by
  refine bd_low hD.zero_or_one (by omega) (fun y hy ↦ ?_) hb
  obtain ⟨h₁, h₂⟩ := hs y hy
  have h₃ : -(H : ℝ) - 2 ≤ 2 * ((y 0 : ℤ) : ℝ) := by linarith
  have h₄ : 2 * ((y 0 : ℤ) : ℝ) ≤ (H : ℝ) := by linarith
  have h₅ : -(H : ℤ) - 2 ≤ 2 * y 0 := by exact_mod_cast h₃
  have h₆ : 2 * y 0 ≤ (H : ℤ) := by exact_mod_cast h₄
  omega

/-- Removing walls keeps the interface in the long cylinder, if it stays in the slab. -/
theorem remove_mem_of_slab (hk : 2 ≤ k) (hD : StepData g Q H)
    (hU : U ∈ stepInterfaces g (cylinder Q H H)) (A : Finset (Cell k → Col))
    (hs : InSlab ((H : ℝ) / 2 + 1) (removeW g U A)) :
    removeW g U A ∈ stepInterfaces g (cylinder Q H H) := by
  refine remove_mem hk hD.tame hD.zero_or_one hD.out hU A ?_ hs
  have h : (8 : ℝ) ≤ H := by exact_mod_cast hD.high
  linarith

/-- The two interfaces, with and without a standard group, as shifts of each other. -/
theorem change_of_removeW (hk : 2 ≤ k) (hD : StepData g Q H) (hG : G ⊆ walls g U)
    (hs : InSlab ((H : ℝ) / 2 + 1) U) (hs' : InSlab ((H : ℝ) / 2 + 1) (removeW g U G)) :
    ∃ h : Site k → ℤ,
      Compare.Shifted (↑(fat G) : Set (Site k)) h (spins (ground g) (removeW g U G))
          (spins (ground g) U) ∧
        Stays (↑(fat G) : Set (Site k)) h (contours (cylinder Q H H)) (H / 4)
          (spins (ground g) (removeW g U G)) ∧
        Stays (↑(fat G) : Set (Site k)) (-h) (contours (cylinder Q H H)) (H / 4)
          (spins (ground g) U) := by
  have h := shifted_removeW hk hD.tame hG
  have hroom : ((H / 2 : ℕ) : ℤ) + 1 + 1 + ((H / 4 : ℕ) : ℤ) ≤ (H : ℤ) := by
    have := hD.high
    omega
  exact ⟨_, h, stays_cylinder (by omega) h (low_of_slab hD hs) hroom,
    stays_cylinder (by omega) h.symm (low_of_slab hD hs') hroom⟩

theorem linked_of_mem {Λ : Finset (Site (k + 1))} :
    ∀ Γ ∈ contours Λ, LinkedSets.Linked Contours.near Γ :=
  fun _ hΓ ↦ (mem_contours.1 hΓ).2.2

/-- The excess of a standard group is at least one. -/
theorem one_le_excess (hk : 2 ≤ k) (hD : StepData g Q H) (hG : G ∈ stdGroups g U) :
    1 ≤ ∑ b ∈ G, excess b := by
  have P := facts_of_two_le hk
  have hF := isFamily_walls hk hD.tame U
  have hone : ∀ b ∈ G, 1 ≤ excess b := by
    intro b hb
    have hbs := hF.standard b (stdGroups_subset hG hb)
    have h₁ := two_mul_size_le hbs.config
    have h₂ := ncard_bad_le_size hbs.config
    have h₃ : 0 < (bad b).ncard :=
      (Set.ncard_pos (finite_bad hbs.config)).2 (P.nonempty hbs.wall)
    omega
  obtain ⟨b, hb⟩ := (isGroup_of_std hG).nonempty
  exact (hone b hb).trans (Finset.single_le_sum (f := excess)
    (fun c hc ↦ zero_le_one.trans (hone c hc)) hb)

theorem spins_eq_compose (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    spins (ground g) U = Columns.spinsOf (compose (baseWall g U) (walls g U)) := by
  rw [cols_eq_compose hk hg, spinsOf_cols]

theorem spins_removeW (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1)))
    (A : Finset (Cell k → Col)) :
    spins (ground g) (removeW g U A) =
      Columns.spinsOf (compose (baseWall g U) (walls g U \ A)) := by
  rw [← cols_remove hk hg, spinsOf_cols]

/-- The clusters over a standard group, in the interface with or without other walls. -/
theorem exists_over_std (hk : 2 ≤ k) : ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 64 * ((k + 1 : ℕ) : ℝ) ≤ β →
    ∀ (g : Cell k → ℤ) (U : Finset (Site (k + 1))) (G A : Finset (Cell k → Col))
      (Λ : Finset (Site (k + 1))) (n : ℕ), Tame g → G ∈ stdGroups g U →
        cutAbs β (contours Λ) n (spins (ground g) (removeW g U A))
            (Over (↑(fat G) : Set (Site k))) ≤
          D * Real.exp (-(β / 8)) * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  obtain ⟨C, hC, hone⟩ := exists_one_group hk
  refine ⟨16 * ((k + 1 : ℕ) : ℝ) * 3 ^ k * C, by positivity,
    fun β hβ g U G A Λ n hg hG ↦ ?_⟩
  refine over_le_of_sum hk hβ fun α hα ↦ ?_
  rw [spins_removeW hk hg]
  exact hone α hα g _ _ _ G Λ (isFamily_walls hk hg U) Finset.sdiff_subset (stdGroups_subset hG)
    (isGroup_of_std hG)

/-- The clusters over two standard groups. -/
theorem exists_both_std (hk : 2 ≤ k) : ∃ D : ℝ, 0 < D ∧ ∀ β : ℝ, 64 * ((k + 1 : ℕ) : ℝ) ≤ β →
    ∀ (g : Cell k → ℤ) (U : Finset (Site (k + 1))) (G G' A : Finset (Cell k → Col))
      (Λ : Finset (Site (k + 1))) (n : ℕ), Tame g → G ∈ stdGroups g U → G' ∈ stdGroups g U →
        G ≠ G' →
        cutAbs β (contours Λ) n (spins (ground g) (removeW g U A))
            (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
          D * Real.exp (-(β / 8)) *
            ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(β / 64 * dist u u')) := by
  obtain ⟨C, hC, htwo⟩ := exists_two_groups hk
  refine ⟨16 * ((k + 1 : ℕ) : ℝ) * (3 ^ k * 3 ^ k) * C, by positivity,
    fun β hβ g U G G' A Λ n hg hG hG' hne ↦ ?_⟩
  refine both_le_of_sum hk hβ fun α hα hhalf ↦ ?_
  rw [spins_removeW hk hg, ← hhalf]
  exact htwo α hα g _ _ _ G G' Λ (isFamily_walls hk hg U) Finset.sdiff_subset
    (stdGroups_subset hG) (stdGroups_subset hG') (isGroup_of_std hG) (isGroup_of_std hG') hne

theorem removeW_empty (hk : 2 ≤ k) (hg : Tame g) (U : Finset (Site (k + 1))) :
    spins (ground g) (removeW g U ∅) = spins (ground g) U := by
  rw [spins_removeW hk hg, Finset.sdiff_empty, ← spins_eq_compose hk hg]

/-- **Removing a standard group** multiplies the weight of a stepped interface by nearly
`exp (β * m)`, where `m` is the excess of the group. -/
theorem stepRemoval (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ) (Q : Finset (Site k))
    (H : ℕ), StepData g Q H → ∀ U ∈ stepInterfaces g (cylinder Q H H), ∀ G ∈ stdGroups g U,
      InSlab ((H : ℝ) / 2 + 1) U → InSlab ((H : ℝ) / 2 + 1) (removeW g U G) →
        Real.exp (-((β + 1) * (∑ b ∈ G, excess b : ℤ))) *
            stepWeight g β Q H (removeW g U G) ≤ stepWeight g β Q H U ∧
          stepWeight g β Q H U ≤
            Real.exp (-((β - 1) * (∑ b ∈ G, excess b : ℤ))) *
              stepWeight g β Q H (removeW g U G) := by
  obtain ⟨D, hD0, hover⟩ := exists_over_std hk
  refine ⟨max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (2 * D)), fun β hβ g Q H hD U hU G hG hs hs' ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (2 * D) ≤ β := (le_max_right _ _).trans hβ
  have hone := one_le_excess hk hD hG
  have hV := remove_mem_of_slab hk hD hU G hs'
  have hUsub := ((mem_stepInterfaces hk).1 hU).1
  have hVsub := ((mem_stepInterfaces hk).1 hV).1
  have hgain := cost_remove hk hD.tame hUsub (stdGroups_subset hG) hVsub
  obtain ⟨h, hshift, hstay, hstay'⟩ := change_of_removeW hk hD (stdGroups_subset hG) hs hs'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((∑ b ∈ G, excess b : ℤ) : ℝ) := ⟨_, rfl⟩
  have hm₀ : 0 ≤ m := by
    rw [hm]
    exact Int.cast_nonneg (zero_le_one.trans hone)
  have hcl : |nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) U)) -
      nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) (removeW g U G)))| ≤ m := by
    rw [nearSum_eq_cutSum, nearSum_eq_cutSum]
    have h := abs_cutSum_sub_le (β := β) hshift linked_of_mem hstay hstay'
    have a₁ : cutAbs β (contours (cylinder Q H H)) (H / 4) (spins (ground g) U)
        (Over (↑(fat G) : Set (Site k))) ≤ D * Real.exp (-(β / 8)) * m := by
      rw [hm, ← removeW_empty hk hD.tame U]
      exact hover β hβ₁ g U G ∅ _ _ hD.tame hG
    have a₂ : cutAbs β (contours (cylinder Q H H)) (H / 4) (spins (ground g) (removeW g U G))
        (Over (↑(fat G) : Set (Site k))) ≤ D * Real.exp (-(β / 8)) * m := by
      rw [hm]
      exact hover β hβ₁ g U G G _ _ hD.tame hG
    have a₃ : 2 * D * Real.exp (-(β / 8)) ≤ 1 := mul_exp_neg_le_one (by linarith)
    have a₄ := mul_le_mul_of_nonneg_right a₃ hm₀
    linarith
  have hcost : (cost (ground g) (cylinder Q H H) U : ℝ) =
      cost (ground g) (cylinder Q H H) (removeW g U G) + m := by
    rw [hm]
    exact_mod_cast hgain
  have hcl' := abs_le.1 hcl
  constructor
  · unfold stepWeight stepEnergy
    rw [← Real.exp_add, ← hm, hcost]
    exact Real.exp_le_exp.2 (by linarith [hcl'.2])
  · unfold stepWeight stepEnergy
    rw [← Real.exp_add, ← hm, hcost]
    exact Real.exp_le_exp.2 (by linarith [hcl'.1])

/-- **Two standard groups hardly influence each other.** -/
theorem stepInfluence (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ)
    (Q : Finset (Site k)) (H : ℕ), StepData g Q H → ∀ U ∈ stepInterfaces g (cylinder Q H H),
      ∀ G ∈ stdGroups g U, ∀ G' ∈ stdGroups g U, G ≠ G' →
        InSlab ((H : ℝ) / 2 + 1) U → InSlab ((H : ℝ) / 2 + 1) (removeW g U G) →
        InSlab ((H : ℝ) / 2 + 1) (removeW g U G') →
        InSlab ((H : ℝ) / 2 + 1) (removeW g U (G ∪ G')) →
          |stepEnergy g β (cylinder Q H H) (H / 4) U -
              stepEnergy g β (cylinder Q H H) (H / 4) (removeW g U G) -
              stepEnergy g β (cylinder Q H H) (H / 4) (removeW g U G') +
              stepEnergy g β (cylinder Q H H) (H / 4) (removeW g U (G ∪ G'))| ≤
            nearness (β / 64) G G' := by
  obtain ⟨D, hD0, hboth⟩ := exists_both_std hk
  refine ⟨max (64 * ((k + 1 : ℕ) : ℝ)) (8 * (4 * D)),
    fun β hβ g Q H hD U hU G hG G' hG' hne hs hs₁ hs₂ hs₁₂ ↦ ?_⟩
  have hβ₁ : 64 * ((k + 1 : ℕ) : ℝ) ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : 8 * (4 * D) ≤ β := (le_max_right _ _).trans hβ
  have hg := hD.tame
  have e₁ : removeW g (removeW g U G) G' = removeW g U (G ∪ G') := removeW_removeW hk hg G G'
  have e₂ : removeW g (removeW g U G') G = removeW g U (G ∪ G') := by
    rw [removeW_removeW hk hg, Finset.union_comm]
  have hG₁ := mem_stdGroups_remove hk hg hG hG' hne.symm
  have hG₂ := mem_stdGroups_remove hk hg hG' hG hne
  -- the four changes
  obtain ⟨g₁, s₁, t₁⟩ := change_of_removeW hk hD (stdGroups_subset hG) hs hs₁
  obtain ⟨g₂, s₂, t₂⟩ := change_of_removeW hk hD (stdGroups_subset hG') hs hs₂
  obtain ⟨g₂', s₂', t₂'⟩ := change_of_removeW hk hD (stdGroups_subset hG₁) hs₁
    (by rw [e₁]; exact hs₁₂)
  obtain ⟨g₁', s₁', t₁'⟩ := change_of_removeW hk hD (stdGroups_subset hG₂) hs₂
    (by rw [e₂]; exact hs₁₂)
  rw [e₁] at s₂' t₂'
  rw [e₂] at s₁' t₁'
  -- the energies of the plaquettes cancel
  have hsub : ∀ V ∈ stepInterfaces g (cylinder Q H H), V ⊆ cylinder Q H H :=
    fun V hV ↦ ((mem_stepInterfaces hk).1 hV).1
  have hV₁ := remove_mem_of_slab hk hD hU G hs₁
  have hV₂ := remove_mem_of_slab hk hD hU G' hs₂
  have hV₁₂ := remove_mem_of_slab hk hD hU (G ∪ G') hs₁₂
  have n₁ := cost_remove hk hg (hsub U hU) (stdGroups_subset hG) (hsub _ hV₁)
  have n₂ := cost_remove hk hg (hsub U hU) (stdGroups_subset hG') (hsub _ hV₂)
  have n₃ := cost_remove hk hg (hsub _ hV₁) (stdGroups_subset hG₁)
    (by rw [e₁]; exact hsub _ hV₁₂)
  rw [e₁] at n₃
  have hgain : (cost (ground g) (cylinder Q H H) U : ℝ) -
      cost (ground g) (cylinder Q H H) (removeW g U G) -
      cost (ground g) (cylinder Q H H) (removeW g U G') +
      cost (ground g) (cylinder Q H H) (removeW g U (G ∪ G')) = 0 := by
    have h : (cost (ground g) (cylinder Q H H) U : ℤ) -
        cost (ground g) (cylinder Q H H) (removeW g U G) -
        cost (ground g) (cylinder Q H H) (removeW g U G') +
        cost (ground g) (cylinder Q H H) (removeW g U (G ∪ G')) = 0 := by omega
    exact_mod_cast h
  -- the clusters over both groups
  have hsep := separate_walls hk hg U
  have hnear : nearness (β / 64) G G' =
      ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(β / 64 * dist u u')) :=
    nearness_eq (fun b hb ↦ hsep.1 b (stdGroups_subset hG hb))
      (fun b hb ↦ hsep.1 b (stdGroups_subset hG' hb)) _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nearness (β / 64) G G' := ⟨_, rfl⟩
  have hN₀ : 0 ≤ N := by
    rw [hN, hnear]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun u' _ ↦ (Real.exp_pos _).le
  have hbound : ∀ A : Finset (Cell k → Col),
      cutAbs β (contours (cylinder Q H H)) (H / 4) (spins (ground g) (removeW g U A))
        (fun K ↦ Over (↑(fat G) : Set (Site k)) K ∧ Over (↑(fat G') : Set (Site k)) K) ≤
          D * Real.exp (-(β / 8)) * N := by
    intro A
    rw [hN, hnear]
    exact hboth β hβ₁ g U G G' A _ _ hg hG hG' hne
  have b₀ := hbound ∅
  rw [removeW_empty hk hg] at b₀
  have b₁ := hbound G
  have b₂ := hbound G'
  have b₁₂ := hbound (G ∪ G')
  have h := abs_cutSum_double_le (β := β) linked_of_mem s₁ s₁' s₂ s₂' t₁ t₁' t₂ t₂'
  have a₃ : 4 * D * Real.exp (-(β / 8)) ≤ 1 := mul_exp_neg_le_one (by linarith)
  have a₄ := mul_le_mul_of_nonneg_right a₃ hN₀
  have hcl : |nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) U)) -
      nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) (removeW g U G))) -
      nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) (removeW g U G'))) +
      nearSum β (cylinder Q H H) (H / 4) (bd (spins (ground g) (removeW g U (G ∪ G'))))| ≤
        N := by
    rw [nearSum_eq_cutSum, nearSum_eq_cutSum, nearSum_eq_cutSum, nearSum_eq_cutSum]
    linarith
  rw [← hN]
  unfold stepEnergy
  refine le_trans (le_of_eq (congrArg (fun r : ℝ ↦ |r|) ?_)) hcl
  linear_combination β * hgain

end ColdIsing.Stepped
