/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.StepPaths
public import ColdIsingBox.Stepped.Relax

/-!
# Nearly all stepped interfaces satisfy `StepSet`

Fix the base and a special group that stays near the level.  The standard groups are rare
(`stepGroups_rare`), so the flat interface made by their walls is typical with nearly full
probability (`exists_chance_not_typical`), and then the whole interface stays near the level.

* `flatOf_mem_capped`: the flat interface of the standard walls has small groups.
* `low_of_typical`: a typical interface is low.
* `exists_stepSet`: **the set of the interfaces with a typical flat part satisfies `StepSet`, and it
  has nearly full probability.**
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose GroupGas
open Contours (Site bd spins ind)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder mem_cylinder InSlab IsAllowed Sizes groupsOf groupExcess wallsOf
  chance AtScales)
open ColdIsing.TypicalInterfaces (IsTypical typicalInterfaces mem_typicalInterfaces cappedSetting
  allGroups mem_allGroups)

variable {k L H H₀ M R : ℕ} {g : Cell k → ℤ} {Q : Finset (Site k)} {b₀ : Cell k → Col}
  {S : Finset (Cell k → Col)} {U : Finset (Site (k + 1))}

/-- **The flat interface of the standard walls** has the standard groups as its groups. -/
theorem flatOf_mem_capped (hk : 2 ≤ k) (hD : StepData g Q H) (hQ : Sizes k L H₀ M Q)
    (hU : U ∈ stepClass g Q H M b₀ S) :
    flatOf g U ∈ Frame.capped M (cylinder Q H₀ H₀) ∧ groupsOf (flatOf g U) = stdGroups g U := by
  have had := admissible_of_mem hk hD hU
  obtain ⟨W, hW, e⟩ := Frame.exists_capped hk hQ had.allowed had.apart
  have hflat := Frame.flat_of_mem_capped hW
  have ew : Frame.wallsOf W = stdW g U := by
    ext b
    rw [Frame.mem_wallsOf, e]
    unfold stdW
    rw [Finset.mem_biUnion]
    rfl
  obtain ⟨-, hc, -⟩ := Frame.walls_of_interface hk hflat
  rw [ew] at hc
  have eW : flatOf g U = W := by
    refine eq_of_cols_eq (g := fun _ : Cell k ↦ (0 : ℤ)) ?_
    change cols 0 (flatOf g U) = cols 0 W
    rw [cols_flatOf hk hD.tame, ← frame_columns_eq]
    exact hc
  rw [eW]
  exact ⟨hW, e⟩

/-- **A stepped interface whose standard walls form a typical interface stays near the level.** -/
theorem low_of_typical (hk : 2 ≤ k) (hD : StepData g Q H) (hR : 1 ≤ R)
    (hlow : Low g R (compose b₀ S)) (hU : U ∈ stepClass g Q H M b₀ S) {r : ℝ} {E : ℕ}
    (hE : 1 ≤ E) (hrE : r ≤ E) (hs : InSlab r (flatOf g U)) :
    ∀ y ∈ U, |y 0| ≤ ((R + E + 1 : ℕ) : ℤ) := by
  have hg := hD.tame
  obtain ⟨-, hb, hSe, -⟩ := mem_stepClass.1 hU
  have eS : walls g U \ stdW g U = S := hSe
  have hlowT : Low (fun _ ↦ 0) E (Groups.conf (stdW g U)) := by
    intro x z hz
    rw [← cols_flatOf hk hg, ← frame_columns_eq]
    refine Frame.columns_iff.2 fun hmem ↦ ?_
    obtain ⟨h₁, h₂⟩ := hs _ hmem
    rw [Fin.cons_zero] at h₁ h₂
    have h₃ : -(E : ℝ) ≤ (z : ℝ) := by linarith
    have h₄ : (z : ℝ) + 1 ≤ (E : ℝ) := by linarith
    have h₅ : -(E : ℤ) ≤ z := by exact_mod_cast h₃
    have h₆ : z + 1 ≤ (E : ℤ) := by exact_mod_cast h₄
    omega
  have hcomp := low_compose (facts_of_two_le hk) (isFamily_walls hk hg U) (stdW_subset g U)
    (separate_stdW hk hg U) hD.zero_or_one hR hE hlowT (by rw [eS, hb]; exact hlow)
  intro y hy
  obtain ⟨x, z, e⟩ := Columns.exists_site y
  have hy0 : y 0 = z := by
    rw [e]
    rfl
  rw [hy0, abs_le]
  by_contra hcon
  have h₁ := hcomp x z (by omega)
  rw [cols_eq_compose hk hg] at h₁
  have h₂ : spins (ground g) U (site x z) = ground g (site x z) := by
    rw [spins_eq_cols, h₁]
    rfl
  have h₃ : ind U (site x z) = 0 := by
    have h₄ : ground g (site x z) + ind U (site x z) = ground g (site x z) + 0 := by
      rw [add_zero]
      exact h₂
    exact add_left_cancel h₄
  have h₅ : site x z ∈ U := by
    have e' : y = site x z := e
    rwa [e'] at hy
  exact (Contours.ind_ne_zero.2 h₅) h₃

/-- **The flat interface of the standard walls is rarely not typical**, given the special group. -/
theorem exists_chance_not_typical (hk : 2 ≤ k) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (g : Cell k → ℤ)
    (Q : Finset (Site k)) (L M H H₀ R : ℕ) (b₀ : Cell k → Col) (S : Finset (Cell k → Col)),
      StepData g Q H → Sizes k L H M Q → Sizes k L H₀ M Q → Room H R → Low g R (compose b₀ S) →
      ∀ m r s : ℝ, 0 ≤ r → 0 ≤ s → ∀ 𝒥 : Finset (Finset (Cell k)),
        chance (stepClass g Q H M b₀ S) (stepWeight g β Q H)
            (fun U ↦ ¬ IsTypical m r s 𝒥 (flatOf g U)) ≤
          (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (-((β - 1) / 2 * m)) +
            (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (1 - (β - 1) / 4 * r) +
            (𝒥.card : ℝ) * Real.exp (-((β - 1) / 2 * s)) +
            (((L + 2) ^ k : ℕ) : ℝ) * Real.exp (1 - (β - 1) / 2 * s) := by
  obtain ⟨β₁, hrare⟩ := stepGroups_rare hk
  obtain ⟨c₀, hfew⟩ := TypicalInterfaces.exists_fewGroups hk
  refine ⟨max β₁ (max (c₀ + 1) 5), fun β hβ g Q L M H H₀ R b₀ S hD hS hS₀ hR hlow m r s hr hs 𝒥 ↦ ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ₂ : c₀ + 1 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ₃ : 5 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hw : ∀ U ∈ stepClass g Q H M b₀ S, 0 ≤ stepWeight g β Q H U := fun U _ ↦ by
    unfold stepWeight
    exact (Real.exp_pos _).le
  have hfew' : (cappedSetting hk hS₀).FewGroups (β - 1) :=
    hfew (β - 1) (by linarith) L M Q hS₀.base (allGroups M (cylinder Q H₀ H₀))
      (TypicalInterfaces.isAllowed_of_mem_allGroups hk hS₀)
  have hsub : ∀ U ∈ stepClass g Q H M b₀ S, stdGroups g U ⊆ (cappedSetting hk hS₀).groups := by
    intro U hU G hG
    obtain ⟨h₁, h₂⟩ := flatOf_mem_capped hk hD hS₀ hU
    exact mem_allGroups.2 ⟨flatOf g U, h₁, by rw [h₂]; exact hG⟩
  have hisRare : Typical.IsRare (stepClass g Q H M b₀ S) (stepWeight g β Q H) (stdGroups g)
      (cappedSetting hk hS₀).groups ((cappedSetting hk hS₀).activity (β - 1)) := by
    refine
      { nonneg := hw
        subset := hsub
        activity_nonneg := fun G _ ↦ ((cappedSetting hk hS₀).activity_pos (β - 1) G).le
        mass_le := fun T hT ↦ ?_ }
    have h := TypicalInterfaces.mass_le_of_chance_le hw
      (hrare β hβ₁ g Q L H M R b₀ S hD hS hR hlow T)
    have e : ∏ G ∈ T, (cappedSetting hk hS₀).activity (β - 1) G =
        ∏ G ∈ T, Real.exp (-((β - 1) * groupExcess G)) :=
      Finset.prod_congr rfl fun G hG ↦ TypicalInterfaces.activity_setting hk hS₀.base
        (allGroups M (cylinder Q H₀ H₀)) (TypicalInterfaces.isAllowed_of_mem_allGroups hk hS₀)
        (β - 1) (hT hG)
    rw [e]
    exact h
  have h₁ := (cappedSetting hk hS₀).mass_not_typical_le (by linarith : 4 ≤ β - 1) hfew' hisRare
    m r hs 𝒥
  have e : (cappedSetting hk hS₀).cells.card = (L + 2) ^ k := TypicalInterfaces.card_wideBox k L
  rw [e] at h₁
  refine TypicalInterfaces.chance_le_of_mass_le hw (by positivity) (le_trans ?_ h₁)
  refine Typical.mass_mono hw fun U hU hT hT' ↦ hT ?_
  obtain ⟨h₂, h₃⟩ := flatOf_mem_capped hk hD hS₀ hU
  exact TypicalInterfaces.isTypical_of_setting hk hS₀ h₂ hr hs (by rw [h₃]; exact hT')

/-- **The interfaces whose flat part is typical** satisfy `StepSet`, and all but a small power of
`L` of the probability is on them, given the base and a special group near the level. -/
theorem exists_stepSet {m : ℕ} (hk : 2 ≤ m + 1) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ → ℝ,
    AtScales fun C β L ↦ ∀ (g : Cell (m + 1) → ℤ) (Q : Finset (Site (m + 1))) (H H₀ R : ℕ)
      (b₀ : Cell (m + 1) → Col) (S : Finset (Cell (m + 1) → Col))
      (𝒥 : Finset (Finset (Cell (m + 1)))),
      StepData g Q H → Sizes (m + 1) L H L Q → Sizes (m + 1) L H₀ L Q → Room H R → 1 ≤ R →
      Low g R (compose b₀ S) → (𝒥.card : ℝ) ≤ (L : ℝ) ^ a C →
      ∃ Ts ⊆ stepClass g Q H L b₀ S,
        StepSet g Q H (R + (⌊C * Real.log L / 8⌋₊ + 1) + 1)
          (typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀)) Ts ∧
        chance (stepClass g Q H L b₀ S) (stepWeight g β Q H) (fun U ↦ U ∉ Ts) ≤
          (L : ℝ) ^ (c - β / c) := by
  obtain ⟨β₀, hβ₀⟩ := exists_chance_not_typical (k := m + 1) hk
  refine ⟨2 * (m + 1 : ℕ) + 4, by positivity, fun a ↦ ?_⟩
  unfold AtScales
  refine (Filter.eventually_ge_atTop (16 : ℝ)).mono fun C hC ↦ ?_
  refine ((Filter.eventually_ge_atTop β₀).and
    (Filter.eventually_ge_atTop (max 1 (4 * a C + 1)))).mono fun β hβ ↦ ?_
  refine (Filter.eventually_ge_atTop (3 : ℕ)).mono fun L hL ↦ ?_
  intro g Q H H₀ R b₀ S 𝒥 hD hS hS₀ hR hR₁ hlow h𝒥
  obtain ⟨hβ₁, hβ₂⟩ := hβ
  have hβ₃ : 1 ≤ β := (le_max_left _ _).trans hβ₂
  have hβ₄ : 4 * a C + 1 ≤ β := (le_max_right _ _).trans hβ₂
  have hL₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl : 1 ≤ Real.log L := TypicalInterfaces.one_le_log hL₃
  have hCl : 16 * Real.log L ≤ C * Real.log L :=
    mul_le_mul_of_nonneg_right hC (zero_le_one.trans hl)
  obtain ⟨T, hT⟩ : ∃ T, T = typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀) := ⟨_, rfl⟩
  rw [← hT]
  refine ⟨(stepClass g Q H L b₀ S).filter fun U ↦ flatOf g U ∈ T, Finset.filter_subset _ _,
    ?_, ?_⟩
  · refine ⟨hD, fun U hU ↦ ⟨L, b₀, S, (Finset.mem_filter.1 hU).1⟩,
      fun U hU ↦ (Finset.mem_filter.1 hU).2, fun U hU ↦ ?_⟩
    obtain ⟨hUc, hUT⟩ := Finset.mem_filter.1 hU
    rw [hT] at hUT
    obtain ⟨h₁, h₂⟩ := mem_typicalInterfaces.1 hUT
    refine low_of_typical hk hD hR₁ hlow hUc (E := ⌊C * Real.log L / 8⌋₊ + 1) (by omega) ?_
      (h₂.inSlab hk (Frame.flat_of_mem_capped h₁))
    have h := Nat.lt_floor_add_one (C * Real.log L / 8)
    push_cast
    linarith
  · have hw : ∀ U ∈ stepClass g Q H L b₀ S, 0 ≤ stepWeight g β Q H U := fun U _ ↦ by
      unfold stepWeight
      exact (Real.exp_pos _).le
    have h₁ : ∀ U ∈ stepClass g Q H L b₀ S,
        U ∉ (stepClass g Q H L b₀ S).filter (fun U ↦ flatOf g U ∈ T) →
          ¬ IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥 (flatOf g U) := by
      intro U hU h h'
      refine h (Finset.mem_filter.2 ⟨hU, ?_⟩)
      rw [hT]
      exact mem_typicalInterfaces.2 ⟨(flatOf_mem_capped hk hD hS₀ hU).1, h'⟩
    refine (TypicalInterfaces.chance_mono hw h₁).trans ?_
    refine (hβ₀ β hβ₁ g Q L L H H₀ R b₀ S hD hS hS₀ hR hlow (Real.log L)
      (C * Real.log L / 8 - 1) (Real.log L) (by linarith) (by linarith) 𝒥).trans ?_
    rw [Real.rpow_def_of_pos hL₀] at h𝒥 ⊢
    exact TypicalInterfaces.four_terms_le hl hβ₃ hβ₄ (by linarith)
      (TypicalInterfaces.cells_le_exp (m + 1) hL₃) h𝒥

end ColdIsing.Stepped
