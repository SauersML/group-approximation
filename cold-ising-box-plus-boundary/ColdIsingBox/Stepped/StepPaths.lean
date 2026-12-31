/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Loss

/-!
# Removal paths for the typical stepped interfaces

`exists_step_paths`: for stepped interfaces whose finite walls form a typical flat interface and
which are not too high, each standard group is removed along a path on which the loss of
probability is at most a power of `L`, and the labels of the steps are polynomially many.

The hypothesis that the interfaces in question are all but rare is the business of the file
`Tall` and of the rarity of the groups; here they are the set `Ts`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose
open Contours (Site Bond bd bdry spins ind cost touching NoBubble Isolated Escapes)
open ColdIsing.Columns (ground site)
open ColdIsing.Frame (cylinder mem_cylinder InSlab groupsOf groupExcess wallsOf Pairs Sizes
  IsRegion)
open ColdIsing.GroupSetting (nearCells covered)
open ColdIsing.Removal (Known Trace FewKeys)
open ColdIsing.TypicalInterfaces (IsTypical typicalInterfaces seen seenBound mem_typicalInterfaces)
open Compare (Shifted loss visible)
open Bubbles (Labelled massOf)
open Groups (GroupAround IsStd plaqs root)

variable {m : ℕ}

/-- The height of the base under a covered cell is small if both interfaces are low. -/
theorem height_covered {k : ℕ} {g : Cell k → ℤ} (hk : 2 ≤ k) (hg : Tame g)
    (h01 : ∀ x, g x = 0 ∨ g x = 1) {U : Finset (Site (k + 1))} {x : Cell k}
    (hr : Regular (spec g U x)) {h ρ : ℕ} (hF : ∀ w ∈ flatOf g U, |w 0| ≤ (h : ℤ))
    (hU : ∀ w ∈ U, |w 0| ≤ (ρ : ℤ)) : |height (spec g U x)| ≤ (h : ℤ) + ρ + 4 := by
  obtain ⟨H, hH⟩ : ∃ H, H = height (spec g U x) := ⟨_, rfl⟩
  rw [← hH]
  have key := fun z ↦ spins_regular (U := U) hk hg hr z
  rw [← hH] at key
  have hflat : ∀ (z : ℤ), (h : ℤ) < |z| → spins (Frame.ground k) (flatOf g U) (site x z) =
      ((Walls.flat 0 z : ℤ) : ZMod 2) := by
    intro z hz
    have hn : site x z ∉ flatOf g U := fun hm ↦ absurd (hF _ hm) (not_le.2 hz)
    rw [RearrangePaths.spins_ground, Columns.spinsOf_site]
    exact congrArg _ (Frame.columns_iff.2 hn)
  have hstep : ∀ (z : ℤ), (ρ : ℤ) < |z| → spins (ground g) U (site x z) =
      ((Walls.flat (g x) z : ℤ) : ZMod 2) := by
    intro z hz
    have hn : site x z ∉ U := fun hm ↦ absurd (hU _ hm) (not_le.2 hz)
    unfold spins
    rw [Contours.ind_of_notMem hn, add_zero]
    rfl
  have hgx := h01 x
  rw [abs_le]
  constructor
  · by_contra hcon
    have e := key (-(ρ : ℤ) - 2)
    rw [hstep _ (lt_abs.2 (Or.inr (by omega))), hflat _ (lt_abs.2 (Or.inl (by omega))),
      Walls.Compose.flat_of_lt (by omega), Walls.Compose.flat_of_le (by omega)] at e
    rw [Int.cast_one, Int.cast_zero] at e
    exact one_ne_zero (α := ZMod 2) e
  · by_contra hcon
    have e := key ((ρ : ℤ) + 2)
    rw [hstep _ (lt_abs.2 (Or.inl (by omega))), hflat _ (lt_abs.2 (Or.inr (by omega))),
      Walls.Compose.flat_of_le (by omega), Walls.Compose.flat_of_lt (by omega)] at e
    rw [Int.cast_one, Int.cast_zero] at e
    exact zero_ne_one (α := ZMod 2) e

/-- The plaquettes of a low state are low. -/
theorem visible_low {k : ℕ} {g : Cell k → ℤ} (h01 : ∀ x, g x = 0 ∨ g x = 1)
    {V Λ : Finset (Site (k + 1))} {s : ℕ} (hV : ∀ y ∈ V, |y 0| ≤ (s : ℤ)) :
    ∀ p ∈ visible Λ (spins (ground g) V), |p.1 0 - 0| ≤ (s : ℤ) + 2 := by
  intro p hp
  have h := bd_low (U := V) (R := (s : ℤ) + 1) h01 (by omega) (fun y hy ↦ by
    have h' := abs_le.1 (hV y hy)
    omega) (Finset.mem_filter.1 hp).2
  rw [sub_zero, abs_le]
  omega

/-- The two comparisons of probabilities, put together. -/
theorem chain_le {a b c β x₁ x₂ M₁ M₂ M₃ L₁ L₂ X bb : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (h₁ : M₁ ≤ Real.exp (c * β * (x₁ + L₁)) * M₂) (h₂ : M₂ ≤ Real.exp (c * β * (x₂ + L₂)) * M₃)
    (hL₂ : L₂ ≤ c * (x₁ + L₁)) (hL₁ : L₁ ≤ X) (hM₃ : 0 ≤ M₃) (ha : x₁ ≤ a) (hb : x₂ ≤ b)
    (hbb : c * (a + X) + c * (b + c * (a + X)) ≤ bb) : M₁ ≤ Real.exp (bb * β) * M₃ := by
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hM₃
  have h₃ : x₁ + L₁ ≤ a + X := add_le_add ha hL₁
  have h₄ : x₂ + L₂ ≤ b + c * (a + X) := add_le_add hb (hL₂.trans (mul_le_mul_of_nonneg_left h₃ hc))
  have h₅ := add_le_add (mul_le_mul_of_nonneg_left h₃ hc) (mul_le_mul_of_nonneg_left h₄ hc)
  have h₆ := mul_le_mul_of_nonneg_right (h₅.trans hbb) hβ
  refine le_trans (le_of_eq ?_) h₆
  ring

/-- The number of the labels is at most a power of `L`. -/
theorem labels_le {l β c c₂ bb : ℝ} {K NG : ℕ} (hl : 1 ≤ l) (hβ : 1 ≤ β) (hc : 0 ≤ c)
    (hc₂ : 0 ≤ c₂) (hbb : 0 ≤ bb) (hK : (K : ℝ) ≤ Real.exp (c * β * l))
    (hNG : (NG : ℝ) ≤ Real.exp (c₂ * l)) :
    (((NG + 1) * K + ⌈Real.exp (bb * β * l)⌉₊ : ℕ) : ℝ) ≤ Real.exp ((c + c₂ + bb + 4) * β * l) := by
  have hβ₀ : 0 ≤ β := by linarith
  have hl₀ : 0 ≤ l := by linarith
  have hy : 1 ≤ β * l := one_le_mul_of_one_le_of_one_le hβ hl
  have hly : l ≤ β * l := le_mul_of_one_le_left hl₀ hβ
  have h₁ : ((NG : ℝ) + 1) ≤ Real.exp (c₂ * (β * l) + 1) := by
    have h₂ : Real.exp (c₂ * l) ≤ Real.exp (c₂ * (β * l)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hly hc₂)
    have h₃ : 1 ≤ Real.exp (c₂ * (β * l)) := Real.one_le_exp (mul_nonneg hc₂ (by linarith))
    have h₄ : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [Real.exp_add]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (Real.exp_pos (c₂ * (β * l))).le
    linarith
  have h₆ : (⌈Real.exp (bb * β * l)⌉₊ : ℝ) ≤ Real.exp (bb * β * l + 2) := by
    have h := Removal.ceil_exp_le (t := bb * β * l) (mul_nonneg (mul_nonneg hbb hβ₀) hl₀)
    linarith
  have h₇ : ((NG : ℝ) + 1) * K ≤ Real.exp (c₂ * (β * l) + 1 + c * β * l) := by
    rw [Real.exp_add]
    exact mul_le_mul h₁ hK (Nat.cast_nonneg _) (Real.exp_pos _).le
  obtain ⟨t, ht⟩ : ∃ t, t = (c + c₂ + bb) * (β * l) + 2 := ⟨_, rfl⟩
  have h₈ : c₂ * (β * l) + 1 + c * β * l ≤ t := by
    have h := mul_nonneg hbb (show 0 ≤ β * l by linarith)
    have e : t = c₂ * (β * l) + 2 + c * β * l + bb * (β * l) := by
      rw [ht]
      ring
    linarith
  have h₉ : bb * β * l + 2 ≤ t := by
    have h := mul_nonneg (add_nonneg hc hc₂) (show 0 ≤ β * l by linarith)
    have e : t = bb * β * l + 2 + (c + c₂) * (β * l) := by
      rw [ht]
      ring
    linarith
  have h₁₀ : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  push_cast
  calc ((NG : ℝ) + 1) * K + (⌈Real.exp (bb * β * l)⌉₊ : ℝ)
      ≤ Real.exp t + Real.exp t :=
        add_le_add (h₇.trans (Real.exp_le_exp.2 h₈)) (h₆.trans (Real.exp_le_exp.2 h₉))
    _ ≤ Real.exp t * Real.exp 1 := by
        have h := mul_le_mul_of_nonneg_left h₁₀ (Real.exp_pos t).le
        linarith
    _ = Real.exp (t + 1) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((c + c₂ + bb + 4) * β * l) := by
        refine Real.exp_le_exp.2 ?_
        have e : (c + c₂ + bb + 4) * β * l = t - 2 + 4 * (β * l) := by
          rw [ht]
          ring
        linarith

/-- The base and the walls that are in no standard group form one group. -/
theorem isGroup_special {k : ℕ} {g : Cell k → ℤ} (hk : 2 ≤ k) (hg : Tame g)
    (U : Finset (Site (k + 1))) :
    Groups.IsGroup plaqs (root k) (insert (baseWall g U) (walls g U))
      (insert (baseWall g U) (walls g U \ stdW g U)) := by
  have hr : ∀ m, 1 ≤ m → 1 ≤ root k m := Groups.one_le_root hk
  obtain ⟨S, hS, hb⟩ := Groups.exists_group (n := plaqs) (r := root k)
    (B := insert (baseWall g U) (walls g U)) (b := baseWall g U) (Finset.mem_insert_self _ _)
  have hstd : ∀ H, Groups.IsGroup plaqs (root k) (insert (baseWall g U) (walls g U)) H →
      baseWall g U ∉ H → H ∈ stdGroups g U := fun H hH hn ↦ (mem_stdGroups hk hg).2 ⟨hn, hH⟩
  have e : S = insert (baseWall g U) (walls g U \ stdW g U) := by
    ext a
    rw [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · intro ha
      by_cases h : a = baseWall g U
      · exact Or.inl h
      refine Or.inr ⟨(Finset.mem_insert.1 (hS.subset ha)).resolve_left h, fun hs ↦ ?_⟩
      obtain ⟨H, hH, haH⟩ := Finset.mem_biUnion.1 hs
      have h₁ := (mem_stdGroups hk hg).1 hH
      have e := h₁.2.eq_of_mem hS haH ha
      exact h₁.1 (e ▸ hb)
    · rintro (h | ⟨ha, hs⟩)
      · rw [h]
        exact hb
      obtain ⟨H, hH, haH⟩ := Groups.exists_group (n := plaqs) (r := root k)
        (B := insert (baseWall g U) (walls g U)) (b := a) (Finset.mem_insert_of_mem ha)
      by_cases hbH : baseWall g U ∈ H
      · rw [hS.eq_of_mem hH hb hbH]
        exact haH
      · exact absurd (Finset.mem_biUnion.2 ⟨H, hstd H hH hbH, haH⟩) hs
  rw [← e]
  exact hS

/-- What is needed of a set of stepped interfaces to carry the flat paths to it. -/
structure StepSet (g : Cell (m + 1) → ℤ) (b₀ : Cell (m + 1) → Col)
    (S : Finset (Cell (m + 1) → Col))
    (Q : Finset (Site (m + 1))) (Hs ρ : ℕ) (T Ts : Finset (Finset (Site (m + 1 + 1)))) : Prop where
  data : StepData g Q Hs
  mem : ∀ U ∈ Ts, ∃ M : ℕ, U ∈ stepClass g Q Hs M b₀ S
  flat : ∀ U ∈ Ts, flatOf g U ∈ T
  low : ∀ U ∈ Ts, ∀ y ∈ U, |y 0| ≤ (ρ : ℤ)

/-- **Removal paths for the typical stepped interfaces.** -/
theorem exists_step_paths (hk : 2 ≤ m + 1) : ∃ c₁ c : ℝ, 0 ≤ c₁ ∧ 1 ≤ c ∧
    ∀ (C β p : ℝ) (L H₀ r : ℕ) (Q : Finset (Site (m + 1))) (D : Finset (Site (m + 1 + 1)))
      (𝒥 : Finset (Finset (Cell (m + 1)))), c ≤ C → c + C ≤ β → 3 ≤ (L : ℝ) → C ≤ L →
      Sizes (m + 1) L H₀ L Q → IsRegion Q H₀ (C * Real.log L / 2) D →
      D.card ≤ L ^ (m + 1 + 2) → c₁ * Real.log L ≤ r → (r : ℝ) ≤ (c₁ + 1) * Real.log L →
      (∀ J ⊆ Q, (∀ v ∈ J, ∀ w ∈ J, v 0 = w 0) →
        (∀ v ∈ J, ∀ w ∈ J, ∀ i, v i - w i ≤ (r : ℤ)) → ∃ I ∈ 𝒥, J ⊆ I ∧ I.card ≤ r + 1) →
      ∀ (g : Cell (m + 1) → ℤ) (b₀ : Cell (m + 1) → Col)
        (S : Finset (Cell (m + 1) → Col)) (Hs ρ h : ℕ)
        (Ts : Finset (Finset (Site (m + 1 + 1)))),
        StepSet g b₀ S Q Hs ρ (typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀)) Ts →
        (∀ w ∈ D, |w 0| ≤ (h : ℤ)) → 1 ≤ p →
        ((cylinder Q Hs Hs).card : ℝ) ≤ Real.exp (p * Real.log L) →
        4 * h + 2 * ρ + 2 * ⌊Real.log L⌋₊ + ⌈p * Real.log L⌉₊ + 30 ≤ Hs →
        ∃ (K : ℕ) (Lab : Type) (len : Pairs (m + 1) → ℕ)
          (V : Pairs (m + 1) → ℕ → Finset (Site (m + 1 + 1)))
          (v : Pairs (m + 1) → ℕ → Site (m + 1 + 1)) (label : Pairs (m + 1) → ℕ → Lab),
          (K : ℝ) ≤ (L : ℝ) ^ (c * β) ∧
            Labelled β (ground g) (cylinder Q Hs Hs) (Ts.sigma fun U ↦ stdGroups g U) K
              len V v label ∧
            (∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, V i 0 = i.1) ∧
            ∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, V i (len i) = removeW g i.1 i.2 := by
  obtain ⟨c₁, cP, a, hc₁, hcP, ha, hpaths⟩ := Removal.exists_paths (m := m) hk
  obtain ⟨c₂, hc₂, hkeys⟩ := Removal.exists_card_keys_le hk
  obtain ⟨aL, bL, haL, hbL, hloss⟩ := exists_step_loss (k := m + 1) hk
  obtain ⟨cm, hcm, hmass⟩ := PathMass.exists_massOf_le_of_shifted (D := m + 1) (by omega)
  have hsb := GroupLoad.seenBound_nonneg (m + 1)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 3 / 2 * 3 ^ (m + 1) := ⟨_, rfl⟩
  have hw₀ : 0 ≤ w := by
    rw [hw]
    positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = aL * (seenBound (m + 1) * (w + 1) + seenBound (m + 1) * (c₁ + 3)) +
      bL * (w + (c₁ + 2)) + 1 := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X := by
    have h₁ : 0 ≤ aL * (seenBound (m + 1) * (w + 1) + seenBound (m + 1) * (c₁ + 3)) :=
      mul_nonneg haL (add_nonneg (mul_nonneg hsb (by linarith)) (mul_nonneg hsb (by linarith)))
    have h₂ : 0 ≤ bL * (w + (c₁ + 2)) := mul_nonneg hbL (by linarith)
    rw [hX]
    linarith
  obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = cm * (6 + X) +
      cm * (2 * ((m : ℝ) + 1) * a + cm * (6 + X)) := ⟨_, rfl⟩
  have hbb₀ : 0 ≤ bb := by
    have h₁ : 0 ≤ cm * (6 + X) := mul_nonneg hcm.le (by linarith)
    have h₂ : 0 ≤ 2 * ((m : ℝ) + 1) * a := mul_nonneg (by positivity) ha
    have h₃ := mul_nonneg hcm.le (add_nonneg h₂ h₁)
    rw [hbb]
    linarith
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : ℝ, g₁ = 64 * ((m + 1 + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hg₁₀ : 0 ≤ g₁ := by
    rw [hg₁]
    positivity
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : ℝ, g₂ =
      4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) := ⟨_, rfl⟩
  have hg₂₀ : 0 ≤ g₂ := by
    rw [hg₂]
    positivity
  refine ⟨c₁, cP + c₂ + bb + g₁ + g₂ + 10, hc₁, by linarith, ?_⟩
  intro C β p L H₀ r Q D 𝒥 hC hβ hL hCL hS hD hDcard hr₁ hr₂ hrows g b₀ S Hs ρ h Ts hTs hDh hp
    hDs hroom
  obtain ⟨K, Lab, len, W, v, label, M, N, C₀, C₁, τ, hK, hW, hM, hN, hcount, hinfo⟩ :=
    hpaths C β L H₀ r Q D 𝒥 (by linarith) (by linarith) hL hCL hS hD hDcard hr₁ hr₂ hrows
  obtain ⟨T, hT⟩ : ∃ T, T = typicalInterfaces C L 𝒥 (cylinder Q H₀ H₀) := ⟨_, rfl⟩
  rw [← hT] at hTs hW hinfo
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log L := ⟨_, rfl⟩
  rw [← hl] at hr₁ hr₂ hDs hM hN hroom
  have hL₀ : (0 : ℝ) < L := by linarith
  have hl₁ : 1 ≤ l := by
    rw [hl]
    exact TypicalInterfaces.one_le_log hL
  have hl₀ : 0 ≤ l := by linarith
  have hβ₁ : 1 ≤ β := by linarith
  have hβ₀ : 0 ≤ β := by linarith
  have hβ₄ : 4 ≤ β := by linarith
  have hβm : 64 * ((m + 1 + 1 : ℕ) : ℝ) ≤ β := by
    rw [← hg₁]
    linarith
  have hβf : 4 * (16 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) + 2) ≤ β := by
    rw [← hg₂]
    linarith
  have hg := hTs.data.tame
  have h01 := hTs.data.zero_or_one
  obtain ⟨Ds, hDsdef⟩ : ∃ Ds, Ds = cylinder Q Hs Hs := ⟨_, rfl⟩
  rw [← hDsdef] at hDs ⊢
  -- the groups
  have hadm : ∀ U ∈ Ts, ∀ G ∈ stdGroups g U, spec g U = compose b₀ S ∧
      Apart g (baseWall g U) (walls g U) (stdW g U) G ∧ IsStd plaqs (root (m + 1)) G ∧
        (∀ b ∈ G, IsStandard b ∧ IsInterface b) ∧ covered G ⊆ Q := by
    intro U hU G hG
    obtain ⟨M', hmem⟩ := hTs.mem U hU
    obtain ⟨-, hb, hSe, -⟩ := mem_stepClass.1 hmem
    have had := admissible_of_mem hk hTs.data hmem
    have hal := had.allowed G hG
    have hF := isFamily_walls hk hg U
    have eS : walls g U \ stdW g U = S := hSe
    have hspec : spec g U = compose b₀ S := by
      unfold spec
      rw [hb, eS]
    have hfar : Groups.FarApart plaqs (root (m + 1))
        (insert (baseWall g U) (walls g U \ stdW g U)) G := by
      rw [eS, hb]
      exact had.special G hG
    have h₀ : baseWall g U ∉ walls g U :=
      notMem_base (facts_of_two_le hk) hF
    have hdis : ∀ a ∈ insert (baseWall g U) (walls g U \ stdW g U), a ∉ G := by
      intro a ha haG
      rcases Finset.mem_insert.1 ha with e | ha
      · exact h₀ (e ▸ stdGroups_subset hG haG)
      · exact (Finset.mem_sdiff.1 ha).2 (subset_stdW hG haG)
    exact ⟨hspec, ⟨hF, subset_stdW hG, stdW_subset g U, separate_stdW hk hg U, hfar,
      outer_of_group hk hF (stdGroups_subset hG) (isGroup_special hk hg U)
        (Finset.mem_insert_self _ _) hdis hfar⟩,
      hal.std, fun b hb' ↦ ⟨hal.separate.1 b hb', hal.connected b hb'⟩,
      Removal.covered_subset hk hal⟩
  have hstep : ∀ U ∈ Ts, U ⊆ Ds ∧ NoBubble (bd (spins (ground g) U)) ∧
      IsInterface (cols g U) := by
    intro U hU
    obtain ⟨M', hmem⟩ := hTs.mem U hU
    have h₁ := (mem_stepClass.1 hmem).1
    have h₂ := (mem_stepInterfaces hk).1 h₁
    rw [hDsdef]
    exact ⟨h₂.1, (Finset.mem_filter.1 h₁).2, h₂.2⟩
  have htyp : ∀ U ∈ Ts, IsTypical (Real.log L) (C * Real.log L / 8 - 1) (Real.log L) 𝒥
      (flatOf g U) := fun U hU ↦ by
    have h₁ := hTs.flat U hU
    rw [hT] at h₁
    exact (mem_typicalInterfaces.1 h₁).2
  -- the flat paths
  have f : FlatPaths β D T K len W v label r M N 𝒥 C₀ C₁ τ :=
    { labelled :=
        { short := hW.short
          inside := hW.inside
          step := hW.step
          mass := hW.mass
          starts := hW.starts
          labels := hW.labels
          sets := hW.sets }
      first := fun V hV G hG ↦ hW.first ⟨V, G⟩ (Finset.mem_sigma.2 ⟨hV, hG⟩)
      last := fun V hV G hG ↦ hW.last ⟨V, G⟩ (Finset.mem_sigma.2 ⟨hV, hG⟩)
      trace := fun V hV G hG ↦ (hinfo V hV G hG).1
      known := fun V hV G hG ↦ (hinfo V hV G hG).2
      count := hcount }
  -- the states that are carried are low
  have hflatlow : ∀ U ∈ Ts, ∀ G ∈ stdGroups g U, ∀ y ∈ flatOf g U, |y 0| ≤ (h : ℤ) := by
    intro U hU G hG y hy
    have hV := hTs.flat U hU
    have hG' := mem_groupsOf_flatOf hk hg hG
    have hi : (⟨flatOf g U, G⟩ : Pairs (m + 1)) ∈ T.sigma groupsOf :=
      Finset.mem_sigma.2 ⟨hV, hG'⟩
    have h₁ := f.labelled.inside _ hi 0 (Nat.zero_le _)
    rw [f.first _ hV _ hG'] at h₁
    exact hDh y (h₁ hy)
  have hroomZ : (4 * h + 2 * ρ + 2 * ⌊l⌋₊ + ⌈p * l⌉₊ + 30 : ℤ) ≤ Hs := by exact_mod_cast hroom
  have hlift : ∀ U ∈ Ts, ∀ G ∈ stdGroups g U, ∀ X : Finset (Site (m + 1 + 1)), Away g U G X →
      X ⊆ D → liftState g U X ⊆ Ds ∧
        ∀ y ∈ liftState g U X, |y 0| ≤ ((2 * h + ρ + 4 : ℕ) : ℤ) := by
    intro U hU G hG X hX hXD
    have hA := (hadm U hU G hG).2.1
    have hmem : ∀ y ∈ liftState g U X, y ∈ U ∨ (y ∈ Ds ∧ |y 0| ≤ ((2 * h + ρ + 4 : ℕ) : ℤ)) := by
      intro y hy
      rcases Finset.mem_symmDiff.1 hy with ⟨hy, -⟩ | ⟨hy, -⟩
      · exact Or.inl hy
      refine Or.inr ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
      have hcov : (Fin.tail u : Cell (m + 1)) ∈ covered G := by
        refine tail_mem_covered (g := g) (U := U) (W₁ := flatOf g U) (fun _ _ ↦ Iff.rfl) hX
          fun e ↦ ?_
        rw [Finset.mem_symmDiff] at hu
        tauto
      have hu0 : |u 0| ≤ (h : ℤ) := by
        rcases Finset.mem_symmDiff.1 hu with ⟨hu, -⟩ | ⟨hu, -⟩
        · exact hflatlow U hU G hG u hu
        · exact hDh u (hXD hu)
      have hH := height_covered hk hg h01 (regular_covered hk hA hcov) (hflatlow U hU G hG)
        (hTs.low U hU)
      have e0 : upSite (spec g U) u 0 = u 0 + height (spec g U (Fin.tail u)) := rfl
      have h₁ := abs_le.1 hu0
      have h₂ := abs_le.1 hH
      have h₃ : |upSite (spec g U) u 0| ≤ ((2 * h + ρ + 4 : ℕ) : ℤ) := by
        rw [e0, abs_le]
        push_cast
        constructor <;> omega
      refine ⟨?_, h₃⟩
      rw [hDsdef]
      have h₄ := abs_le.1 h₃
      push_cast at h₄
      refine mem_cylinder.2 ⟨⟨by omega, by omega⟩, ?_⟩
      rw [tail_upSite]
      exact (hadm U hU G hG).2.2.2.2 hcov
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rcases hmem y hy with h' | h'
      · exact (hstep U hU).1 h'
      · exact h'.1
    · rcases hmem y hy with h' | h'
      · refine (hTs.low U hU y h').trans ?_
        exact_mod_cast (show ρ ≤ 2 * h + ρ + 4 by omega)
      · exact h'.2
  have hcarried : Carried g (compose b₀ S) T Ts D Ds :=
    { two := hk
      tame := hg
      zero_or_one := h01
      base := fun U hU ↦ by
        obtain ⟨M', hmem⟩ := hTs.mem U hU
        obtain ⟨-, hb, hSe, -⟩ := mem_stepClass.1 hmem
        have eS : walls g U \ stdW g U = S := hSe
        unfold spec
        rw [hb, eS]
      interface := fun U hU ↦ ⟨(hstep U hU).2.2, (hstep U hU).2.1⟩
      flat := hTs.flat
      apart := fun U hU G hG ↦ (hadm U hU G hG).2.1
      inside := fun U hU ↦ (hstep U hU).1
      room := fun U hU G hG u hu hcov ↦ by
        have hH := height_covered hk hg h01
          (regular_covered hk (hadm U hU G hG).2.1 hcov) (hflatlow U hU G hG) (hTs.low U hU)
        have e0 : upSite (spec g U) u 0 = u 0 + height (spec g U (Fin.tail u)) := rfl
        have h₁ := abs_le.1 (hDh u hu)
        have h₂ := abs_le.1 hH
        rw [hDsdef]
        refine mem_cylinder.2 ⟨⟨by omega, by omega⟩, ?_⟩
        rw [tail_upSite]
        exact (hadm U hU G hG).2.2.2.2 hcov }
  -- the number of the groups around a cell
  obtain ⟨NG, hNGdef⟩ : ∃ NG : ℕ, NG = ⌊Real.exp (c₂ * l)⌋₊ := ⟨_, rfl⟩
  have hNGle : (NG : ℝ) ≤ Real.exp (c₂ * l) := by
    rw [hNGdef]
    exact Nat.floor_le (Real.exp_pos _).le
  have hNG : ∀ (y : Cell (m + 1)) (𝒢 : Finset (Finset (Cell (m + 1) → Col))),
      (∀ G ∈ 𝒢, ∃ U ∈ Ts, G ∈ stdGroups g U ∧ y ∈ covered G) → 𝒢.card ≤ NG := by
    intro y 𝒢 h𝒢
    have hinj : Function.Injective fun G : Finset (Cell (m + 1) → Col) ↦ (G, (0 : ℤ)) :=
      fun G G' e ↦ (Prod.mk.inj e).1
    have h₁ := hkeys l 0 y (𝒢.image fun G ↦ (G, (0 : ℤ))) fun q hq ↦ by
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨U, hU, hGU, hy⟩ := h𝒢 G hG
      obtain ⟨-, hA, hstd, hint, -⟩ := hadm U hU G hGU
      have hex := (htyp U hU).excess_le G (mem_groupsOf_flatOf hk hg hGU)
      rw [← hl] at hex
      exact ⟨hstd, hint, Groups.groupAround_of_ne hk hA.separate
        ((GroupSetting.mem_covered hk hA.separate).1 hy), hex, le_refl _, le_refl _⟩
    rw [Finset.card_image_of_injective _ hinj, Nat.cast_zero, mul_zero, zero_add, mul_one] at h₁
    rw [hNGdef]
    exact Nat.le_floor h₁
  -- the number of the labels
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, K' = (NG + 1) * K + ⌈Real.exp (bb * β * l)⌉₊ := ⟨_, rfl⟩
  have hKK : K ≤ K' := by
    rw [hK']
    exact (Nat.le_mul_of_pos_left K (Nat.succ_pos NG)).trans (Nat.le_add_right _ _)
  have hKG : NG * K ≤ K' := by
    rw [hK']
    exact (Nat.mul_le_mul_right K (Nat.le_succ NG)).trans (Nat.le_add_right _ _)
  have hKbb : Real.exp (bb * β * l) ≤ K' := by
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    rw [hK']
    exact Nat.le_add_left _ _
  -- the loss of probability
  have hmassle : ∀ i ∈ Ts.sigma fun U ↦ stdGroups g U, ∀ j ≤ len (flatPair g i),
      massOf β (ground g) Ds (upPath g W i 0) ≤
        K' * massOf β (ground g) Ds (upPath g W i j) := by
    intro i hi j hj
    obtain ⟨hU, hG, hV, hG', -⟩ := hcarried.pair hi
    obtain ⟨U, G⟩ := i
    change U ∈ Ts at hU
    change G ∈ stdGroups g U at hG
    change flatOf g U ∈ T at hV
    change G ∈ groupsOf (flatOf g U) at hG'
    change j ≤ len ⟨flatOf g U, G⟩ at hj
    change massOf β (ground g) Ds (liftState g U (W ⟨flatOf g U, G⟩ 0)) ≤
      K' * massOf β (ground g) Ds (liftState g U (W ⟨flatOf g U, G⟩ j))
    rw [f.first _ hV _ hG', liftState_flatOf]
    have hA := (hadm U hU G hG).2.1
    have htr := f.trace _ hV _ hG' j hj
    obtain ⟨J, I, W₀, sh, hI, hJI, hIc, hJ, hW₀D, haw₀, hsh₀, hc₀, hsh₁, hshb, hc₁'⟩ := htr.data
    have haw : Away g U G (W ⟨flatOf g U, G⟩ j) := htr.away
    have haw₀' : Away g U G W₀ := haw₀
    have haV : Away g U G (flatOf g U) := fun _ _ ↦ Iff.rfl
    have hi' : (⟨flatOf g U, G⟩ : Pairs (m + 1)) ∈ T.sigma groupsOf :=
      Finset.mem_sigma.2 ⟨hV, hG'⟩
    have hWD := f.labelled.inside _ hi' j hj
    have hVD : flatOf g U ⊆ D := by
      have h₁ := f.labelled.inside _ hi' 0 (Nat.zero_le _)
      rwa [f.first _ hV _ hG'] at h₁
    obtain ⟨hsubW, hloww⟩ := hlift U hU G hG _ haw hWD
    obtain ⟨hsub₀, hlow₀⟩ := hlift U hU G hG _ haw₀' hW₀D
    have hUlow : ∀ y ∈ U, |y 0| ≤ ((2 * h + ρ + 4 : ℕ) : ℤ) := fun y hy ↦
      (hTs.low U hU y hy).trans (by exact_mod_cast (show ρ ≤ 2 * h + ρ + 4 by omega))
    have hUD := (hstep U hU).1
    have hsubV : liftState g U (flatOf g U) ⊆ Ds := by rwa [liftState_flatOf]
    have hcost₀ := cost_lift hk hg hA haV haw₀' hVD hW₀D hsubV hsub₀ (m := 6 * M) hc₀
    rw [liftState_flatOf] at hcost₀
    have hcost₁ := cost_lift hk hg hA haw₀' haw hW₀D hWD hsub₀ hsubW (m := 2 * (m + 1) * N) hc₁'
    have hshift₀ := shifted_lift (Q := ↑(SweepPaths.nearby (nearCells G ∪ J) 1)) (f := 0) hk hg
      hA haV haw₀' hsh₀
    rw [liftState_flatOf] at hshift₀
    have hshift₁ := shifted_lift (Q := ↑(SweepPaths.nearby (nearCells G ∪ J) 1)) (f := sh) hk hg
      hA haw₀' haw hsh₁
    have hesc : Escapes (ground g) Ds := by
      rw [hDsdef]
      exact escapes_step hTs.data
    have hbase : ∀ x ∈ Ds, (Fin.tail x : Cell (m + 1)) ∈ (↑Q : Set (Cell (m + 1))) := by
      intro x hx
      rw [hDsdef] at hx
      exact (mem_cylinder.1 hx).2
    have hreg : ∀ x : Site (m + 1 + 1), (Fin.tail x : Cell (m + 1)) ∈ (↑Q : Set (Cell (m + 1))) →
        |x 0 - 0| ≤ (Hs : ℤ) - 1 → x ∈ Ds := by
      intro x hx hxr
      rw [sub_zero] at hxr
      have h₁ := abs_le.1 hxr
      rw [hDsdef]
      exact mem_cylinder.2 ⟨⟨by omega, by omega⟩, hx⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈p * l⌉₊ := ⟨_, rfl⟩
    have hpl : p * l ≤ n := by
      rw [hn]
      exact Nat.le_ceil _
    rw [← hn] at hroomZ
    have hMN : (M : ℤ) ≤ (⌊l⌋₊ : ℤ) := by exact_mod_cast Nat.le_floor hM
    have h₁ := (hmass (β := β) (η := ground g) (Λ := Ds) (U := U) (W := liftState g U W₀)
      (Q := SweepPaths.nearby (nearCells G ∪ J) 1) (g := 0) (B := (↑Q : Set (Cell (m + 1))))
      (ℓ := 0) (r := (Hs : ℤ) - 1) (s := ((2 * h + ρ + 4 : ℕ) : ℤ) + 2) (T := 0) (n := n)
      (m := 6 * M) hβm hesc hUD hsub₀ hshift₀ hbase hreg
      (fun _ ↦ by rw [Pi.zero_apply, abs_zero])
      (visible_low h01 hUlow) (visible_low h01 hlow₀) (by push_cast; omega)
      (by push_cast; omega) hcost₀)
    have h₂ := (hmass (β := β) (η := ground g) (Λ := Ds) (U := liftState g U W₀)
      (W := liftState g U (W ⟨flatOf g U, G⟩ j))
      (Q := SweepPaths.nearby (nearCells G ∪ J) 1) (g := sh) (B := (↑Q : Set (Cell (m + 1))))
      (ℓ := 0) (r := (Hs : ℤ) - 1) (s := ((2 * h + ρ + 4 : ℕ) : ℤ) + 2)
      (T := 2 * (M : ℤ) + 1) (n := n) (m := 2 * (m + 1) * N) hβm hesc hsub₀ hsubW hshift₁
      hbase hreg hshb (visible_low h01 hlow₀) (visible_low h01 hloww) (by push_cast; omega)
      (by push_cast; omega) hcost₁).1
    -- the loss of the interface
    have hX' : loss β (SweepPaths.nearby (nearCells G ∪ J) 1) n
        (visible Ds (spins (ground g) U)) ≤ X * l := by
      have h₃ := hloss g β l l U Ds G J I 𝒥 _ _ n hg hβ₄ hA hG' (hl ▸ htyp U hU) hI hJI hJ
      have h₄ := Removal.far_term_le (k := m + 1) (β := β) (l := p * l) (d := Ds.card) (n := n)
        (v := (visible Ds (spins (ground g) U)).card)
        (one_le_mul_of_one_le_of_one_le hp hl₁) hpl
        (hDs.trans (Real.exp_le_exp.2 (le_mul_of_one_le_left
          (mul_nonneg (by linarith) hl₀)
          (by
            have := Nat.cast_nonneg (α := ℝ) (m + 1)
            linarith))))
        (PathLoss.card_visible_le_card Ds (spins (ground g) U)) hβf
      have h₅ : ((nearCells G).card : ℝ) ≤ w * l := by
        have h := Removal.card_nearCells_le (G := G)
          (fun b hb ↦ (hA.separate.1 b hb).config)
        have hex := (htyp U hU).excess_le G hG'
        rw [← hl] at hex
        rw [← hw] at h
        exact h.trans (mul_le_mul_of_nonneg_left hex hw₀)
      have h₆ : (I.card : ℝ) ≤ (c₁ + 2) * l := by
        have h : (I.card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hIc
        have e : (c₁ + 2) * l = (c₁ + 1) * l + l := by ring
        linarith
      have h₇ : (J.card : ℝ) ≤ (c₁ + 2) * l :=
        (Nat.cast_le.2 (Finset.card_le_card hJI)).trans h₆
      have h₈ : seenBound (m + 1) * ((nearCells G).card + l) +
          seenBound (m + 1) * (I.card + l) ≤
          (seenBound (m + 1) * (w + 1) + seenBound (m + 1) * (c₁ + 3)) * l := by
        have a₁ : ((nearCells G).card : ℝ) + l ≤ (w + 1) * l := by
          have e : (w + 1) * l = w * l + l := by ring
          linarith
        have a₂ : (I.card : ℝ) + l ≤ (c₁ + 3) * l := by
          have e : (c₁ + 3) * l = (c₁ + 2) * l + l := by ring
          linarith
        have a₃ := add_le_add (mul_le_mul_of_nonneg_left a₁ hsb)
          (mul_le_mul_of_nonneg_left a₂ hsb)
        refine a₃.trans (le_of_eq ?_)
        ring
      have h₉ : ((nearCells G).card : ℝ) + J.card ≤ (w + (c₁ + 2)) * l := by
        have e : (w + (c₁ + 2)) * l = w * l + (c₁ + 2) * l := by ring
        linarith
      have h₁₀ := mul_le_mul_of_nonneg_left h₈ haL
      have h₁₁ := mul_le_mul_of_nonneg_left h₉ hbL
      have e : X * l = aL * ((seenBound (m + 1) * (w + 1) + seenBound (m + 1) * (c₁ + 3)) * l) +
          bL * ((w + (c₁ + 2)) * l) + l := by
        rw [hX]
        ring
      linarith
    have h₁₂ : massOf β (ground g) Ds U ≤ Real.exp (bb * l * β) *
        massOf β (ground g) Ds (liftState g U (W ⟨flatOf g U, G⟩ j)) := by
      refine chain_le (a := 6 * l) (b := 2 * ((m : ℝ) + 1) * a * l) (X := X * l) hcm.le hβ₀
        h₁.1 h₂ h₁.2 hX' (Bubbles.massOf_pos _).le ?_ ?_ (le_of_eq ?_)
      · push_cast
        have h : (M : ℝ) ≤ l := hM
        linarith
      · have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity)
        push_cast
        linarith
      · rw [hbb]
        ring
    refine h₁₂.trans (mul_le_mul_of_nonneg_right ?_ (Bubbles.massOf_pos _).le)
    rw [show bb * l * β = bb * β * l by ring]
    exact hKbb
  refine ⟨K', _, _, _, _, _, ?_, stepLabelled hcarried f hNG hKK hKG hmassle, ?_, ?_⟩
  · have h₁ := labels_le (K := K) (NG := NG) (c := cP) (c₂ := c₂) (bb := bb) hl₁ hβ₁
      (by linarith) hc₂ hbb₀ (by
        rw [Real.rpow_def_of_pos hL₀, ← hl] at hK
        rwa [show cP * β * l = l * (cP * β) by ring]) hNGle
    rw [← hK'] at h₁
    refine h₁.trans ?_
    rw [Real.rpow_def_of_pos hL₀, ← hl]
    refine Real.exp_le_exp.2 ?_
    have h₂ : cP + c₂ + bb + 4 ≤ cP + c₂ + bb + g₁ + g₂ + 10 := by linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hβ₀ hl₀)
    refine le_trans (le_of_eq (by ring)) (h₃.trans (le_of_eq (by ring)))
  · intro i hi
    obtain ⟨hU, -, hV, hG', -⟩ := hcarried.pair hi
    change liftState g i.1 (W (flatPair g i) 0) = i.1
    rw [show W (flatPair g i) 0 = flatOf g i.1 from f.first _ hV _ hG', liftState_flatOf]
  · intro i hi
    obtain ⟨hU, hG, hV, hG', hp'⟩ := hcarried.pair hi
    change liftState g i.1 (W (flatPair g i) (len (flatPair g i))) = removeW g i.1 i.2
    have e : W (flatPair g i) (len (flatPair g i)) = Frame.remove (flatOf g i.1) i.2 :=
      f.last _ hV _ hG'
    rw [e]
    refine liftState_remove hk hg (hstep _ hU).2.2 (hadm _ hU _ hG).2.1 ?_
    have h₁ := (f.trace _ hV _ hG' _ le_rfl).away
    rw [show W ⟨flatOf g i.1, i.2⟩ (len ⟨flatOf g i.1, i.2⟩) = Frame.remove (flatOf g i.1) i.2
      from e] at h₁
    exact h₁

end ColdIsing.Stepped
