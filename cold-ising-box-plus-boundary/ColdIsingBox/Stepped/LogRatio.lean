/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogDiff
public import ColdIsingBox.Stepped.XSum
public import ColdIsingBox.Stepped.CostDiff
public import ColdIsingBox.Stepped.CutWeight

/-!
# L14: the weight of a class against the base weight of its words
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

variable {s j k A B : ℤ} {σ σ' : ℤ → ℤ} {a a' : Cell 2 → Col} {rm N₀ Rw : ℕ}

/-- The sets which can matter for a field inside a window are finitely many. -/
theorem exists_relevant_sets (h : NearPath s σ a) (o₁ : j + 2 * rm + 4 ≤ A)
    (o₂ : B + 2 * rm + 4 ≤ k) (cj : Clear Rw N₀ s a ∅ j) (ck : Clear Rw N₀ s a ∅ k)
    (load : 1 ≤ N₀) :
    ∃ 𝒩 : Finset (Finset (Cell 2)), ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a R → R ∈ 𝒩 := by
  refine ⟨(Ico j k).biUnion fun t ↦
    ((finite_tpieces h t).toFinset.biUnion fun p ↦ nearSets rm N₀ (pcells p)) ∪
      ((finite_largeAt (N₀ := N₀) h t).toFinset.biUnion fun u ↦
        nearSets (2 * Groups.plaqs a u) N₀ {u}), fun R linked card inside pos ↦ ?_⟩
  unfold nR at pos
  rcases Nat.eq_zero_or_pos (relPlaq rm R a).ncard with z | z
  · have big : 0 < (relBig N₀ R (Groups.plaqs a)).ncard := by omega
    obtain ⟨⟨u, w⟩, hw, large, g⟩ := Set.nonempty_of_ncard_ne_zero big.ne'
    change w ∈ R at hw
    change N₀ < Groups.plaqs a u at large
    change (Groups.gap u w : ℝ) ≤ 2 * Real.sqrt (Groups.plaqs a u) at g
    have x := inside w hw
    have lo : j ≤ tm s u := by
      by_contra q
      have := cj.disc_left large (not_le.1 q) g
      omega
    have hi : tm s u < k := by
      by_contra q
      have := ck.disc_right large (not_lt.1 q) g
      omega
    refine mem_biUnion.2 ⟨tm s u, Finset.mem_Ico.2 ⟨lo, hi⟩, mem_union_right _ ?_⟩
    refine mem_biUnion.2 ⟨u, (Set.Finite.mem_toFinset _).2 ⟨rfl, large⟩, ?_⟩
    refine mem_nearSets.2 ⟨linked, card, u, mem_singleton_self u, w, hw, ?_⟩
    have le : Real.sqrt (Groups.plaqs a u) ≤ (Groups.plaqs a u : ℝ) := by
      have one : (1 : ℝ) ≤ Groups.plaqs a u := by
        exact_mod_cast (show 1 ≤ Groups.plaqs a u by omega)
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have : (Groups.gap u w : ℝ) ≤ ((2 * Groups.plaqs a u : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  · obtain ⟨q, -, hb, u, hu, w, hw, g⟩ := Set.nonempty_of_ncard_ne_zero z.ne'
    have t := ptime_near (s := s) hu
    have x := tm_le_of_gap (s := s) g
    have y := tm_ge_of_gap (s := s) g
    have z' := inside w hw
    refine mem_biUnion.2 ⟨ptime s q.under, Finset.mem_Ico.2 ⟨by omega, by omega⟩,
      mem_union_left _ ?_⟩
    refine mem_biUnion.2 ⟨q.under, (mem_toFinset_tpieces h _ _).2 ⟨hb, rfl⟩, ?_⟩
    exact mem_nearSets.2 ⟨linked, card, u, mem_pcells.2 hu, w, hw, g⟩

/-- **L14.**  Against the base weight of their words, two fields with the same ends have the
same weight, up to the errors of their middle sets. -/
theorem exists_log_ratio : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (g : Cell 2 → ℤ) (H L M Rm Rm' rm N₀ Rw : ℕ) (c : ℝ)
      (s : ℤ) (σ σ' : ℤ → ℤ) (a a' : Cell 2 → Col), Good s σ a → Good s σ' a' →
      Env g Q H L M Rm (rest a) (family a) → Env g Q H L M Rm' (rest a') (family a') →
      Room H (Rm + 1) → Room H (Rm' + 1) → 384 ≤ H → 24 * Q.card ≤ H →
      7 ≤ Rw → 27 ≤ N₀ → 4 * Real.sqrt N₀ + 10 < Rw → Nat.sqrt N₀ + 1 ≤ rm →
      ∀ (j k A B J₁ J₂ δ : ℤ), j + 2 * rm + 4 ≤ A → B + 2 * rm + 4 ≤ k →
      A + 2 * rm + 2 * N₀ + 3 ≤ j + δ → k - δ + 2 * rm + 2 * N₀ + 3 ≤ B →
      A + 2 * N₀ ≤ j + Rw → k + 2 * N₀ ≤ B + Rw →
      A + 2 * N₀ + Rw < J₁ → J₂ + Rw + 2 * N₀ < B → j + δ ≤ J₁ → J₂ ≤ k - δ →
      j ≤ J₁ → J₂ ≤ k →
      (∀ x, tm s x ≤ J₁ → a x = a' x) → (∀ x, J₂ ≤ tm s x → a x = a' x) →
      Clear Rw N₀ s a ∅ j → Clear Rw N₀ s a' ∅ j → Clear Rw N₀ s a ∅ k →
      Clear Rw N₀ s a' ∅ k → Clear Rw N₀ s a ∅ J₁ → Clear Rw N₀ s a' ∅ J₁ →
      Clear Rw N₀ s a ∅ J₂ → Clear Rw N₀ s a' ∅ J₂ →
      ∀ V ∈ stepClass g Q H M (rest a) (family a), stdGroups g V = ∅ →
      ∀ V' ∈ stepClass g Q H M (rest a') (family a'), stdGroups g V' = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ 𝒲 : Finset (Finset (Site 2)), 𝒦 ⊆ 𝒲 →
        |(Real.log (∑ U ∈ stepClass g Q H M (rest a) (family a),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (baseField rm N₀ N₀ β c s j k a) +
              ∑ R ∈ midSets s A B rm N₀ a a' 𝒲,
                (thMean Q₀ H L M β a R + psiR c R * nR rm N₀ a R))) -
          (Real.log (∑ U ∈ stepClass g Q H M (rest a') (family a'),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            (Real.log (baseField rm N₀ N₀ β c s j k a') +
              ∑ R ∈ midSets s A B rm N₀ a a' 𝒲,
                (thMean Q₀ H L M β a' R + psiR c R * nR rm N₀ a' R)))| ≤
          2 + ∑ R ∈ midSets s A B rm N₀ a a' 𝒲,
              |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| +
            ∑ R ∈ midSets s A B rm N₀ a a' 𝒲,
              |Thetas g Q H L M β (rest a') (family a') R - thMean Q₀ H L M β a' R| +
            (∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
                |Thetas g Q H L M β (rest a) (family a) R| +
              ∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
                |Thetas g Q H L M β (rest a') (family a') R|) := by
  obtain ⟨β₀, diff⟩ := exists_log_mass_diff
  refine ⟨β₀, fun β hβ Q₀ Q g H L M Rm Rm' rm N₀ Rw c s σ σ' a a' ga ga' env env' room room'
    hH hQ r7 n27 big hrm j k A B J₁ J₂ δ o₁ o₂ i₁ i₂ w₁ w₂ hA hB d₁ d₂ e₁ e₂ agree₁ agree₂
    cj cj' ck ck' c1 c1' c2 c2' V hV e V' hV' e' ↦ ?_⟩
  obtain ⟨𝒦, h⟩ := diff β hβ Q₀ Q g H L M Rm Rm' Rw rm N₀ s σ σ' a a' ga ga' env env' room
    room' hH hQ r7 n27 big hrm A B J₁ J₂ hA hB agree₁ agree₂ c1 c1' c2 c2' V hV e V' hV' e'
  obtain ⟨𝒩, n⟩ := exists_relevant_sets ga.near o₁ o₂ cj ck (by omega : 1 ≤ N₀)
  obtain ⟨𝒩', n'⟩ := exists_relevant_sets ga'.near o₁ o₂ cj' ck' (by omega : 1 ≤ N₀)
  refine ⟨𝒦 ∪ 𝒩 ∪ 𝒩', fun 𝒲 hW ↦ ?_⟩
  have one := h 𝒲 ((subset_union_left.trans subset_union_left).trans hW)
  obtain ⟨S, hSdef⟩ : ∃ S, S = midSets s A B rm N₀ a a' 𝒲 := ⟨_, rfl⟩
  rw [← hSdef] at one ⊢
  have hS : ∀ R ∈ S, FootLinked R ∧ R.card ≤ N₀ ∧ ∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B := by
    intro R hR
    rw [hSdef] at hR
    obtain ⟨-, -, linked, card, -, inside⟩ := mem_filter.1 hR
    exact ⟨linked, card, inside⟩
  have nonempty : ∀ (b : Cell 2 → Col) (R : Finset (Cell 2)), 0 < nR rm N₀ b R → R.Nonempty := by
    intro b R pos
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have x : relPlaq rm ∅ b = ∅ :=
      Set.eq_empty_of_forall_notMem fun q ⟨_, _, _, _, w, hw, _⟩ ↦ notMem_empty w hw
    have y : relBig N₀ ∅ (Groups.plaqs b) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ notMem_empty p.2 hp.1
    unfold nR at pos
    rw [x, y, Set.ncard_empty] at pos
    omega
  have full : ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a R → R ∈ S := by
    intro R linked card inside pos
    rw [hSdef]
    exact mem_filter.2 ⟨hW (mem_union_left _ (mem_union_right _ (n R linked card inside pos))),
      nonempty a R pos, linked, card, Or.inl pos, inside⟩
  have full' : ∀ R : Finset (Cell 2), FootLinked R → R.card ≤ N₀ →
      (∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B) → 0 < nR rm N₀ a' R → R ∈ S := by
    intro R linked card inside pos
    rw [hSdef]
    exact mem_filter.2 ⟨hW (mem_union_right _ (n' R linked card inside pos)),
      nonempty a' R pos, linked, card, Or.inr pos, inside⟩
  have x := sum_xT_sub_congr (c := c) ga.near ga'.near hS full full' o₁ o₂ i₁ i₂ cj ck cj' ck'
    w₁ w₂ (fun y hy ↦ agree₁ y (by omega)) (fun y hy ↦ agree₂ y (by omega))
  have cost' := cost_sub_eq env.data.tame ⟨ga.near.column, ga.near.finite⟩ ga.few
    ⟨ga'.near.column, ga'.near.finite⟩ ga'.few ga.near ga'.near hV e hV' e'
    (A := J₁ + 1) (B := J₂ - 1) (fun y hy ↦ by
      rcases hy with q | q
      · exact agree₁ y (by omega)
      · exact agree₂ y (by omega))
  have window : ∑ t ∈ Icc (J₁ + 1 - 1) (J₂ - 1), (texc s a t - texc s a' t) =
      ∑ t ∈ Ico j k, texc s a t - ∑ t ∈ Ico j k, texc s a' t := by
    rw [← sum_sub_distrib]
    refine sum_subset (fun t ht ↦ ?_) fun t ht out ↦ ?_
    · rw [Finset.mem_Icc] at ht
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at out
      refine sub_eq_zero.2 (texc_congr fun y l r ↦ ?_)
      rcases lt_or_ge t J₁ with q | q
      · exact agree₁ y (by omega)
      · exact agree₂ y (by omega)
  have base : ∀ b : Cell 2 → Col, Real.log (baseField rm N₀ N₀ β c s j k b) =
      -(β * ((∑ t ∈ Ico j k, texc s b t : ℤ) : ℝ)) - (∑ t ∈ Ico j k, xT rm N₀ N₀ c s b t) +
        psiV c rm N₀ * (k - j : ℤ) := by
    intro b
    unfold baseField
    rw [Real.log_exp]
    push_cast
    ring
  have cost'' : (cost (ground g) (cylinder Q H H) V : ℝ) - cost (ground g) (cylinder Q H H) V' =
      ((∑ t ∈ Ico j k, texc s a t : ℤ) : ℝ) - ((∑ t ∈ Ico j k, texc s a' t : ℤ) : ℝ) := by
    exact_mod_cast cost'.trans window
  rw [cost''] at one
  rw [base a, base a', sum_add_distrib, sum_add_distrib]
  refine le_trans (le_of_eq (congrArg _ ?_)) one
  linear_combination x

end ColdIsing.Stepped
