/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LogSub
public import ColdIsingBox.Stepped.Cancel
public import ColdIsingBox.Stepped.LogMass
public import ColdIsingBox.Stepped.ThetaMirror
public import ColdIsingBox.Stepped.ThetaBounds
public import ColdIsingBox.Stepped.NearWeight

/-!
# L10 and L14 together: two fields with the same ends

The logarithms of the weights of the classes of two fields which agree near and beyond both ends
differ by `β` times the difference of the costs and the difference of the sums of `Θ♭` over the
middle sets, up to the errors of the middle sets and of the large sets.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open Contours (Site cost)
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder)

/-- The times of a connected set of cells differ by at most twice its size. -/
theorem tm_le_of_linked {s : ℤ} {R : Finset (Cell 2)} (h : FootLinked R) {x y : Cell 2}
    (hx : x ∈ R) (hy : y ∈ R) : tm s y ≤ tm s x + 2 * R.card := by
  have g := Groups.gap_le_iff.1 (gap_le_card h hx hy)
  have g0 := g 0
  have g1 := g 1
  unfold tm
  omega

/-- The sets inside the times `[A, B]` which matter for one of the fields. -/
noncomputable def midSets (s A B : ℤ) (r N₀ : ℕ) (a a' : Cell 2 → Col)
    (𝒲 : Finset (Finset (Cell 2))) : Finset (Finset (Cell 2)) :=
  𝒲.filter fun R ↦ R.Nonempty ∧ FootLinked R ∧ R.card ≤ N₀ ∧ (0 < nR r N₀ a R ∨
    0 < nR r N₀ a' R) ∧ ∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B

/-- **L10 for two fields with the same ends.** -/
theorem exists_log_mass_diff : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (Q₀ Q : Finset (Site 2)) (g : Cell 2 → ℤ) (H L M Rm Rm' r N₀ : ℕ) (s : ℤ) (σ σ' : ℤ → ℤ)
      (a a' : Cell 2 → Col), Good s σ a → Good s σ' a' →
      Env g Q H L M Rm (rest a) (family a) → Env g Q H L M Rm' (rest a') (family a') →
      Room H (Rm + 1) → Room H (Rm' + 1) → 384 ≤ H → 24 * Q.card ≤ H →
      7 ≤ r → 27 ≤ N₀ → 4 * Real.sqrt N₀ + 10 < r →
      ∀ (A B J₁ J₂ : ℤ), A + 2 * N₀ + r < J₁ → J₂ + r + 2 * N₀ < B →
      (∀ x, tm s x ≤ J₁ → a x = a' x) → (∀ x, J₂ ≤ tm s x → a x = a' x) →
      Clear r N₀ s a ∅ J₁ → Clear r N₀ s a' ∅ J₁ → Clear r N₀ s a ∅ J₂ →
      Clear r N₀ s a' ∅ J₂ →
      ∀ V ∈ stepClass g Q H M (rest a) (family a), stdGroups g V = ∅ →
      ∀ V' ∈ stepClass g Q H M (rest a') (family a'), stdGroups g V' = ∅ →
      ∃ 𝒦 : Finset (Finset (Site 2)), ∀ 𝒲 : Finset (Finset (Site 2)), 𝒦 ⊆ 𝒲 →
        |Real.log (∑ U ∈ stepClass g Q H M (rest a) (family a),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) -
            Real.log (∑ U ∈ stepClass g Q H M (rest a') (family a'),
              Bubbles.massOf β (ground g) (cylinder Q H H) U) +
              β * ((cost (ground g) (cylinder Q H H) V : ℝ) -
                cost (ground g) (cylinder Q H H) V') -
            (∑ R ∈ midSets s A B r N₀ a a' 𝒲, thMean Q₀ H L M β a R -
              ∑ R ∈ midSets s A B r N₀ a a' 𝒲, thMean Q₀ H L M β a' R)| ≤
          2 + ∑ R ∈ midSets s A B r N₀ a a' 𝒲,
              |Thetas g Q H L M β (rest a) (family a) R - thMean Q₀ H L M β a R| +
            ∑ R ∈ midSets s A B r N₀ a a' 𝒲,
              |Thetas g Q H L M β (rest a') (family a') R - thMean Q₀ H L M β a' R| +
            (∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
                |Thetas g Q H L M β (rest a) (family a) R| +
              ∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
                |Thetas g Q H L M β (rest a') (family a') R|) := by
  obtain ⟨β₁, sub⟩ := exists_log_mass_sub
  obtain ⟨β₂, support⟩ := thetas_support
  obtain ⟨β₃, bound⟩ := abs_thetas_le (c := 24) le_rfl
  refine ⟨max β₁ (max β₂ β₃), fun β hβ Q₀ Q g H L M Rm Rm' r N₀ s σ σ' a a' ga ga' env env'
    room room' hH hQ r7 n27 big A B J₁ J₂ hA hB agree₁ agree₂ c1 c1' c2 c2' V hV e V' hV'
    e' ↦ ?_⟩
  have h₁ : β₁ ≤ β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have h₃ : β₃ ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hr : Nat.sqrt N₀ + 1 ≤ r := by
    have one : (Nat.sqrt N₀ : ℝ) ≤ Real.sqrt N₀ := Real.nat_sqrt_le_real_sqrt
    have two : (Nat.sqrt N₀ : ℝ) + 1 ≤ (r : ℝ) := by
      have := Real.sqrt_nonneg (N₀ : ℝ)
      linarith
    exact_mod_cast two
  obtain ⟨𝒦, h⟩ := sub β h₁ g Q H L M Rm Rm' _ _ _ _ env env' room room' hH hQ V hV e V' hV' e'
  refine ⟨𝒦, fun 𝒲 hW ↦ ?_⟩
  have tall : Room H (max Rm Rm' + 1) := by
    rcases max_choice Rm Rm' with m | m <;> rw [m] <;> assumption
  have low' : Room H (max Rm Rm') := by
    have := room.pos
    have := room.room
    have := room'.room
    exact ⟨by omega, by omega⟩
  have up := env.raise (le_max_left Rm Rm') low'
  have up' := env'.raise (le_max_right Rm Rm') low'
  have one := h 𝒲 hW
  have two := abs_sum_sub_sub_le 𝒲 (midSets s A B r N₀ a a' 𝒲) (filter_subset _ _)
    (Thetas g Q H L M β (rest a) (family a)) (Thetas g Q H L M β (rest a') (family a'))
    (thMean Q₀ H L M β a) (thMean Q₀ H L M β a')
  have rest_le : ∑ R ∈ 𝒲 \ midSets s A B r N₀ a a' 𝒲,
        |Thetas g Q H L M β (rest a) (family a) R -
          Thetas g Q H L M β (rest a') (family a') R| ≤
      ∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
          |Thetas g Q H L M β (rest a) (family a) R| +
        ∑ R ∈ 𝒲.filter (fun R ↦ N₀ < R.card),
          |Thetas g Q H L M β (rest a') (family a') R| := by
    rw [← sum_add_distrib, sum_filter]
    refine (sum_le_sum fun R hR ↦ ?_).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset fun R _ _ ↦ ?_)
    swap
    · split_ifs
      · positivity
      · exact le_rfl
    obtain ⟨hW', out⟩ := mem_sdiff.1 hR
    split_ifs with large
    · exact abs_sub _ _
    refine le_of_eq (abs_eq_zero.2 (sub_eq_zero.2 ?_))
    have card : R.card ≤ N₀ := not_lt.1 large
    have irrelevant : nR r N₀ a R = 0 → nR r N₀ a' R = 0 →
        Thetas g Q H L M β (rest a) (family a) R =
          Thetas g Q H L M β (rest a') (family a') R := by
      intro z z'
      have x := bound β h₃ g Q H L M Rm _ _ env room r N₀ hr R
      have y := bound β h₃ g Q H L M Rm' _ _ env' room' r N₀ hr R
      rw [relevance_eq_nR ⟨ga.near.column, ga.near.finite⟩ ga.few, z, Nat.cast_zero,
        mul_zero] at x
      rw [relevance_eq_nR ⟨ga'.near.column, ga'.near.finite⟩ ga'.few, z', Nat.cast_zero,
        mul_zero] at y
      rw [abs_nonpos_iff.1 x, abs_nonpos_iff.1 y]
    by_cases linked : R.Nonempty ∧ FootLinked R
    swap
    · have zero : ∀ (Rn : ℕ) (b : Cell 2 → Col) (S : Finset (Cell 2 → Col)),
          Env g Q H L M Rn b S → Room H (Rn + 1) → Thetas g Q H L M β b S R = 0 := by
        intro Rn b S hb hRn
        by_contra nz
        exact linked (support β h₂ g Q H L M Rn b S hb hRn R nz)
      rw [zero Rm _ _ env room, zero Rm' _ _ env' room']
    by_cases rel : 0 < nR r N₀ a R ∨ 0 < nR r N₀ a' R
    swap
    · exact irrelevant (by omega) (by omega)
    have mid : ¬∀ w ∈ R, A ≤ tm s w ∧ tm s w ≤ B := fun m ↦
      out (mem_filter.2 ⟨hW', linked.1, linked.2, card, rel, m⟩)
    simp only [not_forall] at mid
    obtain ⟨w, hw, out'⟩ := mid
    have cardz : (R.card : ℤ) ≤ N₀ := by exact_mod_cast card
    rcases not_and_or.1 out' with low | high
    · refine (thetas_eq_of_agree_left r7 n27 ga' ga (fun x hx ↦ (agree₁ x hx).symm) c1' c1 up
        up' tall big (fun y hy ↦ ?_) card)
      have := tm_le_of_linked (s := s) linked.2 hw hy
      omega
    · refine (thetas_eq_of_agree_right r7 n27 ga' ga (fun x hx ↦ (agree₂ x hx).symm) c2' c2 up
        up' tall big (fun y hy ↦ ?_) card)
      have := tm_le_of_linked (s := s) linked.2 hy hw
      omega
  have a1 := abs_le.1 one
  have a2 := abs_le.1 (two.trans (add_le_add le_rfl rest_le))
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end ColdIsing.Stepped
