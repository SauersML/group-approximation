/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.LowerWords

/-!
# The strip words of a field carry its weight
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

/-- **L12 and L13 below, in strip words.**  The field `a` between its two clear times is the
field of the strip words in `X`, which carry at least its base weight times
`exp (∑ Θ♭ + x_R)`, up to a loss exponentially small in the window. -/
theorem exists_sum_words_ge {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ P : Par, P.c = c → β₀ ≤ P.β →
    ∀ (l ℓ E D₀ X : ℕ) (j k y z : ℤ) (σ σ' : ℤ → ℤ) (a : Cell 2 → Col)
      (S : Finset (Finset (Cell 2))),
      ∀ hs : P.s % 2 = 0, 4 * Real.sqrt P.N₀ + 10 < P.r → 2 * P.rm + 8 ≤ P.r →
      Nat.sqrt P.N₀ + 1 ≤ P.rm → P.N₀ ≤ P.ρ₀ →
      Front P.r P.N₀ P.s j y σ a → Front P.r P.N₀ P.s k z σ' a → j + ℓ ≤ k →
      cutL P.s k z a = a →
      (∀ R ∈ S, FootLinked R ∧ R.Nonempty ∧ R.card ≤ P.N₀ ∧
        ∀ w ∈ R, j + P.r < tm P.s w ∧ tm P.s w < k - P.r) →
      (∀ R ∈ S, 0 < nR P.rm P.N₀ a R) → (∀ t, wexc P.s a t ℓ ≤ E) →
      D₀ = P.r + 2 * P.N₀ + 2 * P.rm + 4 →
      X = (2 * D₀ + 1) * (3 * E) + (2 * D₀ + 10) * (72 * E) →
      D₀ + 8 * E + 4 ≤ ℓ → 2 * (X + 1) ≤ ℓ → 7 ≤ ℓ →
      48 * Real.exp (8 * D₀) * Real.exp (-(c / 4)) * (2 * P.rm + 5) ^ 2 + 1 ≤
        c / (8 * (2 * P.r + 1)) →
      ℓ ≤ l →
      (∀ n : ℕ, (n : ℝ) ≤ ℓ / (2 * (2 * P.r + 1)) +
          P.N₀ * (Real.exp (5 * P.N₀) * (2 * (2 * P.rm + 5) ^ 2 *
            (2 * (3 * E + X * (4 * P.N₀ + 4 * P.rm + 7))) + 98 * (72 * E))) →
        P.Kc * (E + n) ≤ l) →
      (∀ D ⊆ S, ∀ bs : List P.DBlock, IsCut P.r P.N₀ P.s j k y z a D bs →
        ∀ p ∈ bs, p.1.n ≤ ℓ → ∀ R ∈ p.2, Envs P.Q₀ P.H P.L P.M p.1.b R) →
      (∀ D ⊆ S, ∀ bs : List P.DBlock, IsCut P.r P.N₀ P.s j k y z a D bs →
        ∀ p ∈ bs, p.1.n ≤ ℓ → ∀ B : Block P.r P.N₀ P.s, B.SymNormal → B.n = p.1.n →
          B.exc = p.1.exc → ∀ d : ℤ, ∀ R ∈ p.2,
            Envs P.Q₀ P.H P.L P.M B.b (R.image fun x ↦ x + ![d, d])) →
      (∀ R ∈ S, Envs P.Q₀ P.H P.L P.M a R) →
      ∃ 𝒳 : Finset (List (Bool ⊕ P.Tau l)),
        (∀ x ∈ 𝒳, ∃ w : List (P.Alpha l), (P.strips l).expand 1 l w = x ∧
          (x.length : ℤ) = k - j ∧ (P.strips l).bdisp x = z - y ∧
          ∀ v, tm P.s v < k →
            chain j y (cutL P.s j y a) ((w.map (Par.dec hs)).map Prod.fst) v = a v) ∧
        baseField P.rm P.ρ₀ P.N₀ P.β c P.s j k a * ((1 - (k - j : ℤ) * Real.exp (-ℓ)) *
            Real.exp (∑ R ∈ S, (thMean P.Q₀ P.H P.L P.M P.β a R +
              Real.exp (-(c / 2) * R.card) * nR P.rm P.N₀ a R))) ≤
          ∑ x ∈ 𝒳, (P.strips l).W x := by
  obtain ⟨β₁, codable⟩ := exists_codable hc
  obtain ⟨β₂, mean⟩ := abs_thMean_le hc
  refine ⟨max β₁ β₂, fun P ec hβ l ℓ E D₀ X j k y z σ σ' a S hs big wide hrm hρ hj hk le
    straight hS hn window hD₀ hX reach len seven cold hℓ hsize eb oracle ea ↦ ?_⟩
  have h₁ : β₁ ≤ P.β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ P.β := (le_max_right _ _).trans hβ
  have room := P.room
  have load := P.load27
  obtain ⟨G, sub, word, cut, inj, mass⟩ := exists_words_ge (Q₀ := P.Q₀) (H := P.H)
    (L := P.L) (M := P.M) (β := P.β) (c := c) (rm := P.rm) (ρ₀ := P.ρ₀) (S := S) room load
    big P.load (by linarith) wide hj hk le straight hS hn
    (fun R _ ↦ mean P.β h₂ P.Q₀ P.H P.L P.M P.s σ a hj.toGood P.rm P.N₀ hrm R)
    window hD₀ hX reach len seven cold eb ea
  have good : ∀ D ∈ G, ∃ w : List (P.Alpha l),
      (((P.strips l).expand 1 l w).length : ℤ) = k - j ∧
      (P.strips l).bdisp ((P.strips l).expand 1 l w) = z - y ∧
      (P.strips l).W ((P.strips l).expand 1 l w) =
        ((word D).map fun p ↦ p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β c).prod ∧
      wordSet j y (w.map (Par.dec hs)) = D ∧
      ∀ v, tm P.s v < k →
        chain j y (cutL P.s j y a) ((w.map (Par.dec hs)).map Prod.fst) v = a v := by
    intro D hD
    have DS : D ⊆ S := mem_powerset.1 (sub hD)
    obtain ⟨cD, bounds⟩ := cut D hD
    have codes : ∀ p ∈ word D, Par.Codable P l p := by
      refine codable P ec h₁ l ℓ E ⌊(ℓ : ℝ) / (2 * (2 * P.r + 1)) +
          P.N₀ * (Real.exp (5 * P.N₀) * (2 * (2 * P.rm + 5) ^ 2 *
            (2 * (3 * E + X * (4 * P.N₀ + 4 * P.rm + 7))) + 98 * (72 * E)))⌋₊ j k y z σ a D
        (word D) big wide hrm hρ hj straight cD (fun p hp ↦ ?_) hℓ
        (hsize _ (Nat.floor_le (by positivity))) (fun R hR ↦ ⟨hn R (DS hR), ea R (DS hR)⟩)
        (fun p hp ↦ eb D DS _ cD p hp (bounds p hp).1)
        (fun p hp ↦ oracle D DS _ cD p hp (bounds p hp).1)
      exact ⟨(bounds p hp).1, (bounds p hp).2.1, Nat.le_floor (bounds p hp).2.2⟩
    obtain ⟨w, len, disp, weight, deco, field⟩ :=
      Par.exists_cut_word hs big wide hj hk cD codes
    refine ⟨w, len, disp, by rw [weight, ec], deco, fun v hv ↦ ?_⟩
    have := congrFun field v
    unfold glue at this
    rwa [if_pos hv] at this
  choose! word' props using good
  refine ⟨G.image fun D ↦ (P.strips l).expand 1 l (word' D), fun x hx ↦ ?_, ?_⟩
  · obtain ⟨D, hD, rfl⟩ := mem_image.1 hx
    obtain ⟨len', disp, -, -, field⟩ := props D hD
    exact ⟨word' D, rfl, len', disp, field⟩
  rw [sum_image]
  · refine mass.trans (le_of_eq (sum_congr rfl fun D hD ↦ ?_))
    exact (props D hD).2.2.1.symm
  intro D hD D' hD' e
  have one := (props D hD).2.2.2.1
  have two := (props D' hD').2.2.2.1
  have same := Strips.expand_inj (P.good_strips l) e
  rw [← one, ← two, same]

end ColdIsing.Stepped
