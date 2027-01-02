/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.CutWord
public import ColdIsingBox.Stepped.Box

/-!
# The lower bound for the strip words of a field
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words


/-- **The blocks of a cut are codable.** -/
theorem exists_codable {c : ℝ} (hc : 24 ≤ c) : ∃ β₀ : ℝ, ∀ (P : Par), P.c = c → β₀ ≤ P.β →
    ∀ (l ℓ E B : ℕ) (j k y z : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col)
      (D : Finset (Finset (Cell 2))) (bs : List P.DBlock),
      4 * Real.sqrt P.N₀ + 10 < P.r → 2 * P.rm + 8 ≤ P.r → Nat.sqrt P.N₀ + 1 ≤ P.rm →
      P.N₀ ≤ P.ρ₀ → Front P.r P.N₀ P.s j y σ a → cutL P.s k z a = a →
      IsCut P.r P.N₀ P.s j k y z a D bs →
      (∀ p ∈ bs, p.1.n ≤ ℓ ∧ p.1.exc ≤ E ∧ ∑ R ∈ p.2, R.card ≤ B) →
      ℓ ≤ l → P.Kc * (E + B) ≤ l →
      (∀ R ∈ D, 0 < nR P.rm P.N₀ a R ∧ Envs P.Q₀ P.H P.L P.M a R) →
      (∀ p ∈ bs, ∀ R ∈ p.2, Envs P.Q₀ P.H P.L P.M p.1.b R) →
      (∀ p ∈ bs, ∀ X : Block P.r P.N₀ P.s, X.SymNormal → X.n = p.1.n → X.exc = p.1.exc →
        ∀ d : ℤ, ∀ R ∈ p.2, Envs P.Q₀ P.H P.L P.M X.b (R.image fun x ↦ x + ![d, d])) →
      ∀ p ∈ bs, Par.Codable P l p := by
  obtain ⟨β₁, mean⟩ := abs_thMean_le (c := c + 1) (by linarith)
  obtain ⟨β₂, flat'⟩ := abs_thFlat_le hc
  refine ⟨max β₁ β₂, fun P ec hβ l ℓ E B j k y z σ a D bs big wide hrm hρ hj straight cut
    bounds hℓ hl ea eb oracle p hp ↦ ?_⟩
  have h₁ : β₁ ≤ P.β := (le_max_left _ _).trans hβ
  have h₂ : β₂ ≤ P.β := (le_max_right _ _).trans hβ
  have room := P.room
  have load := P.load27
  have pos : ∀ R ∈ D, 0 < qF P.Q₀ P.H P.L P.M P.rm P.N₀ P.β P.c a R := by
    intro R hR
    have n : (0 : ℝ) < nR P.rm P.N₀ a R := by exact_mod_cast (ea R hR).1
    have one := mean P.β h₁ P.Q₀ P.H P.L P.M P.s σ a hj.good P.rm P.N₀ hrm R
    have card : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
    have lt : Real.exp (-((c + 1) / 2) * R.card) * nR P.rm P.N₀ a R ≤
        Real.exp (-(c / 2) * R.card) * nR P.rm P.N₀ a R :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) n.le
    have strict : 0 < thMean P.Q₀ P.H P.L P.M P.β a R +
        Real.exp (-(P.c / 2) * R.card) * nR P.rm P.N₀ a R := by
      rw [ec]
      rcases Finset.eq_empty_or_nonempty R with e | ne
      · exfalso
        have x : relPlaq P.rm ∅ a = ∅ :=
          Set.eq_empty_of_forall_notMem fun q ⟨_, _, _, _, w, hw, _⟩ ↦ notMem_empty w hw
        have y' : relBig P.N₀ ∅ (Groups.plaqs a) = ∅ :=
          Set.eq_empty_of_forall_notMem fun q hq ↦ notMem_empty q.2 hq.1
        have := (ea R hR).1
        unfold nR at this
        rw [e, x, y', Set.ncard_empty, Set.ncard_empty] at this
        omega
      have size : (1 : ℝ) ≤ R.card := by exact_mod_cast card_pos.2 ne
      have strictly : Real.exp (-((c + 1) / 2) * R.card) * nR P.rm P.N₀ a R <
          Real.exp (-(c / 2) * R.card) * nR P.rm P.N₀ a R :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by nlinarith)) n
      have := (abs_le.1 one).1
      linarith
    unfold qF
    exact sub_pos.2 (Real.one_lt_exp_iff.2 strict)
  obtain ⟨τ, f⟩ := front_cutL hj room load big
  have prod := prod_wordSet (Q₀ := P.Q₀) (H := P.H) (L := P.L) (M := P.M) (rm := P.rm)
    (β := P.β) (c := P.c) room load big wide (fun x ↦ x) bs j y τ _ f cut.fine eb
    (fun R hR ↦ by
      rw [cut.field, straight]
      rw [cut.deco] at hR
      exact (ea R hR).2)
  rw [cut.deco, cut.field, straight] at prod
  have whole : 0 < (bs.map fun p ↦ ∏ R ∈ p.2, p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R).prod :=
    prod ▸ prod_pos pos
  have nonneg : ∀ q ∈ bs, ∀ R ∈ q.2, 0 ≤ q.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R := by
    intro q _ R _
    refine Block.qR_nonneg ?_
    have := flat' P.β h₂ P.Q₀ P.H P.L P.M P.r P.rm P.N₀ P.s q.1 hrm R
    rwa [ec]
  have qpos : ∀ R ∈ p.2, 0 < p.1.qR P.Q₀ P.H P.L P.M P.rm P.β P.c R := by
    intro R hR
    refine (nonneg p hp R hR).lt_of_ne fun zero ↦ whole.ne' ?_
    exact List.prod_eq_zero (List.mem_map.2 ⟨p, hp, prod_eq_zero hR zero.symm⟩)
  have count : ∀ R ∈ p.2, 1 ≤ nR P.rm P.N₀ p.1.b R := by
    intro R hR
    rw [Nat.one_le_iff_ne_zero]
    intro zero
    have x : p.1.xR P.rm P.c R = 0 := by
      unfold Block.xR
      rw [zero, Nat.cast_zero, mul_zero]
    have bound := flat' P.β h₂ P.Q₀ P.H P.L P.M P.r P.rm P.N₀ P.s p.1 hrm R
    rw [← ec, x] at bound
    have := qpos R hR
    unfold Block.qR at this
    rw [abs_nonpos_iff.1 bound, x, add_zero, Real.exp_zero, sub_self] at this
    exact lt_irrefl _ this
  obtain ⟨short, exc, cards⟩ := bounds p hp
  refine ⟨cut.normal p hp, cut.nc p hp, fun R hR ↦ ?_, eb p hp, oracle p hp, short.trans hℓ, ?_⟩
  · obtain ⟨ne, card, inside⟩ := cut.fine p hp R hR
    exact ⟨cut.linked p hp R hR, ne, card, card.trans hρ, count R hR, inside, qpos R hR⟩
  · refine le_trans (Nat.mul_le_mul_left _ ?_) hl
    have e : p.1.ex p.2 = p.1.exc + ((∑ R ∈ p.2, R.card : ℕ) : ℤ) := rfl
    have := p.1.exc_nonneg
    omega

end ColdIsing.Stepped
