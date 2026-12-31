/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Mixing.FlatStages
public import ColdIsingBox.Mixing.Mirror

/-!
# The stepped box, and the symmetry `i ↦ 4 L - i`

* `stepB L i`: plus above the height `0`, minus below it, and at the height `0` plus at the first `i`
  of the `4 L` neighbours of the square.
* `HalfStepRelaxes`: the weak Poincaré inequality in the box with this boundary condition, for
  `1 ≤ i ≤ 2 L`.
* `stepRelaxes_of_half`: it gives all stages with a step.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.Frame (cylinder)

namespace ColdIsing.Mixing

noncomputable section

open scoped Classical in
/-- The boundary condition with a step. -/
def stepB (L i : ℕ) (x : Site 3) : Bool :=
  decide (0 < x 0 ∨ x 0 = 0 ∧ ∃ k < i, (x 1, x 2) = side L k)

/-- The box of heights `-P, …, Q - 1` over the square, with the step. -/
def stepStage (L P Q i : ℕ) : Stage 3 :=
  ⟨cylinder (base 1 L 0) P Q, stepB L i⟩

/-- **The stages with a step on one half**: what is left of Proposition 2 in dimension three. -/
def HalfStepRelaxes : Prop :=
  ∃ C₁ : ℕ, ∀ C : ℕ, C₁ ≤ C → ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ P Q : ℕ, 2 * (C * Nat.log 2 L) ≤ P → 2 * (C * Nat.log 2 L) ≤ Q →
      P ≤ L + 6 * (C * Nat.log 2 L) + 1 → Q ≤ L + 6 * (C * Nat.log 2 L) + 1 →
      ∀ i, 1 ≤ i → i ≤ 2 * L →
        Relaxes b ((L : ℝ) ^ (c₀ * b)) (err 1 L) (stepStage L P Q i)

/-! ## The `4 L` neighbours of the square -/

theorem side_injective {L k k' : ℕ} (hk : k < 4 * L) (hk' : k' < 4 * L)
    (h : side L k = side L k') : k = k' := by
  unfold side at h
  split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega

/-- The half turn of the square reverses the order of its neighbours. -/
theorem side_turn {L k : ℕ} (hk : k < 4 * L) :
    (((L : ℤ) + 1 - (side L k).1, (L : ℤ) + 1 - (side L k).2) : ℤ × ℤ) =
      side L (4 * L - 1 - k) := by
  unfold side
  split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-! ## The symmetry -/

/-- The centre of the reflection. -/
def turnCentre (L : ℕ) : Site 3 :=
  ![0, (L : ℤ) + 1, (L : ℤ) + 1]

theorem turn_zero (L : ℕ) (x : Site 3) : (turnCentre L - x) 0 = -x 0 := by
  rw [Pi.sub_apply]
  change 0 - x 0 = -x 0
  exact zero_sub _

theorem turn_one (L : ℕ) (x : Site 3) : (turnCentre L - x) 1 = (L : ℤ) + 1 - x 1 :=
  rfl

theorem turn_two (L : ℕ) (x : Site 3) : (turnCentre L - x) 2 = (L : ℤ) + 1 - x 2 :=
  rfl

theorem mem_stepBox {L P Q : ℕ} {x : Site 3} :
    x ∈ cylinder (base 1 L 0) P Q ↔ (-(P : ℤ) ≤ x 0 ∧ x 0 < Q) ∧
      (1 ≤ x 1 ∧ x 1 ≤ L) ∧ 1 ≤ x 2 ∧ x 2 ≤ L := by
  rw [mem_cylinder', mem_base, Fin.forall_fin_two]
  simp only [Fin.val_zero, Fin.val_one, zero_add, lt_irrefl, if_false,
    show ¬(1 + 1 < 1) by omega]
  rfl

/-- The reflected box. -/
theorem turn_stepBox {L P Q : ℕ} (hQ : 1 ≤ Q) :
    (cylinder (base 1 L 0) P Q).map (mirror (turnCentre L)) =
      cylinder (base 1 L 0) (Q - 1) (P + 1) := by
  ext x
  rw [mem_mirror, mem_stepBox, mem_stepBox, turn_zero, turn_one, turn_two]
  omega

/-- **The symmetry** `i ↦ 4 L - i`. -/
theorem relaxes_turn {b α δ : ℝ} {L P Q i : ℕ} (hQ : 1 ≤ Q) (hi : i ≤ 4 * L)
    (h : Relaxes b α δ (stepStage L P Q i)) :
    Relaxes b α δ (stepStage L (Q - 1) (P + 1) (4 * L - i)) := by
  have h1 := relaxes_mirror _ (turnCentre L) _ h
  rw [turn_stepBox hQ] at h1
  refine relaxes_agree (fun u hu w hw hadj ↦ ?_) h1
  classical
  unfold stepB
  rw [turn_zero, turn_one, turn_two, ← decide_not]
  refine decide_eq_decide.2 ?_
  by_cases h0 : w 0 = 0
  swap
  · have e1 : ¬(-w 0 = 0) := by omega
    simp only [h0, e1, false_and, or_false]
    omega
  -- a neighbour at the height `0` is one of the `4 L` neighbours of the square
  have hu' := mem_stepBox.1 hu
  obtain ⟨k, hk, e⟩ : ∃ k < 4 * L, side L k = (w 1, w 2) := by
    refine exists_side ?_
    have hw' : ¬((1 ≤ w 1 ∧ w 1 ≤ (L : ℤ)) ∧ 1 ≤ w 2 ∧ w 2 ≤ (L : ℤ)) := fun hc ↦
      hw (mem_stepBox.2 ⟨by omega, hc⟩)
    obtain ⟨j, hj⟩ := hadj
    have hco : ∀ m, m ≠ j → w m = u m := by
      intro m hm
      rcases hj with h | h
      · rw [h, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
      · rw [h, Pi.add_apply, Pi.single_eq_of_ne hm, add_zero]
    have hj1 : w j = u j + 1 ∨ u j = w j + 1 := by
      rcases hj with h | h
      · exact Or.inl (by rw [h, Pi.add_apply, Pi.single_eq_same])
      · exact Or.inr (by rw [h, Pi.add_apply, Pi.single_eq_same])
    have hcase : j = 0 ∨ j = 1 ∨ j = 2 := by
      have := j.isLt
      rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hcase with rfl | rfl | rfl
    · have a := hco 1 (by decide)
      have c := hco 2 (by decide)
      exact absurd ⟨by omega, by omega⟩ hw'
    · have a := hco 2 (by decide)
      exact Or.inr ⟨by omega, by omega, by omega⟩
    · have a := hco 1 (by decide)
      exact Or.inl ⟨by omega, by omega, by omega⟩
  have e' : (((L : ℤ) + 1 - w 1, (L : ℤ) + 1 - w 2) : ℤ × ℤ) = side L (4 * L - 1 - k) := by
    rw [← side_turn hk, e]
  have h3 : (∃ m < i, (((L : ℤ) + 1 - w 1, (L : ℤ) + 1 - w 2) : ℤ × ℤ) = side L m) ↔
      4 * L - 1 - k < i := by
    constructor
    · rintro ⟨m, hm, h4⟩
      rw [e'] at h4
      rw [side_injective (by omega) (by omega) h4]
      exact hm
    · exact fun h4 ↦ ⟨_, h4, e'⟩
  have h5 : (∃ m < 4 * L - i, (w 1, w 2) = side L m) ↔ k < 4 * L - i := by
    constructor
    · rintro ⟨m, hm, h4⟩
      rw [← e] at h4
      rw [side_injective hk (by omega) h4]
      exact hm
    · exact fun h4 ↦ ⟨k, h4, e.symm⟩
  simp only [h0, neg_zero, lt_irrefl, false_or, true_and]
  rw [h3, h5]
  omega

/-! ## All the stages with a step -/

/-- The stage `(p, i)` of the descent is the stepped box, translated. -/
theorem relaxes_desc_of_step {b α δ : ℝ} {L K i P Q : ℕ} {p : Lex (Fin 1 → ℤ)}
    (hP : (P : ℤ) = ofLex p 0 + 4 * K) (hQ : (Q : ℤ) = L + 4 * K - ofLex p 0 + 1)
    (h : Relaxes b α δ (stepStage L P Q i)) : Relaxes b α δ (desc L K p i) := by
  have hsh := relaxes_shift _ (shiftBy 1 K (ofLex p 0)) _ h
  have hbase : base 1 L 0 = base 1 L K := by
    unfold base
    refine congrArg _ (funext fun j ↦ ?_)
    rw [if_neg (by omega), if_neg (by omega)]
  rw [hbase, ← wide_eq_map le_rfl hP hQ] at hsh
  have hb : (fun y : Site 3 ↦ stepB L i (y - shiftBy 1 K (ofLex p 0))) = bdry L p i := by
    funext y
    classical
    have s0 : shiftBy 1 K (ofLex p 0) 0 = ofLex p 0 := by
      unfold shiftBy
      rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)]
    have s1 : shiftBy 1 K (ofLex p 0) 1 = 0 := rfl
    have s2 : shiftBy 1 K (ofLex p 0) 2 = 0 := rfl
    have key : p < level y ↔ ofLex p 0 < y 0 := by
      have hlev : ofLex (level y) 0 = y 0 := level_first le_rfl y
      constructor
      · rintro ⟨j, _, h⟩
        rw [Subsingleton.elim j 0] at h
        exact h.trans_eq hlev
      · intro h
        exact ⟨0, fun j hj ↦ absurd hj (by rw [Subsingleton.elim j 0]; exact lt_irrefl _),
          h.trans_eq hlev.symm⟩
    have hsite : ∀ q : ℤ × ℤ, y = siteAt p q ↔ y 0 = ofLex p 0 ∧ (y 1, y 2) = q := by
      intro q
      constructor
      · intro h
        rw [h]
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h12⟩
        funext m
        have := m.isLt
        rcases (show (m : ℕ) = 0 ∨ (m : ℕ) = 1 ∨ (m : ℕ) = 2 by omega) with h | h | h
        · rw [show m = 0 from Fin.ext h]
          exact h0
        · rw [show m = 1 from Fin.ext h]
          exact congrArg Prod.fst h12
        · rw [show m = 2 from Fin.ext h]
          exact congrArg Prod.snd h12
    unfold stepB bdry
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, s0, s1, s2, sub_zero, sub_zero]
    refine decide_eq_decide.2 (or_congr (by rw [key]; omega) ?_)
    constructor
    · rintro ⟨h0, k, hk, e⟩
      exact ⟨k, hk, (hsite _).2 ⟨by omega, e⟩⟩
    · rintro ⟨k, hk, e⟩
      have h1 := (hsite _).1 e
      exact ⟨by omega, k, hk, h1.2⟩
  rw [hb] at hsh
  exact hsh

/-- **All stages with a step, from one half of them.** -/
theorem stepRelaxes_of_half (h : HalfStepRelaxes) : StepRelaxes := by
  obtain ⟨C₁, h⟩ := h
  refine ⟨C₁, fun C hC ↦ ?_⟩
  obtain ⟨b₀, c₀, h⟩ := h C hC
  refine ⟨b₀, c₀, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h⟩ := h b hb
  refine ⟨L₀, fun L hL p hp i hi hi' ↦ ?_⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C * Nat.log 2 L := ⟨_, rfl⟩
  have h' := h L hL
  rw [← hK] at hp h' ⊢
  have hpr := mem_levels.1 hp 0
  obtain ⟨P, hP⟩ : ∃ P : ℕ, (P : ℤ) = ofLex p 0 + 4 * K :=
    ⟨(ofLex p 0 + 4 * K).toNat, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = L + 4 * K - ofLex p 0 + 1 :=
    ⟨((L : ℤ) + 4 * K - ofLex p 0 + 1).toNat, by omega⟩
  refine relaxes_desc_of_step hP hQ ?_
  by_cases hhalf : i ≤ 2 * L
  · exact h' P Q (by omega) (by omega) (by omega) (by omega) i hi hhalf
  have h1 := h' (Q - 1) (P + 1) (by omega) (by omega) (by omega) (by omega) (4 * L - i)
    (by omega) (by omega)
  have h2 := relaxes_turn (L := L) (P := Q - 1) (Q := P + 1) (by omega) (by omega) h1
  rwa [Nat.add_sub_cancel, Nat.sub_add_cancel (show 1 ≤ Q by omega),
    Nat.sub_sub_self (show i ≤ 4 * L by omega)] at h2

end

end ColdIsing.Mixing
