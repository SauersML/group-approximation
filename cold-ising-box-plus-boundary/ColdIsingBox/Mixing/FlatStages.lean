/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Flat.T2
public import ColdIsingBox.Mixing.Core
public import ColdIsingBox.Mixing.Transport

/-!
# The flat stages of the descent in dimension three

The stage `(p, 4 L)` has a flat boundary condition. So it relaxes, by the weak Poincaré inequality
for a flat interface (`ColdIsing.Flat.t2`). What is left of Proposition 2 in dimension three is
`StepRelaxes`: the stages `(p, i)` with `1 ≤ i < 4 L`, where the boundary condition has a step.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov Filter
open Contours (Site)
open ColdIsing.Stages ColdIsing.Spins
open ColdIsing.Frame (cube cylinder tower flatSpins)

namespace ColdIsing.Mixing

noncomputable section

/-- **The stages with a step**, in dimension three: what is left of Proposition 2. -/
def StepRelaxes : Prop :=
  ∃ C₁ : ℕ, ∀ C : ℕ, C₁ ≤ C → ∃ b₀ c₀ : ℝ, ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ p ∈ levels 1 L (C * Nat.log 2 L), ∀ i, 1 ≤ i → i < 4 * L →
      Relaxes b ((L : ℝ) ^ (c₀ * b)) (err 1 L) (desc L (C * Nat.log 2 L) p i)

theorem flatSpins_eq : (flatSpins : Site 3 → Bool) = flatB 0 := by
  funext x
  unfold flatSpins flatB
  refine decide_eq_decide.2 ⟨fun h ↦ h 0 rfl, fun h i hi ↦ ?_⟩
  have e : i = 0 := Fin.ext hi
  rw [e]
  exact h

theorem tower_eq (L K p q : ℕ) : tower 3 L p q = cylinder (base 1 L K) p q := by
  ext x
  have hsplit : (∀ i : Fin 3, x i ∈ (if (i : ℕ) = 0 then Ico (-(p : ℤ)) (q : ℤ)
      else Icc 1 (L : ℤ))) ↔ x 0 ∈ Ico (-(p : ℤ)) (q : ℤ) ∧
        ∀ j : Fin 2, x j.succ ∈ Icc 1 (L : ℤ) := by
    refine Fin.forall_fin_succ.trans (and_congr ?_ (forall_congr' fun j ↦ ?_))
    · rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)]
    · rw [Fin.val_succ, if_neg (Nat.succ_ne_zero _)]
  unfold tower
  rw [Fintype.mem_piFinset, hsplit, mem_cylinder', mem_base, Finset.mem_Ico]
  refine and_congr_right' (forall_congr' fun j ↦ ?_)
  rw [if_neg (by omega), Finset.mem_Icc]
  rfl

/-- The flat interface, for the box over the square and the boundary condition of the stages. -/
theorem relaxes_tower : ∃ C b₀ c : ℝ, ∀ b ≥ b₀, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ K p q : ℕ,
    C * Real.log L ≤ p → C * Real.log L ≤ q → p ≤ 2 * L → q ≤ 2 * L →
      Relaxes b ((L : ℝ) ^ (c * b)) ((L : ℝ) ^ (-60 : ℝ))
        ⟨cylinder (base 1 L K) p q, flatB 0⟩ := by
  obtain ⟨C, b₀, c, h⟩ := ColdIsing.Flat.t2
  refine ⟨C, b₀, c, fun b hb ↦ ?_⟩
  obtain ⟨L₀, h'⟩ := h b hb
  refine ⟨L₀, fun L hL K p q hp hq hp2 hq2 ↦ ?_⟩
  have h1 := h' L hL p q hp hq hp2 hq2
  rw [ColdIsing.Spins.gibbs_eq, ColdIsing.Spins.glauber_eq, flatSpins_eq, tower_eq L K] at h1
  have hw : weight b ⟨cylinder (base 1 L K) p q, flatB 0⟩ =
      coldWeight b (flatB 0) (cylinder (base 1 L K) p q) := rfl
  have hlaw : law b ⟨cylinder (base 1 L K) p q, flatB 0⟩ =
      normalized (coldWeight b (flatB 0) (cylinder (base 1 L K) p q)) := by
    funext σ
    rw [law_eq, part_eq]
    exact congrArg₂ (· / ·) rfl (sum_congr (by ext; simp) fun _ _ ↦ rfl)
  unfold Relaxes dyn
  rw [hlaw, hw]
  exact h1

/-- Next to `W`, the boundary condition `(p, 4 L)` is flat. -/
theorem bdry_flat {L K : ℕ} (hK : 1 ≤ K) {p : Lex (Fin 1 → ℤ)} (hp : p ∈ levels 1 L K) :
    ∀ u ∈ wide 1 L K, ∀ w ∉ wide 1 L K, Adj u w →
      flatB (k := 2) (ofLex p 0) w = by
        classical
        exact bdry L p (4 * L) w := by
  intro u hu w hw hadj
  classical
  have key : ∀ s t : Lex (Fin 1 → ℤ), s < t ↔ ofLex s 0 < ofLex t 0 := by
    intro s t
    constructor
    · rintro ⟨i, _, h⟩
      rwa [Subsingleton.elim i 0] at h
    · intro h
      exact ⟨0, fun j hj ↦ absurd hj (by rw [Subsingleton.elim j 0]; exact lt_irrefl _), h⟩
  have hlev : ofLex (level w) 0 = w 0 := level_first le_rfl w
  unfold flatB bdry
  refine decide_eq_decide.2 ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h.lt_or_eq with h | h
    · exact Or.inl ((key _ _).2 (hlev.symm ▸ h))
    · have e : level w = p := by
        refine congrArg toLex (funext fun j ↦ ?_)
        rw [Subsingleton.elim j 0]
        exact hlev.trans h.symm
      obtain ⟨k, hk, hs⟩ := eq_siteAt_of_adj hu hw hadj (e ▸ hp) hK
      exact Or.inr ⟨k, hk, e ▸ hs⟩
  · rcases h with h | ⟨k, _, e⟩
    · have h' := (key _ _).1 h
      rw [hlev] at h'
      exact h'.le
    · have h' : level w = p := by rw [e, level_siteAt]
      rw [h', Eq.comm] at hlev
      exact hlev.symm.le

/-- **The flat stages relax.** -/
theorem exists_flat_stages : ∃ C₂ : ℕ, ∀ C : ℕ, C₂ ≤ C → 1 ≤ C → ∃ b₀ c₀ : ℝ,
    ∀ b : ℝ, b₀ ≤ b → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∀ p ∈ levels 1 L (C * Nat.log 2 L),
        Relaxes b ((L : ℝ) ^ (c₀ * b)) (err 1 L) (desc L (C * Nat.log 2 L) p (4 * L)) := by
  obtain ⟨Ct, b₀, c, h⟩ := relaxes_tower
  refine ⟨⌈Ct⌉₊, fun C hC2 hC ↦ ⟨b₀, c, fun b hb ↦ ?_⟩⟩
  obtain ⟨L₁, h₁⟩ := h b hb
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 24 * (C : ℝ) + 1 := ⟨_, rfl⟩
  refine ⟨max (max L₁ 16) ⌈4 * T ^ 2⌉₊, fun L hL p hp ↦ ?_⟩
  have hL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLT : 4 * T ^ 2 ≤ L := (Nat.le_ceil _).trans
    (Nat.cast_le.2 (le_trans (le_max_right _ _) hL))
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num : 1 ≤ 16) hL16
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C * Nat.log 2 L := ⟨_, rfl⟩
  rw [← hK] at hp ⊢
  have hk4 : 4 ≤ Nat.log 2 L := Nat.le_log_of_pow_le one_lt_two (le_trans (by norm_num) hL16)
  have hK1 : 1 ≤ K := hK ▸ le_trans (by omega : 1 ≤ Nat.log 2 L)
    (Nat.le_mul_of_pos_left _ hC)
  -- `6 K + 1 ≤ L`
  have h6 : 6 * K + 1 ≤ L := by
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
    have h2 : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log L := by
      have h3 : (2 : ℝ) ^ Nat.log 2 L ≤ L := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : L ≠ 0)
      have h4 := Real.log_le_log (pow_pos two_pos _) h3
      rwa [Real.log_pow] at h4
    have h5 : (Nat.log 2 L : ℝ) ≤ 2 * Real.log L := by
      have h7 := Real.log_two_gt_d9
      nlinarith [mul_le_mul_of_nonneg_left h7.le (Nat.cast_nonneg (α := ℝ) (Nat.log 2 L))]
    have h8 := mul_log_le (T := T) (by rw [hT]; positivity) hL1 hLT
    have h9 : (6 : ℝ) * K + 1 ≤ L := by
      have hKr : (K : ℝ) = C * (Nat.log 2 L : ℝ) := by exact_mod_cast hK
      have hC0 : (1 : ℝ) ≤ C := by exact_mod_cast hC
      have h10 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 6 * C by positivity)
      have h11 : (1 : ℝ) ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL0]
        refine le_trans Real.exp_one_lt_d9.le (le_trans (by norm_num) (show (16 : ℝ) ≤ L by
          exact_mod_cast hL16))
      rw [hKr]
      rw [hT] at h8
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ C by linarith) hlog]
    exact_mod_cast h9
  obtain ⟨h0, hh0⟩ : ∃ h0 : ℤ, h0 = ofLex p 0 := ⟨_, rfl⟩
  have hpr := mem_levels.1 hp 0
  rw [← hh0] at hpr
  obtain ⟨P, hP⟩ : ∃ P : ℕ, (P : ℤ) = h0 + 4 * K := ⟨(h0 + 4 * K).toNat, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℤ) = L + 4 * K - h0 + 1 :=
    ⟨((L : ℤ) + 4 * K - h0 + 1).toNat, by omega⟩
  -- the heights
  have hlow : ∀ m : ℕ, 2 * K ≤ m → Ct * Real.log L ≤ m := by
    intro m hm
    have h2 : Ct ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC2)
    have h3 : Real.log L ≤ (Nat.log 2 L : ℝ) := log_le_natLog (le_trans (by norm_num) hL16)
    have h4 := mul_le_mul h2 h3 (Real.log_nonneg hL1) (Nat.cast_nonneg C)
    have h5 : (C : ℝ) * (Nat.log 2 L : ℝ) ≤ m := by
      have h6' : C * Nat.log 2 L ≤ m := by omega
      exact_mod_cast h6'
    exact h4.trans h5
  have hrel := h₁ L hL₁ K P Q (hlow P (by omega)) (hlow Q (by omega)) (by omega) (by omega)
  have hsh := relaxes_shift _ (shiftBy 1 K h0) _ hrel
  rw [← wide_eq_map le_rfl hP hQ] at hsh
  have hflat : (fun y : Site 3 ↦ flatB 0 (y - shiftBy 1 K h0)) = flatB h0 := by
    funext y
    have hs0 : shiftBy 1 K h0 0 = h0 := by
      unfold shiftBy
      rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)]
    unfold flatB
    rw [Pi.sub_apply, hs0]
    exact decide_eq_decide.2 (by omega)
  rw [hflat] at hsh
  have hstage := relaxes_agree (η' := by classical exact bdry L p (4 * L))
    (hh0 ▸ bdry_flat hK1 hp) hsh
  refine ColdIsing.PlusStart.weakPoincare_mono (isProbability_law b _) (isGenerator_dyn b _)
    le_rfl ?_ hstage
  unfold err
  exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)

/-- **Proposition 2 in dimension three, from the stages with a step.** -/
theorem descentRelaxes_of_step (h : StepRelaxes) : DescentRelaxes 1 := by
  obtain ⟨C₁, h⟩ := h
  obtain ⟨C₂, hf⟩ := exists_flat_stages
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = max (max C₁ C₂) 1 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_right _ _
  obtain ⟨b₀, c₀, h⟩ := h C (hC ▸ le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨b₁, c₁, hf⟩ := hf C (hC ▸ le_trans (le_max_right _ _) (le_max_left _ _)) hC1
  refine ⟨C, hC1, max (max b₀ b₁) 0, max c₀ c₁, fun b hb ↦ ?_⟩
  have hb0 : b₀ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb1 : b₁ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbn : 0 ≤ b := le_trans (le_max_right _ _) hb
  obtain ⟨L₀, h⟩ := h b hb0
  obtain ⟨L₁, hf⟩ := hf b hb1
  refine ⟨max (max L₀ L₁) 1, fun L hL p hp i hi hi' ↦ ?_⟩
  have hL₀ : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₁ : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL
  have mono : ∀ c : ℝ, c ≤ max c₀ c₁ → Relaxes b ((L : ℝ) ^ (c * b)) (err 1 L)
      (desc L (C * Nat.log 2 L) p i) →
      Relaxes b ((L : ℝ) ^ (max c₀ c₁ * b)) (err 1 L) (desc L (C * Nat.log 2 L) p i) :=
    fun c hc hr ↦ ColdIsing.PlusStart.weakPoincare_mono (isProbability_law b _)
      (isGenerator_dyn b _) (Real.rpow_le_rpow_of_exponent_le hL1
        (mul_le_mul_of_nonneg_right hc hbn)) le_rfl hr
  rcases hi'.lt_or_eq with hlt | heq
  · exact mono c₀ (le_max_left _ _) (h L hL₀ p hp i hi hlt)
  · refine mono c₁ (le_max_right _ _) ?_
    rw [heq]
    exact hf L hL₁ p hp

end

end ColdIsing.Mixing
