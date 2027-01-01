/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.BlockEnv
public import ColdIsingBox.Ising.Heights

/-!
# The height of a block, and the environment of a translated block (P7 L12)
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Heights
open ColdIsing.Frame (Sizes)

variable {s : ℤ} {r N₀ : ℕ} {B : Block r N₀ s}

/-- The layers with a vertical plaquette are `0` and those of the pieces between the ends. -/
theorem Block.layers (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) :
    ∃ T : Finset ℤ, (T.card : ℤ) ≤ 2 * E + 1 ∧
      ∀ (x : Cell 2) (i : Fin 2) (j : ℤ), Plaq.ver x i j ∈ surface B.b → j ∈ T := by
  have column := B.good.near.column
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = insert 0 ((winP B 0 B.n).biUnion fun q ↦
      (finite_fiber column q).toFinset.image lev) := ⟨_, rfl⟩
  refine ⟨T, ?_, fun x i j hj ↦ ?_⟩
  · have a : T.card ≤ (∑ q ∈ winP B 0 B.n, platesOver B.b q) + 1 := by
      rw [hT]
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine card_biUnion_le.trans (sum_le_sum fun q _ ↦ card_image_le.trans (le_of_eq ?_))
      exact (Set.ncard_eq_toFinset_card _ (finite_fiber column q)).symm
    have b := sum_plates_winP (B := B) (a := 0) (b := B.n) le_rfl le_rfl
    rw [sub_zero, ← Nat.cast_sum] at b
    omega
  have ne : B.b x j ≠ B.b (x + dir i) j := hj
  have bp : Piece.face x i ∈ bad B.b := fun e ↦ ne (congrFun e j)
  have tx := tm_cellsOf (s := s) (p := Piece.face x i) (x := x) (by simp [cellsOf])
  have ty := tm_cellsOf (s := s) (p := Piece.face x i) (x := x + dir i) (by simp [cellsOf])
  have straight : ∀ c : ℤ, (c = B.c₁ ∨ c = B.c₂) →
      B.b x = flat (if c ≤ x 1 then 0 else 1) →
      (∃ d : ℤ, (d = 0 ∨ d = 1) ∧ B.b (x + dir i) = flat d) → j = 0 := by
    intro c _ a ⟨d, d01, b⟩
    rw [a, b] at ne
    unfold flat at ne
    rcases d01 with rfl | rfl <;> split_ifs at ne <;> first | omega | exact absurd rfl ne
  have zo : ∀ (c : ℤ) (y : Cell 2), ∃ d : ℤ, (d = 0 ∨ d = 1) ∧
      (if c ≤ y 1 then (0 : ℤ) else 1) = d := fun c y ↦ by
    refine ⟨_, ?_, rfl⟩
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [hT, mem_insert, mem_biUnion]
  by_cases left : ptime s (.face x i) < 0
  · refine Or.inl (straight B.c₁ (Or.inl rfl) (B.tail_left h x (by omega)) ?_)
    obtain ⟨d, d01, e⟩ := zo B.c₁ (x + dir i)
    exact ⟨d, d01, (B.tail_left h _ (by omega)).trans (congrArg flat e)⟩
  by_cases right : (B.n : ℤ) ≤ ptime s (.face x i)
  · refine Or.inl (straight B.c₂ (Or.inr rfl) (B.tail_right h x (by omega)) ?_)
    obtain ⟨d, d01, e⟩ := zo B.c₂ (x + dir i)
    exact ⟨d, d01, (B.tail_right h _ (by omega)).trans (congrArg flat e)⟩
  refine Or.inr ⟨.face x i, mem_winP.2 ⟨bp, by omega, by omega⟩,
    mem_image.2 ⟨.ver x i j, ?_, rfl⟩⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨hj, rfl⟩

/-- **A column of a block changes only near the level.** -/
theorem Block.jump_le (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) {x : Cell 2} {z : ℤ}
    (ne : B.b x (z - 1) ≠ B.b x z) : |z| ≤ 2 * E + 1 := by
  obtain ⟨T, card, ver⟩ := B.layers h hE
  obtain ⟨v, hv⟩ : ∃ v : Cell 2, B.b v = flat (if B.c₁ ≤ v 1 then 0 else 1) ∧ B.c₁ ≤ v 1 := by
    refine ⟨![B.c₁ + s, B.c₁], B.tail_left h _ ?_, ?_⟩
    · simp [tm]
    · simp
  have flat0 : B.b v = flat 0 := by rw [hv.1, if_pos hv.2]
  have hu : Plaq.hor x z ∈ surface B.b := ne
  have hv' : Plaq.hor v 0 ∈ surface B.b := Columns.hor_mem flat0
  have hi := B.good.interface
  have layer : ∀ U : Finset ℤ, (∀ j ∈ U, ∃ y i, Plaq.ver y i j ∈ surface B.b) →
      (U.card : ℤ) ≤ 2 * E + 1 := by
    intro U hU
    have sub : U ⊆ T := fun j hj ↦ by
      obtain ⟨y, i, m⟩ := hU j hj
      exact ver y i j m
    have := card_le_card sub
    omega
  rcases le_total 0 z with hz | hz
  · have a := layer (Finset.Ico 0 z) fun j hj ↦ by
      have hj' := Finset.mem_Ico.1 hj
      exact exists_ver hi hu hv' hj'.2 hj'.1
    rw [Int.card_Ico] at a
    rw [abs_of_nonneg hz]
    omega
  · have a := layer (Finset.Ico z 0) fun j hj ↦ by
      have hj' := Finset.mem_Ico.1 hj
      exact exists_ver hi hv' hu hj'.2 hj'.1
    rw [Int.card_Ico] at a
    rw [abs_of_nonpos hz]
    omega

/-- **A column of a block is flat away from the level.** -/
theorem Block.column_far (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) (x : Cell 2) (z : ℤ) :
    ((2 * E + 3 : ℕ) : ℤ) ≤ z ∨ z < -((2 * E + 3 : ℕ) : ℤ) →
      ∀ d : ℤ, d = 0 ∨ d = 1 → B.b x z = flat d z := by
  intro far d d01
  have column := B.good.near.column x
  have same : ∀ a b : ℤ, a ≤ b → (∀ w, a < w → w ≤ b → B.b x (w - 1) = B.b x w) →
      B.b x a = B.b x b := by
    intro a b ab q
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
    clear ab
    induction k with
    | zero => simp
    | succ k ih =>
      refine (ih fun w w1 w2 ↦ q w w1 (by push_cast; omega)).trans ?_
      have := q (a + ((k + 1 : ℕ) : ℤ)) (by push_cast; omega) le_rfl
      rwa [show a + ((k + 1 : ℕ) : ℤ) - 1 = a + (k : ℤ) by push_cast; ring] at this
  have none : ∀ w : ℤ, 2 * (E : ℤ) + 1 < |w| → B.b x (w - 1) = B.b x w := by
    intro w hw
    by_contra ne
    have := B.jump_le h hE ne
    omega
  push_cast at far
  rcases far with far | far
  · obtain ⟨m, hm⟩ := column.above
    have e := same z (max z m) (le_max_left _ _) fun w w1 _ ↦
      none w (lt_of_lt_of_le (by omega) (le_abs_self w))
    rw [e, hm _ (le_max_right _ _)]
    unfold flat
    rw [if_neg (by omega)]
  · obtain ⟨m, hm⟩ := column.below
    have e := same (min z (m - 1)) z (min_le_left _ _) fun w _ w2 ↦
      none w (lt_of_lt_of_le (by omega) (neg_le_abs w))
    rw [← e, hm _ (lt_of_le_of_lt (min_le_right _ _) (by omega))]
    unfold flat
    rw [if_pos (by omega)]

/-- A translated normal block: its steps, its far field and its columns. -/
theorem Block.translate (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) (w : Cell 2) {K : ℕ}
    (hK : B.side E + |w 0| + |w 1| ≤ K) :
    |B.c₁ - w 1| ≤ K ∧ |B.c₂ - w 1| ≤ K ∧
      (∀ x : Cell 2, x ∉ Groups.cube (0 : Cell 2) K →
        B.b (x + w) = flat (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) x)) ∧
      ∀ (x : Cell 2) (z : ℤ), ((2 * E + 3 : ℕ) : ℤ) ≤ z ∨ z < -((2 * E + 3 : ℕ) : ℤ) →
        ∀ d : ℤ, d = 0 ∨ d = 1 → B.b (x + w) z = flat d z := by
  have nn : (0 : ℤ) ≤ B.n := Nat.cast_nonneg _
  have w0 := abs_le.1 (le_refl |w 0|)
  have w1 := abs_le.1 (le_refl |w 1|)
  have a0 := abs_nonneg (w 0)
  have a1 := abs_nonneg (w 1)
  have p1 := B.at_start.1
  have p2 := B.at_end.1
  have au := abs_le.1 (le_refl |B.u|)
  have av := abs_le.1 (le_refl |B.v|)
  have as := abs_le.1 (le_refl |s|)
  have u0 := abs_nonneg B.u
  have v0 := abs_nonneg B.v
  have s0 := abs_nonneg s
  have bd0 : 0 ≤ B.bd E := by
    unfold Block.bd
    positivity
  have hK' := hK
  unfold Block.side at hK'
  have c1 : |B.c₁ - w 1| ≤ K := by
    rw [abs_le]
    unfold Block.c₁
    omega
  have c2 : |B.c₂ - w 1| ≤ K := by
    rw [abs_le]
    unfold Block.c₂
    omega
  have e : (fun x ↦ B.b (x + w)) = (tr (-w)).map B.b := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have good := B.good.tr (-w)
  have step : ∀ x : Cell 2, flat (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) x) =
      flat (stepG 0 B.c₁ B.c₂ (x + w)) := by
    intro x
    refine congrArg flat ?_
    unfold stepG
    have key : (if x 0 ≤ -w 0 then B.c₁ - w 1 else B.c₂ - w 1) ≤ x 1 ↔
        (if (x + w) 0 ≤ 0 then B.c₁ else B.c₂) ≤ (x + w) 1 := by
      simp only [Pi.add_apply]
      split_ifs <;> omega
    rw [if_congr key rfl rfl]
  have out : ∀ x : Cell 2, x ∉ Groups.cube (0 : Cell 2) K →
      B.b (x + w) = flat (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1) x) := by
    intro x hx
    rw [step]
    obtain ⟨K', hK2⟩ : ∃ K' : ℕ, (K' : ℤ) = K - |w 0| - |w 1| :=
      ⟨(K - |w 0| - |w 1|).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine B.eq_step h hE (K := K') (by omega) (x + w) fun mem ↦ hx ?_
    have g := Groups.mem_cube.1 mem
    have b0 := Groups.natAbs_le_gap (0 : Cell 2) (x + w) 0
    have b1 := Groups.natAbs_le_gap (0 : Cell 2) (x + w) 1
    simp only [Pi.zero_apply, Pi.add_apply] at b0 b1
    refine Groups.mem_cube.2 (Groups.gap_le_iff.2 fun i ↦ ?_)
    have t : i = 0 ∨ i = 1 :=
        (Fin.forall_fin_two (p := fun k : Fin 2 ↦ k = 0 ∨ k = 1)).2
          ⟨Or.inl rfl, Or.inr rfl⟩ i
    simp only [Pi.zero_apply]
    rcases t with rfl | rfl <;> omega
  exact ⟨c1, c2, out, fun x z far d d01 ↦ B.column_far h hE _ z far d d01⟩

/-- **The environment of a translated normal block.** -/
theorem Block.env (h : B.Normal) {E : ℕ} (hE : B.exc + B.n ≤ E) (w : Cell 2) {K H L M Rm : ℕ}
    (hK : B.side E + |w 0| + |w 1| ≤ K) (hH : 8 ≤ H) (low : 2 * E + 3 ≤ Rm)
    (room : Room H Rm) (sizes : Sizes 2 L H M (Groups.cube (0 : Cell 2) K)) :
    Env (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1)) (Groups.cube (0 : Cell 2) K) H L M Rm
      (rest fun x ↦ B.b (x + w)) (family fun x ↦ B.b (x + w)) := by
  obtain ⟨c1, c2, out, col⟩ := B.translate h hE w hK
  have e : (fun x ↦ B.b (x + w)) = (tr (-w)).map B.b := by
    funext x
    rw [tr_apply, sub_neg_eq_add]
  have good := B.good.tr (-w)
  have config : IsConfig (stepG (-w 0) (B.c₁ - w 1) (B.c₂ - w 1)) (fun x ↦ B.b (x + w)) := by
    refine ⟨fun x ↦ B.good.near.column _, (Groups.cube (0 : Cell 2) K).finite_toSet.subset
      fun x hx ↦ ?_⟩
    by_contra c
    exact hx (out x c)
  refine env_step (stepData_stepG c1 c2 hH) sizes room config (e ▸ good.interface) out ?_
    (e ▸ good.group)
  intro x z hz
  have far : ((2 * E + 3 : ℕ) : ℤ) ≤ z ∨ z < -((2 * E + 3 : ℕ) : ℤ) := by
    rcases hz with q | q
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact col x z far _ (stepG_cases _ _ _ _)

end ColdIsing.Stepped
