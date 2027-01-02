/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.ChainTimes
public import ColdIsingBox.Stepped.BlockNear
public import ColdIsingBox.Stepped.WindowCells
public import ColdIsingBox.Stepped.Bdist

/-!
# The error terms of a chain of blocks, block by block
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset
open ColdIsing.Words.Kinds (cellTerm)

variable {s : ℤ} {r N₀ : ℕ}

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- The `i`-th block of a chain, moved to its place, agrees with the chain between its ends. -/
theorem agree_chain (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a →
      ∀ (i : ℕ) (hi : i < l.length),
        (Y + chainDisp (l.take i) + (T + chainTime (l.take i)) + s) % 2 = 0 ∧
        ∀ x, T + chainTime (l.take i) ≤ tm s x →
          tm s x ≤ T + chainTime (l.take i) + (l[i]).n →
          chain T Y a l x = (tr (place (T + chainTime (l.take i))
            (Y + chainDisp (l.take i)) (l[i]).u)).map (l[i]).b x := by
  induction l with
  | nil => intro T Y σ a _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | cons B l ih =>
    intro T Y σ a h i hi
    obtain ⟨σ', f⟩ := front_attach room load big h B
    cases i with
    | zero =>
      have e₁ : T + chainTime ((B :: l).take 0) = T := by simp [chainTime]
      have e₂ : Y + chainDisp ((B :: l).take 0) = Y := by simp [chainDisp]
      rw [e₁, e₂, List.getElem_cons_zero]
      exact ⟨h.at_time.1, (same_chain room load big B l h).agree⟩
    | succ i =>
      have e₁ : T + chainTime ((B :: l).take (i + 1)) = T + B.n + chainTime (l.take i) := by
        rw [List.take_succ_cons, chainTime_cons, add_assoc]
      have e₂ : Y + chainDisp ((B :: l).take (i + 1)) =
          Y - B.u + B.v + chainDisp (l.take i) := by
        rw [List.take_succ_cons, chainDisp_cons]
        ring
      rw [e₁, e₂, List.getElem_cons_succ]
      exact ih _ _ _ _ f i (by simpa using hi)

/-- **The error terms of a chain of normal blocks.**  `D i` is at most the distance to the
complement of `Q` of every cell near the `i`-th block. -/
theorem sum_letters (l : List (Block r N₀ s)) (normal : ∀ B ∈ l, B.Normal) {T Y : ℤ}
    {σ : ℤ → ℤ} {a : Cell 2 → Col} (f : Front r N₀ s T Y σ a) (Q : Finset (Cell 2))
    (Pl : Finset (Plaq 2)) (U : Finset (Cell 2))
    (hPl : ∀ q ∈ Pl, q ∈ surface (chain T Y a l) ∧ q.under ∈ bad (chain T Y a l) ∧
      T ≤ ptime s q.under ∧ ptime s q.under < T + chainTime l)
    (hU : ∀ u ∈ U, N₀ < Groups.plaqs (chain T Y a l) u ∧ T ≤ tm s u ∧ tm s u < T + chainTime l)
    (D : ℕ → ℝ) (D0 : ∀ i < l.length, 0 ≤ D i)
    (far : ∀ (i : ℕ) (hi : i < l.length) (u : Cell 2),
      T + chainTime (l.take i) - 3 ≤ tm s u →
      tm s u ≤ T + chainTime (l.take i) + (l[i]).n + 3 →
      |sm u - (Y + chainDisp (l.take i))| ≤ 330 * ((l[i]).exc + (l[i]).n) + 3710 →
      D i ≤ bdist Q u) :
    ∑ q ∈ Pl, Real.exp (-(pdist Q q : ℝ) / 4) +
        ∑ u ∈ U, cellTerm (Groups.plaqs (chain T Y a l) u) (bdist Q u) ≤
      ∑ i ∈ range l.length,
        2 * cellTerm (if h : i < l.length then 18 * (((l[i]).exc : ℝ) + (l[i]).n) else 0)
          (D i) := by
  obtain ⟨σ', g⟩ := front_chain room load big l T Y σ a f
  have near := g.toGood.near
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℤ, ∀ i, τ i = T + chainTime (l.take i) := ⟨_, fun _ ↦ rfl⟩
  have τ0 : τ 0 = T := by
    rw [hτ]
    simp [chainTime]
  have τm : τ l.length = T + chainTime l := by rw [hτ, List.take_length]
  have step : ∀ (i : ℕ) (hi : i < l.length), τ (i + 1) = τ i + (l[i]).n := by
    intro i hi
    rw [hτ, hτ, List.take_succ_eq_append_getElem hi]
    unfold chainTime
    rw [List.map_append, List.sum_append]
    simp [add_assoc]
  have clear : ∀ i ≤ l.length, Clear r N₀ s (chain T Y a l) ∅ (τ i) := fun i hi ↦ by
    rw [hτ]
    exact chain_clear_take room load big l T Y σ a f i hi
  -- a piece near a cell, in a window, puts the cell near the block of the window
  have close : ∀ (i : ℕ) (hi : i < l.length) (p : Piece 2) (u : Cell 2),
      p ∈ bad (chain T Y a l) → u ∈ Walls.near {p} → τ i ≤ ptime s p → ptime s p < τ (i + 1) →
      D i ≤ bdist Q u := by
    intro i hi p u pb pu p0 p1
    obtain ⟨par, agree⟩ := agree_chain room load big l T Y σ a f i hi
    have mem : l[i] ∈ l := List.getElem_mem hi
    have e0 := (l[i]).exc_nonneg
    obtain ⟨E, hE⟩ : ∃ E : ℕ, (E : ℤ) = (l[i]).exc + (l[i]).n :=
      ⟨((l[i]).exc + (l[i]).n).toNat, Int.toNat_of_nonneg (by omega)⟩
    rw [step i hi] at p1
    rw [← hτ] at agree par
    have conf := near_attached (T := τ i) (Y := Y + chainDisp (l.take i)) (normal _ mem) par
      agree (E := E) hE.ge pb p0 p1
    have around' := mem_around pu
    have box : Walls.base p ∈ Groups.cube u 1 := by
      unfold around at around'
      rcases mem_union.1 around' with m | m
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 m
        exact hc
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 m
        exact (mem_product.1 hc).1
    rw [Groups.mem_cube] at box
    have c0 := Groups.gap_le_iff.1 box 0
    have c1 := Groups.gap_le_iff.1 box 1
    have t := ptime_near (s := s) pu
    have c' := abs_le.1 conf
    refine far i hi u ?_ ?_ ?_
    · rw [← hτ]
      omega
    · rw [← hτ]
      omega
    · rw [abs_le]
      unfold sm at c' ⊢
      omega
  have main := sum_windows near room load clear Pl U
    (fun q hq ↦ by rw [τ0, τm]; exact hPl q hq)
    (fun u hu ↦ by rw [τ0, τm]; exact hU u hu)
    (fun q ↦ (pdist Q q : ℝ)) (fun u ↦ (bdist Q u : ℝ))
    (fun i ↦ if h : i < l.length then 18 * (((l[i]).exc : ℝ) + (l[i]).n) else 0) D D0
    (fun q hq i hi q0 q1 ↦ by
      obtain ⟨u, hu, e⟩ : ∃ u ∈ Walls.near {q.under}, pdist Q q = bdist Q u := by
        have ne : (Walls.near {q.under} : Set (Cell 2)).Nonempty :=
          ⟨Walls.base q.under, base_near q.under⟩
        obtain ⟨u, hu, e⟩ := Nat.sInf_mem (ne.image fun u ↦ bdist Q u)
        exact ⟨u, hu, e.symm⟩
      rw [e]
      exact close i hi q.under u (hPl q hq).2.1 hu q0 q1)
    (fun u hu i hi u0 u1 ↦ by
      have large := (hU u hu).1
      have deep : ∀ j ≤ l.length, ¬(τ j - r + 3 ≤ tm s u ∧ tm s u ≤ τ j + r - 3) := by
        intro j hj c
        have few : Groups.plaqs (chain T Y a l) u ≤ 27 :=
          straight_plaqs_le near fun t t1 t2 ↦ (clear j hj).straight t (by omega) (by omega)
        omega
      have ne : Groups.plaqs (chain T Y a l) u ≠ 0 := by omega
      obtain ⟨q, -, qb, qn⟩ := Set.nonempty_of_ncard_ne_zero ne
      have t := ptime_near (s := s) qn
      have one := deep i (by omega)
      have two := deep (i + 1) (by omega)
      exact close i hi q.under u qb qn (by omega) (by omega))
    (fun i hi ↦ by
      have sum := sum_texc_take room load big l T Y σ a f i hi
      rw [← hτ, ← hτ] at sum
      have len := step i hi
      have total : ∑ t ∈ Ico (τ i) (τ (i + 1)), (texc s (chain T Y a l) t + 1) =
          (l[i]).exc + (l[i]).n := by
        rw [sum_add_distrib, sum, sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
        omega
      have cast : ∑ t ∈ Ico (τ i) (τ (i + 1)), ((texc s (chain T Y a l) t : ℝ) + 1) =
          ((l[i]).exc : ℝ) + (l[i]).n := by exact_mod_cast total
      rw [dif_pos hi, cast])
  exact main

end ColdIsing.Stepped
