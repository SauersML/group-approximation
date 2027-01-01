/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Blocks

/-!
# The field of a list of blocks

Attaching a list of blocks one after another gives the field of a word.  Its durations,
displacements and excesses add up.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s T Y : ℤ} {σ : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}

/-- The duration of a list of blocks. -/
def chainTime (l : List (Block r N₀ s)) : ℤ := (l.map fun B ↦ (B.n : ℤ)).sum

/-- The displacement of a list of blocks. -/
def chainDisp (l : List (Block r N₀ s)) : ℤ := (l.map fun B ↦ B.v - B.u).sum

/-- The excess of a block. -/
noncomputable def Block.exc (B : Block r N₀ s) : ℤ := ∑ t ∈ range B.n, texc s B.b t

/-- The excess of a list of blocks. -/
noncomputable def chainExc (l : List (Block r N₀ s)) : ℤ := (l.map Block.exc).sum

/-- The front `a` at the time `T` and position `Y` with the blocks `l` attached. -/
noncomputable def chain : ℤ → ℤ → (Cell 2 → Col) → List (Block r N₀ s) → (Cell 2 → Col)
  | _, _, a, [] => a
  | T, Y, a, B :: l => chain (T + B.n) (Y - B.u + B.v) (attach T Y a B) l

theorem chainTime_cons (B : Block r N₀ s) (l : List (Block r N₀ s)) :
    chainTime (B :: l) = B.n + chainTime l := by
  simp [chainTime]

theorem chainDisp_cons (B : Block r N₀ s) (l : List (Block r N₀ s)) :
    chainDisp (B :: l) = B.v - B.u + chainDisp l := by
  simp [chainDisp]

theorem chainExc_cons (B : Block r N₀ s) (l : List (Block r N₀ s)) :
    chainExc (B :: l) = B.exc + chainExc l := by
  simp [chainExc]

theorem chainTime_nonneg (l : List (Block r N₀ s)) : 0 ≤ chainTime l := by
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨B, -, rfl⟩ := List.mem_map.1 hx
  exact Nat.cast_nonneg _

variable (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include room load big

/-- **The field of a word is a front at its end.** -/
theorem front_chain (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a →
      ∃ σ', Front r N₀ s (T + chainTime l) (Y + chainDisp l) σ' (chain T Y a l) := by
  induction l with
  | nil =>
    intro T Y σ a h
    exact ⟨σ, by simpa [chain, chainTime, chainDisp] using h⟩
  | cons B l ih =>
    intro T Y σ a h
    obtain ⟨σ', f⟩ := front_attach room load big h B
    obtain ⟨τ, g⟩ := ih _ _ _ _ f
    refine ⟨τ, ?_⟩
    have e1 : T + chainTime (B :: l) = T + B.n + chainTime l := by
      rw [chainTime_cons]
      ring
    have e2 : Y + chainDisp (B :: l) = Y - B.u + B.v + chainDisp l := by
      rw [chainDisp_cons]
      ring
    rw [e1, e2]
    exact g

/-- Before the front the excess does not change. -/
theorem texc_chain_lt (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a → ∀ t < T,
      texc s (chain T Y a l) t = texc s a t := by
  induction l with
  | nil => intro T Y σ a _ t _; rfl
  | cons B l ih =>
    intro T Y σ a h t ht
    obtain ⟨σ', f⟩ := front_attach room load big h B
    change texc s (chain _ _ (attach T Y a B) l) t = _
    rw [ih _ _ _ _ f t (by omega), texc_attach room load h B, if_pos ht]

/-- **The excesses add up.** -/
theorem sum_texc_chain (l : List (Block r N₀ s)) :
    ∀ (T Y : ℤ) (σ : ℤ → ℤ) (a : Cell 2 → Col), Front r N₀ s T Y σ a →
      ∑ t ∈ Ico T (T + chainTime l), texc s (chain T Y a l) t = chainExc l := by
  induction l with
  | nil =>
    intro T Y σ a _
    simp [chainTime, chainExc]
  | cons B l ih =>
    intro T Y σ a h
    obtain ⟨σ', f⟩ := front_attach room load big h B
    have n0 := chainTime_nonneg l
    have split : Ico T (T + chainTime (B :: l)) =
        Ico T (T + B.n) ∪ Ico (T + B.n) (T + B.n + chainTime l) := by
      rw [chainTime_cons, Ico_union_Ico_eq_Ico (by omega) (by omega), add_assoc]
    rw [split, sum_union (Ico_disjoint_Ico_consecutive _ _ _), chainExc_cons]
    change ∑ t ∈ Ico T (T + B.n), texc s (chain _ _ (attach T Y a B) l) t +
      ∑ t ∈ Ico (T + B.n) (T + B.n + chainTime l),
        texc s (chain _ _ (attach T Y a B) l) t = _
    rw [ih _ _ _ _ f]
    congr 1
    unfold Block.exc
    refine (sum_bij (fun (i : ℕ) _ ↦ T + (i : ℤ)) (fun i hi ↦ ?_) (fun i _ k _ e ↦ ?_)
      (fun t ht ↦ ?_) fun i hi ↦ ?_).symm
    · rw [mem_range] at hi
      rw [mem_Ico]
      omega
    · omega
    · rw [mem_Ico] at ht
      exact ⟨(t - T).toNat, mem_range.2 (by omega), by omega⟩
    · rw [mem_range] at hi
      rw [texc_chain_lt room load big l _ _ _ _ f _ (by omega), texc_attach room load h B,
        if_neg (by omega), add_sub_cancel_left]

end ColdIsing.Stepped
