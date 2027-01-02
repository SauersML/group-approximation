/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.WordOf
public import ColdIsingBox.Stepped.WordLower

/-!
# The word of a cut
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset ColdIsing.Words

namespace Par

variable {P : Par} {l : ℕ} {j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col}
  {D : Finset (Finset (Cell 2))} {bs : List P.DBlock}

/-- The displacement of a cut is that of its ends. -/
theorem chainDisp_cut (big : 4 * Real.sqrt P.N₀ + 10 < P.r) (hj : Front P.r P.N₀ P.s j y σ a) (hk : Front P.r P.N₀ P.s k z σ' a)
    (cut : IsCut P.r P.N₀ P.s j k y z a D bs) : chainDisp (bs.map Prod.fst) = z - y := by
  have room := P.room
  have load := P.load27
  obtain ⟨τ, f⟩ := front_cutL hj room load big
  obtain ⟨τ', g⟩ := front_chain room load big (bs.map Prod.fst) j y τ _ f
  obtain ⟨τ'', g'⟩ := front_cutL hk room load big
  have one := g.at_time
  rw [cut.time, cut.field, show j + (k - j) = k by ring] at one
  have := one.unique g'.at_time
  omega

/-- The word of a cut with codable blocks. -/
theorem exists_cut_word (hs : P.s % 2 = 0) (big : 4 * Real.sqrt P.N₀ + 10 < P.r)
    (wide : 2 * P.rm + 8 ≤ P.r) (hj : Front P.r P.N₀ P.s j y σ a)
    (hk : Front P.r P.N₀ P.s k z σ' a) (cut : IsCut P.r P.N₀ P.s j k y z a D bs)
    (h : ∀ p ∈ bs, Codable P l p) :
    ∃ w : List (P.Alpha l),
      (((P.strips l).expand 1 l w).length : ℤ) = k - j ∧
      (P.strips l).bdisp ((P.strips l).expand 1 l w) = z - y ∧
      (P.strips l).W ((P.strips l).expand 1 l w) =
        (bs.map fun p ↦ p.1.wt p.2 P.Q₀ P.H P.L P.M P.rm P.ρ₀ P.β P.c).prod ∧
      wordSet j y (w.map (dec hs)) = D ∧
      glue P.s k (chain j y (cutL P.s j y a) ((w.map (dec hs)).map Prod.fst)) a = a := by
  obtain ⟨w, len, disp, weight, deco, field⟩ := exists_word hs big wide bs h
  refine ⟨w, len.trans cut.time, disp.trans (chainDisp_cut big hj hk cut), weight, ?_⟩
  refine ⟨by rw [deco j y ?_, cut.deco]; have := hj.at_time.1; omega, ?_⟩
  funext x
  unfold glue
  split_ifs with before
  · rw [field j y _ (cutL P.s j y a) (fun _ _ ↦ rfl) x (by rw [cut.time]; omega), cut.field]
    exact if_pos before
  · rfl

end Par

end ColdIsing.Stepped
