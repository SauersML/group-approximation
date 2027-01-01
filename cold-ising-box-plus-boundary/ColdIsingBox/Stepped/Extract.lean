/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Stepped.Cut

/-!
# The block of a field between two of its clear times

If a field is a front at the times `j ≤ k`, its part before `k` is its part before `j` with a
block attached.  Iterating this cuts a field at all its clear times.
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Walls Walls.Compose Finset

variable {s j k y z : ℤ} {σ σ' : ℤ → ℤ} {a : Cell 2 → Col} {r N₀ : ℕ}

theorem tr_cancel (w : Cell 2) (c : Cell 2 → Col) : (tr (-w)).map ((tr w).map c) = c := by
  funext x
  rw [tr_apply, tr_apply]
  congr 1
  abel

theorem cutR_eq_right {x : Cell 2} (h : j ≤ tm s x) : cutR s j y a x = a x := by
  unfold cutR glue
  rw [if_neg (not_lt.2 h)]

variable (hj : Front r N₀ s j y σ a) (hk : Front r N₀ s k z σ' a) (le : j ≤ k)
  (room : 7 ≤ r) (load : 27 ≤ N₀) (big : 4 * Real.sqrt N₀ + 10 < r)
include hj hk le room load big

/-- The part from `j` on is still a front at the later time `k`. -/
theorem front_cutR_later : ∃ τ, Front r N₀ s k z τ (cutR s j y a) := by
  obtain ⟨τ, f⟩ := front_cutR hj room load big
  refine ⟨τ, f.toGood, (clear_cutR hj room load le).2 hk.clear, hk.at_time.1, fun x hx ↦ ?_⟩
  rw [cutR_eq_right (by omega)]
  exact hk.at_time.2 x hx

/-- **The block between two clear times.** -/
theorem exists_block : ∃ B : Block r N₀ s, (B.n : ℤ) = k - j ∧
    attach j y (cutL s j y a) B = cutL s k z a ∧
    (∀ t : ℤ, 0 ≤ t → t < B.n → texc s B.b t = texc s a (t + j)) ∧
    B.v - B.u = z - y := by
  obtain ⟨τ, f⟩ := front_cutR_later hj hk le room load big
  obtain ⟨τ', g⟩ := front_cutL f room load big
  have straight : ∀ t : ℤ, t < j ∨ k ≤ t → texc s (cutL s k z (cutR s j y a)) t = 0 := by
    intro t ht
    rw [texc_cutL f room load]
    split_ifs with c
    · rw [texc_cutR hj room load, if_pos (show t < j by omega)]
    · rfl
  have at_j : AtTime s (cutL s k z (cutR s j y a)) j y := by
    refine ⟨hj.at_time.1, fun x hx ↦ ?_⟩
    have e : cutL s k z (cutR s j y a) x = cutR s j y a x := by
      unfold cutL glue
      split_ifs with c
      · rfl
      · have : tm s x = k := by omega
        have f' := front_line (r := r) hk.at_time.1 load
        exact (f'.at_time.2 x this).trans (f.at_time.2 x this).symm
    rw [e, cutR_eq_right hx.ge]
    exact hj.at_time.2 x hx
  have cl_j : Clear r N₀ s (cutL s k z (cutR s j y a)) ∅ j :=
    (clear_cutL f room load le).2 ((junction_cutR hj room load).clear_junction)
  have ew : (![0, j] : Cell 2) 0 - (![0, j] : Cell 2) 1 = -j := by simp
  have es : (![0, j] : Cell 2) 0 + (![0, j] : Cell 2) 1 = j := by simp
  have en : ((k - j).toNat : ℤ) = k - j := Int.toNat_of_nonneg (by omega)
  have Gt := g.toGood.tr ![0, j]
  have cs := clear_tr (w := ![0, j]) cl_j
  rw [ew, add_neg_cancel] at cs
  have ce := clear_tr (w := ![0, j]) g.clear
  rw [ew, ← sub_eq_add_neg, ← en] at ce
  have as := atTime_tr (w := ![0, j]) at_j
  rw [ew, es, add_neg_cancel] at as
  have ae := atTime_tr (w := ![0, j]) g.at_time
  rw [ew, es, ← sub_eq_add_neg, ← en] at ae
  refine ⟨⟨(k - j).toNat, y + j, z + j, _, (tr ![0, j]).map (cutL s k z (cutR s j y a)), Gt,
    fun t ht ↦ ?_, cs, ce, as, ae⟩, en, ?_, fun t t0 tn ↦ ?_, by ring⟩
  · rw [texc_tr', ew]
    exact straight _ (by omega)
  · have pl : place j y (y + j) = -![0, j] := by
      have h1 : (y - (y + j) + j) / 2 = 0 := by omega
      have h2 : (y - (y + j) - j) / 2 = -j := by omega
      unfold place
      rw [h1, h2]
      funext i
      fin_cases i <;> simp
    unfold attach
    dsimp only
    rw [pl, tr_cancel]
    funext x
    unfold glue
    split_ifs with c
    · unfold cutL glue
      rw [if_pos c, if_pos (show tm s x < k by omega)]
    · unfold cutL glue
      split_ifs with d
      · rw [cutR_eq_right (by omega)]
      · rfl
  · dsimp only at tn ⊢
    rw [texc_tr', ew, sub_neg_eq_add, texc_cutL f room load, if_pos (by omega),
      texc_cutR hj room load, if_neg (by omega)]

end ColdIsing.Stepped
