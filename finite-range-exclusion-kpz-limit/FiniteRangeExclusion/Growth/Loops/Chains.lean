/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Exchange
public import Mathlib.Tactic.LinearCombination

/-!
# Every flip is a chain of moves of the exclusion process

If the symmetrised jump law is irreducible, there is a path from step `0` to step `1` whose jumps are
allowed in one of the two directions.  Along this path and back the steps `i` and `i + 1` of a height
function are exchanged, and if they go down and up, this raises the local minimum between them.  All
of this happens in a window of fixed size around `i`.

The chain is given by permutations of the steps in the window, the same for all height functions, so
from any height function in the chain one finds the first one.  This gives the bound for the number of
chains that use a given move.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Loops

section ChainMap

variable {N n : ℕ}

/-- The steps of `h` in the window at `x` are permuted by `τ`. -/
def chainMap (x : ZMod N) (τ : Equiv.Perm (Fin n)) (h : ZMod N → ℤ) : ZMod N → ℤ :=
  put x (steps n x h ∘ τ) h

variable [NeZero N] {h : ZMod N → ℤ}

theorem chainMap_one (hh : IsHeight h) (x : ZMod N) :
    chainMap x (1 : Equiv.Perm (Fin n)) h = h := by
  unfold chainMap
  rw [Equiv.Perm.coe_one, Function.comp_id, put_steps hh]

theorem isHeight_chainMap (hh : IsHeight h) (hn : n < N) (x : ZMod N) (τ : Equiv.Perm (Fin n)) :
    IsHeight (chainMap x τ h) :=
  isHeight_put hh hn (rise_comp _ τ)

theorem chainMap_outside (x : ZMod N) (τ : Equiv.Perm (Fin n)) (h : ZMod N → ℤ) {j : ZMod N}
    (hj : ∀ l ∈ range n, j ≠ x + (l : ZMod N)) : chainMap x τ h j = h j := by
  refine put_of_ge _ h (not_lt.1 fun hlt ↦ ?_)
  exact hj _ (mem_range.2 hlt) (add_val_sub x j).symm

omit [NeZero N] in
/-- One more exchange, seen from the height function that has been reached. -/
theorem chainMap_mul (hh : IsHeight h) (hn : n < N) (x : ZMod N) (τ σ : Equiv.Perm (Fin n)) :
    chainMap x (τ * σ) h = put x (steps n x (chainMap x τ h) ∘ σ) (chainMap x τ h) := by
  have e : steps n x (chainMap x τ h) = steps n x h ∘ τ := steps_put hh hn (rise_comp _ τ)
  rw [e]
  unfold chainMap
  rw [put_put, Equiv.Perm.coe_mul, Function.comp_assoc]

/-- The first height function of a chain can be found from any other one. -/
theorem chainMap_injective {h' : ZMod N → ℤ} (hh : IsHeight h) (hh' : IsHeight h') (hn : n < N)
    (x : ZMod N) (τ : Equiv.Perm (Fin n)) (e : chainMap x τ h = chainMap x τ h') : h = h' := by
  have e1 : steps n x h ∘ τ = steps n x h' ∘ τ :=
    calc steps n x h ∘ τ = steps n x (chainMap x τ h) := (steps_put hh hn (rise_comp _ τ)).symm
      _ = steps n x (chainMap x τ h') := by rw [e]
      _ = steps n x h' ∘ τ := steps_put hh' hn (rise_comp _ τ)
  have e2 : steps n x h = steps n x h' := by
    funext k
    have e3 := congrFun e1 (τ.symm k)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using e3
  calc h = put x (steps n x h) h := (put_steps hh x).symm
    _ = put x (steps n x h) (chainMap x τ h) := (put_put x _ _ h).symm
    _ = put x (steps n x h') (chainMap x τ h') := by rw [e, e2]
    _ = put x (steps n x h') h' := put_put x _ _ h'
    _ = h' := put_steps hh' x

end ChainMap

/-- A path that is allowed by the symmetrised law, placed in a window. -/
theorem exists_path_window (p : ℤ →₀ ℝ) (hirr : SymmIrreducible p) :
    ∃ (n R l : ℕ) (z : ℕ → Fin n) (ε : ℝ), 0 < ε ∧ 2 * l ≤ n ∧ ((z 0 : Fin n) : ℕ) = R ∧
      ((z l : Fin n) : ℕ) = R + 1 ∧
      ∀ j < l, ε ≤ p ((((z (j + 1) : Fin n) : ℕ) : ℤ) - (((z j : Fin n) : ℕ) : ℤ)) +
        p ((((z j : Fin n) : ℕ) : ℤ) - (((z (j + 1) : Fin n) : ℕ) : ℤ)) := by
  obtain ⟨l, y, hy0, hyl, hy⟩ := exists_path (hirr 0 1)
  obtain ⟨ε, hε, hεy⟩ := exists_lower_bound
    (fun j ↦ p (y (j + 1) - y j) + p (y j - y (j + 1))) l hy
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ j ≤ l, (y j).natAbs ≤ R :=
    ⟨(range (l + 1)).sup fun j ↦ (y j).natAbs, fun j hj ↦
      le_sup (f := fun j ↦ (y j).natAbs) (mem_range.2 (by omega))⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * l + 2 * R + 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ → Fin n, ∀ j ≤ l, (((z j : Fin n) : ℕ) : ℤ) = y j + R := by
    refine ⟨fun j ↦ ⟨(y j + R).toNat % n, Nat.mod_lt _ (by omega)⟩, fun j hj ↦ ?_⟩
    have h1 := hR j hj
    change (((y j + R).toNat % n : ℕ) : ℤ) = y j + R
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hz0 := hz 0 (Nat.zero_le l)
  have hzl := hz l (Nat.le_refl l)
  refine ⟨n, R, l, z, ε, hε, by omega, by omega, by omega, fun j hj ↦ ?_⟩
  have h1 := hz j hj.le
  have h2 := hz (j + 1) hj
  rw [h1, h2, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact hεy j hj

theorem chainsOfMoves : Statement.ChainsOfMoves := by
  intro p hp hd hirr
  obtain ⟨n, R, l, z, ε, hε, hln, hz0, hzl, hz⟩ := exists_path_window p hirr
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_swaps z l
  obtain ⟨τ, hτ0, hτ1, hτ2⟩ := exists_prefixes L
  have hd' : 0 < (drift p)⁻¹ := inv_pos.2 hd
  have hq : ∀ v, 0 ≤ ((drift p)⁻¹ • p) v := by
    intro v
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg hd'.le (hp v)
  refine ⟨n, (drift p)⁻¹ * ε / 2, div_pos (mul_pos hd' hε) two_pos, fun N _ hN ↦
    ⟨fun i ↦ i - (R : ZMod N), fun i k h ↦ chainMap (i - (R : ZMod N)) (τ k) h, ?_, ?_⟩⟩
  · intro i h hh
    refine ⟨?_, fun hD hU ↦ ?_, fun k ↦ ⟨?_, fun j hj ↦ ?_, ?_⟩⟩
    · change chainMap (i - (R : ZMod N)) (τ 0) h = h
      rw [hτ0, chainMap_one hh]
    · change chainMap (i - (R : ZMod N)) (τ n) h = hop i 1 h
      have e0 : i - (R : ZMod N) + (((z 0 : Fin n) : ℕ) : ZMod N) = i := by
        rw [hz0]
        ring
      have e1 : i - (R : ZMod N) + (((z l : Fin n) : ℕ) : ZMod N) = i + 1 := by
        rw [hzl, Nat.cast_add, Nat.cast_one]
        ring
      have e2 : (((z l : Fin n) : ℕ) : ℤ) - (((z 0 : Fin n) : ℕ) : ℤ) = 1 := by
        omega
      have ha : steps n (i - (R : ZMod N)) h (z 0) = false := by
        rw [steps_eq_false hh, e0]
        exact hD
      have hb : steps n (i - (R : ZMod N)) h (z l) = true := by
        rw [steps_eq_true, e1]
        exact hU
      have e3 := put_swap hh hN (i - (R : ZMod N)) (z 0) (z l) ha hb
      rw [e0, e2] at e3
      rw [hτ1 n (hL1.trans hln), hL3]
      exact e3
    · exact isHeight_chainMap hh hN _ _
    · exact chainMap_outside _ _ _ hj
    · change chainMap (i - (R : ZMod N)) (τ (k + 1)) h = chainMap (i - (R : ZMod N)) (τ k) h ∨
        (drift p)⁻¹ * ε / 2 ≤ (rate ((drift p)⁻¹ • p) (chainMap (i - (R : ZMod N)) (τ k) h)
          (chainMap (i - (R : ZMod N)) (τ (k + 1)) h) + rate ((drift p)⁻¹ • p)
          (chainMap (i - (R : ZMod N)) (τ (k + 1)) h) (chainMap (i - (R : ZMod N)) (τ k) h)) / 2
      rcases hτ2 k with e | ⟨s, hs, e⟩
      · rw [e]
        exact Or.inl rfl
      · obtain ⟨j, hj, hs'⟩ := hL2 s hs
        rw [e, hs', chainMap_mul hh hN]
        rcases chain_step hN hq (isHeight_chainMap hh hN (i - (R : ZMod N)) (τ k))
          (i - (R : ZMod N)) (z j) (z (j + 1)) with h1 | h1
        · exact Or.inl h1
        · refine Or.inr ?_
          rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add] at h1
          have h2 := mul_le_mul_of_nonneg_left (hz j hj) hd'.le
          exact div_le_div_of_nonneg_right (h2.trans h1) two_pos.le
  · intro k h₁ h₂ hne S hS
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hlt : ∀ e ∈ S, (j - (e.1 - (R : ZMod N))).val < n := by
      intro e he
      by_contra hc
      obtain ⟨-, a2, a3⟩ := hS e he
      have b2 : chainMap (e.1 - (R : ZMod N)) (τ k) e.2 j = e.2 j := put_of_ge _ _ (not_lt.1 hc)
      have b3 : chainMap (e.1 - (R : ZMod N)) (τ (k + 1)) e.2 j = e.2 j :=
        put_of_ge _ _ (not_lt.1 hc)
      exact hj ((congrFun a2 j).symm.trans (b2.trans (b3.symm.trans (congrFun a3 j))))
    calc S.card ≤ (range n).card := by
          refine card_le_card_of_injOn (fun e ↦ (j - (e.1 - (R : ZMod N))).val)
            (fun e he ↦ mem_coe.2 (mem_range.2 (hlt e (mem_coe.1 he)))) ?_
          intro e he e' he' h
          have c1 : j - (e.1 - (R : ZMod N)) = j - (e'.1 - (R : ZMod N)) := ZMod.val_injective N h
          have c2 : e.1 = e'.1 := by linear_combination (-1 : ZMod N) * c1
          obtain ⟨a1, a2, -⟩ := hS e (mem_coe.1 he)
          obtain ⟨b1, b2, -⟩ := hS e' (mem_coe.1 he')
          have c3 : chainMap (e.1 - (R : ZMod N)) (τ k) e.2 =
              chainMap (e.1 - (R : ZMod N)) (τ k) e'.2 := by
            refine a2.trans (b2.symm.trans ?_)
            rw [c2]
          exact Prod.ext c2 (chainMap_injective a1 b1 hN _ _ c3)
      _ = n := card_range n

end FiniteRangeExclusion.Growth.Loops
