/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.MQRKernel

/-!
# The finite kernel is the kernel of Matetski, Quastel and Remenik
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Tasep

variable {n : ℕ}

/-- The starting positions, indexed by all natural numbers. -/
def yNat (y : Fin (n + 1) → ℤ) (j : ℕ) : ℤ := y ⟨min j n, by omega⟩

theorem yNat_val (y : Fin (n + 1) → ℤ) (k : Fin (n + 1)) : yNat y k = y k := by
  unfold yNat
  congr 1
  exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 k.isLt))

theorem yNat_antitone {y : Fin (n + 1) → ℤ} (hy : StrictAnti y) : Antitone (yNat y) := by
  intro a b hab
  exact hy.antitone (Fin.le_def.2 (min_le_min_right n hab))

variable (y : Fin (n + 1) → ℤ) (t : ℝ) (a : ℕ → ℕ)

theorem Am_eq (k : Fin (n + 1)) (q : Pts a (n + 1)) :
    Am a (n + 1) k q
      = if (k : ℕ) ≤ q.1 then qb ((q.1 : ℕ) - k) (q.2 : ℕ) else 0 := by
  rw [Am, Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  have e := sumFrom_iterate_delta q.2 ((q.1 : ℕ) - k) 0
  rw [if_pos (Nat.zero_le _), Nat.cast_zero, sub_zero, Function.iterate_succ',
    Function.comp_apply] at e
  rw [← e]
  exact tsum_congr fun z => by rw [zero_add]

theorem Lm_eq (p q : Pts a (n + 1)) :
    Lm a (n + 1) p q = if (p.1 : ℕ) < q.1 then
      (if (p.2 : ℕ) ≤ q.2 then qb ((q.1 : ℕ) - p.1 - 1) ((q.2 : ℕ) - (p.2 : ℕ) : ℤ) else 0)
      else 0 := by
  rw [Lm, Matrix.of_apply]
  split_ifs with h h'
  · have e : (q.1 : ℕ) - p.1 = ((q.1 : ℕ) - p.1 - 1) + 1 := by omega
    rw [e, sumFrom_iterate_delta, if_pos h', Nat.add_sub_cancel]
  · have e : (q.1 : ℕ) - p.1 = ((q.1 : ℕ) - p.1 - 1) + 1 := by omega
    rw [e, sumFrom_iterate_delta, if_neg h']
  · rfl

theorem Bm_eq (p : Pts a (n + 1)) (l : Fin (n + 1)) :
    Bm a (n + 1) (ftas y t) p l
      = F ((l : ℤ) - (p.1 : ℕ)) t (y (Fin.last n) + (p.2 : ℕ) - y l) := by
  have hp : (p.1 : ℕ) ≤ n := Nat.lt_succ_iff.1 p.1.isLt
  rw [Bm, Matrix.of_apply, sumFrom_ftas]
  change F _ t _ = _
  congr 1
  · omega
  · ring

set_option maxHeartbeats 1600000 in
/-- `Φ m' l` expanded in the free sums below level `m'`, and `M0⁻¹`. -/
theorem sum_inv_Am (hy : StrictAnti y) (l : Fin (n + 1)) (q : Pts a (n + 1)) :
    ∑ k, (M0 (n + 1) (ftas y t))⁻¹ l k * Am a (n + 1) k q
      = if (l : ℕ) ≤ q.1 then
          Phi (yNat y) t q.1 l (y (Fin.last n) + (q.2 : ℕ)) else 0 := by
  set M := M0 (n + 1) (ftas y t) with hM
  set m' : ℕ := (q.1 : ℕ) with hm'
  have hm'n : m' ≤ n := Nat.lt_succ_iff.1 q.1.isLt
  have htri : M.BlockTriangular id := by
    intro k j h
    change j < k at h
    rw [hM, M0_ftas]
    have h1 := sub_le_sub_of_strictAnti hy (Fin.le_last j)
    have h2 : (j : ℕ) < k := h
    have h3 : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.isLt
    simp only [Fin.val_last] at h1
    exact F_eq_zero_of_lt (by omega) t (by omega)
  have hdiag : ∀ k, M k k = 1 := by
    intro k
    rw [hM, M0_ftas, sub_self, zero_add]
    refine F_one_of_nonpos t ?_
    have := hy.antitone (Fin.le_last k)
    omega
  have hdet : M.det = 1 := det_M0_ftas y t hy
  have hu : IsUnit M.det := hdet ▸ isUnit_one
  haveI : Invertible M := M.invertibleOfIsUnitDet hu
  have hinv : M⁻¹.BlockTriangular id := blockTriangular_inv_of_blockTriangular htri
  have hAm : ∀ k : Fin (n + 1), m' < (k : ℕ) → Am a (n + 1) k q = 0 := by
    intro k hk
    rw [Am_eq, if_neg (by omega)]
  split_ifs with hl
  swap
  · refine sum_eq_zero fun k _ => ?_
    by_cases hk : (k : ℕ) ≤ m'
    · have : k < l := Fin.lt_def.2 (by omega)
      rw [hinv this, zero_mul]
    · rw [hAm k (by omega), mul_zero]
  set v0 : ℤ := y (Fin.last n) with hv0
  set c : Fin (n + 1) → ℝ := fun k => if (k : ℕ) ≤ m' then
    nabla^[m' - k] (Phi (yNat y) t m' l) (v0 - 1) else 0 with hc
  have hexp : ∀ w : ℕ, Phi (yNat y) t m' l (v0 + w)
      = ∑ k : Fin (n + 1), c k * (if (k : ℕ) ≤ m' then qb (m' - k) w else 0) := by
    intro w
    have h := (polyDeg_Phi (yNat y) t m' l).eq_newton v0 (v0 + w)
    rw [add_sub_cancel_left] at h
    have e : ∀ k : Fin (n + 1), c k * (if (k : ℕ) ≤ m' then qb (m' - k) w else 0)
        = (fun k : ℕ => if k ≤ m' then
          nabla^[m' - k] (Phi (yNat y) t m' l) (v0 - 1) * qb (m' - k) w else 0) k := by
      intro k
      simp only [hc]
      split_ifs <;> simp
    rw [h, sum_congr rfl fun k _ => e k, Fin.sum_univ_eq_sum_range
      (fun k : ℕ => if k ≤ m' then
        nabla^[m' - k] (Phi (yNat y) t m' l) (v0 - 1) * qb (m' - k) w else 0) (n + 1),
      ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_range]
    omega
  have hbi : ∀ l' : Fin (n + 1), (l' : ℕ) ≤ m' →
      ∑ k, c k * M k l' = if l' = l then 1 else 0 := by
    intro l' hl'
    have hyl : v0 + ((m' - l' : ℕ) : ℤ) ≤ yNat y l' := by
      have h1 := sub_le_sub_of_strictAnti hy (Fin.le_last l')
      have h2 : (l' : ℕ) ≤ n := by omega
      simp only [Fin.val_last] at h1
      rw [yNat_val]
      omega
    have h := biorth (yNat y) t v0 (m := m') (l := l) (l' := l') hl hl' hyl
    rw [yNat_val] at h
    have e1 : ∀ z : ℕ, F ((l' : ℤ) - m') t (v0 + z - y l') * Phi (yNat y) t m' l (v0 + z)
        = ∑ k : Fin (n + 1), c k * (if (k : ℕ) ≤ m' then
          qb (m' - k) z * F ((l' : ℤ) - m') t (v0 - y l' + z) else 0) := by
      intro z
      have e : v0 + (z : ℤ) - y l' = v0 - y l' + z := by ring
      rw [e, hexp, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have hs : ∀ k : Fin (n + 1), Summable fun z : ℕ => (if (k : ℕ) ≤ m' then
        qb (m' - k) z * F ((l' : ℤ) - m') t (v0 - y l' + z) else 0) := by
      intro k
      split_ifs
      swap
      · exact summable_zero
      have hg : PolyBound fun z : ℕ => qb (m' - k) z := by
        refine ⟨1, m' - k, fun z => ?_⟩
        rw [one_mul]
        have := abs_qb_le (m' - k) (z : ℤ)
        rwa [Int.cast_natCast, Nat.abs_cast] at this
      exact (hg.summable_mul (rapid_F _ _ _)).of_abs
    rw [tsum_congr e1, Summable.tsum_finsetSum fun k _ => (hs k).mul_left _] at h
    have e2 : ∀ k : Fin (n + 1), ∑' z : ℕ, c k * (if (k : ℕ) ≤ m' then
        qb (m' - k) z * F ((l' : ℤ) - m') t (v0 - y l' + z) else 0) = c k * M k l' := by
      intro k
      rw [tsum_mul_left]
      by_cases hk : (k : ℕ) ≤ m'
      swap
      · simp only [hc, if_neg hk, zero_mul]
      congr 1
      simp only [if_pos hk]
      rw [tsum_qb_mul _ (rapid_F _ _ _),
        congrFun (sumFrom_iterate_F ((l' : ℤ) - m') t (v0 - y l') (m' - k + 1)) 0,
        hM, M0_ftas, Nat.cast_zero, add_zero]
      congr 1
      omega
    rw [sum_congr rfl fun k _ => e2 k] at h
    rw [h]
    exact if_congr (Fin.ext_iff.symm) rfl rfl
  have hN : ∀ l' : Fin (n + 1), ∑ k, M⁻¹ l k * M k l' = if l' = l then 1 else 0 := by
    intro l'
    have := congrFun (congrFun (Matrix.nonsing_inv_mul M hu) l) l'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]
    exact if_congr eq_comm rfl rfl
  have hd : ∀ k : Fin (n + 1), (k : ℕ) ≤ m' → c k - M⁻¹ l k = 0 := by
    have key : ∀ (d : ℕ) (k : Fin (n + 1)), (k : ℕ) = d → d ≤ m' → c k - M⁻¹ l k = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k hk hdm
        have h0 : ∑ j, (c j - M⁻¹ l j) * M j k = 0 := by
          simp only [sub_mul]
          rw [sum_sub_distrib, hbi k (by omega), hN k, sub_self]
        rw [sum_eq_single k] at h0
        · rwa [hdiag, mul_one] at h0
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with h | h
          · have h' : (j : ℕ) < d := hk ▸ h
            rw [ih _ h' j rfl (by omega), zero_mul]
          · rw [htri h, mul_zero]
        · exact fun h => absurd (mem_univ _) h
    exact fun k hk => key k k rfl hk
  rw [hexp]
  refine sum_congr rfl fun k _ => ?_
  rw [Am_eq]
  change _ = c k * (if (k : ℕ) ≤ m' then qb (m' - k) (q.2 : ℕ) else 0)
  change M⁻¹ l k * (if (k : ℕ) ≤ m' then qb (m' - k) (q.2 : ℕ) else 0) = _
  split_ifs with hk
  · rw [sub_eq_zero.1 (hd k hk)]
  · rw [mul_zero, mul_zero]

/-- **The kernel of Matetski, Quastel and Remenik.** -/
theorem Kfin_eq (hy : StrictAnti y) (p q : Pts a (n + 1)) :
    Kfin a (n + 1) (ftas y t) p q
      = (∑' w : ℤ, F (-(((p.1 : ℕ) + 1 : ℕ) : ℤ)) t (y (Fin.last n) + (p.2 : ℕ) - w)
          * Gw (yNat y) t q.1 0 w (y (Fin.last n) + (q.2 : ℕ)))
        + (if (p.1 : ℕ) < q.1 then
            (if (q.2 : ℕ) < p.2 then
              qb ((q.1 : ℕ) - p.1 - 1) ((q.2 : ℕ) - (p.2 : ℕ) : ℤ) else 0)
          else 0) := by
  set m : ℕ := (p.1 : ℕ) with hm
  set m' : ℕ := (q.1 : ℕ) with hm'
  set v : ℤ := y (Fin.last n) + (p.2 : ℕ) with hv
  set v' : ℤ := y (Fin.last n) + (q.2 : ℕ) with hv'
  have hm'n : m' ≤ n := Nat.lt_succ_iff.1 q.1.isLt
  have h1 : (Bm a (n + 1) (ftas y t) * (M0 (n + 1) (ftas y t))⁻¹ * Am a (n + 1)) p q
      = ∑ l ∈ range (m' + 1), F ((l : ℤ) - m) t (v - yNat y l) * Phi (yNat y) t m' l v' := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have e : ∀ l : Fin (n + 1), Bm a (n + 1) (ftas y t) p l
        * ((M0 (n + 1) (ftas y t))⁻¹ * Am a (n + 1)) l q
        = (fun l : ℕ => if l ≤ m' then
          F ((l : ℤ) - m) t (v - yNat y l) * Phi (yNat y) t m' l v' else 0) l := by
      intro l
      rw [Matrix.mul_apply, sum_inv_Am y t a hy, Bm_eq]
      simp only [yNat_val, ← hm, ← hm', ← hv, ← hv']
      split_ifs <;> simp
    rw [sum_congr rfl fun l _ => e l, Fin.sum_univ_eq_sum_range
      (fun l : ℕ => if l ≤ m' then
        F ((l : ℤ) - m) t (v - yNat y l) * Phi (yNat y) t m' l v' else 0) (n + 1), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [mem_filter, mem_range]
    omega
  rw [Kfin, Matrix.sub_apply, h1, sum_F_Phi, sum_Hpair_Phi, Lm_eq, add_sub_assoc]
  congr 1
  have e : v' - v = ((q.2 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ) := by
    rw [hv, hv']
    ring
  rw [e]
  by_cases h : m < m'
  swap
  · rw [if_neg h, if_neg h, if_neg h, sub_zero]
  rw [if_pos h, if_pos h, if_pos h]
  by_cases h' : (q.2 : ℕ) < p.2
  · rw [if_pos h', if_neg (by omega), sub_zero]
  · rw [if_neg h', if_pos (by omega), sub_self]

end FiniteRangeExclusion.Tasep
