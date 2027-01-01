/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Biorth

/-!
# The kernel of Matetski, Quastel and Remenik

The kernel of the determinantal formula is `∑_w S (v - w) G (w, v') + Q`, where `G` is given by a
walk that goes strictly down until it is above the curve of the starting positions.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix
open scoped Nat

namespace FiniteRangeExclusion.Tasep

theorem sumFrom_iterate_delta (w r : ℕ) (z : ℕ) :
    sumFrom^[r + 1] (delta w) z = if z ≤ w then qb r ((w : ℤ) - z) else 0 := by
  induction r generalizing z with
  | zero =>
    simp only [zero_add, Function.iterate_one, qb_zero]
    unfold sumFrom delta
    split_ifs with h
    · rw [tsum_eq_single (w - z)]
      · rw [if_pos (by omega)]
      · intro j hj
        rw [if_neg (by omega)]
    · refine (tsum_congr fun j => ?_).trans tsum_zero
      rw [if_neg (by omega)]
  | succ r ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    unfold sumFrom
    rw [tsum_congr fun j => ih (z + j)]
    split_ifs with h
    swap
    · refine (tsum_congr fun j => ?_).trans tsum_zero
      rw [if_neg (by omega)]
    set d : ℕ := w - z with hd
    rw [tsum_eq_sum (s := range (d + 1))]
    swap
    · intro j hj
      rw [mem_range] at hj
      rw [if_neg (by omega)]
    have e1 : ∀ j ∈ range (d + 1), (if z + j ≤ w then qb r ((w : ℤ) - (z + j : ℕ)) else 0)
        = qb r ((d - j : ℕ) : ℤ) := by
      intro j hj
      rw [mem_range] at hj
      rw [if_pos (by omega)]
      congr 1
      omega
    have e2 : (w : ℤ) - z = d := by omega
    rw [sum_congr rfl e1, e2]
    have e3 := sum_range_reflect (fun j => qb r (j : ℤ)) (d + 1)
    simp only [Nat.add_sub_cancel] at e3
    rw [e3]
    have hock : ∀ d : ℕ, ∑ j ∈ range (d + 1), qb r (j : ℤ) = qb (r + 1) (d : ℤ) := by
      intro d
      induction d with
      | zero =>
        have h1 := qb_sub r 0
        rw [zero_sub, qb_neg_one, sub_zero] at h1
        simp [h1]
      | succ d ihd =>
        have h1 := qb_sub r ((d + 1 : ℕ) : ℤ)
        have e : ((d + 1 : ℕ) : ℤ) - 1 = d := by
          push_cast
          ring
        rw [e] at h1
        rw [sum_range_succ, ihd]
        linarith
    exact hock d

/-- `∑_u qb r u · f u = T^(r+1) f (0)`. -/
theorem tsum_qb_mul (r : ℕ) {f : ℕ → ℝ} (hf : Rapid f) :
    ∑' u : ℕ, qb r u * f u = sumFrom^[r + 1] f 0 := by
  induction r generalizing f with
  | zero =>
    simp only [qb_zero, one_mul, zero_add, Function.iterate_one]
    exact tsum_congr fun j => by rw [zero_add]
  | succ r ih =>
    have hg : PolyBound fun u : ℕ => qb r u := by
      refine ⟨1, r, fun u => ?_⟩
      rw [one_mul]
      have := abs_qb_le r (u : ℤ)
      rwa [Int.cast_natCast, Nat.abs_cast] at this
    rw [Function.iterate_succ_apply, ← ih hf.sumFrom, ← tsum_sum_range_mul hg hf]
    refine tsum_congr fun u => ?_
    congr 1
    have h := congrFun (sumFrom_iterate_delta u (r + 1) 0) 0
    clear h
    induction u with
    | zero =>
      have h1 := qb_sub r 0
      rw [zero_sub, qb_neg_one, sub_zero] at h1
      simp [h1]
    | succ u ihu =>
      have h1 := qb_sub r ((u + 1 : ℕ) : ℤ)
      have e : ((u + 1 : ℕ) : ℤ) - 1 = u := by
        push_cast
        ring
      rw [e] at h1
      rw [sum_range_succ, ← ihu]
      linarith

/-- `H l k` is the pairing of the Poisson differences with the right supported inverse of the
`l + 1` fold difference. -/
noncomputable def Hpair (t : ℝ) (l k : ℕ) (x : ℤ) : ℝ :=
  -∑' s : ℕ, F (-(k : ℤ)) t (x - 1 - s) * qb l (-1 - s)

theorem summable_Hpair (t : ℝ) (k : ℕ) (x : ℤ) (g : ℕ → ℝ) :
    Summable fun s : ℕ => F (-(k : ℤ)) t (x - 1 - s) * g s := by
  refine summable_of_ne_finset_zero (s := range (x + k).toNat) fun s hs => ?_
  rw [mem_range] at hs
  rw [F_eq_zero_of_lt (by omega) t (by omega), zero_mul]

theorem Hpair_zero (t : ℝ) (k : ℕ) (x : ℤ) : Hpair t 0 (k + 1) x = F (-(k : ℤ)) t x := by
  unfold Hpair
  simp only [qb_zero, mul_one]
  have e : ∀ s : ℕ, F (-((k + 1 : ℕ) : ℤ)) t (x - 1 - s)
      = F (-(k : ℤ)) t (x - (s + 1 : ℕ)) - F (-(k : ℤ)) t (x - s) := by
    intro s
    have e1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by
      push_cast
      ring
    have e2 : x - ((s + 1 : ℕ) : ℤ) = x - 1 - s := by
      push_cast
      ring
    have e3 : x - (s : ℤ) = x - 1 - s + 1 := by ring
    rw [e1, e2, e3, F_sub_F]
  have hs := summable_Hpair t (k + 1) x fun _ => 1
  simp only [mul_one] at hs
  have hsum : ∀ J : ℕ, ∑ s ∈ range J, F (-((k + 1 : ℕ) : ℤ)) t (x - 1 - s)
      = F (-(k : ℤ)) t (x - J) - F (-(k : ℤ)) t x := by
    intro J
    rw [sum_congr rfl fun s _ => e s, sum_range_sub fun s : ℕ => F (-(k : ℤ)) t (x - s),
      Nat.cast_zero, sub_zero]
  set J : ℕ := (x + k + 1).toNat with hJ
  have hz : ∀ s ∉ range J, F (-((k + 1 : ℕ) : ℤ)) t (x - 1 - s) = 0 := by
    intro s hs'
    rw [mem_range] at hs'
    exact F_eq_zero_of_lt (by omega) t (by omega)
  rw [tsum_eq_sum hz, hsum, F_eq_zero_of_lt (n := -(k : ℤ)) (by omega) t (by omega), zero_sub,
    neg_neg]

theorem Hpair_succ (t : ℝ) (l k : ℕ) (x : ℤ) : Hpair t (l + 1) (k + 1) x = Hpair t l k x := by
  unfold Hpair
  congr 1
  have hq : ∀ s : ℕ, qb l (-1 - s) = qb (l + 1) (-1 - s) - qb (l + 1) (-1 - (s + 1 : ℕ)) := by
    intro s
    have e : (-1 - ((s + 1 : ℕ) : ℤ)) = -1 - s - 1 := by
      push_cast
      ring
    rw [e, qb_sub]
  have e : ∀ s : ℕ, F (-((k + 1 : ℕ) : ℤ)) t (x - 1 - s)
      = F (-(k : ℤ)) t (x - 1 - s) - F (-(k : ℤ)) t (x - s) := by
    intro s
    have e1 : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by
      push_cast
      ring
    have e3 : x - (s : ℤ) = x - 1 - s + 1 := by ring
    rw [e1, e3, F_sub_F]
  have h1 := summable_Hpair t k x fun s => qb (l + 1) (-1 - s)
  have h2 : Summable fun s : ℕ => F (-(k : ℤ)) t (x - s) * qb (l + 1) (-1 - s) :=
    (summable_Hpair t k (x + 1) fun s => qb (l + 1) (-1 - s)).congr fun s => by
      rw [add_sub_cancel_right]
  have h3 : ∑' s : ℕ, F (-(k : ℤ)) t (x - s) * qb (l + 1) (-1 - s)
      = ∑' s : ℕ, F (-(k : ℤ)) t (x - 1 - s) * qb (l + 1) (-1 - (s + 1 : ℕ)) := by
    rw [h2.tsum_eq_zero_add]
    have h0 : (-1 - ((0 : ℕ) : ℤ)) = -1 := by simp
    rw [h0, qb_neg_one, mul_zero, zero_add]
    refine tsum_congr fun s => ?_
    have e4 : x - ((s + 1 : ℕ) : ℤ) = x - 1 - s := by
      push_cast
      ring
    rw [e4]
  have h4 := summable_Hpair t k x fun s => qb (l + 1) (-1 - (s + 1 : ℕ))
  simp only [e, sub_mul]
  rw [h1.tsum_sub h2, h3, ← h1.tsum_sub h4]
  exact tsum_congr fun s => by rw [hq, mul_sub]

theorem Hpair_of_le (t : ℝ) {l m : ℕ} (h : l ≤ m) (x : ℤ) :
    Hpair t l (m + 1) x = F ((l : ℤ) - m) t x := by
  induction l generalizing m with
  | zero => rw [Hpair_zero, Nat.cast_zero, zero_sub]
  | succ l ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Hpair_succ, ih (by omega)]
    congr 1
    push_cast
    ring

theorem Hpair_add (t : ℝ) (r j : ℕ) (x : ℤ) : Hpair t (r + j) j x = Hpair t r 0 x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc, Hpair_succ, ih]

/-- Above the diagonal the pairing differs from `F` by a Poisson moment. -/
theorem F_sub_Hpair (t : ℝ) (r : ℕ) (x : ℤ) :
    F ((r : ℤ) + 1) t x - Hpair t r 0 x = ∑' j : ℕ, pois t j * qb r ((j : ℤ) - x) := by
  set G : ℤ → ℝ := fun j => pois t j * qb r (j - x) with hG
  have hG0 : ∀ j < 0, G j = 0 := by
    intro j hj
    simp only [hG, pois, if_neg (not_le.2 hj), zero_mul]
  have hP : PolyDeg r fun v => qb r (v - x) := polyDeg_qb r x
  have hsum : Summable fun j : ℕ => pois t j * qb r ((j : ℤ) - x) := by
    have := summable_Rop hP t 0
    simpa only [zero_add] using this
  have h1 : F ((r : ℤ) + 1) t x = ∑' u : ℕ, G (x + u) := by
    have hr : Rapid fun u : ℕ => F 0 t (x + u) := rapid_F 0 t x
    have h := tsum_qb_mul r hr
    have h2 := congrFun (sumFrom_iterate_F 0 t x (r + 1)) 0
    rw [h2] at h
    have e : (0 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by
      push_cast
      ring
    rw [e, Nat.cast_zero, add_zero] at h
    rw [← h]
    refine tsum_congr fun u => ?_
    simp only [hG, add_sub_cancel_left]
    rw [mul_comm]
    rfl
  have h3 : Hpair t r 0 x = -∑ s ∈ range x.toNat, G (x - 1 - s) := by
    unfold Hpair
    congr 1
    have hz : ∀ s ∉ range x.toNat, F (-((0 : ℕ) : ℤ)) t (x - 1 - s) * qb r (-1 - s) = 0 := by
      intro s hs
      rw [mem_range] at hs
      rw [F_eq_zero_of_lt (by omega) t (by omega), zero_mul]
    rw [tsum_eq_sum hz]
    refine sum_congr rfl fun s _ => ?_
    have e : x - 1 - (s : ℤ) - x = -1 - s := by ring
    simp only [hG, e]
    rfl
  rw [h1, h3, sub_neg_eq_add]
  change _ = ∑' j : ℕ, G j
  rcases le_total 0 x with hx | hx
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, x = d := ⟨x.toNat, by omega⟩
    have hs : Summable fun j : ℕ => G j := hsum
    rw [Int.toNat_natCast, ← hs.sum_add_tsum_nat_add d, add_comm]
    congr 1
    · rw [← sum_range_reflect (fun j : ℕ => G j) d]
      refine sum_congr rfl fun s hs' => ?_
      rw [mem_range] at hs'
      congr 1
      omega
    · refine tsum_congr fun u => ?_
      congr 1
      push_cast
      ring
  · have h0 : x.toNat = 0 := by omega
    rw [h0, sum_range_zero, add_zero]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, x = -(d : ℤ) := ⟨(-x).toNat, by omega⟩
    have hsupp : Function.support (fun u : ℕ => G (x + u)) ⊆ Set.range fun j : ℕ => d + j := by
      intro u hu
      by_cases hdu : d ≤ u
      · exact ⟨u - d, by simp only; omega⟩
      · exact absurd (hG0 _ (by omega)) hu
    rw [← (add_right_injective d).tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    congr 1
    push_cast
    omega

/-- The part of the kernel that carries the starting positions. -/
theorem sum_F_Phi (y : ℕ → ℤ) (t : ℝ) (m m' : ℕ) (v v' : ℤ) :
    ∑ l ∈ range (m' + 1), F ((l : ℤ) - m) t (v - y l) * Phi y t m' l v'
      = (∑ l ∈ range (m' + 1), Hpair t l (m + 1) (v - y l) * Phi y t m' l v')
        + (if m < m' then qb (m' - m - 1) (v' - v) else 0) := by
  set c : ℕ → ℝ := fun l => if m < l then
    Rop t (fun u => qb (l - m - 1) (u - v)) (y l) else 0 with hc
  have h1 : ∀ l, F ((l : ℤ) - m) t (v - y l) = Hpair t l (m + 1) (v - y l) + c l := by
    intro l
    by_cases h : m < l
    swap
    · simp only [hc, if_neg h, add_zero]
      exact (Hpair_of_le t (not_lt.1 h) _).symm
    have e1 : Hpair t l (m + 1) (v - y l) = Hpair t (l - m - 1) 0 (v - y l) := by
      have := Hpair_add t (l - m - 1) (m + 1) (v - y l)
      have e : l - m - 1 + (m + 1) = l := by omega
      rwa [e] at this
    have e2 : ((l - m - 1 : ℕ) : ℤ) + 1 = (l : ℤ) - m := by omega
    have e3 := F_sub_Hpair t (l - m - 1) (v - y l)
    rw [e2] at e3
    have e4 : Rop t (fun u => qb (l - m - 1) (u - v)) (y l)
        = ∑' j : ℕ, pois t j * qb (l - m - 1) ((j : ℤ) - (v - y l)) := by
      refine tsum_congr fun j => ?_
      have : y l + (j : ℤ) - v = j - (v - y l) := by ring
      simp only [this]
    simp only [hc, if_pos h]
    rw [e1, e4, ← e3]
    ring
  simp only [h1, add_mul]
  rw [sum_add_distrib]
  congr 1
  split_ifs with hm
  swap
  · refine sum_eq_zero fun l hl => ?_
    rw [mem_range] at hl
    simp only [hc, if_neg (show ¬ m < l by omega), zero_mul]
  set p : ℤ → ℝ := fun u => qb (m' - m - 1) (u - v) with hp
  have hpd : PolyDeg m' p := (polyDeg_qb _ v).mono (by omega)
  have hcoef : ∀ l ∈ range (m' + 1), nabla^[m' - l] (Rop t p) (y l) = c l := by
    intro l hl
    rw [mem_range] at hl
    rw [(nabla_iterate_Rop hpd t _).1]
    simp only [hc]
    split_ifs with h
    · rw [hp, nabla_iterate_qb v _ _ (by omega)]
      have e : m' - m - 1 - (m' - l) = l - m - 1 := by omega
      rw [e]
    · have e : m' - l = (m' - l - (m' - m - 1 + 1)) + (m' - m - 1 + 1) := by omega
      have h0 : PolyDeg (m' - m - 1) p := polyDeg_qb _ v
      unfold PolyDeg at h0
      rw [e, Function.iterate_add_apply, h0, nabla_iterate_zero, Rop_zero, Pi.zero_apply]
  have hint := (hpd.Rop t).eq_sum y
  have hrep : p v' = ∑ l ∈ range (m' + 1), c l * Phi y t m' l v' := by
    have h2 : Rop (-t) (Rop t p) = p := by
      have := Rop_Rop_neg hpd (-t)
      rwa [neg_neg] at this
    rw [← congrFun h2 v', hint]
    unfold Rop Phi
    have h3 : ∀ s : ℕ, pois (-t) s
        * (∑ l ∈ range (m' + 1), nabla^[m' - l] (Rop t p) (y l) • Ppoly y m' l) (v' + s)
        = ∑ l ∈ range (m' + 1), c l * (pois (-t) s * Ppoly y m' l (v' + s)) := by
      intro s
      rw [Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [Pi.smul_apply, smul_eq_mul, hcoef l hl]
      ring
    change ∑' s : ℕ, pois (-t) s
      * (∑ l ∈ range (m' + 1), nabla^[m' - l] (Rop t p) (y l) • Ppoly y m' l) (v' + s) = _
    rw [tsum_congr h3, Summable.tsum_finsetSum fun l _ =>
      (summable_Rop (polyDeg_Ppoly y m' l) (-t) v').mul_left _]
    exact sum_congr rfl fun l _ => tsum_mul_left
  exact hrep.symm

section Walk

variable (y : ℕ → ℤ) (t : ℝ) (m' : ℕ)

/-- The polynomial `S̄` of Matetski, Quastel and Remenik. -/
noncomputable def Sbar (k : ℕ) (w v' : ℤ) : ℝ := Rop (-t) (fun u => qb k (u - w)) v'

/-- `G j w v'`: the walk from `w` at level `j`. -/
noncomputable def Gw (j : ℕ) (w v' : ℤ) : ℝ :=
  -∑ l ∈ Icc j m', if y l < w then qb (l - j) (y l - w) * Phi y t m' l v' else 0

theorem Gw_of_lt (hy : ∀ a b, a ≤ b → b ≤ m' → y b ≤ y a) {j : ℕ} (hj : j ≤ m') {w : ℤ}
    (hw : y j < w) (v' : ℤ) : Gw y t m' j w v' = -Sbar t (m' - j) w v' := by
  unfold Gw Sbar
  congr 1
  set p : ℤ → ℝ := fun u => qb (m' - j) (u - w) with hp
  have hpd : PolyDeg m' p := (polyDeg_qb _ w).mono (Nat.sub_le _ _)
  have hint := hpd.eq_sum y
  have hcoef : ∀ l ∈ range (m' + 1), nabla^[m' - l] p (y l)
      = if j ≤ l then qb (l - j) (y l - w) else 0 := by
    intro l hl
    rw [mem_range] at hl
    split_ifs with h
    · rw [hp, nabla_iterate_qb w _ _ (by omega)]
      have e : m' - j - (m' - l) = l - j := by omega
      rw [e]
    · have e : m' - l = (m' - l - (m' - j + 1)) + (m' - j + 1) := by omega
      have h0 : PolyDeg (m' - j) p := polyDeg_qb _ w
      unfold PolyDeg at h0
      rw [e, Function.iterate_add_apply, h0, nabla_iterate_zero, Pi.zero_apply]
  have h1 : Rop (-t) p v' = ∑ l ∈ range (m' + 1), nabla^[m' - l] p (y l) * Phi y t m' l v' := by
    conv_lhs => rw [hint]
    unfold Rop Phi
    have h3 : ∀ s : ℕ, pois (-t) s
        * (∑ l ∈ range (m' + 1), nabla^[m' - l] p (y l) • Ppoly y m' l) (v' + s)
        = ∑ l ∈ range (m' + 1), nabla^[m' - l] p (y l)
          * (pois (-t) s * Ppoly y m' l (v' + s)) := by
      intro s
      rw [Finset.sum_apply, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [tsum_congr h3, Summable.tsum_finsetSum fun l _ =>
      (summable_Rop (polyDeg_Ppoly y m' l) (-t) v').mul_left _]
    exact sum_congr rfl fun l _ => tsum_mul_left
  rw [h1]
  have h2 : Icc j m' = (range (m' + 1)).filter (fun l => j ≤ l) := by
    ext l
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [h2, sum_filter]
  refine sum_congr rfl fun l hl => ?_
  rw [hcoef l hl]
  split_ifs with h h'
  · rfl
  · rw [mem_range] at hl
    exact absurd ((hy j l h (by omega)).trans_lt hw) h'
  · rw [zero_mul]

/-- The sum of `[c < u] qb k (c - u)` over `u < w`. -/
theorem tsum_ite_qb (k : ℕ) (c w : ℤ) :
    ∑' s : ℕ, (if c < w - 1 - s then qb k (c - (w - 1 - s)) else 0)
      = -(if c < w then qb (k + 1) (c - w) else 0) := by
  have hz : ∀ s ∉ range (w - 1 - c).toNat,
      (if c < w - 1 - s then qb k (c - (w - 1 - s)) else 0) = 0 := by
    intro s hs
    rw [mem_range] at hs
    rw [if_neg (by omega)]
  rw [tsum_eq_sum hz]
  have h1 : ∀ d : ℕ, ∑ s ∈ range d, qb k (-1 - (s : ℤ)) = -qb (k + 1) (-1 - d) := by
    intro d
    induction d with
    | zero => simp [qb_neg_one]
    | succ d ih =>
      have h := qb_sub k (-1 - (d : ℤ))
      have e : -1 - ((d + 1 : ℕ) : ℤ) = -1 - d - 1 := by
        push_cast
        ring
      rw [sum_range_succ, ih, e]
      linarith
  split_ifs with h
  swap
  · have : (w - 1 - c).toNat = 0 := by omega
    rw [this, sum_range_zero, neg_zero]
  set d : ℕ := (w - 1 - c).toNat with hd
  have h2 : ∀ s ∈ range d, (if c < w - 1 - (s : ℤ) then qb k (c - (w - 1 - s)) else 0)
      = qb k (-1 - ((d - 1 - s : ℕ) : ℤ)) := by
    intro s hs
    rw [mem_range] at hs
    rw [if_pos (by omega)]
    congr 1
    omega
  rw [sum_congr rfl h2, sum_range_reflect (fun s => qb k (-1 - (s : ℤ))) d, h1]
  congr 2
  omega

theorem Gw_of_le {j : ℕ} {w : ℤ} (hw : w ≤ y j) (v' : ℤ) :
    Gw y t m' j w v' = -∑' s : ℕ, Gw y t m' (j + 1) (w - 1 - s) v' := by
  have hs : ∀ l, Summable fun s : ℕ => if y l < w - 1 - s then
      qb (l - (j + 1)) (y l - (w - 1 - s)) * Phi y t m' l v' else 0 := by
    intro l
    refine summable_of_ne_finset_zero (s := range (w - 1 - y l).toNat) fun s hs => ?_
    rw [mem_range] at hs
    rw [if_neg (by omega)]
  have h1 : ∑' s : ℕ, Gw y t m' (j + 1) (w - 1 - s) v'
      = -∑ l ∈ Icc (j + 1) m', ∑' s : ℕ, if y l < w - 1 - s then
          qb (l - (j + 1)) (y l - (w - 1 - s)) * Phi y t m' l v' else 0 := by
    unfold Gw
    rw [tsum_neg, Summable.tsum_finsetSum fun l _ => hs l]
  rw [h1, neg_neg]
  have h2 : ∀ l ∈ Icc (j + 1) m', (∑' s : ℕ, if y l < w - 1 - s then
        qb (l - (j + 1)) (y l - (w - 1 - s)) * Phi y t m' l v' else 0)
      = -(if y l < w then qb (l - j) (y l - w) * Phi y t m' l v' else 0) := by
    intro l hl
    rw [mem_Icc] at hl
    have e : ∀ s : ℕ, (if y l < w - 1 - s then
        qb (l - (j + 1)) (y l - (w - 1 - s)) * Phi y t m' l v' else 0)
        = (if y l < w - 1 - s then qb (l - (j + 1)) (y l - (w - 1 - s)) else 0)
          * Phi y t m' l v' := by
      intro s
      rw [ite_mul, zero_mul]
    have e2 : l - (j + 1) + 1 = l - j := by omega
    rw [tsum_congr e, tsum_mul_right, tsum_ite_qb, e2, neg_mul, ite_mul, zero_mul]
  rw [sum_congr rfl h2, sum_neg_distrib]
  unfold Gw
  congr 1
  refine (sum_subset (Icc_subset_Icc (Nat.le_succ j) le_rfl) fun l hl hl' => ?_).symm
  rw [mem_Icc] at hl hl'
  have : l = j := by omega
  rw [this, if_neg (not_lt.2 hw)]

end Walk

/-- `∑_l Hpair · Φ` is the sum over `w` of the Poisson difference times the walk. -/
theorem sum_Hpair_Phi (y : ℕ → ℤ) (t : ℝ) (m m' : ℕ) (v v' : ℤ) :
    ∑ l ∈ range (m' + 1), Hpair t l (m + 1) (v - y l) * Phi y t m' l v'
      = ∑' w : ℤ, F (-((m + 1 : ℕ) : ℤ)) t (v - w) * Gw y t m' 0 w v' := by
  have hsupp : ∀ l, Function.support (fun w : ℤ => if y l < w then
      F (-((m + 1 : ℕ) : ℤ)) t (v - w) * qb l (y l - w) else 0)
      ⊆ Set.range fun s : ℕ => y l + 1 + (s : ℤ) := by
    intro l w hw
    by_cases h : y l < w
    · exact ⟨(w - y l - 1).toNat, by simp only; omega⟩
    · exact absurd (if_neg h) hw
  have hinj : ∀ l, Function.Injective fun s : ℕ => y l + 1 + (s : ℤ) := by
    intro l a b h
    simpa using h
  have hs : ∀ l, Summable fun w : ℤ => if y l < w then
      F (-((m + 1 : ℕ) : ℤ)) t (v - w) * qb l (y l - w) else 0 := by
    intro l
    refine summable_of_ne_finset_zero (s := Finset.Ioc (y l) (v + (m + 1))) fun w hw => ?_
    rw [Finset.mem_Ioc] at hw
    split_ifs with h
    · rw [F_eq_zero_of_lt (by omega) t (by push_cast at hw ⊢; omega), zero_mul]
    · rfl
  have h1 : ∀ l, Hpair t l (m + 1) (v - y l)
      = -∑' w : ℤ, if y l < w then F (-((m + 1 : ℕ) : ℤ)) t (v - w) * qb l (y l - w) else 0 := by
    intro l
    unfold Hpair
    rw [← (hinj l).tsum_eq (hsupp l)]
    congr 1
    refine tsum_congr fun s => ?_
    rw [if_pos (by omega)]
    have e1 : v - (y l + 1 + (s : ℤ)) = v - y l - 1 - s := by ring
    have e2 : y l - (y l + 1 + (s : ℤ)) = -1 - s := by ring
    rw [e1, e2]
  have h2 : ∀ w : ℤ, F (-((m + 1 : ℕ) : ℤ)) t (v - w) * Gw y t m' 0 w v'
      = -∑ l ∈ range (m' + 1), (if y l < w then
          F (-((m + 1 : ℕ) : ℤ)) t (v - w) * qb l (y l - w) else 0) * Phi y t m' l v' := by
    intro w
    unfold Gw
    have e : Icc 0 m' = range (m' + 1) := by
      ext l
      simp
    rw [e, mul_neg, mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [Nat.sub_zero, mul_assoc]
    · rw [mul_zero, zero_mul]
  rw [tsum_congr h2, tsum_neg, Summable.tsum_finsetSum fun l _ => (hs l).mul_right _,
    ← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [h1, tsum_mul_right, neg_mul]

end FiniteRangeExclusion.Tasep
