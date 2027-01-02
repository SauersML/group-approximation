/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Splitting

/-!
# All parts of the splitting identity are one scattering functional
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace FiniteRangeExclusion.Tasep

variable (s : ℝ≥0) (c : ℝ)

theorem scatter_succ_index (b : ℕ → ℝ) (B : ℕ → ℝ → ℝ) (n j : ℕ) :
    scatter s c b B n (j + 1) = scatter s c (fun k => b (k + 1)) (fun k => B (k + 1)) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    funext v
    simp only [scatter]
    rw [ih (j + 1)]

/-- The two sided functional is a scattering from the time `-i`. -/
theorem scatterLeft_eq_scatter (d b : ℕ → ℝ) (B : ℕ → ℝ → ℝ) (M i : ℕ) :
    scatterLeft s c d b B M i
      = scatter s c (fun k => if k < i then d (i - k) else b (k - i))
          (fun k => if k < i then (shift s c)^[i - k] (B 0) else B (k - i)) (M + i) 0 := by
  induction i with
  | zero => simp [scatterLeft]
  | succ i ih =>
    funext v
    rw [← Nat.add_assoc]
    simp only [scatterLeft, scatter]
    rw [scatter_succ_index, ih]
    have e1 : (fun k => if k + 1 < i + 1 then d (i + 1 - (k + 1)) else b (k + 1 - (i + 1)))
        = fun k => if k < i then d (i - k) else b (k - i) := by
      funext k
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    have e2 : (fun k => if k + 1 < i + 1 then (shift s c)^[i + 1 - (k + 1)] (B 0)
          else B (k + 1 - (i + 1)))
        = fun k => if k < i then (shift s c)^[i - k] (B 0) else B (k - i) := by
      funext k
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    rw [e1, e2, if_pos (Nat.succ_pos i), if_pos (Nat.succ_pos i)]
    simp only [Nat.sub_zero]

variable {s c}

theorem shift_add {f g : ℝ → ℝ} (hf : ExpGrowth f) (hg : ExpGrowth g) (v : ℝ) :
    shift s c (fun w => f w + g w) v = shift s c f v + shift s c g v :=
  integral_add (hf.integrable_shift v) (hg.integrable_shift v)

theorem indicator_Iic_add_Ioi (f : ℝ → ℝ) (t v : ℝ) :
    (Iic t).indicator f v + (Ioi t).indicator f v = f v := by
  by_cases h : v ≤ t
  · rw [indicator_of_mem (mem_Iic.2 h), indicator_of_notMem (notMem_Ioi.2 h), add_zero]
  · rw [indicator_of_notMem (mt mem_Iic.1 h), indicator_of_mem (mem_Ioi.2 (not_le.1 h)),
      zero_add]

theorem iterate_shift_add {f g : ℝ → ℝ} (hf : LeftSmall f) (hg : LeftSmall g) (k : ℕ) (v : ℝ) :
    (shift s c)^[k] (fun w => f w + g w) v = (shift s c)^[k] f v + (shift s c)^[k] g v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [funext ih]
    exact shift_add (hf.iterate_shift k).toExpGrowth (hg.iterate_shift k).toExpGrowth v

theorem iterate_shift_split {a : ℝ → ℝ} (ha : LeftSmall a) (t : ℝ) (k : ℕ) (v : ℝ) :
    (shift s c)^[k] a v
      = (shift s c)^[k] ((Iic t).indicator a) v + (shift s c)^[k] ((Ioi t).indicator a) v := by
  have e : a = fun w => (Iic t).indicator a w + (Ioi t).indicator a w :=
    funext fun w => (indicator_Iic_add_Ioi a t w).symm
  conv_lhs => rw [e]
  exact iterate_shift_add (ha.indicator measurableSet_Iic) (ha.indicator measurableSet_Ioi) k v

/-- Peeling off the last time of a scattering with martingale values. -/
theorem scatter_peel {a : ℝ → ℝ} (ha : LeftSmall a) (n : ℕ) (b : ℕ → ℝ) (v : ℝ) :
    scatter s c b (fun k => (shift s c)^[n + 1 - k] a) (n + 1) 0 v
      = (shift s c)^[n + 1] ((Iic (b (n + 1))).indicator a) v
        + scatter s c b (fun k => (shift s c)^[n - k]
            (shift s c ((Ioi (b (n + 1))).indicator a))) n 0 v := by
  induction n generalizing b v with
  | zero =>
    have e1 : scatter s c b (fun k => (shift s c)^[0 + 1 - k] a) (0 + 1) 0 v
        = (Iic (b 0)).indicator (shift s c a) v
          + (Ioi (b 0)).indicator (shift s c ((Iic (b 1)).indicator a)) v := rfl
    have e2 : scatter s c b (fun k => (shift s c)^[0 - k]
          (shift s c ((Ioi (b (0 + 1))).indicator a))) 0 0 v
        = (Iic (b 0)).indicator (shift s c ((Ioi (b 1)).indicator a)) v := rfl
    rw [e1, e2]
    have h := iterate_shift_split (s := s) (c := c) ha (b 1) 1
    simp only [Function.iterate_one] at h
    simp only [Nat.zero_add, Function.iterate_one]
    by_cases hv : v ≤ b 0
    · rw [indicator_of_mem (mem_Iic.2 hv), indicator_of_notMem (notMem_Ioi.2 hv),
        indicator_of_mem (mem_Iic.2 hv), h v, add_zero]
    · rw [indicator_of_notMem (mt mem_Iic.1 hv), indicator_of_mem (mem_Ioi.2 (not_le.1 hv)),
        indicator_of_notMem (mt mem_Iic.1 hv), zero_add, add_zero]
  | succ n ih =>
    set b' : ℕ → ℝ := fun k => b (k + 1) with hb'
    set a1 : ℝ → ℝ := (Iic (b (n + 2))).indicator a with ha1
    set a2 : ℝ → ℝ := shift s c ((Ioi (b (n + 2))).indicator a) with ha2
    have hl1 : LeftSmall a1 := ha.indicator measurableSet_Iic
    have hl2 : LeftSmall a2 := (ha.indicator measurableSet_Ioi).shift
    have e1 : scatter s c b (fun k => (shift s c)^[n + 2 - k] a) (n + 2) 0 v
        = (Iic (b 0)).indicator ((shift s c)^[n + 2] a) v
          + (Ioi (b 0)).indicator (shift s c
              (scatter s c b' (fun k => (shift s c)^[n + 1 - k] a) (n + 1) 0)) v := by
      have h1 : scatter s c b (fun k => (shift s c)^[n + 2 - k] a) (n + 1) 1
          = scatter s c b' (fun k => (shift s c)^[n + 1 - k] a) (n + 1) 0 := by
        rw [scatter_succ_index]
        have e : (fun k => (shift s c)^[n + 2 - (k + 1)] a)
            = fun k => (shift s c)^[n + 1 - k] a :=
          funext fun k => by rw [show n + 2 - (k + 1) = n + 1 - k by omega]
        rw [e]
        rfl
      rw [← h1]
      rfl
    have e2 : scatter s c b (fun k => (shift s c)^[n + 1 - k] a2) (n + 1) 0 v
        = (Iic (b 0)).indicator ((shift s c)^[n + 1] a2) v
          + (Ioi (b 0)).indicator (shift s c
              (scatter s c b' (fun k => (shift s c)^[n - k] a2) n 0)) v := by
      have h1 : scatter s c b (fun k => (shift s c)^[n + 1 - k] a2) n 1
          = scatter s c b' (fun k => (shift s c)^[n - k] a2) n 0 := by
        rw [scatter_succ_index]
        have e : (fun k => (shift s c)^[n + 1 - (k + 1)] a2)
            = fun k => (shift s c)^[n - k] a2 :=
          funext fun k => by rw [show n + 1 - (k + 1) = n - k by omega]
        rw [e]
        rfl
      rw [← h1]
      rfl
    have e3 : shift s c (scatter s c b' (fun k => (shift s c)^[n + 1 - k] a) (n + 1) 0) v
        = (shift s c)^[n + 2] a1 v
          + shift s c (scatter s c b' (fun k => (shift s c)^[n - k] a2) n 0) v := by
      have h1 : scatter s c b' (fun k => (shift s c)^[n + 1 - k] a) (n + 1) 0
          = fun w => (shift s c)^[n + 1] a1 w
              + scatter s c b' (fun k => (shift s c)^[n - k] a2) n 0 w :=
        funext fun w => ih b' w
      rw [h1, shift_add (hl1.iterate_shift (n + 1)).toExpGrowth
        (expSmall_scatter (fun k => hl2.iterate_shift (n - k)) n 0).expGrowth,
        Function.iterate_succ_apply' (shift s c) (n + 1) a1]
    have e4 : (shift s c)^[n + 2] a v
        = (shift s c)^[n + 2] a1 v + (shift s c)^[n + 1] a2 v := by
      rw [ha2, ← Function.iterate_succ_apply (shift s c) (n + 1)]
      exact iterate_shift_split ha (b (n + 2)) (n + 2) v
    change scatter s c b (fun k => (shift s c)^[n + 2 - k] a) (n + 2) 0 v
        = (shift s c)^[n + 2] a1 v
          + scatter s c b (fun k => (shift s c)^[n + 1 - k] a2) (n + 1) 0 v
    rw [e1, e2]
    by_cases hv : v ≤ b 0
    · rw [indicator_of_mem (mem_Iic.2 hv), indicator_of_notMem (notMem_Ioi.2 hv),
        indicator_of_mem (mem_Iic.2 hv), indicator_of_notMem (notMem_Ioi.2 hv), e4]
      ring
    · rw [indicator_of_notMem (mt mem_Iic.1 hv), indicator_of_mem (mem_Ioi.2 (not_le.1 hv)),
        indicator_of_notMem (mt mem_Iic.1 hv), indicator_of_mem (mem_Ioi.2 (not_le.1 hv)), e3]
      ring

/-- The absorbed weight is a scattering that starts at the time `1`, with the martingale values. -/
theorem absorbed_eq_shift_scatter (d : ℕ → ℝ) (i : ℕ) {a : ℝ → ℝ} (ha : LeftSmall a) :
    absorbed s c d (i + 1) a
      = shift s c (scatter s c (fun k => d (k + 1))
          (fun k => (shift s c)^[i - k] a) i 0) := by
  induction i generalizing a with
  | zero =>
    funext w
    have e : scatter s c (fun k => d (k + 1)) (fun k => (shift s c)^[0 - k] a) 0 0
        = (Iic (d 1)).indicator a := rfl
    rw [e]
    simp [absorbed]
  | succ i ih =>
    set a1 : ℝ → ℝ := (Iic (d (i + 2))).indicator a with ha1
    set a2 : ℝ → ℝ := shift s c ((Ioi (d (i + 2))).indicator a) with ha2
    have hl1 : LeftSmall a1 := ha.indicator measurableSet_Iic
    have hl2 : LeftSmall a2 := (ha.indicator measurableSet_Ioi).shift
    funext w
    have e : absorbed s c d (i + 2) a w
        = (shift s c)^[i + 2] a1 w + absorbed s c d (i + 1) a2 w := rfl
    have h1 : scatter s c (fun k => d (k + 1)) (fun k => (shift s c)^[i + 1 - k] a) (i + 1) 0
        = fun v => (shift s c)^[i + 1] a1 v
            + scatter s c (fun k => d (k + 1)) (fun k => (shift s c)^[i - k] a2) i 0 v :=
      funext fun v => scatter_peel ha i (fun k => d (k + 1)) v
    rw [e, ih hl2, h1, shift_add (hl1.iterate_shift (i + 1)).toExpGrowth
      (expSmall_scatter (fun k => hl2.iterate_shift (i - k)) i 0).expGrowth,
      Function.iterate_succ_apply' (shift s c) (i + 1) a1]

end FiniteRangeExclusion.Tasep
