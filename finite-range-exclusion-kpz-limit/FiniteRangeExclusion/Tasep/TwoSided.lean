/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Tasep.Grid
public import FiniteRangeExclusion.Tasep.Scattering

/-!
# The two sided kernel on a grid

Scattering from the time `-N s` off a barrier, paired with the kernel at that time, is the
extended kernel of Matetski, Quastel and Remenik on the grid.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped Real NNReal

namespace FiniteRangeExclusion.Tasep

open Airy

variable (s : ℝ≥0) (c : ℝ)

theorem scatter_congr {b b' : ℕ → ℝ} {B B' : ℕ → ℝ → ℝ} (n j : ℕ)
    (hb : ∀ k, j ≤ k → k ≤ j + n → b k = b' k) (hB : ∀ k, j ≤ k → k ≤ j + n → B k = B' k) :
    scatter s c b B n j = scatter s c b' B' n j := by
  induction n generalizing j with
  | zero => simp only [scatter, hb j le_rfl le_rfl, hB j le_rfl le_rfl]
  | succ n ih =>
    funext v
    simp only [scatter]
    rw [hb j le_rfl (by omega), hB j le_rfl (by omega),
      ih (j + 1) (fun k h1 h2 => hb k (by omega) (by omega))
        (fun k h1 h2 => hB k (by omega) (by omega))]

/-- Below the first barrier the scattering is immediate. -/
theorem scatter_of_le {b : ℕ → ℝ} {B : ℕ → ℝ → ℝ} (n j : ℕ) {v : ℝ} (hv : v ≤ b j) :
    scatter s c b B n j v = B j v := by
  cases n with
  | zero => exact indicator_of_mem (mem_Iic.2 hv) _
  | succ n =>
    change (Iic (b j)).indicator (B j) v + (Ioi (b j)).indicator _ v = B j v
    rw [indicator_of_mem (mem_Iic.2 hv), indicator_of_notMem (notMem_Ioi.2 hv), add_zero]

variable {s c}

theorem survive_add_absorbed (d : ℕ → ℝ) (i : ℕ) {a : ℝ → ℝ} (ha : LeftSmall a) (w : ℝ) :
    survive s c d i a w + absorbed s c d i a w = (shift s c)^[i] a w := by
  induction i generalizing a with
  | zero => simp [survive, absorbed]
  | succ i ih =>
    have e : survive s c d (i + 1) a w + absorbed s c d (i + 1) a w
        = (survive s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w
            + absorbed s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w)
          + (shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w := by
      change survive s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w
          + ((shift s c)^[i + 1] ((Iic (d (i + 1))).indicator a) w
            + absorbed s c d i (shift s c ((Ioi (d (i + 1))).indicator a)) w) = _
      ring
    rw [e, ih (ha.indicator measurableSet_Ioi).shift, ← Function.iterate_succ_apply,
      iterate_shift_split ha (d (i + 1)) (i + 1), add_comm]

/-- The martingale `S t (y - k s) (U - ·)`. -/
theorem iterate_shift_S {t : ℝ} (ht : 0 < t) (y U : ℝ) (k : ℕ) :
    (shift s (√2))^[k] (fun v => S t y (U - v)) = fun v => S t (y + k * s) (U - v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext v
    have := shift_S ht (y + (k + 1 : ℕ) * s) U v s
    have e : y + ((k + 1 : ℕ) : ℝ) * s - s = y + (k : ℝ) * s := by
      push_cast
      ring
    rwa [e] at this

set_option maxHeartbeats 1600000 in
/-- **The two sided kernel on a grid.** -/
theorem integral_mul_scatter_twoSided {t : ℝ} (ht : 0 < t) (x x' u u' : ℝ) (h : ℝ → ℝ)
    (M N : ℕ) :
    ∫ v, S t (-x - N * s) (u - v)
        * scatter s (√2) (fun k => h (((k : ℝ) - N) * s))
            (fun k v => S t (x' - ((k : ℝ) - N) * s) (u' - v)) (M + N) 0 v
      = ∫ w, (scatter s (√2) (fun k => h (-((k : ℝ) * s)))
              (fun k v => S t (-x - k * s) (u - v)) N 0 w * S t x' (u' - w)
          + S t (-x) (u - w) * scatter s (√2) (fun k => h ((k : ℝ) * s))
              (fun k v => S t (x' - k * s) (u' - v)) M 0 w
          - scatter s (√2) (fun k => h (-((k : ℝ) * s)))
              (fun k v => S t (-x - k * s) (u - v)) N 0 w
            * scatter s (√2) (fun k => h ((k : ℝ) * s))
              (fun k v => S t (x' - k * s) (u' - v)) M 0 w) := by
  set a : ℝ → ℝ := fun v => S t (-x - N * s) (u - v) with ha'
  set B : ℕ → ℝ → ℝ := fun j v => S t (x' - j * s) (u' - v) with hB'
  set d : ℕ → ℝ := fun i => h (-((i : ℝ) * s)) with hd
  set b : ℕ → ℝ := fun j => h ((j : ℝ) * s) with hb
  have ha : LeftSmall a := leftSmall_S ht _ _
  have hB : ∀ j, LeftSmall (B j) := fun j => leftSmall_S ht _ _
  have hA : ∀ k : ℕ, (shift s (√2))^[k] a = fun v => S t (-x - N * s + k * s) (u - v) :=
    fun k => iterate_shift_S ht _ _ k
  have hB0 : ∀ k : ℕ, (shift s (√2))^[k] (B 0) = fun v => S t (x' + k * s) (u' - v) := by
    intro k
    have e : B 0 = fun v => S t x' (u' - v) := by
      simp only [hB', Nat.cast_zero, zero_mul, sub_zero]
    rw [e, iterate_shift_S ht]
  -- the left side
  have eL : scatter s (√2) (fun k => h (((k : ℝ) - N) * s))
        (fun k v => S t (x' - ((k : ℝ) - N) * s) (u' - v)) (M + N) 0
      = scatterLeft s (√2) d b B M N := by
    rw [scatterLeft_eq_scatter]
    refine scatter_congr _ _ _ _ (fun k _ _ => ?_) (fun k _ _ => ?_)
    · split_ifs with hk
      · simp only [hd]
        rw [Nat.cast_sub hk.le]
        congr 1
        ring
      · simp only [hb]
        rw [Nat.cast_sub (not_lt.1 hk)]
    · split_ifs with hk
      · rw [hB0, Nat.cast_sub hk.le]
        funext v
        congr 1
        ring
      · simp only [hB']
        rw [Nat.cast_sub (not_lt.1 hk)]
  set Hm : ℝ → ℝ := scatter s (√2) d (fun k v => S t (-x - k * s) (u - v)) N 0 with hHm
  set Hp : ℝ → ℝ := scatter s (√2) b B M 0 with hHp
  have hHmS : ExpSmall Hm := expSmall_scatter (fun k => leftSmall_S ht _ _) _ _
  have hHpS : ExpSmall Hp := expSmall_scatter hB _ _
  have hA0 : LeftSmall fun v => S t (-x) (u - v) := leftSmall_S ht _ _
  have hPA : (shift s (√2))^[N] a = fun v => S t (-x) (u - v) := by
    rw [hA]
    funext v
    congr 1
    ring
  -- the absorbed weight is `Hm`, above the barrier at time `0`
  have hab : ∀ w, d 0 < w → absorbed s (√2) d N a w = Hm w := by
    intro w hw
    rcases N with _ | N
    · change (0 : ℝ) = (Iic (d 0)).indicator _ w
      rw [indicator_of_notMem (mt mem_Iic.1 (not_le.2 hw))]
    · have e1 : Hm w = shift s (√2) (scatter s (√2) d
          (fun k v => S t (-x - k * s) (u - v)) N 1) w := by
        change (Iic (d 0)).indicator _ w + (Ioi (d 0)).indicator _ w = _
        rw [indicator_of_notMem (mt mem_Iic.1 (not_le.2 hw)), indicator_of_mem (mem_Ioi.2 hw),
          zero_add]
      rw [e1, absorbed_eq_shift_scatter d N ha, scatter_succ_index]
      refine congrArg (fun G => shift s (√2) G w) ?_
      refine scatter_congr _ _ _ _ (fun k _ _ => rfl) (fun k _ hk => ?_)
      rw [hA]
      funext v
      congr 1
      rw [Nat.cast_sub (by omega : k ≤ N)]
      push_cast
      ring
  -- assemble
  have key := integral_mul_scatterLeft (s := s) (c := √2) d b hB M N ha
  rw [← eL] at key
  rw [key]
  have hS0 : ExpSmall (absorbed s (√2) d N a) := expSmall_absorbed d N ha
  have hB00 : B 0 = fun v => S t x' (u' - v) := by
    simp only [hB', Nat.cast_zero, zero_mul, sub_zero]
  have i1 : Integrable fun w => absorbed s (√2) d N a w * B 0 w :=
    hS0.integrable_mul (hB 0).toExpGrowth
  have i2 : Integrable fun w => survive s (√2) d N a w * Hp w :=
    (hHpS.integrable_mul (leftSmall_survive d N ha).toExpGrowth).congr
      (ae_of_all _ fun w => mul_comm _ _)
  rw [← integral_add i1 i2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hs : survive s (√2) d N a w = S t (-x) (u - w) - absorbed s (√2) d N a w := by
    have := survive_add_absorbed (s := s) (c := √2) d N ha w
    rw [hPA] at this
    linarith
  dsimp only
  rw [hs, congrFun hB00 w]
  rcases le_or_gt w (d 0) with hw | hw
  · have h1 : Hp w = S t x' (u' - w) := by
      rw [hHp, scatter_of_le s (√2) M 0 (show w ≤ b 0 by simpa [hb, hd] using hw),
        congrFun hB00 w]
    rw [h1]
    ring
  · rw [hab w hw]
    ring

end FiniteRangeExclusion.Tasep
