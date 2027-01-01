/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Adjoint
public import FiniteRangeExclusion.Growth.Rings.Window

/-!
# The adjoint of the growth rule in a box

For the measure `boxWeight N a b` the adjoint of the rule with the rates `p`, `q`, `k` is the rule
with the rates `q`, `p`, `k`, up to the growth constant `(p - q) * cornerRate a b`
(`isAdjoint_boxRule`).

* A minimum that rises is undone by a maximum that falls, and the weight of the front is the same.
* At an end the weight of the front changes by the factor `exp (∓ 2 a)`, and this is the quotient of
  the probabilities of the two steps beyond the end.
* Drawing a window anew is symmetric.
* In a front the number of maxima minus the number of minima depends on the first and on the last
  step only; together with the rates at the ends this gives the growth constant.

`adjointRule` is the consequence for the semigroups.  For `a = b` the measure is invariant
(`sum_boxWeight_semi`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth

/-! ### The probabilities of the steps beyond the ends -/

theorem stepUp_eq (a : ℝ) : stepUp a = (1 + Real.tanh a) / 2 := by
  have h := (Real.cosh_pos a).ne'
  rw [stepUp, Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
  field_simp

theorem stepUp_neg (a : ℝ) : stepUp (-a) = 1 - stepUp a := by
  rw [stepUp_eq, stepUp_eq, Real.tanh_neg]
  ring

/-- The quotient of the probabilities of a step down and of a step up is `exp (-2 a)`. -/
theorem stepUp_neg_eq (a : ℝ) : stepUp (-a) = Real.exp (-(2 * a)) * stepUp a := by
  rw [stepUp, stepUp, Real.cosh_neg, mul_div_assoc', ← Real.exp_add]
  congr 2
  ring

theorem cornerRate_eq (a b : ℝ) : cornerRate a b = stepUp a - stepUp b := by
  rw [cornerRate, stepUp_eq, stepUp_eq]
  ring

namespace Front

/-! ### Tidy fronts -/

/-- In a tidy front the heights beyond the ends are given by the heights at the ends. -/
theorem tidy_iff {N : ℕ} {h : Front} : Tidy N h ↔
    (∀ x : ℤ, x ≤ -N → h x = h (-N) + (zigzag x - zigzag (-N))) ∧
      ∀ x : ℤ, (N : ℤ) ≤ x → h x = h N + (zigzag x - zigzag N) := by
  have hz : ∀ x : ℤ, (if Even x then (1 : ℤ) else -1) = zigzag (x + 1) - zigzag x := by
    intro x
    rw [zigzag_eq, zigzag_eq]
    split_ifs with e
    · have e' := Int.even_iff.1 e
      omega
    · have e' := Int.odd_iff.1 (Int.not_even_iff_odd.1 e)
      omega
  constructor
  · intro ht
    constructor
    · intro x hx
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, x = -N - d := ⟨(-N - x).toNat, by omega⟩
      clear hx
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ht (-N - ((d + 1 : ℕ) : ℤ)) (Or.inl (by push_cast; omega))
        have e : -(N : ℤ) - ((d + 1 : ℕ) : ℤ) + 1 = -N - d := by push_cast; ring
        rw [hz, e, ih] at h1
        omega
    · intro x hx
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, x = N + d := ⟨(x - N).toNat, by omega⟩
      clear hx
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ht (N + (d : ℤ)) (Or.inr (by omega))
        have e : (N : ℤ) + ((d + 1 : ℕ) : ℤ) = N + d + 1 := by push_cast; ring
        rw [hz, ih] at h1
        rw [e]
        omega
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · rw [hz, h1 x hx.le, h1 (x + 1) (by omega)]
      ring
    · rw [hz, h2 x hx, h2 (x + 1) (by omega)]
      ring

/-- The weight depends on the front beyond the ends only. -/
theorem boxWeight_congr {N : ℕ} {a b : ℝ} {h g : Front} (h1 : ∀ x : ℤ, x ≤ -N → h x = g x)
    (h2 : ∀ x : ℤ, (N : ℤ) ≤ x → h x = g x) : boxWeight N a b h = boxWeight N a b g := by
  have ht : Tidy N h ↔ Tidy N g := by
    rw [tidy_iff, tidy_iff, ← h1 (-N) le_rfl, ← h2 N le_rfl]
    exact and_congr (forall₂_congr fun x hx ↦ by rw [h1 x hx])
      (forall₂_congr fun x hx ↦ by rw [h2 x hx])
  unfold boxWeight
  rw [h1 (-N) le_rfl, h2 N le_rfl]
  by_cases e : Tidy N g
  · rw [if_pos e, if_pos (ht.2 e)]
  · rw [if_neg e, if_neg (mt ht.1 e)]

theorem boxWeight_of_tidy {N : ℕ} {h : Front} (ht : Tidy N h) (a b : ℝ) : boxWeight N a b h =
    Real.exp (b * h N - a * h (-N)) / ((2 * Real.cosh a) ^ N * (2 * Real.cosh b) ^ N) :=
  if_pos ht

theorem boxWeight_of_not_tidy {N : ℕ} {h : Front} (ht : ¬ Tidy N h) (a b : ℝ) :
    boxWeight N a b h = 0 :=
  if_neg ht

theorem boxWeight_nonneg (N : ℕ) (a b : ℝ) (h : Front) : 0 ≤ boxWeight N a b h := by
  have h1 := Real.cosh_pos a
  have h2 := Real.cosh_pos b
  unfold boxWeight
  split_ifs
  · positivity
  · exact le_rfl

/-! ### Each move and the one that undoes it -/

/-- A maximum that has risen from a minimum can fall back, and the other way round. -/
theorem up_eq_iff {y : ℤ} {h g : Front} (hne : h ≠ g) : h.up y = g ↔ g.down y = h := by
  constructor
  · rintro rfl
    have hv : h.Valley y := by
      by_contra hv
      exact hne (if_neg hv).symm
    have h1 := hv.1
    have h2 := hv.2
    have a1 := up_apply y h y
    have a2 := up_apply y h (y + 1)
    have a3 := up_apply y h (y - 1)
    rw [if_pos ⟨hv, rfl⟩] at a1
    rw [if_neg fun e ↦ by omega] at a2 a3
    have hp : (h.up y).Peak y := ⟨by omega, by omega⟩
    refine ext_iff'.2 fun z ↦ ?_
    rw [down_apply, up_apply]
    by_cases e : z = y
    · rw [if_pos ⟨hp, e⟩, if_pos ⟨hv, e⟩]
      ring
    · rw [if_neg fun e' ↦ e e'.2, if_neg fun e' ↦ e e'.2]
  · rintro rfl
    have hv : g.Peak y := by
      by_contra hv
      exact hne (if_neg hv)
    have h1 := hv.1
    have h2 := hv.2
    have a1 := down_apply y g y
    have a2 := down_apply y g (y + 1)
    have a3 := down_apply y g (y - 1)
    rw [if_pos ⟨hv, rfl⟩] at a1
    rw [if_neg fun e ↦ by omega] at a2 a3
    have hp : (g.down y).Valley y := ⟨by omega, by omega⟩
    refine ext_iff'.2 fun z ↦ ?_
    rw [up_apply, down_apply]
    by_cases e : z = y
    · rw [if_pos ⟨hp, e⟩, if_pos ⟨hv, e⟩]
      ring
    · rw [if_neg fun e' ↦ e e'.2, if_neg fun e' ↦ e e'.2]

open Classical in
/-- Inner sites: the weights agree. -/
theorem inner_balance {N : ℕ} (a b r : ℝ) {h g : Front} (hne : h ≠ g) :
    boxWeight N a b h * ∑ y : Inner N, (if h.up y = g then r else 0) =
      boxWeight N a b g * ∑ y : Inner N, if g.down y = h then r else 0 := by
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  have hy := mem_Ioo.1 y.2
  by_cases h1 : h.up y = g
  · rw [if_pos h1, if_pos ((up_eq_iff hne).1 h1)]
    congr 1
    refine boxWeight_congr (fun x hx ↦ ?_) fun x hx ↦ ?_
    · rw [← h1, up_apply, if_neg fun e ↦ by omega]
    · rw [← h1, up_apply, if_neg fun e ↦ by omega]
  · rw [if_neg h1, if_neg fun h2 ↦ h1 ((up_eq_iff hne).2 h2), mul_zero, mul_zero]

/-- What a move at the left end does to a tidy front. -/
theorem liftLeft_of_tidy {N : ℕ} (hN : 0 < N) {s : ℤ} {h g : Front} (ht : Tidy N h)
    (hg : liftLeft (-N) s h = g) (hne : h ≠ g) : Tidy N g ∧ h (-N + 1) = h (-N) + s ∧
      g (-N) = h (-N) + 2 * s ∧ g N = h N ∧ liftLeft (-N) (-s) g = h := by
  obtain ⟨t1, t2⟩ := tidy_iff.1 ht
  have hs : h (-N + 1) = h (-N) + s := by
    by_contra hs
    refine hne (ext_iff'.2 fun x ↦ ?_)
    rw [← hg, liftLeft_apply, if_neg hs]
    split_ifs with hx
    · rw [t1 x hx]
      ring
    · rfl
  have g1 : ∀ x : ℤ, x ≤ -N → g x = h (-N) + 2 * s + (zigzag x - zigzag (-N)) := fun x hx ↦ by
    rw [← hg, liftLeft_apply, if_pos hs, if_pos hx]
  have g2 : ∀ x : ℤ, ¬ x ≤ -N → g x = h x := fun x hx ↦ by
    rw [← hg, liftLeft_apply, if_neg hx]
  have g3 : g (-N) = h (-N) + 2 * s := by
    rw [g1 _ le_rfl]
    ring
  have g4 : g N = h N := g2 _ (by omega)
  have g5 := g2 (-N + 1) (by omega)
  refine ⟨tidy_iff.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hs, g3, g4, ext_iff'.2 fun x ↦ ?_⟩
  · rw [g1 x hx, g3]
  · rw [g2 x (by omega), g4, t2 x hx]
  · rw [liftLeft_apply, if_pos (show g (-N + 1) = g (-N) + -s by omega)]
    split_ifs with hx
    · rw [g3, t1 x hx]
      ring
    · exact g2 x hx

theorem liftRight_of_tidy {N : ℕ} (hN : 0 < N) {s : ℤ} {h g : Front} (ht : Tidy N h)
    (hg : liftRight N s h = g) (hne : h ≠ g) : Tidy N g ∧ h (N - 1) = h N + s ∧
      g N = h N + 2 * s ∧ g (-N) = h (-N) ∧ liftRight N (-s) g = h := by
  obtain ⟨t1, t2⟩ := tidy_iff.1 ht
  have hs : h (N - 1) = h N + s := by
    by_contra hs
    refine hne (ext_iff'.2 fun x ↦ ?_)
    rw [← hg, liftRight_apply, if_neg hs]
    split_ifs with hx
    · rw [t2 x hx]
      ring
    · rfl
  have g1 : ∀ x : ℤ, (N : ℤ) ≤ x → g x = h N + 2 * s + (zigzag x - zigzag N) := fun x hx ↦ by
    rw [← hg, liftRight_apply, if_pos hs, if_pos hx]
  have g2 : ∀ x : ℤ, ¬ (N : ℤ) ≤ x → g x = h x := fun x hx ↦ by
    rw [← hg, liftRight_apply, if_neg hx]
  have g3 : g N = h N + 2 * s := by
    rw [g1 _ le_rfl]
    ring
  have g4 : g (-N) = h (-N) := g2 _ (by omega)
  have g5 := g2 (N - 1) (by omega)
  refine ⟨tidy_iff.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, hs, g3, g4, ext_iff'.2 fun x ↦ ?_⟩
  · rw [g2 x (by omega), g4, t1 x hx]
  · rw [g1 x hx, g3]
  · rw [liftRight_apply, if_pos (show g (N - 1) = g N + -s by omega)]
    split_ifs with hx
    · rw [g3, t2 x hx]
      ring
    · exact g2 x hx

open Classical in
/-- The left end: the change of the weight is the quotient of the two rates. -/
theorem left_balance {N : ℕ} (hN : 0 < N) (a b r : ℝ) {h g : Front} (hne : h ≠ g) :
    boxWeight N a b h * (if liftLeft (-N) 1 h = g then r * stepUp (-a) else 0) =
      boxWeight N a b g * if liftLeft (-N) (-1) g = h then r * stepUp a else 0 := by
  by_cases h1 : Tidy N h ∧ liftLeft (-N) 1 h = g
  · obtain ⟨ht, h1⟩ := h1
    obtain ⟨t1, _, t3, t4, t5⟩ := liftLeft_of_tidy hN ht h1 hne
    rw [if_pos h1, if_pos t5, boxWeight_of_tidy ht, boxWeight_of_tidy t1, stepUp_neg_eq, t3, t4]
    have e : Real.exp (b * h N - a * ((h (-N) + 2 * 1 : ℤ) : ℝ)) =
        Real.exp (b * h N - a * h (-N)) * Real.exp (-(2 * a)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  · have h2 : ¬ (Tidy N g ∧ liftLeft (-N) (-1) g = h) := by
      rintro ⟨ht, h2⟩
      obtain ⟨t1, _, _, _, t5⟩ := liftLeft_of_tidy hN ht h2 hne.symm
      rw [neg_neg] at t5
      exact h1 ⟨t1, t5⟩
    have e1 : boxWeight N a b h * (if liftLeft (-N) 1 h = g then r * stepUp (-a) else 0) = 0 := by
      by_cases ht : Tidy N h
      · rw [if_neg fun e ↦ h1 ⟨ht, e⟩, mul_zero]
      · rw [boxWeight_of_not_tidy ht, zero_mul]
    have e2 : boxWeight N a b g * (if liftLeft (-N) (-1) g = h then r * stepUp a else 0) = 0 := by
      by_cases ht : Tidy N g
      · rw [if_neg fun e ↦ h2 ⟨ht, e⟩, mul_zero]
      · rw [boxWeight_of_not_tidy ht, zero_mul]
    rw [e1, e2]

open Classical in
/-- The right end. -/
theorem right_balance {N : ℕ} (hN : 0 < N) (a b r : ℝ) {h g : Front} (hne : h ≠ g) :
    boxWeight N a b h * (if liftRight N 1 h = g then r * stepUp b else 0) =
      boxWeight N a b g * if liftRight N (-1) g = h then r * stepUp (-b) else 0 := by
  by_cases h1 : Tidy N h ∧ liftRight N 1 h = g
  · obtain ⟨ht, h1⟩ := h1
    obtain ⟨t1, _, t3, t4, t5⟩ := liftRight_of_tidy hN ht h1 hne
    rw [if_pos h1, if_pos t5, boxWeight_of_tidy ht, boxWeight_of_tidy t1, stepUp_neg_eq, t3, t4]
    have e : Real.exp (b * h N - a * h (-N)) =
        Real.exp (b * ((h N + 2 * 1 : ℤ) : ℝ) - a * h (-N)) * Real.exp (-(2 * b)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring
  · have h2 : ¬ (Tidy N g ∧ liftRight N (-1) g = h) := by
      rintro ⟨ht, h2⟩
      obtain ⟨t1, _, _, _, t5⟩ := liftRight_of_tidy hN ht h2 hne.symm
      rw [neg_neg] at t5
      exact h1 ⟨t1, t5⟩
    have e1 : boxWeight N a b h * (if liftRight N 1 h = g then r * stepUp b else 0) = 0 := by
      by_cases ht : Tidy N h
      · rw [if_neg fun e ↦ h1 ⟨ht, e⟩, mul_zero]
      · rw [boxWeight_of_not_tidy ht, zero_mul]
    have e2 : boxWeight N a b g * (if liftRight N (-1) g = h then r * stepUp (-b) else 0) = 0 := by
      by_cases ht : Tidy N g
      · rw [if_neg fun e ↦ h2 ⟨ht, e⟩, mul_zero]
      · rw [boxWeight_of_not_tidy ht, zero_mul]
    rw [e1, e2]

/-- A window lies inside the box. -/
theorem boxWeight_of_sameOutside {N m : ℕ} (x : Place N m) (a b : ℝ) {h g : Front}
    (hg : SameOutside m x h g) : boxWeight N a b g = boxWeight N a b h := by
  have hx := mem_Icc.1 x.2
  exact boxWeight_congr (fun z hz ↦ hg z (by omega)) fun z hz ↦ hg z (by omega)

open Classical in
/-- Windows: the weights agree and the move is symmetric. -/
theorem window_balance {N m : ℕ} (a b r : ℝ) (h g : Front) :
    boxWeight N a b h * ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        (if h.redraw w.1 w.2 = g then r else 0) =
      boxWeight N a b g * ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        if g.redraw w.1 w.2 = h then r else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  dsimp only
  rw [sum_redraw_symm m x h g r]
  by_cases hg : SameOutside m x h g
  · rw [boxWeight_of_sameOutside x a b hg]
  · have h2 : ∀ σ : Equiv.Perm (Fin (m + 1)), g.redraw x σ ≠ h := by
      rintro σ rfl
      exact hg (sameOutside_redraw _ σ g).symm
    rw [sum_congr rfl fun σ _ ↦ if_neg (h2 σ), sum_const_zero, mul_zero, mul_zero]

/-! ### Maxima minus minima -/

theorem sum_telescope (u : ℤ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ y ∈ Ioo (-(N : ℤ)) N, (u (y - 1) - u y) = u (-N) - u (N - 1) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have e : Ioo (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {0} := by
      ext y
      simp only [mem_Ioo, mem_singleton]
      omega
    rw [e, sum_singleton]
    norm_num
  | succ n hn ih =>
    have e : Ioo (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (n : ℤ) (insert (-(n : ℤ)) (Ioo (-(n : ℤ)) n)) := by
      ext y
      simp only [mem_Ioo, mem_insert]
      omega
    have h1 : (n : ℤ) ∉ insert (-(n : ℤ)) (Ioo (-(n : ℤ)) n) := by
      simp only [mem_Ioo, mem_insert]
      omega
    have h2 : -(n : ℤ) ∉ Ioo (-(n : ℤ)) (n : ℤ) := by
      simp only [mem_Ioo]
      omega
    have e1 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [e, sum_insert h1, sum_insert h2, ih, e1, e2]
    ring

/-- The number of maxima minus the number of minima is given by the first and the last step. -/
theorem sum_peak_sub_valley {N : ℕ} (hN : 0 < N) (h : Front) :
    ∑ y : Inner N, (if h.Peak y then (1 : ℝ) else 0) -
        ∑ y : Inner N, (if h.Valley y then 1 else 0) =
      (if h (-N + 1) = h (-N) + 1 then 1 else 0) - if h (N - 1) = h N + 1 then 0 else 1 := by
  have h1 : ∑ y ∈ Ioo (-(N : ℤ)) N, ((if h (y - 1 + 1) = h (y - 1) + 1 then (1 : ℝ) else 0) -
        if h (y + 1) = h y + 1 then 1 else 0) =
      (if h (-N + 1) = h (-N) + 1 then 1 else 0) -
        if h ((N : ℤ) - 1 + 1) = h (N - 1) + 1 then 1 else 0 :=
    sum_telescope (fun y ↦ if h (y + 1) = h y + 1 then 1 else 0) N hN
  have h2 : ∀ y : ℤ, (if h.Peak y then (1 : ℝ) else 0) - (if h.Valley y then 1 else 0) =
      (if h (y - 1 + 1) = h (y - 1) + 1 then 1 else 0) - if h (y + 1) = h y + 1 then 1 else 0 := by
    intro y
    have s1 := h.step y
    have s2 := h.step_left y
    rw [sub_add_cancel]
    by_cases a : h (y + 1) = h y + 1
    · have hp : ¬ h.Peak y := by
        rintro ⟨k1, k2⟩
        omega
      by_cases b : h y = h (y - 1) + 1
      · have hv : ¬ h.Valley y := by
          rintro ⟨k1, k2⟩
          omega
        rw [if_neg hp, if_neg hv, if_pos b, if_pos a] <;> norm_num
      · have hv : h.Valley y := And.intro a (by omega)
        rw [if_neg hp, if_pos hv, if_neg b, if_pos a] <;> norm_num
    · have hv : ¬ h.Valley y := by
        rintro ⟨k1, k2⟩
        omega
      by_cases b : h y = h (y - 1) + 1
      · have hp : h.Peak y := And.intro (by omega) (by omega)
        rw [if_pos hp, if_neg hv, if_pos b, if_neg a] <;> norm_num
      · have hp : ¬ h.Peak y := by
          rintro ⟨k1, k2⟩
          omega
        rw [if_neg hp, if_neg hv, if_neg b, if_neg a] <;> norm_num
  rw [← sum_sub_distrib, sum_congr rfl fun (y : Inner N) _ ↦ h2 y]
  refine (sum_coe_sort (Ioo (-(N : ℤ)) N) fun y : ℤ ↦
    ((if h (y - 1 + 1) = h (y - 1) + 1 then (1 : ℝ) else 0) -
      if h (y + 1) = h y + 1 then 1 else 0)).trans (h1.trans ?_)
  congr 1
  have s := h.step ((N : ℤ) - 1)
  rw [sub_add_cancel] at s ⊢
  split_ifs <;> first | omega | rfl

end Front

/-! ### The jumps and the rate of leaving -/

section Box

variable {N m : ℕ} {a b p q k : ℝ}

theorem sum_boxClock (f : BoxClock N m → ℝ) : ∑ i, f i =
    ∑ y, f (Sum.inl (Sum.inl y)) + ∑ y, f (Sum.inl (Sum.inr y)) +
      (f (Sum.inr (Sum.inl (Sum.inl true))) + f (Sum.inr (Sum.inl (Sum.inl false)))) +
      (f (Sum.inr (Sum.inl (Sum.inr true))) + f (Sum.inr (Sum.inl (Sum.inr false)))) +
      ∑ w, f (Sum.inr (Sum.inr w)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool]
  ring

open Classical in
theorem jump_boxRule (h g : Front) : (boxRule N m a b p q k).jump h g =
    ∑ y : Inner N, (if h.up y = g then p else 0) + ∑ y : Inner N, (if h.down y = g then q else 0) +
      ((if Front.liftLeft (-N) 1 h = g then p * stepUp (-a) else 0) +
        if Front.liftLeft (-N) (-1) h = g then q * stepUp a else 0) +
      ((if Front.liftRight N 1 h = g then p * stepUp b else 0) +
        if Front.liftRight N (-1) h = g then q * stepUp (-b) else 0) +
      ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        if h.redraw w.1 w.2 = g then k / ((m + 1)! : ℝ) else 0 := by
  rw [Rings.jump, sum_boxClock]
  rfl

theorem leave_boxRule {h : Front} (ht : Tidy N h) : (boxRule N m a b p q k).leave h =
    p * ∑ y : Inner N, (if h.Valley y then 1 else 0) +
      q * ∑ y : Inner N, (if h.Peak y then 1 else 0) +
      (if h (-N + 1) = h (-N) + 1 then p * stepUp (-a) else q * stepUp a) +
      (if h (N - 1) = h N + 1 then p * stepUp b else q * stepUp (-b)) +
      (boxRule N m a b 0 0 k).leave h := by
  classical
  obtain ⟨t1, t2⟩ := Front.tidy_iff.1 ht
  have hl : ∀ s : ℤ, s ≠ 0 → (Front.liftLeft (-N) s h = h ↔ ¬ h (-N + 1) = h (-N) + s) := by
    intro s hs
    constructor
    · intro e1 e2
      have e3 := Front.ext_iff'.1 e1 (-N)
      rw [Front.liftLeft_apply, if_pos le_rfl, if_pos e2] at e3
      omega
    · intro e
      refine Front.ext_iff'.2 fun x ↦ ?_
      rw [Front.liftLeft_apply, if_neg e]
      split_ifs with hx
      · rw [t1 x hx]
        ring
      · rfl
  have hr : ∀ s : ℤ, s ≠ 0 → (Front.liftRight N s h = h ↔ ¬ h (N - 1) = h N + s) := by
    intro s hs
    constructor
    · intro e1 e2
      have e3 := Front.ext_iff'.1 e1 N
      rw [Front.liftRight_apply, if_pos le_rfl, if_pos e2] at e3
      omega
    · intro e
      refine Front.ext_iff'.2 fun x ↦ ?_
      rw [Front.liftRight_apply, if_neg e]
      split_ifs with hx
      · rw [t2 x hx]
        ring
      · rfl
  have hu : ∀ y : ℤ, h.up y = h ↔ ¬ h.Valley y := by
    intro y
    constructor
    · intro e1 e2
      have e3 := Front.ext_iff'.1 e1 y
      rw [Front.up_apply, if_pos ⟨e2, rfl⟩] at e3
      omega
    · exact fun e ↦ if_neg e
  have hd : ∀ y : ℤ, h.down y = h ↔ ¬ h.Peak y := by
    intro y
    constructor
    · intro e1 e2
      have e3 := Front.ext_iff'.1 e1 y
      rw [Front.down_apply, if_pos ⟨e2, rfl⟩] at e3
      omega
    · exact fun e ↦ if_neg e
  have s1 := h.step (-N)
  have s2 := h.step_left N
  have key : ∀ p q : ℝ, (boxRule N m a b p q k).leave h =
      p * ∑ y : Inner N, (if h.Valley y then 1 else 0) +
      q * ∑ y : Inner N, (if h.Peak y then 1 else 0) +
      (if h (-N + 1) = h (-N) + 1 then p * stepUp (-a) else q * stepUp a) +
      (if h (N - 1) = h N + 1 then p * stepUp b else q * stepUp (-b)) +
      ∑ w : Place N m × Equiv.Perm (Fin (m + 1)),
        if h.redraw w.1 w.2 = h then 0 else k / ((m + 1)! : ℝ) := by
    intro p q
    rw [Rings.leave, sum_boxClock, mul_sum, mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
      ?_) rfl
    · refine sum_congr rfl fun y _ ↦ ?_
      change (if h.up y = h then 0 else p) = _
      by_cases e : h.Valley y
      · rw [if_pos e, if_neg fun e' ↦ (hu y).1 e' e, mul_one]
      · rw [if_neg e, if_pos ((hu y).2 e), mul_zero]
    · refine sum_congr rfl fun y _ ↦ ?_
      change (if h.down y = h then 0 else q) = _
      by_cases e : h.Peak y
      · rw [if_pos e, if_neg fun e' ↦ (hd y).1 e' e, mul_one]
      · rw [if_neg e, if_pos ((hd y).2 e), mul_zero]
    · change (if Front.liftLeft (-N) 1 h = h then 0 else p * stepUp (-a)) +
        (if Front.liftLeft (-N) (-1) h = h then 0 else q * stepUp a) = _
      by_cases e : h (-N + 1) = h (-N) + 1
      · rw [if_pos e, if_neg fun e' ↦ (hl 1 one_ne_zero).1 e' e,
          if_pos ((hl (-1) (by norm_num)).2 (by omega)), add_zero]
      · rw [if_neg e, if_pos ((hl 1 one_ne_zero).2 e),
          if_neg fun e' ↦ (hl (-1) (by norm_num)).1 e' (by omega), zero_add]
    · change (if Front.liftRight N 1 h = h then 0 else p * stepUp b) +
        (if Front.liftRight N (-1) h = h then 0 else q * stepUp (-b)) = _
      by_cases e : h (N - 1) = h N + 1
      · rw [if_pos e, if_neg fun e' ↦ (hr 1 one_ne_zero).1 e' e,
          if_pos ((hr (-1) (by norm_num)).2 (by omega)), add_zero]
      · rw [if_neg e, if_pos ((hr 1 one_ne_zero).2 e),
          if_neg fun e' ↦ (hr (-1) (by norm_num)).1 e' (by omega), zero_add]
  have h0 := key 0 0
  simp only [zero_mul, ite_self, add_zero, zero_add] at h0
  rw [key p q, h0]

/-- **The adjoint of the growth rule.** -/
theorem isAdjoint_boxRule (hN : 0 < N) (m : ℕ) (a b p q k : ℝ) :
    Rings.IsAdjoint (boxWeight N a b) (boxRule N m a b p q k) (boxRule N m a b q p k)
      ((p - q) * cornerRate a b) where
  jump_eq h g hne := by
    rw [jump_boxRule, jump_boxRule]
    have a1 := Front.inner_balance (N := N) a b p hne
    have a2 := Front.inner_balance (N := N) a b q hne.symm
    have b1 := Front.left_balance hN a b p hne
    have b2 := Front.left_balance hN a b q hne.symm
    have c1 := Front.right_balance hN a b p hne
    have c2 := Front.right_balance hN a b q hne.symm
    have d := Front.window_balance (N := N) (m := m) a b (k / ((m + 1)! : ℝ)) h g
    linear_combination a1 - a2 + b1 - b2 + c1 - c2 + d
  leave_eq h := by
    by_cases ht : Tidy N h
    · have h1 := Front.sum_peak_sub_valley hN h
      rw [leave_boxRule (p := q) (q := p) ht, leave_boxRule (p := p) (q := q) ht, cornerRate_eq,
        stepUp_neg, stepUp_neg]
      congr 1
      split_ifs at h1 ⊢ <;> linear_combination (p - q) * h1
    · rw [Front.boxWeight_of_not_tidy ht, zero_mul, zero_mul]

/-- **The adjoint semigroup in the box.**  This is the statement `AdjointRule`. -/
theorem adjointRule (N m : ℕ) (a b p q k t M : ℝ) (F G : Front → ℝ) (hN : 0 < N) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hk : 0 ≤ k) (ht : 0 ≤ t) (hF : ∀ h, |F h| ≤ M)
    (hG : Summable fun h ↦ boxWeight N a b h * |G h|) :
    (Summable fun h ↦ boxWeight N a b h * |(boxRule N m a b p q k).semi t G h|) ∧
      ∑' h, boxWeight N a b h * (F h * (boxRule N m a b p q k).semi t G h) =
        Real.exp ((p - q) * cornerRate a b * t) *
          ∑' h, boxWeight N a b h * ((boxRule N m a b q p k).semi t F h * G h) :=
  (isAdjoint_boxRule hN m a b p q k).pairing (Front.boxWeight_nonneg N a b)
    (boxRule_nonneg hp hq hk) (boxRule_nonneg hq hp hk) ht hG hF

/-- **The measure of the box grows at the rate of the corner.**  For `a = b` it is invariant. -/
theorem sum_boxWeight_semi (hN : 0 < N) (hp : 0 ≤ p) (hq : 0 ≤ q) (hk : 0 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    {G : Front → ℝ} (hG : Summable fun h ↦ boxWeight N a b h * |G h|) :
    ∑' h, boxWeight N a b h * (boxRule N m a b p q k).semi t G h =
      Real.exp ((p - q) * cornerRate a b * t) * ∑' h, boxWeight N a b h * G h :=
  (isAdjoint_boxRule hN m a b p q k).sum_semi (Front.boxWeight_nonneg N a b)
    (boxRule_nonneg hp hq hk) (boxRule_nonneg hq hp hk) ht hG

end Box

end FiniteRangeExclusion.Growth
