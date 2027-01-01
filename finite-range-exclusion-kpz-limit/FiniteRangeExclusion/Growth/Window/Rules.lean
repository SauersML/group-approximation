/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Loops.Exchange
public import FiniteRangeExclusion.Growth.Window.Exclusion
public import FiniteRangeExclusion.Growth.Window.RuleStatement

/-!
# The two rules with Poisson clocks: jumps back, adjoints, generators

A jump of a particle from step `i` to step `i + v` can be undone by the jump from `i + v` to `i`
(`allowed_jumpPath`).  So the exclusion process with the time reversed is again an exclusion process
(`isAdjoint_exclusion`); the rates at which a height function is left agree because on a ring there are
as many steps `i` with a particle on `i` and none on `i + v` as the other way round.  For a balanced matrix
in all windows the adjoint is the one of the transposed matrix (`isAdjoint_window`).

`gen_exclusion`, `gen_window`, `gen_strongRule`: the generators are the operators in the other files.
-/

@[expose] public section

set_option autoImplicit false

open Finset Matrix

namespace FiniteRangeExclusion.Growth

/-! ### Two rules at once -/

namespace Rings

variable {Ω I J I' J' : Type*} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']

theorem both_jump (A : Rings Ω I) (B : Rings Ω J) (x y : Ω) :
    (A.both B).jump x y = A.jump x y + B.jump x y :=
  Fintype.sum_sum_type _

theorem both_leave (A : Rings Ω I) (B : Rings Ω J) (x : Ω) :
    (A.both B).leave x = A.leave x + B.leave x :=
  Fintype.sum_sum_type _

theorem both_kernel (A : Rings Ω I) (B : Rings Ω J) (x y : Ω) :
    (A.both B).kernel x y = A.kernel x y + B.kernel x y :=
  Fintype.sum_sum_type _

theorem both_gen (A : Rings Ω I) (B : Rings Ω J) : (A.both B).gen = A.gen + B.gen :=
  LinearMap.ext fun f ↦ funext fun x ↦
    ((A.both B).gen_apply f x).trans (Fintype.sum_sum_type _)

theorem both_isAdjoint {μ : Ω → ℝ} {A : Rings Ω I} {B : Rings Ω J} {A' : Rings Ω I'}
    {B' : Rings Ω J'} (hA : IsAdjoint μ A A' 0) (hB : IsAdjoint μ B B' 0) :
    IsAdjoint μ (A.both B) (A'.both B') 0 where
  jump_eq x y h := by
    rw [both_jump, both_jump, mul_add, mul_add, hA.jump_eq x y h, hB.jump_eq x y h]
  leave_eq x := by
    rw [both_leave, both_leave, mul_add, hA.leave_eq x, hB.leave_eq x]
    ring

/-- The generator of a mixture. -/
theorem blend_gen (A : Rings Ω I) (B : Rings Ω J) (k : ℝ) :
    (A.blend B k).gen = (1 - k) • A.gen + k • B.gen := by
  refine LinearMap.ext fun f ↦ funext fun x ↦
    ((A.blend B k).gen_apply f x).trans ((Fintype.sum_sum_type _).trans ?_)
  change ∑ i, (1 - k) * A.rate i * (f (A.move i x) - f x) +
      ∑ j, k * B.rate j * (f (B.move j x) - f x) =
    (1 - k) * ∑ i, A.rate i * (f (A.move i x) - f x) + k * ∑ j, B.rate j * (f (B.move j x) - f x)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _)
    (Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _)

/-- If each clock of `R` has a clock of `R'` with the same rate that undoes its moves, then the jumps of `R'`
are those of `R` with the time reversed. -/
theorem jump_eq_of_equiv {R : Rings Ω I} {R' : Rings Ω I'} (φ : I ≃ I') {x y : Ω}
    (hrate : ∀ i, R.rate i = R'.rate (φ i))
    (h : ∀ i, R.rate i ≠ 0 → (R.move i x = y ↔ R'.move (φ i) y = x)) :
    R.jump x y = R'.jump y x := by
  classical
  unfold jump
  refine Fintype.sum_equiv φ _ _ fun i ↦ ?_
  rw [← hrate i]
  by_cases h0 : R.rate i = 0
  · rw [h0, ite_self, ite_self]
  · exact if_congr (h i h0) rfl rfl

theorem jump_nonneg {R : Rings Ω I} (hR : R.Nonneg) (x y : Ω) : 0 ≤ R.jump x y := by
  unfold jump
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact hR i
  · exact le_rfl

omit [Fintype I] [Fintype J] in
/-- A mixture of two rules with nonnegative rates has nonnegative rates. -/
theorem blend_nonneg {A : Rings Ω I} {B : Rings Ω J} (hA : A.Nonneg) (hB : B.Nonneg) {k : ℝ}
    (h0 : 0 ≤ k) (h1 : k ≤ 1) : (A.blend B k).Nonneg := by
  rintro (i | j)
  · exact mul_nonneg (sub_nonneg.2 h1) (hA i)
  · exact mul_nonneg h0 (hB j)

/-- The generator on complex functions, by real and imaginary part. -/
theorem sum_rate_complex (R : Rings Ω I) (G : Ω → ℂ) (x : Ω) :
    ∑ i, (R.rate i : ℂ) * (G (R.move i x) - G x) =
      ⟨R.gen (fun y ↦ (G y).re) x, R.gen (fun y ↦ (G y).im) x⟩ := by
  refine Complex.ext ?_ ?_
  · rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.re_ofReal_mul, Complex.sub_re]
  · rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.im_ofReal_mul, Complex.sub_im]

end Rings

namespace Window

variable {N m r : ℕ}

/-! ### Jumps and jumps back -/

/-- A jump of at most `r` steps fits into a window with `r + 1` steps. -/
theorem exists_places (i : ZMod N) (v : ℤ) (hv : v.natAbs ≤ r) :
    ∃ (x : ZMod N) (a b : Fin (r + 1)), x + ((a : ℕ) : ZMod N) = i ∧
      ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) = v := by
  rcases le_total 0 v with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨i, ⟨0, Nat.succ_pos r⟩, ⟨n, by omega⟩, ?_, ?_⟩
    · change i + ((0 : ℕ) : ZMod N) = i
      rw [Nat.cast_zero, add_zero]
    · change ((n : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = v
      omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h)
    refine ⟨i - (n : ZMod N), ⟨n, by omega⟩, ⟨0, Nat.succ_pos r⟩, ?_, ?_⟩
    · change i - (n : ZMod N) + ((n : ℕ) : ZMod N) = i
      exact sub_add_cancel _ _
    · change ((0 : ℕ) : ℤ) - ((n : ℕ) : ℤ) = v
      omega

theorem add_cast_neg (i : ZMod N) (v : ℤ) : i + (v : ZMod N) + ((-v : ℤ) : ZMod N) = i := by
  rw [Int.cast_neg]
  exact add_neg_cancel_right _ _

/-- **A jump can be undone.** -/
theorem hop_back [NeZero N] (hr : r + 1 < N) {h : ZMod N → ℤ} (hh : Loops.IsHeight h) {i : ZMod N}
    {v : ℤ} (hv : v.natAbs ≤ r) (hD : Loops.Down h i) (hU : Loops.Up h (i + (v : ZMod N))) :
    Loops.IsHeight (Loops.hop i v h) ∧ Loops.Down (Loops.hop i v h) (i + (v : ZMod N)) ∧
      Loops.Up (Loops.hop i v h) i ∧
      Loops.hop (i + (v : ZMod N)) (-v) (Loops.hop i v h) = h := by
  obtain ⟨x, a, b, hi, hab⟩ := exists_places i v hv
  subst hi
  subst hab
  rw [Loops.add_sub_window] at hU ⊢
  rw [neg_sub]
  have ha : Loops.steps (r + 1) x h a = false := (Loops.steps_eq_false hh x a).2 hD
  have hb : Loops.steps (r + 1) x h b = true := (Loops.steps_eq_true x b).2 hU
  have hr' := Loops.rise_comp (Loops.steps (r + 1) x h) (Equiv.swap a b)
  obtain ⟨h', hh'⟩ : ∃ h', h' = Loops.put x (Loops.steps (r + 1) x h ∘ Equiv.swap a b) h :=
    ⟨_, rfl⟩
  have e1 : Loops.hop (x + ((a : ℕ) : ZMod N)) (((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) h = h' :=
    (hh'.trans (Loops.put_swap hh hr x a b ha hb)).symm
  rw [e1]
  have s' : Loops.steps (r + 1) x h' = Loops.steps (r + 1) x h ∘ Equiv.swap a b := by
    rw [hh', Loops.steps_put hh hr hr']
  have i' : Loops.IsHeight h' := by
    rw [hh']
    exact Loops.isHeight_put hh hr hr'
  have ha' : Loops.steps (r + 1) x h' a = true := by
    rw [s', Function.comp_apply, Equiv.swap_apply_left, hb]
  have hb' : Loops.steps (r + 1) x h' b = false := by
    rw [s', Function.comp_apply, Equiv.swap_apply_right, ha]
  refine ⟨i', (Loops.steps_eq_false i' x b).1 hb', (Loops.steps_eq_true x a).1 ha', ?_⟩
  rw [← Loops.put_swap i' hr x b a hb' ha', s', Equiv.swap_comm b a, Loops.comp_swap_comp_swap, hh',
    Loops.put_put, Loops.put_steps hh]

theorem jumpPath_pos {i : ZMod N} {v : ℤ} {h : RingHeight N}
    (e : Allowed i v h ∧ Loops.IsHeight (Loops.hop i v h.1)) :
    jumpPath i v h = ⟨Loops.hop i v h.1, e.2⟩ :=
  dif_pos e

theorem jumpPath_neg {i : ZMod N} {v : ℤ} {h : RingHeight N} (e : ¬ Allowed i v h) :
    jumpPath i v h = h :=
  dif_neg fun h1 ↦ e h1.1

theorem not_allowed_back {i : ZMod N} {v : ℤ} {h : RingHeight N} (e : Allowed i v h) :
    ¬ Allowed (i + (v : ZMod N)) (-v) h := by
  intro e'
  have h1 : h.1 (i + 1) = h.1 i - 1 := e.1
  have h2 := e'.2
  rw [add_cast_neg] at h2
  have h3 : h.1 (i + 1) = h.1 i + 1 := h2
  omega

section Jumps

variable [NeZero N] {i : ZMod N} {v : ℤ} {h g : RingHeight N}

theorem jumpPath_val (hr : r + 1 < N) (hv : v.natAbs ≤ r) (e : Allowed i v h) :
    (jumpPath i v h).1 = Loops.hop i v h.1 := by
  have h1 : Allowed i v h ∧ Loops.IsHeight (Loops.hop i v h.1) :=
    ⟨e, (hop_back hr h.2 hv e.1 e.2).1⟩
  unfold jumpPath
  rw [dif_pos h1]

theorem allowed_jumpPath (hr : r + 1 < N) (hv : v.natAbs ≤ r) (e : Allowed i v h) :
    Allowed (i + (v : ZMod N)) (-v) (jumpPath i v h) ∧
      jumpPath (i + (v : ZMod N)) (-v) (jumpPath i v h) = h := by
  obtain ⟨-, h2, h3, h4⟩ := hop_back hr h.2 hv e.1 e.2
  have e1 := jumpPath_val hr hv e
  have h5 : Allowed (i + (v : ZMod N)) (-v) (jumpPath i v h) := by
    constructor
    · rw [e1]
      exact h2
    · rw [add_cast_neg, e1]
      exact h3
  refine ⟨h5, Subtype.ext ?_⟩
  rw [jumpPath_val hr (by rwa [Int.natAbs_neg]) h5, e1, h4]

theorem jumpPath_ne (hr : r + 1 < N) (hv : v.natAbs ≤ r) (e : Allowed i v h) :
    jumpPath i v h ≠ h := by
  intro h1
  have h2 := (allowed_jumpPath hr hv e).1
  rw [h1] at h2
  exact not_allowed_back e h2

theorem jumpPath_eq_back (hr : r + 1 < N) (hv : v.natAbs ≤ r) (hne : h ≠ g)
    (e : jumpPath i v h = g) : jumpPath (i + (v : ZMod N)) (-v) g = h := by
  by_cases h1 : Allowed i v h
  · rw [← e]
    exact (allowed_jumpPath hr hv h1).2
  · exact absurd ((jumpPath_neg h1).symm.trans e) hne

end Jumps

/-! ### The adjoint of the exclusion process -/

theorem ite_sub_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if Q ∧ ¬ P then (1 : ℝ) else 0) - (if P ∧ ¬ Q then (1 : ℝ) else 0) =
      (if Q then (1 : ℝ) else 0) - if P then (1 : ℝ) else 0 := by
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

variable [NeZero N]

/-- On a ring there are as many steps `i` with a particle on `i` and none on `i + v` as steps with a
particle on `i + v` and none on `i`. -/
theorem sum_allowed (h : RingHeight N) (v : ℤ) :
    ∑ i : ZMod N, (if Allowed (i + (v : ZMod N)) (-v) h then (1 : ℝ) else 0) =
      ∑ i : ZMod N, if Allowed i v h then (1 : ℝ) else 0 := by
  have hup : ∀ i, Loops.Up h.1 i ↔ ¬ Loops.Down h.1 i := fun i ↦
    ⟨fun a b ↦ (h.2.not_up i).2 b a, fun a ↦ not_not.1 fun b ↦ a ((h.2.not_up i).1 b)⟩
  have key : ∀ i, (if Allowed (i + (v : ZMod N)) (-v) h then (1 : ℝ) else 0) -
      (if Allowed i v h then (1 : ℝ) else 0) =
        (if Loops.Down h.1 (i + (v : ZMod N)) then (1 : ℝ) else 0) -
          if Loops.Down h.1 i then (1 : ℝ) else 0 := by
    intro i
    have e1 : Allowed (i + (v : ZMod N)) (-v) h ↔
        Loops.Down h.1 (i + (v : ZMod N)) ∧ ¬ Loops.Down h.1 i := by
      refine and_congr Iff.rfl ?_
      rw [add_cast_neg]
      exact hup i
    have e2 : Allowed i v h ↔ Loops.Down h.1 i ∧ ¬ Loops.Down h.1 (i + (v : ZMod N)) :=
      and_congr Iff.rfl (hup _)
    rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    exact ite_sub_ite _ _
  have s : ∑ i : ZMod N, (if Loops.Down h.1 (i + (v : ZMod N)) then (1 : ℝ) else 0) =
      ∑ i : ZMod N, if Loops.Down h.1 i then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.addRight (v : ZMod N)) fun i ↦
      if Loops.Down h.1 i then (1 : ℝ) else 0
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ key i,
    Finset.sum_sub_distrib, s, sub_self]

/-- The rate at which clocks with allowed jumps ring. -/
theorem leave_eq_sum {q : ℤ →₀ ℝ} (R : Rings (RingHeight N) (ZMod N × q.support))
    (hrate : ∀ e, R.rate e = q e.2.1) (h : RingHeight N) (P : ZMod N → ℤ → Prop)
    [∀ i v, Decidable (P i v)] (h1 : ∀ i (v : q.support), P i v.1 → R.move (i, v) h ≠ h)
    (h2 : ∀ i (v : q.support), ¬ P i v.1 → R.move (i, v) h = h) :
    R.leave h = ∑ v : q.support, q v.1 * ∑ i : ZMod N, if P i v.1 then (1 : ℝ) else 0 := by
  unfold Rings.leave
  refine (Fintype.sum_prod_type _).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases e : P i v.1
  · rw [if_neg (h1 i v e), if_pos e, mul_one]
    exact hrate (i, v)
  · rw [if_pos (h2 i v e), if_neg e, mul_zero]

/-- **The exclusion process with the time reversed.** -/
theorem isAdjoint_exclusion (hr : r + 1 < N) {q : ℤ →₀ ℝ} (hq : ∀ v, q v ≠ 0 → v.natAbs ≤ r) :
    Rings.IsAdjoint (fun _ ↦ 1) (exclusionRings N q) (exclusionBack N q) 0 where
  jump_eq h g hne := by
    rw [one_mul, one_mul]
    refine Rings.jump_eq_of_equiv (Equiv.refl _) (fun e ↦ rfl) fun e _ ↦ ?_
    have hv := hq e.2.1 (Finsupp.mem_support_iff.1 e.2.2)
    refine ⟨fun h1 ↦ jumpPath_eq_back (i := e.1) (v := e.2.1) hr hv hne h1, fun h1 ↦ ?_⟩
    have h2 := jumpPath_eq_back (i := e.1 + ((e.2.1 : ℤ) : ZMod N)) (v := -e.2.1) hr
      (by rwa [Int.natAbs_neg]) hne.symm h1
    rw [add_cast_neg, neg_neg] at h2
    exact h2
  leave_eq h := by
    rw [one_mul, one_mul, add_zero]
    have hv : ∀ v : q.support, v.1.natAbs ≤ r := fun v ↦
      hq v.1 (Finsupp.mem_support_iff.1 v.2)
    rw [leave_eq_sum (exclusionRings N q) (fun e ↦ rfl) h (fun i v ↦ Allowed i v h)
        (fun i v e ↦ jumpPath_ne hr (hv v) e) fun i v e ↦ jumpPath_neg e,
      leave_eq_sum (exclusionBack N q) (fun e ↦ rfl) h
        (fun i v ↦ Allowed (i + (v : ZMod N)) (-v) h)
        (fun i v e ↦ jumpPath_ne hr (by rw [Int.natAbs_neg]; exact hv v) e)
        fun i v e ↦ jumpPath_neg e]
    exact Finset.sum_congr rfl fun v _ ↦ congrArg (q v.1 * ·) (sum_allowed h v.1)

/-! ### The adjoint of a balanced matrix in all windows -/

theorem window_move_back (hN : m + 1 < N) {x : ZMod N} {s t : Steps m} {h g : RingHeight N}
    (e : SameEnds s t) (hne : h ≠ g)
    (h3 : (if stepsAt m x h = s then insertPath x t h else h) = g) :
    (if stepsAt m x g = t then insertPath x s g else g) = h := by
  by_cases h4 : stepsAt m x h = s
  · rw [if_pos h4] at h3
    have e' : SameEnds (stepsAt m x h) t := by
      rw [h4]
      exact e
    have h5 : stepsAt m x g = t := by
      rw [← h3]
      exact stepsAt_insertPath hN e'
    rw [if_pos h5, ← h3, insertPath_insertPath hN e' e.symm, ← h4, insertPath_self hN]
  · exact absurd ((if_neg h4).symm.trans h3) hne

theorem sum_off_diag {K : Matrix (Steps m) (Steps m) ℝ} {s : Steps m} (h : ∑ t, K s t = 0) :
    ∑ t, (if s = t then 0 else K s t) = -K s s := by
  have e : ∀ t, (if s = t then 0 else K s t) = K s t - if s = t then K s t else 0 := by
    intro t
    split_ifs
    · rw [sub_self]
    · rw [sub_zero]
  rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_sub_distrib, h, Finset.sum_ite_eq,
    if_pos (mem_univ s), zero_sub]

/-- The rate at which a height function is left. -/
theorem leave_window (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ} (hK : Balanced K)
    (h : RingHeight N) :
    (windowRings N K).leave h = ∑ x : ZMod N, -K (stepsAt m x h) (stepsAt m x h) := by
  unfold Rings.leave
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ ↦ ?_)
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_eq_single (stepsAt m x h) (fun s _ hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_)
    fun h0 ↦ absurd (mem_univ _) h0).trans ?_
  · have h1 : (windowRings N K).move (x, s, t) h = h := if_neg (Ne.symm hs)
    exact if_pos h1
  · rw [← sum_off_diag (hK.row_sum (stepsAt m x h))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : stepsAt m x h = t
    · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = 0 := if_pos h1
      rw [if_pos h1, r1, ite_self]
    · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = K (stepsAt m x h) t := if_neg h1
      rw [if_neg h1, r1]
      by_cases h2 : K (stepsAt m x h) t = 0
      · rw [h2, ite_self]
      · refine if_neg fun h4 ↦ h1 ?_
        have h5 : (windowRings N K).move (x, stepsAt m x h, t) h = insertPath x t h := if_pos rfl
        have h6 := stepsAt_insertPath hN (hK.sameEnds _ _ h2)
        rw [← h5, h4] at h6
        exact h6

/-- **The adjoint of a balanced matrix in all windows.** -/
theorem isAdjoint_window (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ} (hK : Balanced K) :
    Rings.IsAdjoint (fun _ ↦ 1) (windowRings N K) (windowRings N Kᵀ) 0 where
  jump_eq h g hne := by
    rw [one_mul, one_mul]
    refine Rings.jump_eq_of_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) ?_ ?_
    · rintro ⟨x, s, t⟩
      change (if s = t then 0 else K s t) = if t = s then 0 else K s t
      by_cases h1 : s = t
      · rw [if_pos h1, if_pos h1.symm]
      · rw [if_neg h1, if_neg (Ne.symm h1)]
    · rintro ⟨x, s, t⟩ h1
      have h2 : ¬ s = t := fun h3 ↦ h1 (if_pos h3)
      have h3 : (windowRings N K).rate (x, s, t) = K s t := if_neg h2
      rw [h3] at h1
      have e := hK.sameEnds s t h1
      exact ⟨fun h4 ↦ window_move_back hN e hne h4,
        fun h4 ↦ window_move_back hN e.symm hne.symm h4⟩
  leave_eq h := by
    rw [one_mul, one_mul, add_zero, leave_window hN hK, leave_window hN hK.transpose]
    rfl

/-! ### The generators -/

/-- The generator of the exclusion process. -/
theorem gen_exclusion (hr : r + 1 < N) {q : ℤ →₀ ℝ} (hq : ∀ v, q v ≠ 0 → v.natAbs ≤ r) :
    (exclusionRings N q).gen = exclusionOp N q := by
  refine LinearMap.ext fun G ↦ funext fun h ↦
    ((exclusionRings N q).gen_apply G h).trans ((Fintype.sum_prod_type _).trans ?_)
  change _ = ∑ i, ∑ v ∈ q.support, q v * Loops.jump i v (extend G) h.1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Eq.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
    (Finset.sum_attach q.support fun v ↦ q v * Loops.jump i v (extend G) h.1)
  refine congrArg (q v.1 * ·) ?_
  change G (jumpPath i v.1 h) - G h = Loops.jump i v.1 (extend G) h.1
  have hv := hq v.1 (Finsupp.mem_support_iff.1 v.2)
  by_cases e : Allowed i v.1 h
  · have h1 : Loops.jump i v.1 (extend G) h.1 =
        extend G (Loops.hop i v.1 h.1) - extend G h.1 := if_pos e
    rw [h1, ← jumpPath_val hr hv e, extend_val, extend_val]
  · have h1 : Loops.jump i v.1 (extend G) h.1 = 0 := if_neg e
    rw [h1, jumpPath_neg e, sub_self]

/-- The generator of a matrix in all windows. -/
theorem gen_window (hN : m + 1 < N) {K : Matrix (Steps m) (Steps m) ℝ} (hK : Balanced K) :
    (windowRings N K).gen = total N K := by
  refine LinearMap.ext fun G ↦ funext fun h ↦
    ((windowRings N K).gen_apply G h).trans ((Fintype.sum_prod_type _).trans ?_)
  rw [total_apply]
  refine Finset.sum_congr rfl fun x _ ↦ (Fintype.sum_prod_type _).trans ?_
  refine (Finset.sum_eq_single (stepsAt m x h) (fun s _ hs ↦ Finset.sum_eq_zero fun t _ ↦ ?_)
    fun h0 ↦ absurd (mem_univ _) h0).trans ?_
  · have h1 : (windowRings N K).move (x, s, t) h = h := if_neg (Ne.symm hs)
    rw [h1, sub_self, mul_zero]
  · have e : ∀ t, (windowRings N K).rate (x, stepsAt m x h, t) *
        (G ((windowRings N K).move (x, stepsAt m x h, t) h) - G h) =
          K (stepsAt m x h) t * G (insertPath x t h) - K (stepsAt m x h) t * G h := by
      intro t
      have h1 : (windowRings N K).move (x, stepsAt m x h, t) h = insertPath x t h := if_pos rfl
      rw [h1]
      by_cases h2 : stepsAt m x h = t
      · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = 0 := if_pos h2
        rw [r1, zero_mul, ← h2, insertPath_self hN, sub_self]
      · have r1 : (windowRings N K).rate (x, stepsAt m x h, t) = K (stepsAt m x h) t := if_neg h2
        rw [r1, mul_sub]
    rw [Finset.sum_congr rfl fun t _ ↦ e t, Finset.sum_sub_distrib, ← Finset.sum_mul, hK.row_sum,
      zero_mul, sub_zero]
    rfl

theorem natAbs_le_of_single {v : ℤ} (h : Finsupp.single (1 : ℤ) (1 : ℝ) v ≠ 0) (hr : 1 ≤ r) :
    v.natAbs ≤ r := by
  have h1 : 1 = v := by
    by_contra h2
    exact h (Finsupp.single_eq_of_ne (Ne.symm h2))
  rw [← h1]
  exact hr

/-- The generator of growth with strong moves. -/
theorem gen_strongRule (hN : m + 1 < N) (hN' : 2 < N) :
    (strongRule N m).gen = grow N + total N (strong m - 1) := by
  have h1 : (exclusionRings N (Finsupp.single 1 1)).gen = grow N := by
    rw [gen_exclusion (r := 1) (q := Finsupp.single 1 1) hN' fun v h ↦ natAbs_le_of_single h le_rfl]
    exact LinearMap.ext fun G ↦ funext fun h ↦ (grow_eq hN' G h).symm
  rw [strongRule, Rings.both_gen, h1, gen_window hN (balanced_strong_sub_one m)]

theorem isAdjoint_strongRule (hN : m + 1 < N) (hN' : 2 < N) :
    Rings.IsAdjoint (fun _ ↦ 1) (strongRule N m) (strongBack N m) 0 :=
  Rings.both_isAdjoint
    (isAdjoint_exclusion (r := 1) (q := Finsupp.single 1 1) hN' fun _ h ↦ natAbs_le_of_single h le_rfl)
    (isAdjoint_window hN (balanced_strong_sub_one m))

end Window

end FiniteRangeExclusion.Growth
