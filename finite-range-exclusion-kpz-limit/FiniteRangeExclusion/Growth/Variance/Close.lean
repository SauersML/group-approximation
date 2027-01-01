/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Positivity
public import FiniteRangeExclusion.Growth.Variance.Exact
public import FiniteRangeExclusion.Growth.Variance.Mix

/-!
# The two ends of a long window do not matter at its middle

The window has the sites `0, ..., 2 * M`, the origin is `M`.  Let the same clocks drive the rule
`opened`, in which the two ends rise at rates `l, r ≤ 1`, and the rule in which they do not.  For two
states `h`, `g` let `far M h g` be the sum of `2 ^ (-|x - M|) * (h x - g x) ^ 2` over all sites and of
`2 ^ (-M) * (|h x - g x| + 2) ^ 2` for the two ends.  After a clock has rung at an inner site the
difference there is at most the largest of the three old ones, so the generator increases `far` at
most by the factor `4` (`gen_far_le`).  It starts at `8 * 2 ^ (-M)`.  So at time `t` the mean of the
squared difference at the origin is at most `8 * 2 ^ (-M) * exp (4 * t)`.

* `opened_le_frozen`, `frozen_le_opened`: what this says for functions of the height at the origin.
* `frozen_le_opened_of_mono`: for increasing functions one direction has no error.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

open Rings

/-! ### Reachable states -/

/-- The clocks at the ends do nothing. -/
def idle (n : ℕ) : Fin (n - 1) ⊕ Bool → (ℕ → ℤ) → ℕ → ℤ :=
  Sum.elim (fun j ↦ raise j) fun _ h ↦ h

section Reach

variable {n : ℕ} {l r : ℝ}

theorem slow_opened (hn : 0 < n) (i : Fin (n - 1) ⊕ Bool) {h : ℕ → ℤ} (hh : Slow n h) :
    Slow n ((opened n l r).move i h) ∧ ∀ x, h x ≤ (opened n l r).move i h x := by
  rcases i with j | b
  · have hj : (j : ℕ) + 1 < n := by have := j.isLt; omega
    exact ⟨slow_raise hj hh, le_raise hj hh⟩
  · cases b
    · exact ⟨slow_raiseLeft hh, le_raiseLeft hn hh⟩
    · exact ⟨slow_raiseRight hh, le_raiseRight hn hh⟩

theorem slow_idle (i : Fin (n - 1) ⊕ Bool) {h : ℕ → ℤ} (hh : Slow n h) :
    Slow n (idle n i h) ∧ ∀ x, h x ≤ idle n i h x := by
  rcases i with j | b
  · have hj : (j : ℕ) + 1 < n := by have := j.isLt; omega
    exact ⟨slow_raise hj hh, le_raise hj hh⟩
  · exact ⟨hh, fun _ ↦ le_rfl⟩

theorem slow_run {I : Type*} {R : Rings (ℕ → ℤ) I}
    (hR : ∀ i h, Slow n h → Slow n (R.move i h) ∧ ∀ x, h x ≤ R.move i h x) (k : List I) :
    ∀ h, Slow n h → Slow n (R.run h k) ∧ ∀ x, h x ≤ R.run h k x := by
  induction k with
  | nil => exact fun h hh ↦ ⟨hh, fun _ ↦ le_rfl⟩
  | cons i k ih =>
    intro h hh
    have h1 := hR i h hh
    have h2 := ih _ h1.1
    exact ⟨h2.1, fun x ↦ (h1.2 x).trans (h2.2 x)⟩

/-- On the sites up to `n` the heights lie between `-K` and `K`. -/
def Size (n : ℕ) (h : ℕ → ℤ) (K : ℤ) : Prop :=
  ∀ x ≤ n, -K ≤ h x ∧ h x ≤ K

theorem exists_size (n : ℕ) (h : ℕ → ℤ) : ∃ K, 0 ≤ K ∧ Size n h K := by
  refine ⟨∑ x ∈ range (n + 1), |h x|, sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  have h1 : |h x| ≤ ∑ x ∈ range (n + 1), |h x| :=
    single_le_sum (f := fun x ↦ |h x|) (fun _ _ ↦ abs_nonneg _) (mem_range.2 (by omega))
  exact abs_le.1 h1

theorem size_raise {j : ℕ} (hj : j + 1 < n) {h : ℕ → ℤ} {K : ℤ} (hh : Size n h K) :
    Size n (raise j h) (K + 2) := by
  intro x hx
  have h1 := hh x hx
  have h2 := hh j (by omega)
  have h3 := hh (j + 1) (by omega)
  have h4 := hh (j + 2) (by omega)
  rw [raise_apply]
  split_ifs <;> omega

theorem size_opened (hn : 0 < n) (i : Fin (n - 1) ⊕ Bool) {h : ℕ → ℤ} {K : ℤ}
    (hh : Size n h K) : Size n ((opened n l r).move i h) (K + 2) := by
  rcases i with j | b
  · exact size_raise (by have := j.isLt; omega) hh
  · intro x hx
    have h1 := hh x hx
    cases b
    · have h2 := hh 0 (by omega)
      have h3 := hh 1 (by omega)
      change -(K + 2) ≤ raiseLeft h x ∧ raiseLeft h x ≤ K + 2
      rw [raiseLeft_apply]
      split_ifs <;> omega
    · have h2 := hh n le_rfl
      have h3 := hh (n - 1) (by omega)
      change -(K + 2) ≤ raiseRight n h x ∧ raiseRight n h x ≤ K + 2
      rw [raiseRight_apply]
      split_ifs <;> omega

theorem size_idle (i : Fin (n - 1) ⊕ Bool) {h : ℕ → ℤ} {K : ℤ} (hh : Size n h K) :
    Size n (idle n i h) (K + 2) := by
  rcases i with j | b
  · exact size_raise (by have := j.isLt; omega) hh
  · intro x hx
    have h1 := hh x hx
    change -(K + 2) ≤ h x ∧ h x ≤ K + 2
    omega

end Reach

/-! ### The height at one site -/

section Origin

variable {n M : ℕ} {l r : ℝ} {F G : ℤ → ℝ}

theorem tame_opened (hn : 0 < n) (hF : Mild F) {x : ℕ} (hx : x ≤ n) :
    (opened n l r).Tame fun h ↦ F (h x) := by
  obtain ⟨a, b, ha, hF⟩ := hF
  exact tame_of_size (S := Size n) (exists_size n) (fun i h K _ hh ↦ size_opened hn i hh) ha
    fun h K hK hh ↦ hF _ K hK (hh x hx).1 (hh x hx).2

theorem tame_frozen (hF : Mild F) {x : ℕ} (hx : x ≤ n) : (frozen n).Tame fun h ↦ F (h x) := by
  obtain ⟨a, b, ha, hF⟩ := hF
  refine tame_of_size (S := Size n) (exists_size n) (fun i h K _ hh ↦ ?_) ha
    fun h K hK hh ↦ hF _ K hK (hh x hx).1 (hh x hx).2
  exact size_raise (by have := i.isLt; omega) hh

theorem tame_second (hF : Mild F) {x : ℕ} (hx : x ≤ n) :
    (second (opened n l r) (idle n)).Tame fun h ↦ F (h x) := by
  obtain ⟨a, b, ha, hF⟩ := hF
  exact tame_of_size (S := Size n) (exists_size n) (fun i h K _ hh ↦ size_idle i hh) ha
    fun h K hK hh ↦ hF _ K hK (hh x hx).1 (hh x hx).2

/-- Clocks that do nothing can be left out. -/
theorem semi_second (hF : Mild F) {x : ℕ} (hx : x ≤ n) (t : ℝ) (h : ℕ → ℤ) :
    (second (opened n l r) (idle n)).semi t (fun h ↦ F (h x)) h =
      (frozen n).semi t (fun h ↦ F (h x)) h := by
  refine semi_comp (e := fun h ↦ h) (P := fun _ ↦ True) (fun _ _ ↦ trivial) (fun g _ h ↦ ?_) trivial
    (tame_second hF hx) (tame_frozen hF hx) t h
  have e : (second (opened n l r) (idle n)).gen (fun y ↦ g y) h =
      ∑ i, (opened n l r).rate i * (g (idle n i h) - g h) := rfl
  rw [e, Fintype.sum_sum_type]
  have e2 : ∑ b : Bool, (opened n l r).rate (Sum.inr b) * (g (idle n (Sum.inr b) h) - g h) = 0 :=
    sum_eq_zero fun b _ ↦ by
      change _ * (g h - g h) = 0
      rw [sub_self, mul_zero]
  rw [e2, add_zero]
  rfl

theorem nonneg_opened (hl : 0 ≤ l) (hr : 0 ≤ r) : (opened n l r).Nonneg := by
  rintro (j | b)
  · exact zero_le_one
  · cases b
    · exact hl
    · exact hr

/-- The rule without the ends stays below the rule with the ends. -/
theorem run_idle_le (hn : 0 < n) (k : List (Fin (n - 1) ⊕ Bool)) : ∀ h g : ℕ → ℤ, Slow n h →
    (∀ x, g x ≤ h x) →
    ∀ x, (second (opened n l r) (idle n)).run g k x ≤ (opened n l r).run h k x := by
  induction k with
  | nil => exact fun _ _ _ hg ↦ hg
  | cons i k ih =>
    intro h g hh hg
    refine ih ((opened n l r).move i h) (idle n i g) (slow_opened hn i hh).1 fun x ↦ ?_
    rcases i with j | b
    · exact (minPlus_raise j).mono hg x
    · exact (hg x).trans ((slow_opened (l := l) (r := r) hn (Sum.inr b) hh).2 x)

/-- **Increasing functions**: no error. -/
theorem frozen_le_opened_of_mono (hn : 0 < n) (hl : 0 ≤ l) (hr : 0 ≤ r) (hF : Mild F)
    (hm : Monotone F) {x : ℕ} (hx : x ≤ n) {t : ℝ} (ht : 0 ≤ t) {h : ℕ → ℤ} (hh : Slow n h) :
    (frozen n).semi t (fun h ↦ F (h x)) h ≤ (opened n l r).semi t (fun h ↦ F (h x)) h := by
  rw [← semi_second (l := l) (r := r) hF hx]
  have h1 := tame_second (l := l) (r := r) hF hx
  have h2 := tame_opened (l := l) (r := r) hn hF hx
  exact hasSum_le (fun k ↦ mul_le_mul_of_nonneg_left (hm (run_idle_le hn k h h hh (fun _ ↦ le_rfl) x))
    (weight_nonneg (nonneg_opened hl hr) ht k)) (h1.summable t h).hasSum (h2.summable t h).hasSum

end Origin

/-! ### The potential -/

/-- The weight of the site `x`. -/
noncomputable def wt (M x : ℕ) : ℝ :=
  (1 / 2) ^ ((x - M) + (M - x))

theorem wt_pos (M x : ℕ) : 0 < wt M x := by
  unfold wt
  positivity

theorem wt_self (M : ℕ) : wt M M = 1 := by
  rw [wt, Nat.sub_self, add_zero, pow_zero]

theorem wt_zero (M : ℕ) : wt M 0 = (1 / 2) ^ M := by
  rw [wt, Nat.zero_sub, zero_add, Nat.sub_zero]

theorem wt_last (M : ℕ) : wt M (2 * M) = (1 / 2) ^ M := by
  have e : 2 * M - M + (M - 2 * M) = M := by omega
  rw [wt, e]

theorem half_pow_le {a b : ℕ} (h : b ≤ a + 1) : (1 / 2 : ℝ) ^ a ≤ 2 * (1 / 2) ^ b := by
  calc (1 / 2 : ℝ) ^ a = 2 * (1 / 2) ^ (a + 1) := by
        rw [pow_succ]
        ring
    _ ≤ 2 * (1 / 2) ^ b :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) zero_le_two

theorem wt_succ_le (M x : ℕ) : wt M (x + 1) ≤ 2 * wt M x :=
  half_pow_le (by omega)

theorem wt_le_succ (M x : ℕ) : wt M x ≤ 2 * wt M (x + 1) :=
  half_pow_le (by omega)

/-- The squared difference at the site `x`. -/
def gap (h g : ℕ → ℤ) (x : ℕ) : ℝ :=
  (((h x - g x) ^ 2 : ℤ) : ℝ)

/-- A larger number, for the ends. -/
def edge (h g : ℕ → ℤ) (x : ℕ) : ℝ :=
  (((|h x - g x| + 2) ^ 2 : ℤ) : ℝ)

/-- The distance of two states, seen from the origin. -/
noncomputable def far (M : ℕ) (h g : ℕ → ℤ) : ℝ :=
  ∑ x ∈ range (2 * M + 1), wt M x * gap h g x +
    (1 / 2) ^ M * (edge h g 0 + edge h g (2 * M))

theorem gap_nonneg (h g : ℕ → ℤ) (x : ℕ) : 0 ≤ gap h g x := by
  unfold gap
  exact_mod_cast sq_nonneg (h x - g x)

theorem edge_nonneg (h g : ℕ → ℤ) (x : ℕ) : 0 ≤ edge h g x := by
  unfold edge
  exact_mod_cast sq_nonneg (|h x - g x| + 2)

theorem far_self (M : ℕ) (h : ℕ → ℤ) : far M h h = 8 * (1 / 2) ^ M := by
  have h1 : ∀ x, gap h h x = 0 := fun x ↦ by simp [gap]
  have h2 : ∀ x, edge h h x = 4 := fun x ↦ by
    simp [edge]
  rw [far, h2, h2, sum_eq_zero fun x _ ↦ by rw [h1, mul_zero]]
  ring

theorem gap_le_far (M : ℕ) (h g : ℕ → ℤ) : gap h g M ≤ far M h g := by
  have h1 : wt M M * gap h g M ≤ ∑ x ∈ range (2 * M + 1), wt M x * gap h g x :=
    single_le_sum (f := fun x ↦ wt M x * gap h g x)
      (fun x _ ↦ mul_nonneg (wt_pos M x).le (gap_nonneg h g x)) (mem_range.2 (by omega))
  rw [wt_self, one_mul] at h1
  have h2 : 0 ≤ (1 / 2 : ℝ) ^ M * (edge h g 0 + edge h g (2 * M)) :=
    mul_nonneg (by positivity) (add_nonneg (edge_nonneg _ _ _) (edge_nonneg _ _ _))
  unfold far
  linarith

theorem sq_le_of_between {a b : ℤ} (h : (-a ≤ b ∧ b ≤ a) ∨ (a ≤ b ∧ b ≤ -a)) : b ^ 2 ≤ a ^ 2 := by
  rcases h with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h.2) (by linarith [h.1] : 0 ≤ a + b)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h.1) (by linarith [h.2] : 0 ≤ -a - b)]

/-- After a ring at an inner site the difference there is at most the largest of three old ones. -/
theorem gap_raise (j : ℕ) (h g : ℕ → ℤ) :
    gap (raise j h) (raise j g) (j + 1) ≤ gap h g j + gap h g (j + 1) + gap h g (j + 2) := by
  have key : ∀ a b c a' b' c' : ℤ,
      (min (b + 2) (min (a + 1) (c + 1)) - min (b' + 2) (min (a' + 1) (c' + 1))) ^ 2 ≤
        (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 := by
    intro a b c a' b' c'
    obtain ⟨d, hd⟩ : ∃ d, d =
      min (b + 2) (min (a + 1) (c + 1)) - min (b' + 2) (min (a' + 1) (c' + 1)) := ⟨_, rfl⟩
    have h1 : ((-(a - a') ≤ d ∧ d ≤ a - a') ∨ (a - a' ≤ d ∧ d ≤ -(a - a'))) ∨
        ((-(b - b') ≤ d ∧ d ≤ b - b') ∨ (b - b' ≤ d ∧ d ≤ -(b - b'))) ∨
        ((-(c - c') ≤ d ∧ d ≤ c - c') ∨ (c - c' ≤ d ∧ d ≤ -(c - c'))) := by omega
    rw [← hd]
    have ha := sq_nonneg (a - a')
    have hb := sq_nonneg (b - b')
    have hc := sq_nonneg (c - c')
    rcases h1 with h1 | h1 | h1
    · linarith [sq_le_of_between h1]
    · linarith [sq_le_of_between h1]
    · linarith [sq_le_of_between h1]
  unfold gap
  rw [raise_apply, raise_apply, if_pos rfl, if_pos rfl]
  exact_mod_cast key (h j) (h (j + 1)) (h (j + 2)) (g j) (g (j + 1)) (g (j + 2))

/-- What a clock at an inner site does to the potential. -/
theorem far_raise {M j : ℕ} (hj : j + 1 < 2 * M) (h g : ℕ → ℤ) :
    far M (raise j h) (raise j g) ≤ far M h g + wt M (j + 1) * (gap h g j + gap h g (j + 2)) := by
  have h1 : ∀ x, x ≠ j + 1 → gap (raise j h) (raise j g) x = gap h g x := fun x hx ↦ by
    rw [gap, gap, raise_apply, raise_apply, if_neg hx, if_neg hx]
  have h2 : ∀ x, x ≠ j + 1 → edge (raise j h) (raise j g) x = edge h g x := fun x hx ↦ by
    rw [edge, edge, raise_apply, raise_apply, if_neg hx, if_neg hx]
  have h3 : ∑ x ∈ range (2 * M + 1), wt M x * gap (raise j h) (raise j g) x ≤
      ∑ x ∈ range (2 * M + 1), (wt M x * gap h g x +
        if x = j + 1 then wt M (j + 1) * (gap h g j + gap h g (j + 2)) else 0) := by
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : x = j + 1
    · subst hx
      rw [if_pos rfl, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (wt_pos M _).le
      linarith [gap_raise j h g]
    · rw [if_neg hx, h1 x hx, add_zero]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 (by omega))] at h3
  rw [far, far, h2 0 (by omega), h2 (2 * M) (by omega)]
  linarith

/-- What a clock at an end does to the potential. -/
theorem far_end {M y : ℕ} (hM : 0 < M) (hy : y = 0 ∨ y = 2 * M) {h h' : ℕ → ℤ} (g : ℕ → ℤ)
    (h1 : ∀ x, x ≠ y → h' x = h x) (h2 : h y ≤ h' y ∧ h' y ≤ h y + 2) :
    far M h' g ≤ far M h g + 4 * ((1 / 2) ^ M * edge h g y) := by
  have hw : wt M y = (1 / 2) ^ M := by
    rcases hy with rfl | rfl
    · exact wt_zero M
    · exact wt_last M
  have e1 : ∀ x, x ≠ y → gap h' g x = gap h g x := fun x hx ↦ by rw [gap, gap, h1 x hx]
  have e2 : ∀ x, x ≠ y → edge h' g x = edge h g x := fun x hx ↦ by rw [edge, edge, h1 x hx]
  have h3 : |h' y - g y| ≤ |h y - g y| + 2 := by
    have h4 : h' y - g y = (h y - g y) + (h' y - h y) := by ring
    have h5 : |h' y - h y| ≤ 2 := abs_le.2 (by omega)
    rw [h4]
    exact (abs_add_le _ _).trans (by omega)
  have h0 := abs_nonneg (h y - g y)
  have h0' := abs_nonneg (h' y - g y)
  have g1 : gap h' g y ≤ edge h g y := by
    have h6 : (h' y - g y) ^ 2 ≤ (|h y - g y| + 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ h0' h3 2
    unfold gap edge
    exact_mod_cast h6
  have g2 : edge h' g y ≤ 4 * edge h g y := by
    have h6 : (|h' y - g y| + 2) ^ 2 ≤ 4 * (|h y - g y| + 2) ^ 2 := by
      have h7 : |h' y - g y| + 2 ≤ 2 * (|h y - g y| + 2) := by omega
      have h8 := pow_le_pow_left₀ (by omega : 0 ≤ |h' y - g y| + 2) h7 2
      rw [mul_pow] at h8
      exact h8.trans (le_of_eq (by norm_num))
    unfold edge
    exact_mod_cast h6
  have g3 : edge h' g 0 + edge h' g (2 * M) ≤ edge h g 0 + edge h g (2 * M) + 3 * edge h g y := by
    rcases hy with rfl | rfl
    · rw [e2 (2 * M) (by omega)]
      linarith
    · rw [e2 0 (by omega)]
      linarith
  have h4 : ∑ x ∈ range (2 * M + 1), wt M x * gap h' g x ≤
      ∑ x ∈ range (2 * M + 1), (wt M x * gap h g x +
        if x = y then (1 / 2) ^ M * edge h g y else 0) := by
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hx : x = y
    · subst hx
      rw [if_pos rfl, hw, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [gap_nonneg h g x]
    · rw [if_neg hx, e1 x hx, add_zero]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 (by omega))] at h4
  have h5 := mul_le_mul_of_nonneg_left g3 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ M)
  rw [far, far]
  linarith

/-- The two sums over neighbours are at most four times the whole sum. -/
theorem sum_neighbours_le (M : ℕ) (hM : 0 < M) (h g : ℕ → ℤ) :
    ∑ j ∈ range (2 * M - 1), wt M (j + 1) * (gap h g j + gap h g (j + 2)) ≤
      4 * ∑ x ∈ range (2 * M + 1), wt M x * gap h g x := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun x ↦ wt M x * gap h g x := ⟨_, rfl⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by
    rw [hf]
    exact mul_nonneg (wt_pos M x).le (gap_nonneg h g x)
  have h1 : ∑ j ∈ range (2 * M - 1), wt M (j + 1) * (gap h g j + gap h g (j + 2)) ≤
      ∑ j ∈ range (2 * M - 1), (2 * f j + 2 * f (j + 2)) := by
    refine sum_le_sum fun j _ ↦ ?_
    have h2 := mul_le_mul_of_nonneg_right (wt_succ_le M j) (gap_nonneg h g j)
    have h3 := mul_le_mul_of_nonneg_right (wt_le_succ M (j + 1)) (gap_nonneg h g (j + 2))
    rw [hf]
    simp only
    linarith
  have h2 : ∑ j ∈ range (2 * M - 1), f j ≤ ∑ x ∈ range (2 * M + 1), f x :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun x _ _ ↦ hf0 x
  have h3 : ∑ j ∈ range (2 * M - 1), f (j + 2) ≤ ∑ x ∈ range (2 * M + 1), f x := by
    have e : 2 * M + 1 = 2 * M - 1 + 1 + 1 := by omega
    rw [e, sum_range_succ', sum_range_succ']
    have h4 := hf0 0
    have h5 := hf0 (0 + 1)
    linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h6 : ∑ x ∈ range (2 * M + 1), wt M x * gap h g x = ∑ x ∈ range (2 * M + 1), f x := by rw [hf]
  rw [h6]
  linarith

/-- **The generator increases the potential at most by a factor.** -/
theorem gen_far_le {M : ℕ} (hM : 0 < M) {l r : ℝ} (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1)
    {h : ℕ → ℤ} (hh : Slow (2 * M) h) (g : ℕ → ℤ) :
    (couple (opened (2 * M) l r) (idle (2 * M))).gen (fun p ↦ far M p.1 p.2) (h, g) ≤
      4 * far M h g := by
  have hn : 0 < 2 * M := by omega
  have e : (couple (opened (2 * M) l r) (idle (2 * M))).gen (fun p ↦ far M p.1 p.2) (h, g) =
      ∑ j : Fin (2 * M - 1), 1 * (far M (raise j h) (raise j g) - far M h g) +
        (r * (far M (raiseRight (2 * M) h) g - far M h g) +
          l * (far M (raiseLeft h) g - far M h g)) := by
    have e1 : (couple (opened (2 * M) l r) (idle (2 * M))).gen (fun p ↦ far M p.1 p.2) (h, g) =
        ∑ i, (opened (2 * M) l r).rate i *
          (far M ((opened (2 * M) l r).move i h) (idle (2 * M) i g) - far M h g) := rfl
    rw [e1, Fintype.sum_sum_type, Fintype.sum_bool]
    rfl
  have h1 : ∑ j : Fin (2 * M - 1), 1 * (far M (raise j h) (raise j g) - far M h g) ≤
      4 * ∑ x ∈ range (2 * M + 1), wt M x * gap h g x := by
    refine le_trans (sum_le_sum fun j _ ↦ ?_) ((sum_range fun j ↦
      wt M (j + 1) * (gap h g j + gap h g (j + 2))).symm.le.trans (sum_neighbours_le M hM h g))
    have h2 := far_raise (M := M) (j := j) (by have := j.isLt; omega) h g
    linarith
  have h3 : far M (raiseLeft h) g ≤ far M h g + 4 * ((1 / 2) ^ M * edge h g 0) := by
    refine far_end hM (Or.inl rfl) g (fun x hx ↦ ?_) ⟨le_raiseLeft hn hh 0, ?_⟩
    · rw [raiseLeft_apply, if_neg hx]
    · rw [raiseLeft_apply, if_pos rfl]
      omega
  have h4 : far M (raiseRight (2 * M) h) g ≤ far M h g + 4 * ((1 / 2) ^ M * edge h g (2 * M)) := by
    refine far_end hM (Or.inr rfl) g (fun x hx ↦ ?_) ⟨le_raiseRight hn hh _, ?_⟩
    · rw [raiseRight_apply, if_neg hx]
    · rw [raiseRight_apply, if_pos rfl]
      omega
  have hp : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have h5 : l * (far M (raiseLeft h) g - far M h g) ≤ 4 * ((1 / 2) ^ M * edge h g 0) := by
    have h6 := mul_nonneg hp (edge_nonneg h g 0)
    nlinarith [mul_le_mul_of_nonneg_left h3 hl.1, mul_nonneg (sub_nonneg.2 hl.2) h6]
  have h7 : r * (far M (raiseRight (2 * M) h) g - far M h g) ≤
      4 * ((1 / 2) ^ M * edge h g (2 * M)) := by
    have h6 := mul_nonneg hp (edge_nonneg h g (2 * M))
    nlinarith [mul_le_mul_of_nonneg_left h4 hr.1, mul_nonneg (sub_nonneg.2 hr.2) h6]
  rw [e]
  have h8 : 4 * far M h g = 4 * ∑ x ∈ range (2 * M + 1), wt M x * gap h g x +
      (4 * ((1 / 2) ^ M * edge h g (2 * M)) + 4 * ((1 / 2) ^ M * edge h g 0)) := by
    unfold far
    ring
  rw [h8]
  exact add_le_add h1 (add_le_add h7 h5)

/-! ### The conclusion -/

/-- The error. -/
noncomputable def err (M : ℕ) (t : ℝ) : ℝ :=
  Real.exp (4 * t) * (8 * (1 / 2) ^ M)

section Conclusion

variable {M : ℕ} {l r : ℝ} {F G : ℤ → ℝ}

theorem tame_couple (hM : 0 < M) {f : (ℕ → ℤ) × (ℕ → ℤ) → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hf : ∀ (p : (ℕ → ℤ) × (ℕ → ℤ)) (K : ℤ), 0 ≤ K → Size (2 * M) p.1 K → Size (2 * M) p.2 K →
      |f p| ≤ a * Real.exp (b * K)) :
    (couple (opened (2 * M) l r) (idle (2 * M))).Tame f := by
  refine tame_of_size (S := fun p K ↦ Size (2 * M) p.1 K ∧ Size (2 * M) p.2 K) (fun p ↦ ?_)
    (fun i p K _ hp ↦ ⟨size_opened (l := l) (r := r) (by omega) i hp.1, size_idle i hp.2⟩) ha
    fun p K hK hp ↦ hf p K hK hp.1 hp.2
  obtain ⟨K, hK, h1⟩ := exists_size (2 * M) p.1
  obtain ⟨L, hL, h2⟩ := exists_size (2 * M) p.2
  refine ⟨K + L, by omega, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h3 := h1 x hx
    omega
  · have h3 := h2 x hx
    omega

theorem tame_far (hM : 0 < M) :
    (couple (opened (2 * M) l r) (idle (2 * M))).Tame fun p ↦ far M p.1 p.2 := by
  refine tame_couple hM (a := (∑ x ∈ range (2 * M + 1), wt M x + (1 / 2) ^ M * 2) * 4) (b := 2)
    (mul_nonneg (add_nonneg (sum_nonneg fun x _ ↦ (wt_pos M x).le) (by positivity)) (by norm_num))
    fun p K hK h1 h2 ↦ ?_
  have hK' : (0 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 4 * Real.exp (2 * K) := ⟨_, rfl⟩
  have hB : (2 * (K : ℝ) + 2) ^ 2 ≤ E := by
    have h3 := Real.add_one_le_exp (K : ℝ)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [← Real.exp_nat_mul] at h4
    rw [hE]
    have h5 : (2 * (K : ℝ) + 2) ^ 2 = 4 * ((K : ℝ) + 1) ^ 2 := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) (by norm_num)
  have hab : ∀ x ≤ 2 * M, |p.1 x - p.2 x| ≤ 2 * K := fun x hx ↦ by
    have h3 := h1 x hx
    have h4 := h2 x hx
    exact abs_le.2 (by omega)
  have hed : ∀ x ≤ 2 * M, edge p.1 p.2 x ≤ E := fun x hx ↦ by
    refine le_trans ?_ hB
    have h3 : (|p.1 x - p.2 x| + 2) ^ 2 ≤ (2 * K + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by have := hab x hx; omega) 2
    unfold edge
    exact_mod_cast h3
  have hga : ∀ x ≤ 2 * M, gap p.1 p.2 x ≤ E := fun x hx ↦ by
    refine le_trans ?_ (hed x hx)
    have h3 : (p.1 x - p.2 x) ^ 2 ≤ (|p.1 x - p.2 x| + 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by omega) 2
    unfold gap edge
    exact_mod_cast h3
  have h0 : 0 ≤ far M p.1 p.2 := (gap_nonneg _ _ _).trans (gap_le_far M p.1 p.2)
  rw [abs_of_nonneg h0]
  have h3 : ∑ x ∈ range (2 * M + 1), wt M x * gap p.1 p.2 x ≤
      (∑ x ∈ range (2 * M + 1), wt M x) * E := by
    rw [sum_mul]
    exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
      (hga x (by have := mem_range.1 hx; omega)) (wt_pos M x).le
  have h4 : (1 / 2 : ℝ) ^ M * (edge p.1 p.2 0 + edge p.1 p.2 (2 * M)) ≤ (1 / 2) ^ M * (E + E) :=
    mul_le_mul_of_nonneg_left (add_le_add (hed 0 (by omega)) (hed _ le_rfl)) (by positivity)
  have h5 : (∑ x ∈ range (2 * M + 1), wt M x + (1 / 2) ^ M * 2) * 4 * Real.exp (2 * K) =
      (∑ x ∈ range (2 * M + 1), wt M x) * E + (1 / 2) ^ M * (E + E) := by
    rw [hE]
    ring
  rw [h5]
  exact add_le_add h3 h4

theorem semi_far_le (hM : 0 < M) (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    {h : ℕ → ℤ} (hh : Slow (2 * M) h) :
    (couple (opened (2 * M) l r) (idle (2 * M))).semi t (fun p ↦ far M p.1 p.2) (h, h) ≤
      err M t := by
  have hn : 0 < 2 * M := by omega
  have h0 : ∀ k : List (Fin (2 * M - 1) ⊕ Bool),
      (couple (opened (2 * M) l r) (idle (2 * M))).gen (fun p ↦ far M p.1 p.2)
        ((couple (opened (2 * M) l r) (idle (2 * M))).run (h, h) k) ≤
      4 * (fun p : (ℕ → ℤ) × (ℕ → ℤ) ↦ far M p.1 p.2)
        ((couple (opened (2 * M) l r) (idle (2 * M))).run (h, h) k) := by
    intro k
    rw [run_couple]
    exact gen_far_le hM hl hr (slow_run (fun i h ↦ slow_opened hn i) k h hh).1 _
  have h1 : (couple (opened (2 * M) l r) (idle (2 * M))).semi t (fun p ↦ far M p.1 p.2) (h, h) ≤
      Real.exp (4 * t) * far M h h :=
    semi_le_exp (R := couple (opened (2 * M) l r) (idle (2 * M)))
      (fun i ↦ nonneg_opened hl.1 hr.1 i) (tame_far hM) h0 ht
  rwa [far_self] at h1

theorem tame_couple_fst (hM : 0 < M) (hF : Mild F) :
    (couple (opened (2 * M) l r) (idle (2 * M))).Tame fun p ↦ F (p.1 M) := by
  obtain ⟨a, b, ha, hF⟩ := hF
  exact tame_couple hM ha fun p K hK h1 _ ↦ hF _ K hK (h1 M (by omega)).1 (h1 M (by omega)).2

theorem tame_couple_snd (hM : 0 < M) (hF : Mild F) :
    (couple (opened (2 * M) l r) (idle (2 * M))).Tame fun p ↦ F (p.2 M) := by
  obtain ⟨a, b, ha, hF⟩ := hF
  exact tame_couple hM ha fun p K hK _ h1 ↦ hF _ K hK (h1 M (by omega)).1 (h1 M (by omega)).2

/-- The reachable pairs of heights at the origin. -/
theorem le_run_couple (hM : 0 < M) {h : ℕ → ℤ} (hh : Slow (2 * M) h)
    (k : List (Fin (2 * M - 1) ⊕ Bool)) :
    h M ≤ ((couple (opened (2 * M) l r) (idle (2 * M))).run (h, h) k).1 M ∧
      h M ≤ ((couple (opened (2 * M) l r) (idle (2 * M))).run (h, h) k).2 M := by
  rw [run_couple]
  exact ⟨(slow_run (fun i h ↦ slow_opened (by omega) i) k h hh).2 M,
    (slow_run (R := second (opened (2 * M) l r) (idle (2 * M))) (fun i h ↦ slow_idle i) k h hh).2 M⟩

/-- **With the ends, compared with the rule without them.** -/
theorem opened_le_frozen (hM : 0 < M) (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hF : Mild F)
    (hG : Mild G) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) {h : ℕ → ℤ} (hh : Slow (2 * M) h)
    (hFG : ∀ u v : ℤ, h M ≤ u → h M ≤ v → F u ≤ G v + c * (((u - v) ^ 2 : ℤ) : ℝ)) :
    (opened (2 * M) l r).semi t (fun h ↦ F (h M)) h ≤
      (frozen (2 * M)).semi t (fun h ↦ G (h M)) h + c * err M t := by
  have hMn : M ≤ 2 * M := by omega
  rw [← semi_second (l := l) (r := r) hG hMn,
    ← semi_couple_fst (opened (2 * M) l r) (idle (2 * M)) t (fun h ↦ F (h M)) h h,
    ← semi_couple_snd (opened (2 * M) l r) (idle (2 * M)) t (fun h ↦ G (h M)) h h]
  have hfar := tame_far (l := l) (r := r) hM
  have hG' := tame_couple_snd (l := l) (r := r) hM hG
  have hfar' := tame_mul_left hfar c
  have h1 := semi_le_semi_of_run (R := couple (opened (2 * M) l r) (idle (2 * M)))
    (fun i ↦ nonneg_opened hl.1 hr.1 i) ht (tame_couple_fst hM hF) (tame_add hG' hfar')
    (x := (h, h)) (y := (h, h)) fun k ↦ by
      have h2 := le_run_couple (l := l) (r := r) hM hh k
      exact (hFG _ _ h2.1 h2.2).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_le_far M _ _) hc))
  rw [semi_add_fun hG' hfar', semi_mul_left] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (semi_far_le hM hl hr ht hh) hc))

/-- **The rule without the ends, compared with the one with them.** -/
theorem frozen_le_opened (hM : 0 < M) (hl : 0 ≤ l ∧ l ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (hF : Mild F)
    (hG : Mild G) {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) {h : ℕ → ℤ} (hh : Slow (2 * M) h)
    (hFG : ∀ u v : ℤ, h M ≤ u → h M ≤ v → F u ≤ G v + c * (((v - u) ^ 2 : ℤ) : ℝ)) :
    (frozen (2 * M)).semi t (fun h ↦ F (h M)) h ≤
      (opened (2 * M) l r).semi t (fun h ↦ G (h M)) h + c * err M t := by
  have hMn : M ≤ 2 * M := by omega
  rw [← semi_second (l := l) (r := r) hF hMn,
    ← semi_couple_fst (opened (2 * M) l r) (idle (2 * M)) t (fun h ↦ G (h M)) h h,
    ← semi_couple_snd (opened (2 * M) l r) (idle (2 * M)) t (fun h ↦ F (h M)) h h]
  have hfar := tame_far (l := l) (r := r) hM
  have hG' := tame_couple_fst (l := l) (r := r) hM hG
  have hfar' := tame_mul_left hfar c
  have h1 := semi_le_semi_of_run (R := couple (opened (2 * M) l r) (idle (2 * M)))
    (fun i ↦ nonneg_opened hl.1 hr.1 i) ht (tame_couple_snd hM hF) (tame_add hG' hfar')
    (x := (h, h)) (y := (h, h)) fun k ↦ by
      have h2 := le_run_couple (l := l) (r := r) hM hh k
      exact (hFG _ _ h2.2 h2.1).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_le_far M _ _) hc))
  rw [semi_add_fun hG' hfar', semi_mul_left] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (semi_far_le hM hl hr ht hh) hc))

end Conclusion

end FiniteRangeExclusion.Growth.Variance
