/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.Law
public import ColdIsingBox.Words.TrueWeight

/-!
# Weights of words by exponential tilting

The two estimates on words that section 6 of the paper on surfaces needs, without any condition on
the end point.  A letter is a sign `inl b` or a defect `inr a`.

* `kraft`: if the weights of the letters sum to at most one, then the products of the weights over
  a set of words, none of which starts another, sum to at most one.  Words with the same duration
  are such a set.
* `sum_weight_le_binomial` (the core of estimate (10)): the words with duration `τ` and
  displacement `z`, `|z| ≤ 3 τ / 4`, weigh at most `(τ + 1) * exp (τ / 500)` times the words in
  signs only.
* `sum_weight_fast_le` (the core of estimate (9)): the words of duration `τ` whose displacement
  exceeds `3 τ / 4` weigh at most `2 * exp (-τ / 5)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace ColdIsing.Words

/-! ## 1. Words none of which starts another -/

theorem kraft {α : Type*} [Fintype α] [DecidableEq α] {q : α → ℝ} (hq : ∀ a, 0 ≤ q a)
    (h1 : ∑ a, q a ≤ 1) (S : Finset (List α)) (hS : ∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) :
    ∑ w ∈ S, (w.map q).prod ≤ 1 := by
  have main : ∀ (n : ℕ) (S : Finset (List α)), (∀ w ∈ S, w.length ≤ n) →
      (∀ v ∈ S, ∀ w ∈ S, v <+: w → v = w) → ∑ w ∈ S, (w.map q).prod ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro S hn _
      have sub : S ⊆ {[]} := fun w hw ↦
        mem_singleton.2 (List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hn w hw)))
      rcases subset_singleton_iff.1 sub with e | e <;> simp [e]
    | succ n ih =>
      intro S hn hS
      by_cases nil : [] ∈ S
      · have e : S = {[]} := by
          refine eq_singleton_iff_unique_mem.2 ⟨nil, fun w hw ↦ ?_⟩
          exact (hS [] nil w hw List.nil_prefix).symm
        simp [e]
      set T : α → Finset (List α) := fun a ↦ (S.image List.tail).filter fun w ↦ a :: w ∈ S with hT
      have memT : ∀ a w, w ∈ T a ↔ a :: w ∈ S := by
        intro a w
        rw [hT]
        dsimp only
        rw [mem_filter, mem_image]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨a :: w, h, rfl⟩, h⟩⟩
      have split : S = univ.biUnion fun a ↦ (T a).image (List.cons a) := by
        ext w
        rw [mem_biUnion]
        constructor
        · intro hw
          cases w with
          | nil => exact absurd hw nil
          | cons a w => exact ⟨a, mem_univ _, mem_image.2 ⟨w, (memT a w).2 hw, rfl⟩⟩
        · rintro ⟨a, -, h⟩
          obtain ⟨v, hv, rfl⟩ := mem_image.1 h
          exact (memT a v).1 hv
      have disj : ((univ : Finset α) : Set α).PairwiseDisjoint
          fun a ↦ (T a).image (List.cons a) := by
        intro x _ y _ hxy
        rw [Function.onFun, disjoint_left]
        intro w hx hy
        obtain ⟨u, -, rfl⟩ := mem_image.1 hx
        obtain ⟨v, -, e⟩ := mem_image.1 hy
        exact hxy (List.cons.inj e).1.symm
      have each : ∀ a, ∑ w ∈ (T a).image (List.cons a), (w.map q).prod ≤ q a := by
        intro a
        rw [sum_image fun _ _ _ _ e ↦ (List.cons.inj e).2]
        simp only [List.map_cons, List.prod_cons]
        rw [← mul_sum]
        refine mul_le_of_le_one_right (hq a) (ih (T a) (fun w hw ↦ ?_) fun v hv w hw p ↦ ?_)
        · have := hn _ ((memT a w).1 hw)
          simpa using this
        · have := hS _ ((memT a v).1 hv) _ ((memT a w).1 hw) (List.cons_prefix_cons.2 ⟨rfl, p⟩)
          exact (List.cons.inj this).2
      have eq : ∑ w ∈ S, (w.map q).prod =
          ∑ a, ∑ w ∈ (T a).image (List.cons a), (w.map q).prod := by
        conv_lhs => rw [split]
        exact sum_biUnion disj
      rw [eq]
      exact (sum_le_sum fun a _ ↦ each a).trans h1
  exact main (S.sup List.length) S (fun w hw ↦ le_sup (f := List.length) hw) hS

/-! ## 2. Durations, displacements and weights of words -/

namespace Kinds

variable {A : Type*} [Fintype A] [DecidableEq A] (K : Kinds A)

/-- The duration of a letter. -/
def dur : Bool ⊕ A → ℕ
  | .inl _ => 1
  | .inr a => K.t a

/-- Its displacement. -/
def disp : Bool ⊕ A → ℤ
  | .inl true => 1
  | .inl false => -1
  | .inr a => K.s a

/-- Its weight. -/
noncomputable def wt : Bool ⊕ A → ℝ
  | .inl _ => K.P
  | .inr a => K.p a

/-- The duration of a word. -/
def wdur (w : List (Bool ⊕ A)) : ℕ := (w.map K.dur).sum

/-- Its displacement. -/
def wdisp (w : List (Bool ⊕ A)) : ℤ := (w.map K.disp).sum

/-- Its weight. -/
noncomputable def wwt (w : List (Bool ⊕ A)) : ℝ := (w.map K.wt).prod

variable {K} (h : K.Good)
include h

theorem dur_pos (x : Bool ⊕ A) : 1 ≤ K.dur x := by
  rcases x with b | a
  · exact le_rfl
  · exact h.t_pos a

omit [DecidableEq A] in
theorem sum_p_small : ∑ a, K.p a ≤ 1 / 1000 := by
  refine le_trans (sum_le_sum fun a _ ↦ ?_) h.small
  exact le_mul_of_one_le_right (h.p_pos a).le (Real.one_le_exp (by positivity))

omit [DecidableEq A] in
theorem P_close : 999 / 2000 ≤ K.P ∧ K.P ≤ 1 / 2 := by
  have a := sum_p_small h
  have b : 0 ≤ ∑ a, K.p a := sum_nonneg fun a _ ↦ (h.p_pos a).le
  unfold P
  constructor <;> linarith

omit [DecidableEq A] in
theorem wt_nonneg (x : Bool ⊕ A) : 0 ≤ K.wt x := by
  rcases x with b | a
  · exact le_trans (by norm_num) (P_close h).1
  · exact (h.p_pos a).le

omit [DecidableEq A] in
theorem wwt_nonneg (w : List (Bool ⊕ A)) : 0 ≤ K.wwt w := by
  unfold wwt
  refine List.prod_nonneg fun x hx ↦ ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact wt_nonneg h y

/-- Words with the same duration do not start one another. -/
theorem eq_of_prefix_of_wdur {v w : List (Bool ⊕ A)} (p : v <+: w) (e : K.wdur v = K.wdur w) :
    v = w := by
  obtain ⟨r, rfl⟩ := p
  cases r with
  | nil => rw [List.append_nil]
  | cons x r =>
    unfold wdur at e
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at e
    have := dur_pos h x
    omega

omit h [DecidableEq A] in
theorem prod_tilt (u l : ℝ) (w : List (Bool ⊕ A)) :
    (w.map fun x ↦ K.wt x * Real.exp (u * K.disp x - l * K.dur x)).prod =
      K.wwt w * Real.exp (u * K.wdisp w - l * K.wdur w) := by
  induction w with
  | nil => simp [wwt, wdisp, wdur]
  | cons x w ih =>
    have a : K.wwt (x :: w) = K.wt x * K.wwt w := by simp [wwt]
    have b : K.wdisp (x :: w) = K.disp x + K.wdisp w := by simp [wdisp]
    have c : K.wdur (x :: w) = K.dur x + K.wdur w := by simp [wdur]
    rw [List.map_cons, List.prod_cons, ih, a, b, c]
    have e : Real.exp (u * ((K.disp x + K.wdisp w : ℤ) : ℝ) - l * ((K.dur x + K.wdur w : ℕ) : ℝ)) =
        Real.exp (u * K.disp x - l * K.dur x) *
          Real.exp (u * K.wdisp w - l * K.wdur w) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    ring

/-- The tilted weights of the letters sum to at most one. -/
theorem sum_tilt_le {u : ℝ} (hu : |u| ≤ 1) :
    ∑ x, K.wt x * Real.exp (u * K.disp x -
      (Real.log (2 * K.P * Real.cosh u) + 1 / 500) * K.dur x) ≤ 1 := by
  set l := Real.log (2 * K.P * Real.cosh u) + 1 / 500 with hl
  obtain ⟨P1, P2⟩ := P_close h
  have c1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
  have pos : 0 < 2 * K.P * Real.cosh u := mul_pos (by linarith) (by linarith)
  have low : -(1 / 100) ≤ l := by
    have a : (999 : ℝ) / 1000 ≤ 2 * K.P * Real.cosh u := by
      have := mul_le_mul (show (999 : ℝ) / 1000 ≤ 2 * K.P by linarith) c1 zero_le_one
        (by linarith)
      linarith
    have b : -(1 / 100 : ℝ) ≤ Real.log (999 / 1000) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 999 / 1000 by norm_num)
      norm_num at this ⊢
      linarith
    have := b.trans (Real.log_le_log (by norm_num) a)
    rw [hl]
    linarith
  have signs : ∑ b : Bool, K.wt (.inl b) * Real.exp (u * K.disp (.inl b) - l * K.dur (.inl b)) =
      Real.exp (-(1 / 500)) := by
    have e : Real.exp l = 2 * K.P * Real.cosh u * Real.exp (1 / 500) := by
      rw [hl, Real.exp_add, Real.exp_log pos]
    have c : Real.exp u + Real.exp (-u) = 2 * Real.cosh u := by
      rw [Real.cosh_eq]
      ring
    rw [Fintype.sum_bool]
    simp only [wt, disp, dur, Int.cast_one, Int.cast_neg, Nat.cast_one, mul_one, mul_neg]
    rw [Real.exp_sub, Real.exp_sub, e, Real.exp_neg (1 / 500), ← mul_add, ← add_div, c]
    have p0 : K.P ≠ 0 := by
      intro z
      rw [z] at P1
      norm_num at P1
    have c0 : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have x0 := (Real.exp_pos (1 / 500 : ℝ)).ne'
    field_simp
  have defects : ∑ a : A, K.wt (.inr a) * Real.exp (u * K.disp (.inr a) - l * K.dur (.inr a)) ≤
      1 / 1000 := by
    refine le_trans (sum_le_sum fun a _ ↦ ?_) h.small
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h.p_pos a).le
    simp only [disp, dur]
    have s : |(K.s a : ℝ)| ≤ (K.t a : ℝ) := by exact_mod_cast h.s_le a
    have t : (K.t a : ℝ) ≤ 2 * (K.w a : ℝ) := by exact_mod_cast h.t_le a
    have t0 : (0 : ℝ) ≤ (K.t a : ℝ) := Nat.cast_nonneg _
    have us : u * (K.s a : ℝ) ≤ (K.t a : ℝ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul hu s (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have lt := mul_le_mul_of_nonneg_right low t0
    have w0 : (0 : ℝ) ≤ (K.w a : ℝ) := Nat.cast_nonneg _
    linarith
  have e : Real.exp (-(1 / 500)) ≤ 999 / 1000 := by
    have a : (501 : ℝ) / 500 ≤ Real.exp (1 / 500) := by
      have := Real.add_one_le_exp (1 / 500 : ℝ)
      linarith
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) a).trans ?_
    norm_num
  rw [Fintype.sum_sum_type, signs]
  linarith

/-- **The tilted bound**: words of duration `τ` and displacement `z`. -/
theorem sum_weight_le_tilt {u : ℝ} (hu : |u| ≤ 1) {τ : ℕ} (S : Finset (List (Bool ⊕ A)))
    (hS : ∀ w ∈ S, K.wdur w = τ) (z : ℝ) (hz : ∀ w ∈ S, z ≤ u * K.wdisp w) :
    ∑ w ∈ S, K.wwt w ≤
      Real.exp ((Real.log (2 * K.P * Real.cosh u) + 1 / 500) * τ - z) := by
  set l := Real.log (2 * K.P * Real.cosh u) + 1 / 500 with hl
  have kr := kraft (q := fun x ↦ K.wt x * Real.exp (u * K.disp x - l * K.dur x))
    (fun x ↦ mul_nonneg (wt_nonneg h x) (Real.exp_pos _).le) (sum_tilt_le h hu) S
    fun v hv w hw p ↦ eq_of_prefix_of_wdur h p ((hS v hv).trans (hS w hw).symm)
  have each : ∀ w ∈ S, K.wwt w ≤
      Real.exp (l * τ - z) * (w.map fun x ↦ K.wt x * Real.exp (u * K.disp x - l * K.dur x)).prod := by
    intro w hw
    rw [prod_tilt, hS w hw, ← mul_assoc, mul_comm (Real.exp _) (K.wwt w), mul_assoc,
      ← Real.exp_add]
    refine le_mul_of_one_le_right (wwt_nonneg h w) (Real.one_le_exp ?_)
    linarith [hz w hw]
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le kr

/-- **Fast words are rare** (the core of estimate (9)). -/
theorem sum_weight_fast_le {τ : ℕ} (S : Finset (List (Bool ⊕ A))) (hS : ∀ w ∈ S, K.wdur w = τ)
    (hfast : ∀ w ∈ S, 3 * (τ : ℤ) < 4 * |K.wdisp w|) :
    ∑ w ∈ S, K.wwt w ≤ 2 * Real.exp (-(τ : ℝ) / 5) := by
  have side : ∀ u : ℝ, |u| = 1 → ∀ T : Finset (List (Bool ⊕ A)), T ⊆ S →
      (∀ w ∈ T, 3 * (τ : ℝ) / 4 ≤ u * K.wdisp w) →
      ∑ w ∈ T, K.wwt w ≤ Real.exp (-(τ : ℝ) / 5) := by
    intro u hu T hT hz
    refine (sum_weight_le_tilt h hu.le T (fun w hw ↦ hS w (hT hw)) (3 * (τ : ℝ) / 4) hz).trans
      (Real.exp_le_exp.2 ?_)
    obtain ⟨P1, P2⟩ := P_close h
    have c : Real.cosh u = Real.cosh 1 := by
      rw [← Real.cosh_abs u, hu]
    have c2 : Real.cosh 1 ≤ 1.5431 := by
      rw [Real.cosh_eq]
      have a := Real.exp_one_lt_d9
      have b := Real.exp_neg_one_lt_d9
      norm_num at a b ⊢
      linarith
    have lg : Real.log (2 * K.P * Real.cosh u) ≤ 0.44 := by
      have pos : 0 < 2 * K.P * Real.cosh u := mul_pos (by linarith) (Real.cosh_pos u)
      rw [Real.log_le_iff_le_exp pos, c]
      have a : 2 * K.P * Real.cosh 1 ≤ 1.5431 := by
        have := mul_le_mul (show 2 * K.P ≤ 1 by linarith) c2 (Real.cosh_pos 1).le zero_le_one
        linarith
      refine a.trans ?_
      have q := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.44 by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at q ⊢
      linarith
    have t0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right lg t0
    linarith
  set S1 := S.filter fun w ↦ 0 ≤ K.wdisp w with h1
  set S2 := S.filter fun w ↦ ¬0 ≤ K.wdisp w with h2
  have a := side 1 (by norm_num) S1 (filter_subset _ _) fun w hw ↦ by
    obtain ⟨m, p⟩ := mem_filter.1 hw
    have f := hfast w m
    rw [abs_of_nonneg p] at f
    have f' : 3 * (τ : ℝ) < 4 * (K.wdisp w : ℝ) := by exact_mod_cast f
    linarith
  have b := side (-1) (by norm_num) S2 (filter_subset _ _) fun w hw ↦ by
    obtain ⟨m, p⟩ := mem_filter.1 hw
    have f := hfast w m
    rw [abs_of_neg (not_le.1 p)] at f
    have f' : 3 * (τ : ℝ) < 4 * (-(K.wdisp w : ℝ)) := by exact_mod_cast f
    linarith
  rw [← sum_filter_add_sum_filter_not S (fun w ↦ 0 ≤ K.wdisp w), two_mul]
  exact add_le_add a b

/-- **Words with a given end weigh hardly more than words in signs** (the core of estimate
(10)).  There are `k` steps up and `m` steps down among `τ = k + m` signs, and `k`, `m` are within
a factor `7` of each other. -/
theorem sum_weight_le_binomial {k m : ℕ} (hk : k ≤ 7 * m) (hm : m ≤ 7 * k)
    (S : Finset (List (Bool ⊕ A))) (hS : ∀ w ∈ S, K.wdur w = k + m)
    (hz : ∀ w ∈ S, K.wdisp w = (k : ℤ) - m) :
    ∑ w ∈ S, K.wwt w ≤
      ((k + m : ℕ) + 1) * Real.exp ((k + m : ℕ) / 500) *
        (((k + m).choose k : ℝ) * K.P ^ (k + m)) := by
  obtain ⟨P1, P2⟩ := P_close h
  rcases Nat.eq_zero_or_pos k with k0 | kpos
  · have m0 : m = 0 := by omega
    subst k0 m0
    have sub : S ⊆ {[]} := by
      intro w hw
      rw [mem_singleton]
      exact (eq_of_prefix_of_wdur h (v := []) (w := w) List.nil_prefix
        (by rw [hS w hw]; rfl)).symm
    refine (sum_le_sum_of_subset_of_nonneg sub fun w _ _ ↦ wwt_nonneg h w).trans ?_
    simp [wwt]
  have mpos : 0 < m := by omega
  set τ := k + m with hτ
  have kR : (0 : ℝ) < k := by exact_mod_cast kpos
  have mR : (0 : ℝ) < m := by exact_mod_cast mpos
  have τR : (τ : ℝ) = k + m := by rw [hτ, Nat.cast_add]
  set u := Real.log (k / m) / 2 with hu
  have ratio : (0 : ℝ) < k / m := div_pos kR mR
  have u1 : |u| ≤ 1 := by
    have seven : Real.log 7 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have q := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at q
      linarith
    have up : Real.log (k / m) ≤ Real.log 7 := by
      refine Real.log_le_log ratio ((div_le_iff₀ mR).2 ?_)
      exact_mod_cast hk
    have lo : Real.log (1 / 7) ≤ Real.log (k / m) := by
      refine Real.log_le_log (by norm_num) ((le_div_iff₀ mR).2 ?_)
      have : (m : ℝ) ≤ 7 * k := by exact_mod_cast hm
      linarith
    rw [one_div, Real.log_inv] at lo
    rw [hu, abs_le]
    constructor <;> linarith
  have bound := sum_weight_le_tilt h u1 S hS (u * ((k : ℝ) - m)) fun w hw ↦ by
    rw [hz w hw]
    push_cast
    exact le_rfl
  -- the exponential of the tilted bound
  have eu : Real.exp (2 * u) = k / m := by
    rw [hu, show 2 * (Real.log (k / m) / 2) = Real.log (k / m) by ring, Real.exp_log ratio]
  have ch : 2 * Real.cosh u = τ / k * Real.exp u := by
    have a : Real.exp (-u) = Real.exp u * (m / k) := by
      have b : Real.exp (-u) = Real.exp u * (Real.exp (2 * u))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        ring
      rw [b, eu, inv_div]
    rw [Real.cosh_eq, a, τR]
    field_simp
  have ch' : 2 * Real.cosh u = τ / m * Real.exp (-u) := by
    have a : Real.exp u = Real.exp (-u) * (k / m) := by
      rw [← eu, ← Real.exp_add]
      congr 1
      ring
    rw [ch, a, τR]
    field_simp
  have pos : 0 < 2 * K.P * Real.cosh u := mul_pos (by linarith) (Real.cosh_pos u)
  have key : Real.exp ((Real.log (2 * K.P * Real.cosh u) + 1 / 500) * τ - u * ((k : ℝ) - m)) =
      Real.exp (τ / 500) * K.P ^ τ * ((τ / k) ^ k * (τ / m) ^ m) := by
    have a : Real.exp (Real.log (2 * K.P * Real.cosh u) * τ) = K.P ^ τ * (2 * Real.cosh u) ^ τ := by
      rw [mul_comm, Real.exp_natCast_mul, Real.exp_log pos, ← mul_pow]
      congr 1
      ring
    have b : (2 * Real.cosh u) ^ τ =
        (τ / k) ^ k * (τ / m) ^ m * Real.exp (u * ((k : ℝ) - m)) := by
      have c : (2 * Real.cosh u) ^ τ = (2 * Real.cosh u) ^ k * (2 * Real.cosh u) ^ m := by
        rw [← pow_add]
      have d : (2 * Real.cosh u) ^ k = (τ / k) ^ k * Real.exp (k * u) := by
        rw [Real.exp_natCast_mul, ← mul_pow, ← ch]
      have e : (2 * Real.cosh u) ^ m = (τ / m) ^ m * Real.exp (m * -u) := by
        rw [Real.exp_natCast_mul, ← mul_pow, ← ch']
      have f : Real.exp (u * ((k : ℝ) - m)) = Real.exp (k * u) * Real.exp (m * -u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [c, d, e, f]
      ring
    rw [add_mul, sub_eq_add_neg, Real.exp_add, Real.exp_add, a, b, Real.exp_neg,
      show (1 : ℝ) / 500 * τ = τ / 500 by ring]
    have := (Real.exp_pos (u * ((k : ℝ) - m))).ne'
    field_simp
  have binom : (τ / k : ℝ) ^ k * (τ / m) ^ m ≤ (τ + 1) * (τ.choose k : ℝ) := by
    have c := pow_le_choose_mul τ k (by omega)
    have e : τ - k = m := by omega
    rw [e] at c
    have cR : (τ : ℝ) ^ τ ≤ (τ + 1) * ((τ.choose k : ℝ) * k ^ k * m ^ m) := by
      exact_mod_cast c
    rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, ← hτ,
      div_le_iff₀ (mul_pos (pow_pos kR _) (pow_pos mR _))]
    exact cR.trans_eq (by ring)
  refine bound.trans (key.le.trans ?_)
  have nn : 0 ≤ Real.exp (τ / 500) * K.P ^ τ :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  refine (mul_le_mul_of_nonneg_left binom nn).trans_eq ?_
  ring

end Kinds

end ColdIsing.Words
