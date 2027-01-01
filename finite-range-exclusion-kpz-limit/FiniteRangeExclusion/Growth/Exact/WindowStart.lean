/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.Near
public import FiniteRangeExclusion.Growth.Variance.Coin
public import FiniteRangeExclusion.Growth.Variance.Window

/-!
# Starts in a window

`startOf M A` is the start with the height `0` at the site `0` whose step after the site `-M + k`
goes up if `k ∈ A`, for `k < 2 * M`, and down otherwise.  `fromStart` is the mean of `f (h z - k)`
after some time, for the exclusion process in the window with this start and its height `k` at the
site `x`.

`coin_window`: if one looks at `n` consecutive ones of many independent steps, then they are `n`
independent steps.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {M : ℕ}

/-! ### The heights -/

/-- The start with the height `0` at the site `0` whose step after the site `-M + k` goes up if
`k ∈ A`. -/
def startOf (M : ℕ) (A : Finset ℕ) (y : ℤ) : ℤ :=
  path A (y + M).toNat - path A M

theorem steps_startOf (M : ℕ) (A : Finset ℕ) : Steps M (startOf M A) := by
  intro y h1 _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y + M = n := ⟨(y + M).toNat, by omega⟩
  have e1 : (y + M).toNat = n := by omega
  have e2 : (y + 1 + M).toNat = n + 1 := by omega
  unfold startOf
  rw [e1, e2, path_succ]
  split_ifs <;> omega

/-- Heights with these steps are this start. -/
theorem eq_startOf {A : Finset ℕ} {h : ℤ → ℤ} (h0 : h 0 = 0)
    (hs : ∀ n : ℕ, n < 2 * M →
      h (-(M : ℤ) + n + 1) = h (-(M : ℤ) + n) + if n ∈ A then 1 else -1) {y : ℤ}
    (h1 : -(M : ℤ) ≤ y) (h2 : y ≤ M) : h y = startOf M A y := by
  have key : ∀ n : ℕ, n ≤ 2 * M → h (-(M : ℤ) + n) = h (-(M : ℤ)) + path A n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, add_zero, path_zero, add_zero]
    | succ n ih =>
      intro hn
      have e : -(M : ℤ) + ((n + 1 : ℕ) : ℤ) = -(M : ℤ) + n + 1 := by omega
      rw [e, hs n (by omega), ih (by omega), path_succ, add_assoc]
  have k1 := key M (by omega)
  have k2 := key (y + M).toNat (by omega)
  have e2 : -(M : ℤ) + ((y + M).toNat : ℤ) = y := by omega
  rw [neg_add_cancel, h0] at k1
  rw [e2] at k2
  unfold startOf
  linarith

/-- The height at `y` is at most `|y|`. -/
theorem Steps.abs_le {g : ℤ → ℤ} (hg : Steps M g) (h0 : g 0 = 0) {y : ℤ} (h1 : -(M : ℤ) ≤ y)
    (h2 : y ≤ M) : |g y| ≤ |y| := by
  have key : ∀ n : ℕ, n ≤ M → |g (n : ℤ)| ≤ n ∧ |g (-(n : ℤ))| ≤ n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Nat.cast_zero, neg_zero, h0, abs_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨i1, i2⟩ := ih (by omega)
      have a1 := _root_.abs_le.1 i1
      have a2 := _root_.abs_le.1 i2
      have s1 := hg n (by omega) (by omega)
      have s2 := hg (-(n : ℤ) - 1) (by omega) (by omega)
      have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e2 : -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 := by omega
      rw [sub_add_cancel] at s2
      rw [e2, e1]
      exact ⟨_root_.abs_le.2 ⟨by omega, by omega⟩, _root_.abs_le.2 ⟨by omega, by omega⟩⟩
  have k := key y.natAbs (by omega)
  rcases le_total 0 y with h | h
  · have e : ((y.natAbs : ℕ) : ℤ) = y := by omega
    rw [e] at k
    rw [abs_of_nonneg h]
    exact k.1
  · have e : ((y.natAbs : ℕ) : ℤ) = -y := by omega
    rw [e, neg_neg] at k
    rw [abs_of_nonpos h]
    exact k.2

/-- `Settles` for all functions `f (h z - k)` that occur if `k` is the height of the start at the
site `x`. -/
def SettlesGap (M : ℕ) (f : ℤ → ℝ) (c t : ℝ) (x z : ℤ) (ε : ℝ) : Prop :=
  (-(M : ℤ) ≤ x ∧ x ≤ M) ∧
    ∀ k : ℤ, |k| ≤ |x| → Settles M (fun u ↦ f (u - k)) c t z |(z : ℝ)| ε

theorem exists_gap_window {f : ℤ → ℝ} (hf : Mild f) {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (x z : ℤ)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, SettlesGap M f c t x z ε := by
  obtain ⟨a, b, ha, hb, h1⟩ := exists_growth hf
  have ha' : 0 ≤ a * Real.exp (b * |(x : ℝ)|) := mul_nonneg ha (Real.exp_pos _).le
  obtain ⟨M, hM, h2⟩ := exists_window ha' hb hc ht z |(z : ℝ)| x.natAbs hε
  refine ⟨M, by omega, fun k hk ↦ h2 _ fun u ↦ ?_⟩
  refine (h1 (u - k)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha
  have h3 : |((u - k : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(u : ℝ)| := by
    have h4 := Rings.abs_sub_le_add (u : ℝ) (k : ℝ)
    have h5 : |(k : ℝ)| ≤ |(x : ℝ)| := by exact_mod_cast hk
    rw [Int.cast_sub]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h3 hb
  linarith

/-- The mean of `f (h_t z - h_0 x)` in the window, as a function of the steps of the start. -/
noncomputable def fromStart (M : ℕ) (f : ℤ → ℝ) (c t : ℝ) (x z : ℤ) (A : Finset ℕ) : ℝ :=
  (window M c).semi t (fun g ↦ f (g z - startOf M A x)) (startOf M A)

/-! ### Independent steps -/

theorem coin_shift (a n : ℕ) (q : ℝ) : ∀ G : Finset ℕ → ℝ,
    coin (fun _ ↦ q) (a + n) (fun A ↦ G {i ∈ range n | a + i ∈ A}) = coin (fun _ ↦ q) n G := by
  induction n with
  | zero =>
    intro G
    have e : (fun A : Finset ℕ ↦ G {i ∈ range 0 | a + i ∈ A}) = fun _ ↦ G ∅ :=
      funext fun A ↦ by rw [range_zero, filter_empty]
    rw [e, coin_const, coin_zero]
  | succ n ih =>
    intro G
    have e1 : coin (fun _ ↦ q) (a + n) (fun A ↦ G {i ∈ range (n + 1) | a + i ∈ A}) =
        coin (fun _ ↦ q) n G := by
      rw [← ih G]
      refine coin_congr fun A hA ↦ congrArg G ?_
      have hn : a + n ∉ A := fun h ↦ by
        have h1 := mem_range.1 (hA h)
        omega
      rw [range_add_one, filter_insert, if_neg hn]
    have e2 : coin (fun _ ↦ q) (a + n)
        (fun A ↦ G {i ∈ range (n + 1) | a + i ∈ insert (a + n) A}) =
          coin (fun _ ↦ q) n fun A ↦ G (insert n A) := by
      rw [← ih fun A ↦ G (insert n A)]
      refine coin_congr fun A _ ↦ congrArg G ?_
      rw [range_add_one, filter_insert, if_pos (mem_insert_self _ _)]
      refine congrArg (insert n) (filter_congr fun i hi ↦ ?_)
      have h1 := mem_range.1 hi
      rw [mem_insert]
      exact or_iff_right (by omega)
    rw [← add_assoc, coin_succ, e1, e2, coin_succ]

/-- **Consecutive ones of independent steps are independent steps.** -/
theorem coin_window {a n m : ℕ} (h : a + n ≤ m) (q : ℝ) (G : Finset ℕ → ℝ) :
    coin (fun _ ↦ q) m (fun A ↦ G {i ∈ range n | a + i ∈ A}) = coin (fun _ ↦ q) n G := by
  refine (coin_of_left (M := a + n) (p' := fun _ ↦ q) (f := fun A ↦ G {i ∈ range n | a + i ∈ A})
    (fun k hk A ↦ congrArg G (filter_congr fun i hi ↦ ?_)) (fun _ _ ↦ rfl) h).trans
      (coin_shift a n q G)
  have h1 := mem_range.1 hi
  rw [mem_insert]
  exact or_iff_right (by omega)

theorem abs_coin_sub_le {q ε : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) {n : ℕ} {F G : Finset ℕ → ℝ}
    (h : ∀ A ⊆ range n, |F A - G A| ≤ ε) :
    |coin (fun _ ↦ q) n F - coin (fun _ ↦ q) n G| ≤ ε := by
  have h1 : coin (fun _ ↦ q) n F ≤ coin (fun _ ↦ q) n fun A ↦ G A + ε :=
    coin_mono (fun _ _ ↦ hq) fun A hA ↦ by linarith [(_root_.abs_le.1 (h A hA)).2]
  have h2 : coin (fun _ ↦ q) n G ≤ coin (fun _ ↦ q) n fun A ↦ F A + ε :=
    coin_mono (fun _ _ ↦ hq) fun A hA ↦ by linarith [(_root_.abs_le.1 (h A hA)).1]
  have e : ∀ H : Finset ℕ → ℝ, coin (fun _ ↦ q) n (fun A ↦ H A + ε) = coin (fun _ ↦ q) n H + ε :=
    fun H ↦ (coin_add (fun _ ↦ q) n H fun _ ↦ ε).trans (by rw [coin_const])
  rw [e] at h1 h2
  exact _root_.abs_le.2 ⟨by linarith, by linarith⟩

end FiniteRangeExclusion.Growth.Exact
