/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Means over independent steps, and a concave function

`coin p n f` is the mean of `f A`, where the set `A` contains each `k < n` with probability `p k`,
independently.

`concaveOn_coin`: suppose that `f (insert i (insert j A)) + f A ≤ f (insert i A) + f (insert j A)` for
`i < j < M`, so that all mixed second differences in the first `M` steps have one sign.  Then the mean
is a concave function of the common probability `q` of these steps, the others being fixed.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Variance

/-- The mean of `f A` if `A` contains each `k < n` with probability `p k`, independently. -/
def coin (p : ℕ → ℝ) : ℕ → (Finset ℕ → ℝ) → ℝ
  | 0, f => f ∅
  | n + 1, f => (1 - p n) * coin p n f + p n * coin p n fun A ↦ f (insert n A)

variable {p p' : ℕ → ℝ} {n M : ℕ} {f g : Finset ℕ → ℝ}

theorem coin_zero (p : ℕ → ℝ) (f : Finset ℕ → ℝ) : coin p 0 f = f ∅ :=
  rfl

theorem coin_succ (p : ℕ → ℝ) (n : ℕ) (f : Finset ℕ → ℝ) : coin p (n + 1) f =
    (1 - p n) * coin p n f + p n * coin p n fun A ↦ f (insert n A) :=
  rfl

theorem coin_const (p : ℕ → ℝ) (n : ℕ) (c : ℝ) : coin p n (fun _ ↦ c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coin_succ, ih]
    ring

theorem coin_add (p : ℕ → ℝ) (n : ℕ) (f g : Finset ℕ → ℝ) :
    coin p n (fun A ↦ f A + g A) = coin p n f + coin p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [coin_succ, coin_succ, coin_succ, ih f g,
      ih (fun A ↦ f (insert n A)) fun A ↦ g (insert n A)]
    ring

theorem coin_mul_left (p : ℕ → ℝ) (n : ℕ) (c : ℝ) (f : Finset ℕ → ℝ) :
    coin p n (fun A ↦ c * f A) = c * coin p n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [coin_succ, coin_succ, ih f, ih fun A ↦ f (insert n A)]
    ring

theorem coin_sub (p : ℕ → ℝ) (n : ℕ) (f g : Finset ℕ → ℝ) :
    coin p n (fun A ↦ f A - g A) = coin p n f - coin p n g := by
  have h : coin p n (fun A ↦ f A + -1 * g A) = coin p n f + coin p n fun A ↦ -1 * g A :=
    coin_add p n f fun A ↦ -1 * g A
  rw [coin_mul_left] at h
  have e : (fun A ↦ f A - g A) = fun A ↦ f A + -1 * g A := funext fun A ↦ by ring
  rw [e, h]
  ring

/-- Only subsets of `range n` occur. -/
theorem coin_mono (hp : ∀ k < n, 0 ≤ p k ∧ p k ≤ 1) (h : ∀ A ⊆ range n, f A ≤ g A) :
    coin p n f ≤ coin p n g := by
  induction n generalizing f g with
  | zero => exact h ∅ (empty_subset _)
  | succ n ih =>
    rw [coin_succ, coin_succ]
    have h0 := hp n (Nat.lt_succ_self n)
    have hr : range n ⊆ range (n + 1) := range_subset_range.2 (Nat.le_succ n)
    have h1 := ih (f := f) (g := g) (fun k hk ↦ hp k (by omega)) fun A hA ↦ h A (hA.trans hr)
    have h2 := ih (f := fun A ↦ f (insert n A)) (g := fun A ↦ g (insert n A))
      (fun k hk ↦ hp k (by omega)) fun A hA ↦ h _ (insert_subset (self_mem_range_succ n) (hA.trans hr))
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith)) (mul_le_mul_of_nonneg_left h2 h0.1)

theorem coin_nonneg (hp : ∀ k < n, 0 ≤ p k ∧ p k ≤ 1) (h : ∀ A ⊆ range n, 0 ≤ f A) :
    0 ≤ coin p n f := by
  have h1 := coin_mono (p := p) (f := fun _ ↦ 0) (g := f) hp h
  rwa [coin_const] at h1

theorem coin_congr (hf : ∀ A ⊆ range n, f A = g A) : coin p n f = coin p n g := by
  induction n generalizing f g with
  | zero => exact hf ∅ (empty_subset _)
  | succ n ih =>
    have hr : range n ⊆ range (n + 1) := range_subset_range.2 (Nat.le_succ n)
    rw [coin_succ, coin_succ, ih (f := f) (g := g) fun A hA ↦ hf A (hA.trans hr),
      ih (f := fun A ↦ f (insert n A)) (g := fun A ↦ g (insert n A)) fun A hA ↦
        hf _ (insert_subset (self_mem_range_succ n) (hA.trans hr))]

/-- The mean as a sum over all subsets. -/
theorem coin_eq_sum (p : ℕ → ℝ) (n : ℕ) (f : Finset ℕ → ℝ) : coin p n f =
    ∑ A ∈ (range n).powerset, (∏ k ∈ range n, if k ∈ A then p k else 1 - p k) * f A := by
  induction n generalizing f with
  | zero => simp [coin_zero]
  | succ n ih =>
    have hd : Disjoint (range n).powerset ((range n).powerset.image (insert n)) := by
      rw [disjoint_left]
      intro A hA hB
      obtain ⟨B, _, rfl⟩ := mem_image.1 hB
      exact notMem_range_self (mem_powerset.1 hA (mem_insert_self n B))
    have hi : Set.InjOn (insert n) ((range n).powerset : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      have h1 : n ∉ A := fun h ↦ notMem_range_self (mem_powerset.1 (mem_coe.1 hA) h)
      have h2 : n ∉ B := fun h ↦ notMem_range_self (mem_powerset.1 (mem_coe.1 hB) h)
      rw [← erase_insert h1, ← erase_insert h2, hAB]
    rw [coin_succ, ih, ih, range_add_one, powerset_insert, sum_union hd, sum_image hi, mul_sum,
      mul_sum]
    congr 1
    · refine sum_congr rfl fun A hA ↦ ?_
      have h1 : n ∉ A := fun h ↦ notMem_range_self (mem_powerset.1 hA h)
      rw [prod_insert notMem_range_self, if_neg h1]
      ring
    · refine sum_congr rfl fun A hA ↦ ?_
      have h3 : ∏ k ∈ range n, (if k ∈ insert n A then p k else 1 - p k) =
          ∏ k ∈ range n, if k ∈ A then p k else 1 - p k := by
        refine prod_congr rfl fun k hk ↦ ?_
        have h4 : k ∈ insert n A ↔ k ∈ A := by
          rw [mem_insert]
          exact or_iff_right (mem_range.1 hk).ne
        simp only [h4]
      rw [prod_insert notMem_range_self, if_pos (mem_insert_self n A), h3]
      ring

/-! ### Functions that see only some of the steps -/

/-- If `f` does not see the steps from `M` on, their probabilities do not matter, nor their number. -/
theorem coin_of_left (hf : ∀ k, M ≤ k → ∀ A, f (insert k A) = f A) (h : ∀ k < M, p k = p' k)
    (hn : M ≤ n) : coin p n f = coin p' M f := by
  induction n, hn using Nat.le_induction with
  | base =>
    clear hf
    induction M generalizing f with
    | zero => rfl
    | succ M ih =>
      rw [coin_succ, coin_succ, h M (Nat.lt_succ_self M), ih (f := f) fun k hk ↦ h k (by omega),
        ih (f := fun A ↦ f (insert M A)) fun k hk ↦ h k (by omega)]
  | succ n hn ih =>
    have e : (fun A ↦ f (insert n A)) = f := funext (hf n hn)
    rw [coin_succ, e, ih]
    ring

/-- If `f` does not see the steps before `M`, their probabilities do not matter. -/
theorem coin_of_right (hf : ∀ k < M, ∀ A, f (insert k A) = f A) (h : ∀ k, M ≤ k → p k = p' k)
    (n : ℕ) : coin p n f = coin p' n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [coin_succ, coin_succ]
    rcases lt_or_ge n M with h1 | h1
    · have e : (fun A ↦ f (insert n A)) = f := funext (hf n h1)
      rw [e, ih hf]
      ring
    · have h2 : ∀ k < M, ∀ A, (fun A ↦ f (insert n A)) (insert k A) = (fun A ↦ f (insert n A)) A := by
        intro k hk A
        change f (insert n (insert k A)) = f (insert n A)
        rw [insert_comm, hf k hk]
      rw [ih hf, ih (f := fun A ↦ f (insert n A)) h2, h n h1]

/-! ### Monotone and concave in the probability -/

/-- The first `M` steps have probability `q`, the others probability `r`. -/
def split (M : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  if k < M then q else r

theorem split_left {M k : ℕ} (h : k < M) (q r : ℝ) : split M q r k = q :=
  if_pos h

theorem split_right {M k : ℕ} (h : M ≤ k) (q r : ℝ) : split M q r k = r :=
  if_neg (not_lt.2 h)

theorem split_mem {M : ℕ} {q r : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) (k : ℕ) :
    0 ≤ split M q r k ∧ split M q r k ≤ 1 := by
  unfold split
  split_ifs
  · exact hq
  · exact hr

theorem coin_split_mono {r x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∀ {n : ℕ}, n ≤ M → ∀ {f : Finset ℕ → ℝ}, (∀ i < n, ∀ A, f A ≤ f (insert i A)) →
      coin (split M x r) n f ≤ coin (split M y r) n f := by
  intro n
  induction n with
  | zero => exact fun _ _ _ ↦ le_rfl
  | succ n ih =>
    intro hn f hf
    have h1 := ih (by omega) (f := f) fun i hi ↦ hf i (by omega)
    have h2 := ih (by omega) (f := fun A ↦ f (insert n A)) fun i hi A ↦ by
      rw [insert_comm]
      exact hf i (by omega) _
    have h3 : coin (split M x r) n f ≤ coin (split M x r) n fun A ↦ f (insert n A) :=
      coin_mono (fun k hk ↦ by rw [split_left (by omega)]; exact ⟨hx, hxy.trans hy⟩)
        fun A _ ↦ hf n (Nat.lt_succ_self n) A
    rw [coin_succ, coin_succ, split_left (by omega), split_left (by omega)]
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hy)
    have h5 := mul_le_mul_of_nonneg_left h2 (hx.trans hxy)
    have h6 := mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h3)
    nlinarith

/-- All mixed second differences in the first `M` steps are at most zero. -/
def Bends (M : ℕ) (f : Finset ℕ → ℝ) : Prop :=
  ∀ i j, i < j → j < M → ∀ A,
    f (insert i (insert j A)) + f A ≤ f (insert i A) + f (insert j A)

theorem Bends.comp_insert (hf : Bends M f) (k : ℕ) : Bends M fun A ↦ f (insert k A) := by
  intro i j hij hj A
  have h := hf i j hij hj (insert k A)
  have e1 : insert k (insert i (insert j A)) = insert i (insert j (insert k A)) := by
    rw [insert_comm k i, insert_comm k j]
  change f (insert k (insert i (insert j A))) + f (insert k A) ≤
    f (insert k (insert i A)) + f (insert k (insert j A))
  rw [e1, insert_comm k i A, insert_comm k j A]
  exact h

theorem concave_step {A B : ℝ → ℝ} (hA : ConcaveOn ℝ (Set.Icc 0 1) A)
    (hB : ConcaveOn ℝ (Set.Icc 0 1) B)
    (hD : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → A x - B x ≤ A y - B y) :
    ConcaveOn ℝ (Set.Icc 0 1) fun q ↦ (1 - q) * A q + q * B q := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hr := convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have h1 := hA.2 hx hy ha hb hab
  have h2 := hB.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hr h1 h2 ⊢
  have h3 : 0 ≤ (y - x) * ((A y - B y) - (A x - B x)) := by
    rcases le_total x y with h | h
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (hD x y hx.1 h hy.2))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (hD y x hy.1 h hx.2))
  have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hr.2)
  have h5 := mul_le_mul_of_nonneg_left h2 hr.1
  have h6 := mul_nonneg (mul_nonneg ha hb) h3
  obtain rfl : b = 1 - a := by linarith
  nlinarith

/-- **The mean is concave in the probability of the first `M` steps.** -/
theorem concaveOn_coin (hf : Bends M f) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (n : ℕ) :
    ConcaveOn ℝ (Set.Icc 0 1) fun q ↦ coin (split M q r) n f := by
  induction n generalizing f with
  | zero =>
    change ConcaveOn ℝ (Set.Icc 0 1) fun _ ↦ f ∅
    exact concaveOn_const _ (convex_Icc 0 1)
  | succ n ih =>
    rcases lt_or_ge n M with hn | hn
    · have h := concave_step (ih hf) (ih (hf.comp_insert n)) fun x y hx hxy hy ↦ by
        rw [← coin_sub, ← coin_sub]
        refine coin_split_mono hx hxy hy hn.le fun i hi A ↦ ?_
        have h := hf i n hi hn A
        change f A - f (insert n A) ≤ f (insert i A) - f (insert n (insert i A))
        rw [insert_comm n i]
        linarith
      refine h.congr fun q _ ↦ ?_
      rw [coin_succ, split_left hn]
    · have h1 : ConcaveOn ℝ (Set.Icc 0 1) fun q ↦
          (1 - r) • coin (split M q r) n f + r • coin (split M q r) n fun A ↦ f (insert n A) :=
        ((ih hf).smul (sub_nonneg.2 hr.2)).add
          ((ih (hf.comp_insert n)).smul hr.1)
      refine h1.congr fun q _ ↦ ?_
      rw [coin_succ, split_right hn]
      rfl

end FiniteRangeExclusion.Growth.Variance
