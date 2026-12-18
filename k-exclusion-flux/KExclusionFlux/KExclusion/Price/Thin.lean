/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# At most scales a path is thin

Let `f t` be the place of a path at the time `t`, and let `τ` be a function with
`|f (t + 1) - f t| ≤ τ (t + 1) - τ t`; for example, `τ t` may be the number of steps up to the time
`t`.  Cut the time into blocks of length `k`.  A block is a *stray* one if the path gets farther
than `ε * k` away from its chord in this block, or makes more than `ε * k` steps in a single unit
of time (`Stray`).

`exists_thin_scales`: there are numbers `s` and `J`, depending on `C`, `ε` and `ζ` only, such that
for every path with at most `C * n` steps in the time `n`, a multiple of `k₀ * s ^ J`, the share of
stray blocks, in the mean over the lengths `k₀ * s, k₀ * s ^ 2, ..., k₀ * s ^ J`, is at most `ζ`.

*Proof.*  Let `hub A k d` be `d ^ 2 / k` if `|d| ≤ A * k`, and continue this function of `d` along
its tangents.  Add this up over the blocks of length `k`, with the way `d` made in the block.  If
the blocks are cut into `s` pieces each, the sum doesn't fall, as `hub A k` is convex, and it grows
by at least `m ^ 2 * k` for each block of moderate slope in which one of the new points is `m * k`
or more away from the chord (`psi_add_le`).  But it is never more than `2 * A` times the number of
steps.  So there can't be many such blocks in the mean over the scales (`sum_bent_le`).  This is
used for `f`, and for `τ`, too, so that no large way is hidden between two neighbouring points.

The idea of a length that grows when blocks are halved is that of the page
`k-exclusion-is-rough-at-every-density-proof` of this repository, Section 3.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace KExclusionFlux.KExclusion.Price

/-! ### A convex function with bounded slope -/

/-- The function `d ^ 2 / k` for `|d| ≤ A * k`, continued along its tangents. -/
noncomputable def hub (A k d : ℝ) : ℝ :=
  if |d| ≤ A * k then d ^ 2 / k else 2 * A * |d| - A ^ 2 * k

section Hub

variable {A k p : ℝ}

/-- The tangents with slopes up to `2 * A` lie below the function. -/
theorem line_le_hub (hk : 0 < k) (hp : |p| ≤ A) (d : ℝ) :
    2 * p * d - p ^ 2 * k ≤ hub A k d := by
  unfold hub
  split_ifs with h
  · rw [le_div_iff₀ hk]
    nlinarith [sq_nonneg (d - p * k)]
  · have h1 : p * d ≤ |p| * |d| := (le_abs_self _).trans (abs_mul p d).le
    have h2 := mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 (not_le.1 h).le)
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hp)) hk.le
    have h4 := sq_abs p
    rw [← h4]
    linarith

theorem hub_le_sq (hk : 0 < k) (A d : ℝ) : hub A k d ≤ d ^ 2 / k := by
  unfold hub
  split_ifs with h
  · exact le_rfl
  · rw [le_div_iff₀ hk, ← sq_abs d]
    nlinarith [sq_nonneg (|d| - A * k)]

theorem hub_le_abs (hA : 0 ≤ A) (hk : 0 < k) (d : ℝ) : hub A k d ≤ 2 * A * |d| := by
  unfold hub
  split_ifs with h
  · rw [div_le_iff₀ hk, ← sq_abs d]
    have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg d)
    have h2 := mul_nonneg (mul_nonneg hA (abs_nonneg d)) hk.le
    linarith
  · have h1 := mul_nonneg (sq_nonneg A) hk.le
    linarith

/-- One of the tangents touches. -/
theorem exists_line (hA : 0 ≤ A) (hk : 0 < k) (d : ℝ) :
    ∃ p, |p| ≤ A ∧ hub A k d = 2 * p * d - p ^ 2 * k := by
  by_cases h : |d| ≤ A * k
  · obtain ⟨p, hp⟩ : ∃ p, p * k = d := ⟨d / k, div_mul_cancel₀ d hk.ne'⟩
    refine ⟨p, ?_, ?_⟩
    · rw [← hp, abs_mul, abs_of_pos hk] at h
      exact le_of_mul_le_mul_right h hk
    · rw [hub, if_pos h, div_eq_iff hk.ne', ← hp]
      ring
  · rcases le_total 0 d with h1 | h1
    · refine ⟨A, (abs_of_nonneg hA).le, ?_⟩
      rw [hub, if_neg h, abs_of_nonneg h1]
    · refine ⟨-A, by rw [abs_neg, abs_of_nonneg hA], ?_⟩
      rw [hub, if_neg h, abs_of_nonpos h1]
      ring

/-! ### One block -/

theorem line_le_sum (hk : 0 < k) (hp : |p| ≤ A) (u : ℕ → ℝ) (r : ℕ) :
    2 * p * (u r - u 0) - p ^ 2 * (k * r) ≤ ∑ l ∈ range r, hub A k (u (l + 1) - u l) := by
  have h1 : ∑ l ∈ range r, (2 * p * (u (l + 1) - u l) - p ^ 2 * k) =
      2 * p * (u r - u 0) - p ^ 2 * (k * r) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [← h1]
  exact Finset.sum_le_sum fun l _ ↦ line_le_hub hk hp _

/-- Cutting a block into pieces doesn't make the sum smaller. -/
theorem hub_le_sum (hA : 0 ≤ A) (hk : 0 < k) (u : ℕ → ℝ) {s : ℕ} (hs : 0 < s) :
    hub A (k * s) (u s - u 0) ≤ ∑ l ∈ range s, hub A k (u (l + 1) - u l) := by
  obtain ⟨p, hp, h⟩ := exists_line hA (mul_pos hk (Nat.cast_pos.2 hs)) (u s - u 0)
  rw [h]
  exact line_le_sum hk hp u s

/-- If one of the new points is far from the chord, the sum grows. -/
theorem hub_add_le_sum {R m : ℝ} (hm : 0 ≤ m) (hk : 0 < k) (u : ℕ → ℝ) {s L : ℕ} (hs : 0 < s)
    (hL : L ≤ s) (h1 : |u s - u 0| ≤ R * (k * s))
    (h2 : m * (k * s) ≤ |u L - u 0 - L / s * (u s - u 0)|) :
    hub (R + m) (k * s) (u s - u 0) + m ^ 2 * (k * s) ≤
      ∑ l ∈ range s, hub (R + m) k (u (l + 1) - u l) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hL
  have hs0 : (0 : ℝ) < ((L + r : ℕ) : ℝ) := Nat.cast_pos.2 hs
  have hks := mul_pos hk hs0
  have hc : ((L + r : ℕ) : ℝ) = L + r := Nat.cast_add L r
  obtain ⟨d, hd⟩ : ∃ d, d = u (L + r) - u 0 := ⟨_, rfl⟩
  rw [← hd] at h1 h2 ⊢
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * (k * ((L + r : ℕ) : ℝ)) = d :=
    ⟨d / (k * ((L + r : ℕ) : ℝ)), div_mul_cancel₀ d hks.ne'⟩
  have hρR : |ρ| ≤ R := by
    rw [← hρ, abs_mul, abs_of_pos hks] at h1
    exact le_of_mul_le_mul_right h1 hks
  have h3 : (L : ℝ) / ((L + r : ℕ) : ℝ) * d = ρ * (k * L) := by
    rw [← hρ, div_mul_eq_mul_div, div_eq_iff hs0.ne']
    ring
  rw [h3] at h2
  obtain ⟨e, he, he2, h4⟩ : ∃ e, |e| ≤ m ∧ e ^ 2 = m ^ 2 ∧
      m * (m * (k * ((L + r : ℕ) : ℝ))) ≤ e * (u L - u 0 - ρ * (k * L)) := by
    have h5 := mul_le_mul_of_nonneg_left h2 hm
    rcases le_total 0 (u L - u 0 - ρ * (k * L)) with h6 | h6
    · rw [abs_of_nonneg h6] at h5
      exact ⟨m, (abs_of_nonneg hm).le, rfl, h5⟩
    · rw [abs_of_nonpos h6] at h5
      exact ⟨-m, by rw [abs_neg, abs_of_nonneg hm], neg_sq m, by linarith⟩
  have a1 := line_le_sum hk ((abs_add_le ρ e).trans (add_le_add hρR he)) u L
  have a2 : 2 * ρ * (u (L + r) - u L) - ρ ^ 2 * (k * r) ≤
      ∑ x ∈ range r, hub (R + m) k (u (L + x + 1) - u (L + x)) :=
    line_le_sum hk (hρR.trans (le_add_of_nonneg_right hm)) (fun l ↦ u (L + l)) r
  have h5 : hub (R + m) (k * ((L + r : ℕ) : ℝ)) d ≤ ρ * d := by
    refine (hub_le_sq hks _ _).trans (le_of_eq ?_)
    rw [div_eq_iff hks.ne']
    linear_combination (-d) * hρ
  have h6 : 2 * (ρ + e) * (u L - u 0) - (ρ + e) ^ 2 * (k * L) +
      (2 * ρ * (u (L + r) - u L) - ρ ^ 2 * (k * r)) =
        ρ * d + 2 * (e * (u L - u 0 - ρ * (k * L))) - m ^ 2 * (k * L) := by
    rw [hc] at hρ
    linear_combination (-ρ) * hρ - k * L * he2 - 2 * ρ * hd
  have h7 : m ^ 2 * (k * L) ≤ m ^ 2 * (k * ((L + r : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hL) hk.le) (sq_nonneg m)
  rw [Finset.sum_range_add]
  linarith

end Hub

/-! ### All blocks of one length -/

/-- The sum of `hub` over `M` blocks of length `k`. -/
noncomputable def psi (A : ℝ) (g : ℕ → ℝ) (k M : ℕ) : ℝ :=
  ∑ i ∈ range M, hub A k (g (k * (i + 1)) - g (k * i))

/-- The block number `j` of length `k * s` has a slope of at most `R`, and one of the points that
cut it into `s` pieces is at least `m * (k * s)` away from the chord. -/
def Bent (g : ℕ → ℝ) (R m : ℝ) (k s j : ℕ) : Prop :=
  |g (k * s * (j + 1)) - g (k * s * j)| ≤ R * (k * s) ∧ ∃ L ≤ s, m * (k * s) ≤
    |g (k * s * j + k * L) - g (k * s * j) - L / s * (g (k * s * (j + 1)) - g (k * s * j))|

open Classical in
/-- The number of bent blocks among the first `M`. -/
noncomputable def bentCount (g : ℕ → ℝ) (R m : ℝ) (k s M : ℕ) : ℕ :=
  ((range M).filter fun j ↦ Bent g R m k s j).card

theorem sum_blocks (F : ℕ → ℝ) (s M : ℕ) :
    ∑ i ∈ range (s * M), F i = ∑ j ∈ range M, ∑ l ∈ range s, F (s * j + l) := by
  induction M with
  | zero => rw [mul_zero, Finset.sum_range_zero, Finset.sum_range_zero]
  | succ M ih => rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ]

variable {R m : ℝ} {g : ℕ → ℝ}

/-- **From blocks to their pieces.** -/
theorem psi_add_le (hR : 0 ≤ R) (hm : 0 ≤ m) (g : ℕ → ℝ) {k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (M : ℕ) :
    psi (R + m) g (k * s) M + m ^ 2 * (k * s) * bentCount g R m k s M ≤
      psi (R + m) g k (s * M) := by
  classical
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold psi bentCount
  rw [sum_blocks, Finset.natCast_card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have e0 : k * s * j = k * (s * j + 0) := by ring
  have e1 : k * s * (j + 1) = k * (s * j + s) := by ring
  have e2 : ∀ L, k * s * j + k * L = k * (s * j + L) := fun L ↦ by ring
  have hc : ((k * s : ℕ) : ℝ) = k * s := Nat.cast_mul k s
  by_cases h : Bent g R m k s j
  · rw [if_pos h, mul_one, hc, e0, e1]
    obtain ⟨h1, L, hL, h2⟩ := h
    rw [e2 L, e0, e1] at h2
    rw [e0, e1] at h1
    exact hub_add_le_sum hm hk' (fun l ↦ g (k * (s * j + l))) hs hL h1 h2
  · rw [if_neg h, mul_zero, add_zero, hc, e0, e1]
    exact hub_le_sum (add_nonneg hR hm) hk' (fun l ↦ g (k * (s * j + l))) hs

theorem psi_nonneg (hR : 0 ≤ R) {k : ℕ} (hk : 0 < k) (M : ℕ) : 0 ≤ psi R g k M :=
  Finset.sum_nonneg fun i _ ↦ by
    have h := line_le_hub (A := R) (p := 0) (Nat.cast_pos.2 hk)
      (by rwa [abs_zero]) (g (k * (i + 1)) - g (k * i))
    linarith

/-- **In the mean over the scales there are few bent blocks.** -/
theorem sum_bent_le (hR : 0 ≤ R) (hm : 0 ≤ m) (g : ℕ → ℝ) {s : ℕ} (hs : 0 < s) (N J : ℕ) :
    ∀ {k : ℕ}, 0 < k → m ^ 2 * ∑ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
      bentCount g R m (k * s ^ i) s (s ^ (J - 1 - i) * N) ≤ psi (R + m) g k (s ^ J * N) := by
  induction J with
  | zero =>
    intro k hk
    rw [Finset.sum_range_zero, mul_zero]
    exact psi_nonneg (add_nonneg hR hm) hk _
  | succ J ih =>
    intro k hk
    have h1 := ih (Nat.mul_pos hk hs)
    have h2 := psi_add_le hR hm g hk hs (s ^ J * N)
    have e1 : s * (s ^ J * N) = s ^ (J + 1) * N := by ring
    have e2 : ∑ i ∈ range J, ((k * s ^ (i + 1) * s : ℕ) : ℝ) *
        bentCount g R m (k * s ^ (i + 1)) s (s ^ (J + 1 - 1 - (i + 1)) * N) =
          ∑ i ∈ range J, ((k * s * s ^ i * s : ℕ) : ℝ) *
            bentCount g R m (k * s * s ^ i) s (s ^ (J - 1 - i) * N) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have e3 : k * s ^ (i + 1) = k * s * s ^ i := by ring
        have e4 : J + 1 - 1 - (i + 1) = J - 1 - i := by omega
        rw [e3, e4]
    rw [e1] at h2
    rw [Finset.sum_range_succ', e2, pow_zero, mul_one, Nat.add_sub_cancel, Nat.sub_zero, mul_add,
      Nat.cast_mul k s]
    linarith

/-! ### Paths -/

/-- In the block number `j` of length `k` the path gets farther than `ε * k` away from its chord, or
it makes more than `ε * k` steps in one unit of time. -/
def Stray (f τ : ℕ → ℝ) (ε : ℝ) (k j : ℕ) : Prop :=
  (∃ t ≤ k, ε * k < |f (k * j + t) - f (k * j) - t / k * (f (k * (j + 1)) - f (k * j))|) ∨
    ∃ t < k, ε * k < τ (k * j + t + 1) - τ (k * j + t)

open Classical in
/-- The number of stray blocks among the first `M`. -/
noncomputable def strayCount (f τ : ℕ → ℝ) (ε : ℝ) (k M : ℕ) : ℕ :=
  ((range M).filter fun j ↦ Stray f τ ε k j).card

section Path

variable {f τ : ℕ → ℝ} {ε : ℝ}

theorem abs_sub_le_steps (h : ∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) (t r : ℕ) :
    |f (t + r) - f t| ≤ τ (t + r) - τ t := by
  induction r with
  | zero => rw [add_zero, sub_self, sub_self, abs_zero]
  | succ r ih =>
    have h1 := abs_sub_le (f (t + (r + 1))) (f (t + r)) (f t)
    have h2 := h (t + r)
    have h3 : |f (t + (r + 1)) - f (t + r)| ≤ τ (t + (r + 1)) - τ (t + r) := h2
    linarith

theorem monotone_steps (h : ∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) : Monotone τ :=
  monotone_nat_of_le_succ fun t ↦ sub_nonneg.1 ((abs_nonneg _).trans (h t))

theorem exists_piece {k s : ℕ} (hk : 0 < k) (hs : 0 < s) {t : ℕ} (ht : t ≤ k * s) :
    ∃ l < s, k * l ≤ t ∧ t ≤ k * (l + 1) := by
  rcases ht.lt_or_eq with h | h
  · exact ⟨t / k, Nat.div_lt_of_lt_mul h, Nat.mul_div_le t k, (Nat.lt_mul_div_succ t hk).le⟩
  · refine ⟨s - 1, Nat.sub_lt hs Nat.one_pos, ?_, ?_⟩
    · rw [h]
      exact Nat.mul_le_mul_left k (Nat.sub_le s 1)
    · rw [h, Nat.sub_add_cancel hs]

/-- A stray block has a large slope, or it is bent for the path, or it is bent for the number of
steps. -/
theorem stray_cases (h : ∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) {k s : ℕ} (hk : 0 < k)
    (hs : 0 < s) (hR : 4 * R ≤ ε * s) {j : ℕ} (hj : Stray f τ ε (k * s) j) :
    R * (k * s) < τ (k * s * (j + 1)) - τ (k * s * j) ∨ Bent f R (ε / 6) k s j ∨
      Bent τ R (ε / 6) k s j := by
  by_contra hc
  obtain ⟨h1, h2, h3⟩ : ¬ R * (k * s) < τ (k * s * (j + 1)) - τ (k * s * j) ∧
      ¬ Bent f R (ε / 6) k s j ∧ ¬ Bent τ R (ε / 6) k s j :=
    ⟨fun h4 ↦ hc (Or.inl h4), fun h4 ↦ hc (Or.inr (Or.inl h4)), fun h4 ↦ hc (Or.inr (Or.inr h4))⟩
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hs' : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hcast : ((k * s : ℕ) : ℝ) = k * s := Nat.cast_mul k s
  obtain ⟨b, hb⟩ : ∃ b, b = k * s * j := ⟨_, rfl⟩
  have hb1 : k * s * (j + 1) = b + k * s := by rw [hb, mul_add_one]
  have hτm := monotone_steps h
  have hτ0 : 0 ≤ τ (b + k * s) - τ b := sub_nonneg.2 (hτm (Nat.le_add_right _ _))
  rw [hb1, ← hb, not_lt] at h1
  have hf : |f (b + k * s) - f b| ≤ R * (k * s) := (abs_sub_le_steps h b (k * s)).trans h1
  have h2' : ∀ L ≤ s, |f (b + k * L) - f b - L / s * (f (b + k * s) - f b)| < ε / 6 * (k * s) :=
    fun L hL ↦ by
      by_contra h4
      refine h2 ⟨?_, L, hL, ?_⟩
      · rwa [hb1, ← hb]
      · rw [hb1, ← hb]
        exact not_lt.1 h4
  have h3' : ∀ L ≤ s, |τ (b + k * L) - τ b - L / s * (τ (b + k * s) - τ b)| < ε / 6 * (k * s) :=
    fun L hL ↦ by
      by_contra h4
      refine h3 ⟨?_, L, hL, ?_⟩
      · rw [hb1, ← hb, abs_of_nonneg hτ0]
        exact h1
      · rw [hb1, ← hb]
        exact not_lt.1 h4
  have hRk : R * k ≤ ε * (k * s) / 4 := by
    have h4 := mul_le_mul_of_nonneg_right hR hk'.le
    linarith
  -- the steps in one piece
  have hpiece : ∀ l < s, τ (b + k * (l + 1)) - τ (b + k * l) ≤ 7 / 12 * (ε * (k * s)) := by
    intro l hl
    have h4 := (abs_lt.1 (h3' (l + 1) hl)).2
    have h5 := (abs_lt.1 (h3' l hl.le)).1
    have h6 : ((l + 1 : ℕ) : ℝ) / s * (τ (b + k * s) - τ b) =
        l / s * (τ (b + k * s) - τ b) + (τ (b + k * s) - τ b) / s := by
      rw [Nat.cast_add_one]
      ring
    have h7 : (τ (b + k * s) - τ b) / s ≤ R * k := by
      rw [div_le_iff₀ hs']
      linarith
    linarith
  have hε : 0 ≤ ε * (k * s) := by
    have h4 := (abs_nonneg _).trans (h2' 0 (Nat.zero_le s)).le
    linarith
  rcases hj with ⟨t, ht, h4⟩ | ⟨t, ht, h4⟩
  · rw [hb1, ← hb, hcast] at h4
    obtain ⟨l, hl, hl1, hl2⟩ := exists_piece hk hs ht
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl1
    have h5 : |f (b + (k * l + r)) - f (b + k * l)| ≤ 7 / 12 * (ε * (k * s)) := by
      have h6 := abs_sub_le_steps h (b + k * l) r
      have h7 : τ (b + k * l + r) ≤ τ (b + k * (l + 1)) := hτm (by omega)
      rw [← Nat.add_assoc]
      linarith [hpiece l hl]
    have h6 := h2' l hl.le
    have h7 : ((k * l + r : ℕ) : ℝ) / (k * s) * (f (b + k * s) - f b) =
        l / s * (f (b + k * s) - f b) + r / (k * s) * (f (b + k * s) - f b) := by
      rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_mul_left _ _ hk'.ne', add_mul]
    have hr : (r : ℝ) ≤ k := by
      have h8 : r ≤ k := by
        rw [mul_add_one] at hl2
        omega
      exact Nat.cast_le.2 h8
    have h8 : |(r : ℝ) / (k * s) * (f (b + k * s) - f b)| ≤ R * k := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (r : ℝ) / (k * s) * |f (b + k * s) - f b| ≤ r / (k * s) * (R * (k * s)) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
        _ = R * r := by
            rw [div_mul_eq_mul_div, div_eq_iff (mul_pos hk' hs').ne']
            ring
        _ ≤ R * k := mul_le_mul_of_nonneg_left hr
            (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hf) (mul_pos hk' hs'))
    rw [h7] at h4
    have e : f (b + (k * l + r)) - f b - (l / s * (f (b + k * s) - f b) +
        r / (k * s) * (f (b + k * s) - f b)) = f (b + (k * l + r)) - f (b + k * l) +
          (f (b + k * l) - f b - l / s * (f (b + k * s) - f b)) -
            r / (k * s) * (f (b + k * s) - f b) := by ring
    rw [e] at h4
    have h9 := abs_sub (f (b + (k * l + r)) - f (b + k * l) +
      (f (b + k * l) - f b - l / s * (f (b + k * s) - f b)))
        (r / (k * s) * (f (b + k * s) - f b))
    have h10 := abs_add_le (f (b + (k * l + r)) - f (b + k * l))
      (f (b + k * l) - f b - l / s * (f (b + k * s) - f b))
    linarith
  · rw [← hb, hcast] at h4
    have hl : t / k < s := Nat.div_lt_of_lt_mul ht
    have h5 : τ (b + k * (t / k)) ≤ τ (b + t) := hτm (Nat.add_le_add_left (Nat.mul_div_le t k) b)
    have h6 : τ (b + t + 1) ≤ τ (b + k * (t / k + 1)) :=
      hτm (Nat.add_le_add_left (Nat.lt_mul_div_succ t hk) b)
    linarith [hpiece (t / k) hl]

/-- The number of blocks with a large slope. -/
theorem steep_mul_le (hτ : Monotone τ) (r : ℝ) (k M : ℕ) :
    r * ((range M).filter fun j ↦ r < τ (k * (j + 1)) - τ (k * j)).card ≤ τ (k * M) - τ 0 := by
  have h1 : ∑ j ∈ range M, (τ (k * (j + 1)) - τ (k * j)) = τ (k * M) - τ 0 := by
    have h2 := Finset.sum_range_sub (fun j ↦ τ (k * j)) M
    rwa [mul_zero] at h2
  rw [← h1, Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h2
  · rw [mul_one]
    exact h2.le
  · rw [mul_zero]
    exact sub_nonneg.2 (hτ (Nat.mul_le_mul_left k (Nat.le_succ j)))

theorem psi_le_steps (h : ∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) {A : ℝ} (hA : 0 ≤ A) {k : ℕ}
    (hk : 0 < k) (M : ℕ) : psi A f k M ≤ 2 * A * (τ (k * M) - τ 0) := by
  have h1 : ∑ j ∈ range M, (τ (k * (j + 1)) - τ (k * j)) = τ (k * M) - τ 0 := by
    have h2 := Finset.sum_range_sub (fun j ↦ τ (k * j)) M
    rwa [mul_zero] at h2
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ (hub_le_abs hA (Nat.cast_pos.2 hk) _).trans ?_
  have h3 := abs_sub_le_steps h (k * j) k
  rw [← mul_add_one] at h3
  exact mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_two hA)

theorem strayCount_le (h : ∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) {k s : ℕ} (hk : 0 < k)
    (hs : 0 < s) (hR : 4 * R ≤ ε * s) (M : ℕ) :
    strayCount f τ ε (k * s) M ≤
      ((range M).filter fun j ↦ R * (k * s) < τ (k * s * (j + 1)) - τ (k * s * j)).card +
        (bentCount f R (ε / 6) k s M + bentCount τ R (ε / 6) k s M) := by
  classical
  unfold strayCount bentCount
  refine (Finset.card_le_card fun j hj ↦ ?_).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
  rcases stray_cases h hk hs hR h2 with h3 | h3 | h3
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h3⟩)
  · exact Or.inr (Or.inr ⟨h1, h3⟩)

end Path

/-- **At most scales a path is thin.**  There are `s` and `J` such that for every path that makes at
most `C * n` steps in the time `n = k * s ^ J * N` the share of the time in stray blocks is at most
`ζ`, in the mean over the lengths `k * s, k * s ^ 2, ..., k * s ^ J`. -/
theorem exists_thin_scales {C ε ζ : ℝ} (hC : 0 < C) (hε : 0 < ε) (hζ : 0 < ζ) :
    ∃ s J : ℕ, 2 ≤ s ∧ 1 ≤ J ∧ ∀ (f τ : ℕ → ℝ) (k N : ℕ), 0 < k →
      (∀ t, |f (t + 1) - f t| ≤ τ (t + 1) - τ t) →
      τ (k * (s ^ J * N)) - τ 0 ≤ C * (k * (s ^ J * N) : ℕ) →
      ∑ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
        strayCount f τ ε (k * s ^ i * s) (s ^ (J - 1 - i) * N) ≤
          ζ * J * (k * (s ^ J * N) : ℕ) := by
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * C / ζ := ⟨_, rfl⟩
  have hR0 : 0 < R := by
    rw [hR]
    positivity
  obtain ⟨m, hm⟩ : ∃ m, m = ε / 6 := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    positivity
  obtain ⟨s, hs⟩ := exists_nat_ge (max 2 (4 * R / ε))
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 1 (8 * (R + m) * C / (m ^ 2 * ζ)))
  have hs2 : 2 ≤ s := by exact_mod_cast (le_max_left _ _).trans hs
  have hs0 : 0 < s := by omega
  have hsR : 4 * R ≤ ε * s := by
    have h1 := (le_max_right _ _).trans hs
    rw [div_le_iff₀ hε] at h1
    linarith
  have hJC : 8 * (R + m) * C ≤ J * (m ^ 2 * ζ) := by
    have h1 := (le_max_right _ _).trans hJ
    rwa [div_le_iff₀ (by positivity)] at h1
  refine ⟨s, J, hs2, by exact_mod_cast (le_max_left _ _).trans hJ, fun f τ k N hk h hτ ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (k * (s ^ J * N) : ℕ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by
    rw [hn]
    exact Nat.cast_nonneg _
  rw [← hn] at hτ ⊢
  have hτm := monotone_steps h
  have hττ : ∀ t, |τ (t + 1) - τ t| ≤ τ (t + 1) - τ t := fun t ↦
    (abs_of_nonneg (sub_nonneg.2 (hτm (Nat.le_succ t)))).le
  have b1 : ∀ g : ℕ → ℝ, (∀ t, |g (t + 1) - g t| ≤ τ (t + 1) - τ t) →
      m ^ 2 * ∑ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
        bentCount g R m (k * s ^ i) s (s ^ (J - 1 - i) * N) ≤ 2 * (R + m) * (C * n) :=
    fun g hg ↦ (sum_bent_le hR0.le hm0.le g hs0 N J hk).trans
      ((psi_le_steps hg (add_nonneg hR0.le hm0.le) hk _).trans
        (mul_le_mul_of_nonneg_left hτ (by positivity)))
  have b2 := b1 f h
  have b3 := b1 τ hττ
  -- one scale
  have b4 : ∀ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
      strayCount f τ ε (k * s ^ i * s) (s ^ (J - 1 - i) * N) ≤ ζ / 2 * n +
        (((k * s ^ i * s : ℕ) : ℝ) * bentCount f R m (k * s ^ i) s (s ^ (J - 1 - i) * N) +
          ((k * s ^ i * s : ℕ) : ℝ) * bentCount τ R m (k * s ^ i) s (s ^ (J - 1 - i) * N)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hki : 0 < k * s ^ i := Nat.mul_pos hk (pow_pos hs0 i)
    have c1 := strayCount_le h hki hs0 hsR (s ^ (J - 1 - i) * N)
    have c2 := steep_mul_le hτm (R * (((k * s ^ i : ℕ) : ℝ) * s)) (k * s ^ i * s)
      (s ^ (J - 1 - i) * N)
    have e1 : k * s ^ i * s * (s ^ (J - 1 - i) * N) = k * (s ^ J * N) := by
      have e2 : s ^ J = s ^ i * s * s ^ (J - 1 - i) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      rw [e2]
      ring
    rw [e1] at c2
    have e3 : ((k * s ^ i * s : ℕ) : ℝ) = ((k * s ^ i : ℕ) : ℝ) * s := Nat.cast_mul _ _
    rw [← hm] at c1
    have c3 : (strayCount f τ ε (k * s ^ i * s) (s ^ (J - 1 - i) * N) : ℝ) ≤ _ :=
      Nat.cast_le.2 c1
    rw [Nat.cast_add, Nat.cast_add] at c3
    have c4 := mul_le_mul_of_nonneg_left c3 (Nat.cast_nonneg (α := ℝ) (k * s ^ i * s))
    have c5 : ((k * s ^ i * s : ℕ) : ℝ) * ((range (s ^ (J - 1 - i) * N)).filter fun j ↦
        R * (((k * s ^ i : ℕ) : ℝ) * s) <
          τ (k * s ^ i * s * (j + 1)) - τ (k * s ^ i * s * j)).card ≤ ζ / 2 * n := by
      have c6 := c2.trans hτ
      rw [e3]
      have c7 : ζ / 2 * (C * n) = C * (ζ / 2 * n) := by ring
      have c8 : ζ / 2 * R = C := by
        rw [hR, div_mul_div_comm, div_eq_iff (by positivity)]
        ring
      have c9 := mul_le_mul_of_nonneg_left c6 (half_pos hζ).le
      rw [c7] at c9
      refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) c9) hC
      linear_combination (-(((k * s ^ i : ℕ) : ℝ) * s *
        ((range (s ^ (J - 1 - i) * N)).filter fun j ↦ R * (((k * s ^ i : ℕ) : ℝ) * s) <
          τ (k * s ^ i * s * (j + 1)) - τ (k * s ^ i * s * j)).card)) * c8
    rw [mul_add, mul_add] at c4
    linarith
  refine (Finset.sum_le_sum b4).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
    bentCount f R m (k * s ^ i) s (s ^ (J - 1 - i) * N) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ i ∈ range J, ((k * s ^ i * s : ℕ) : ℝ) *
    bentCount τ R m (k * s ^ i) s (s ^ (J - 1 - i) * N) := ⟨_, rfl⟩
  rw [← hx] at b2 ⊢
  rw [← hy] at b3 ⊢
  have b5 : m ^ 2 * (x + y) ≤ m ^ 2 * (J * (ζ / 2 * n)) := by
    have b6 := mul_le_mul_of_nonneg_right hJC hn0
    linarith
  have b7 := le_of_mul_le_mul_left b5 (pow_pos hm0 2)
  linarith

end KExclusionFlux.KExclusion.Price
