/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Law.Calm
public import FiniteRangeExclusion.Growth.Law.TightStatement

/-!
# Corner starts are tight: proof

A corner is a height at the site `0` and two walks, one to each side.  If both walks are calm and
the height is not too large, then the rescaled front lies in a compact set (`curve_controlled`).
The sum over the heights is finite because on one side the weight decays, and on the other side one
of the two walks has to make up for the height, which has a probability that decays faster than the
weight grows (`chance_reaches`).
-/

@[expose] public section


set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Law

open Walk Starts

/-! ### A corner with two calm walks -/

lemma abs_path_sub_rise {N : ℕ} {l : List Bool} (h : l.length = N) (n : ℕ) :
    |path l n - rise (l.take n)| ≤ 1 := by
  rcases le_total n N with hn | hn
  · rw [path_eq_rise (hn.trans h.ge), sub_self, abs_zero]
    exact zero_le_one
  · rw [List.take_of_length_le (h.le.trans hn), ← path_length h]
    exact abs_path_sub_le h hn

section Corner

variable {N : ℕ} {l r : List Bool}

/-- The walk on the side of `t`. -/
noncomputable def arms (l r : List Bool) (t : ℝ) : List Bool :=
  if 0 ≤ t then r else l

lemma near_walk (hl : l.length = N) (hr : r.length = N) (u : ℤ) (t : ℝ) :
    |extension (corner u l r) t - (2 * (u : ℝ) + rise ((arms l r t).take ⌊|t|⌋₊))| ≤ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊|t|⌋₊ := ⟨_, rfl⟩
  have h1 : (n : ℝ) ≤ |t| := by
    rw [hn]
    exact Nat.floor_le (abs_nonneg t)
  have h2 : |t| < n + 1 := by
    rw [hn]
    exact Nat.lt_floor_add_one |t|
  rw [← hn]
  by_cases ht : 0 ≤ t
  · rw [arms, if_pos ht]
    rw [abs_of_nonneg ht] at h1 h2
    have h3 := abs_extension_sub_le (corner u l r) t ((n : ℤ) : ℝ)
    rw [extension_int, corner_right, Int.cast_natCast] at h3
    have h4 : |((path r n : ℤ) : ℝ) - rise (r.take n)| ≤ 1 := by
      exact_mod_cast abs_path_sub_rise hr n
    push_cast at h3
    have h5 := abs_le.1 (h3.trans (show _ ≤ (1 : ℝ) from abs_le.2 ⟨by linarith, by linarith⟩))
    have h6 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩
  · rw [arms, if_neg ht]
    rw [abs_of_neg (not_le.1 ht)] at h1 h2
    have h3 := abs_extension_sub_le (corner u l r) t ((-(n : ℤ) : ℤ) : ℝ)
    rw [extension_int, corner_left] at h3
    have h4 : |((path l n : ℤ) : ℝ) - rise (l.take n)| ≤ 1 := by
      exact_mod_cast abs_path_sub_rise hl n
    push_cast at h3
    have h5 := abs_le.1 (h3.trans (show _ ≤ (1 : ℝ) from abs_le.2 ⟨by linarith, by linarith⟩))
    have h6 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith [h5.1, h6.1], by linarith [h5.2, h6.2]⟩

variable {Q L ρ : ℝ} {δ : ℕ → ℝ}

lemma calm_arms (h1 : Calm Q L δ ρ l) (h2 : Calm Q L δ ρ r) (t : ℝ) :
    Calm Q L δ ρ (arms l r t) := by
  unfold arms
  split_ifs
  · exact h2
  · exact h1

/-- The increment between two places on the same side. -/
lemma same_side (hl : l.length = N) (hr : r.length = N) (h1 : Calm Q L δ ρ l)
    (h2 : Calm Q L δ ρ r) (u : ℤ) {k : ℕ} (hk : 1 ≤ δ k * ρ ^ 2) {s t : ℝ}
    (hst : arms l r s = arms l r t) (h : |s| ≤ |t|) (ht : |t| ≤ 2 * k * ρ ^ 2)
    (hd : |t| ≤ |s| + 2 * δ k * ρ ^ 2) :
    |extension (corner u l r) s - extension (corner u l r) t| ≤ 4 + ρ / (4 * ((k : ℝ) + 1)) := by
  have n1 := abs_le.1 (near_walk hl hr u s)
  have n2 := abs_le.1 (near_walk hl hr u t)
  rw [hst] at n1
  have h3 : |(rise ((arms l r t).take ⌊|t|⌋₊) : ℝ) - rise ((arms l r t).take ⌊|s|⌋₊)| <
      ρ / (4 * ((k : ℝ) + 1)) := by
    by_contra hcon
    refine (calm_arms h1 h2 t).2 k hk ⟨⌊|s|⌋₊, ⌊|t|⌋₊, Nat.floor_le_floor h, ?_, ?_, not_lt.1 hcon⟩
    · exact (Nat.floor_le (abs_nonneg t)).trans ht
    · linarith [Nat.floor_le (abs_nonneg t), Nat.lt_floor_add_one |s|]
  have h4 := abs_lt.1 h3
  exact abs_le.2 ⟨by linarith [n1.1, n2.2, h4.2], by linarith [n1.2, n2.1, h4.1]⟩

/-- The increment between a place near `0` and `0`. -/
lemma from_zero (hl : l.length = N) (hr : r.length = N) (h1 : Calm Q L δ ρ l)
    (h2 : Calm Q L δ ρ r) (u : ℤ) {k : ℕ} (hk : 1 ≤ δ k * ρ ^ 2) {t : ℝ}
    (ht : |t| ≤ 2 * k * ρ ^ 2) (hd : |t| ≤ 2 * δ k * ρ ^ 2) :
    |extension (corner u l r) t - 2 * (u : ℝ)| ≤ 2 + ρ / (4 * ((k : ℝ) + 1)) := by
  have n2 := abs_le.1 (near_walk hl hr u t)
  have h3 : |(rise ((arms l r t).take ⌊|t|⌋₊) : ℝ) - rise ((arms l r t).take 0)| <
      ρ / (4 * ((k : ℝ) + 1)) := by
    by_contra hcon
    refine (calm_arms h1 h2 t).2 k hk ⟨0, ⌊|t|⌋₊, Nat.zero_le _, ?_, ?_, not_lt.1 hcon⟩
    · exact (Nat.floor_le (abs_nonneg t)).trans ht
    · rw [Nat.cast_zero]
      linarith [Nat.floor_le (abs_nonneg t)]
  rw [List.take_zero, rise_nil, Int.cast_zero, sub_zero] at h3
  have h4 := abs_lt.1 h3
  exact abs_le.2 ⟨by linarith [n2.1, h4.1], by linarith [n2.2, h4.2]⟩

lemma increment (hl : l.length = N) (hr : r.length = N) (h1 : Calm Q L δ ρ l)
    (h2 : Calm Q L δ ρ r) (u : ℤ) {k : ℕ} (hk : 1 ≤ δ k * ρ ^ 2) (hρ : 0 < ρ) {s t : ℝ}
    (hs : |s| ≤ 2 * k * ρ ^ 2) (ht : |t| ≤ 2 * k * ρ ^ 2) (hd : |s - t| ≤ 2 * δ k * ρ ^ 2) :
    |extension (corner u l r) s - extension (corner u l r) t| ≤
      8 + 2 * (ρ / (4 * ((k : ℝ) + 1))) := by
  have h0 : 0 < ρ / (4 * ((k : ℝ) + 1)) := by positivity
  have d1 : |s| ≤ |t| + 2 * δ k * ρ ^ 2 := by linarith [abs_sub_abs_le_abs_sub s t]
  have d2 : |t| ≤ |s| + 2 * δ k * ρ ^ 2 := by
    have h3 := abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm t s] at h3
    linarith
  by_cases hst : arms l r s = arms l r t
  · rcases le_total |s| |t| with h | h
    · linarith [same_side hl hr h1 h2 u hk hst h ht d2]
    · have h3 := same_side hl hr h1 h2 u hk hst.symm h hs d1
      rw [abs_sub_comm] at h3
      linarith
  · have h3 : |s| ≤ |s - t| ∧ |t| ≤ |s - t| := by
      unfold arms at hst
      rcases le_or_gt 0 s with h4 | h4
      · rcases le_or_gt 0 t with h5 | h5
        · rw [if_pos h4, if_pos h5] at hst
          exact absurd rfl hst
        · rw [abs_of_nonneg h4, abs_of_neg h5, abs_of_nonneg (show 0 ≤ s - t by linarith)]
          exact ⟨by linarith, by linarith⟩
      · rcases le_or_gt 0 t with h5 | h5
        · rw [abs_of_neg h4, abs_of_nonneg h5, abs_of_nonpos (show s - t ≤ 0 by linarith)]
          exact ⟨by linarith, by linarith⟩
        · rw [if_neg (not_le.2 h4), if_neg (not_le.2 h5)] at hst
          exact absurd rfl hst
    have h4 := abs_le.1 (from_zero hl hr h1 h2 u hk hs (h3.1.trans hd))
    have h5 := abs_le.1 (from_zero hl hr h1 h2 u hk ht (h3.2.trans hd))
    exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩

/-- **A corner with two calm walks is controlled.** -/
lemma curve_controlled (hl : l.length = N) (hr : r.length = N) {U : ℝ} (hρ : 1 ≤ ρ) (hQ : 0 ≤ Q)
    (hL : 0 ≤ L) (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1 / (256 * ((k : ℝ) + 1) ^ 2))
    (h1 : Calm Q L δ ρ l) (h2 : Calm Q L δ ρ r) {u : ℤ} (hu : |(u : ℝ)| ≤ U * ρ) :
    curve ρ (corner u l r) ∈ Controlled (2 * U + 2 * (Q + 1) + L + 2) δ := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hU : 0 ≤ U := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) hρ0
  have hx : ∀ x : ℝ, |2 * x * ρ ^ 2| = 2 * |x| * ρ ^ 2 := fun x ↦ by
    rw [abs_mul, abs_mul, abs_of_pos hρ2, abs_of_pos (two_pos (α := ℝ))]
  constructor
  · intro x
    have n1 := abs_le.1 (near_walk hl hr u (2 * x * ρ ^ 2))
    have n2 := abs_lt.1 ((calm_arms h1 h2 (2 * x * ρ ^ 2)).1 ⌊|2 * x * ρ ^ 2|⌋₊)
    have n3 := Nat.floor_le (abs_nonneg (2 * x * ρ ^ 2))
    rw [hx] at n1 n2 n3
    have n4 : (Q + 1) * (⌊2 * |x| * ρ ^ 2⌋₊ : ℝ) / ρ ≤ 2 * (Q + 1) * (|x| * ρ) := by
      rw [div_le_iff₀ hρ0]
      calc (Q + 1) * (⌊2 * |x| * ρ ^ 2⌋₊ : ℝ) ≤ (Q + 1) * (2 * |x| * ρ ^ 2) :=
            mul_le_mul_of_nonneg_left n3 (by linarith)
        _ = 2 * (Q + 1) * (|x| * ρ) * ρ := by ring
    have n5 := abs_le.1 hu
    have n6 : 0 ≤ (2 * U + L + 2) * (|x| * ρ) := by positivity
    have n7 : 0 ≤ 2 * (Q + 1) * ρ := by positivity
    rw [curve_apply, abs_neg, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0]
    exact abs_le.2 ⟨by linarith [n1.1, n2.1, n5.1], by linarith [n1.2, n2.2, n5.2]⟩
  · intro k x y hxk hyk hxy
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : 0 < 256 * ((k : ℝ) + 1) ^ 2 := by positivity
    have e1 : 2 * x * ρ ^ 2 - 2 * y * ρ ^ 2 = 2 * (x - y) * ρ ^ 2 := by ring
    have d1 : |2 * x * ρ ^ 2 - 2 * y * ρ ^ 2| ≤ 2 * δ k * ρ ^ 2 := by
      rw [e1, hx]
      exact mul_le_mul_of_nonneg_right (by linarith) hρ2.le
    have e2 : curve ρ (corner u l r) x - curve ρ (corner u l r) y =
        (extension (corner u l r) (2 * y * ρ ^ 2) - extension (corner u l r) (2 * x * ρ ^ 2)) /
          ρ := by
      rw [curve_apply, curve_apply]
      ring
    rw [e2, abs_div, abs_of_pos hρ0, div_le_iff₀ hρ0, abs_sub_comm]
    by_cases hd : 1 ≤ δ k * ρ ^ 2
    · have i1 : |2 * x * ρ ^ 2| ≤ 2 * k * ρ ^ 2 := by
        rw [hx]
        exact mul_le_mul_of_nonneg_right (by linarith) hρ2.le
      have i2 : |2 * y * ρ ^ 2| ≤ 2 * k * ρ ^ 2 := by
        rw [hx]
        exact mul_le_mul_of_nonneg_right (by linarith) hρ2.le
      refine (increment hl hr h1 h2 u hd hρ0 i1 i2 d1).trans ?_
      have i3 : 16 * ((k : ℝ) + 1) ≤ ρ := by
        have i4 := hd.trans (mul_le_mul_of_nonneg_right (hδ k).2 hρ2.le)
        rw [one_div_mul_eq_div, le_div_iff₀ hk2, one_mul] at i4
        have i5 : (16 * ((k : ℝ) + 1)) ^ 2 ≤ ρ ^ 2 := by linarith
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq i5 hρ0.le)
      have i6 : 16 ≤ 1 / ((k : ℝ) + 1) * ρ := by
        rw [one_div_mul_eq_div]
        exact (le_div_iff₀ hk).2 i3
      have i7 : ρ / (4 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) * ρ / 4 := by
        rw [one_div_mul_eq_div, div_div, mul_comm]
      rw [i7]
      linarith
    · refine (abs_extension_sub_le _ _ _).trans (d1.trans ?_)
      have i1 : (2 * δ k * ρ) ^ 2 ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by
        have i2 : δ k * (δ k * ρ ^ 2) ≤ δ k * 1 :=
          mul_le_mul_of_nonneg_left (not_le.1 hd).le (hδ k).1.le
        have i3 : 1 / (256 * ((k : ℝ) + 1) ^ 2) = (1 / ((k : ℝ) + 1)) ^ 2 / 256 := by
          rw [one_div_pow, div_div, mul_comm]
        have i4 := (hδ k).2
        rw [i3] at i4
        have i5 : 0 ≤ (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
        have i6 : (2 * δ k * ρ) ^ 2 = 4 * (δ k * (δ k * ρ ^ 2)) := by ring
        rw [i6]
        linarith
      have i7 := (le_abs_self _).trans (abs_le_of_sq_le_sq i1 (by positivity))
      calc 2 * δ k * ρ ^ 2 = 2 * δ k * ρ * ρ := by ring
        _ ≤ 1 / ((k : ℝ) + 1) * ρ := mul_le_mul_of_nonneg_right i7 hρ0.le

/-! ### A start that counts -/

lemma corner_site (hl : l.length = N) (hr : r.length = N) (u : ℤ) {z : ℤ} (hz : |z| ≤ N) :
    ∃ n : ℕ, (n : ℤ) = |z| ∧ (corner u l r z - 2 * u = rise (l.take n) ∨
      corner u l r z - 2 * u = rise (r.take n)) := by
  rcases le_total 0 z with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n : ℤ) := ⟨z.toNat, by omega⟩
    rw [abs_of_nonneg h] at hz
    have h1 : n ≤ r.length := by omega
    refine ⟨n, (abs_of_nonneg h).symm, Or.inr ?_⟩
    rw [corner_right, add_sub_cancel_left, path_eq_rise h1]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = -(n : ℤ) := ⟨(-z).toNat, by omega⟩
    rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)] at hz ⊢
    have h1 : n ≤ l.length := by omega
    refine ⟨n, rfl, Or.inl ?_⟩
    rw [corner_left, add_sub_cancel_left, path_eq_rise h1]

/-- If the height at `0` lies far out on the side where the weight grows, then one of the two walks
goes far. -/
lemma far_of_reaches {S : Type} {a b K : ℝ} {site : S → ℤ} (hl : l.length = N)
    (hr : r.length = N) {M : ℕ} (hM : M ≤ N) (hs : ∀ x, |site x| ≤ M) {u : ℤ} (hab : a ≠ b)
    (hu : (a - b) * u ≤ 0) (h : Reaches a b K site (corner u l r)) :
    ∃ n ≤ M, 2 * |(u : ℝ)| - K ≤ |(rise (l.take n) : ℝ)| ∨
      2 * |(u : ℝ)| - K ≤ |(rise (r.take n) : ℝ)| := by
  have h1 : ∃ x, 2 * |(u : ℝ)| - K ≤ |((corner u l r (site x) - 2 * u : ℤ) : ℝ)| := by
    unfold Reaches at h
    split_ifs at h with hba
    · obtain ⟨x, hx⟩ := h
      have h2 : (u : ℝ) ≤ 0 := by
        by_contra hcon
        exact absurd hu (not_le.2 (mul_pos (sub_pos.2 hba) (not_le.1 hcon)))
      refine ⟨x, le_trans ?_ (le_abs_self _)⟩
      rw [abs_of_nonpos h2]
      push_cast
      linarith
    · obtain ⟨x, hx⟩ := h
      have hab' : a < b := lt_of_le_of_ne (not_lt.1 hba) hab
      have h2 : 0 ≤ (u : ℝ) := by
        by_contra hcon
        exact absurd hu (not_le.2 (mul_pos_of_neg_of_neg (sub_neg.2 hab') (not_le.1 hcon)))
      refine ⟨x, le_trans ?_ (neg_le_abs _)⟩
      rw [abs_of_nonneg h2]
      push_cast
      linarith
  obtain ⟨x, hx⟩ := h1
  have h3 : |site x| ≤ N := (hs x).trans (by exact_mod_cast hM)
  obtain ⟨n, hn, h4⟩ := corner_site hl hr u h3
  have h5 : n ≤ M := by
    have h6 := hs x
    rw [← hn] at h6
    exact_mod_cast h6
  refine ⟨n, h5, ?_⟩
  rcases h4 with h4 | h4
  · rw [h4] at hx
    exact Or.inl hx
  · rw [h4] at hx
    exact Or.inr hx

end Corner

/-! ### Means over two walks -/

open Classical in
/-- An event for two walks that is contained in the union of an event for each. -/
lemma mean_pair_le {p q : ℝ} {N : ℕ} {E : List Bool → List Bool → Prop} {A B : Set (List Bool)}
    {G : List Bool → List Bool → ℝ} (hG : ∀ l r, G l r ≤ if E l r then 1 else 0)
    (h : ∀ l r : List Bool, l.length = N → r.length = N → E l r → l ∈ A ∨ r ∈ B) :
    (mean p N fun l ↦ mean q N fun r ↦ G l r) ≤ chance p N A + chance q N B := by
  have h1 : ∀ l : List Bool, l.length = N → (mean q N fun r ↦ G l r) ≤
      (if l ∈ A then 1 else 0) + chance q N B := by
    intro l hl
    have h2 : (mean q N fun r ↦ G l r) ≤
        mean q N fun r ↦ (if l ∈ A then (1 : ℝ) else 0) + if r ∈ B then 1 else 0 := by
      refine mean_mono fun r hr ↦ (hG l r).trans ?_
      have h3 : (0 : ℝ) ≤ if l ∈ A then 1 else 0 := by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      have h4 : (0 : ℝ) ≤ if r ∈ B then 1 else 0 := by
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      by_cases h5 : E l r
      · rw [if_pos h5]
        rcases h l r hl hr h5 with h6 | h6
        · rw [if_pos h6]
          linarith
        · rw [if_pos h6]
          linarith
      · rw [if_neg h5]
        exact add_nonneg h3 h4
    refine h2.trans (le_of_eq ?_)
    rw [mean_add, mean_const]
    rfl
  refine (mean_mono h1).trans (le_of_eq ?_)
  rw [mean_add, mean_const]
  rfl

/-- The probability that one of the two walks makes up for a height. -/
lemma chance_reaches {Q γ Y ρ : ℝ} (hρ : 0 < ρ) (hγ : 0 ≤ γ) (hQ : 0 ≤ Q) {q : ℝ}
    (hq : |q| ≤ Q) {M : ℕ} (hM : (M : ℝ) ≤ Y * ρ ^ 2) (K u : ℝ) (N : ℕ) :
    chance (q / ρ) N {l | ∃ n ≤ M, 2 * |u| - K * ρ ≤ |(rise (l.take n) : ℝ)|} ≤
      2 * Real.exp (Y * (Q * γ + γ ^ 2 / 2) + γ * |K|) * Real.exp (-(2 * γ * (|u| / ρ))) := by
  have e1 : (2 * (|u| / ρ) - K) * ρ = 2 * |u| - K * ρ := by
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hρ.ne']
  have h1 := chance_window hρ hq hγ (2 * (|u| / ρ) - K) N 0 M
  simp only [List.drop_zero, e1] at h1
  refine h1.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
  have h2 : 0 ≤ (Q * γ + γ ^ 2 / 2) / ρ ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_right hM h2
  have e2 : Y * ρ ^ 2 * ((Q * γ + γ ^ 2 / 2) / ρ ^ 2) = Y * (Q * γ + γ ^ 2 / 2) := by
    rw [mul_assoc, mul_div_cancel₀ _ (pow_pos hρ 2).ne']
  rw [e2] at h3
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self K) hγ
  linarith

/-! ### The sum over the heights -/

lemma sum_heights {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ) :
    Summable (fun u : ℤ ↦ Real.exp (-(κ * (|(u : ℝ)| / ρ)))) ∧
      ∑' u : ℤ, Real.exp (-(κ * (|(u : ℝ)| / ρ))) ≤ (2 / κ + 2) * ρ := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.exp (-(κ / ρ)) := ⟨_, rfl⟩
  have hx : 0 < κ / ρ := by positivity
  have q0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have q1 : q * (κ / ρ + 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (κ / ρ)) q0.le
    have h2 : q * Real.exp (κ / ρ) = 1 := by
      rw [hq, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have q2 : q < 1 := by linarith [mul_pos q0 hx]
  have e : ∀ n : ℕ, Real.exp (-(κ * ((n : ℝ) / ρ))) = q ^ n := by
    intro n
    rw [hq, ← Real.exp_nat_mul]
    congr 1
    ring
  have h1 : HasSum (fun n : ℕ ↦ Real.exp (-(κ * (|((n : ℤ) : ℝ)| / ρ)))) (1 - q)⁻¹ := by
    have e1 : ∀ n : ℕ, Real.exp (-(κ * (|((n : ℤ) : ℝ)| / ρ))) = q ^ n := fun n ↦ by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), e]
    simp only [e1]
    exact hasSum_geometric_of_lt_one q0.le q2
  have h2 : HasSum (fun n : ℕ ↦ Real.exp (-(κ * (|((-(n : ℤ) : ℤ) : ℝ)| / ρ)))) (1 - q)⁻¹ := by
    have e1 : ∀ n : ℕ, Real.exp (-(κ * (|((-(n : ℤ) : ℤ) : ℝ)| / ρ))) = q ^ n := fun n ↦ by
      rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), e]
    simp only [e1]
    exact hasSum_geometric_of_lt_one q0.le q2
  have h3 : HasSum (fun u : ℤ ↦ Real.exp (-(κ * (|(u : ℝ)| / ρ))))
      ((1 - q)⁻¹ + (1 - q)⁻¹ - Real.exp (-(κ * (|((0 : ℤ) : ℝ)| / ρ)))) :=
    HasSum.of_nat_of_neg h1 h2
  refine ⟨h3.summable, ?_⟩
  have h4 : (1 - q)⁻¹ ≤ ρ / κ + 1 := by
    have h5 : 0 < 1 - q := by linarith
    rw [inv_le_iff_one_le_mul₀ h5]
    have h6 : (ρ / κ + 1) * (1 - q) = 1 + ρ / κ * (1 - q * (κ / ρ + 1)) := by
      have h7 : ρ / κ * (κ / ρ) = 1 :=
        (div_mul_div_cancel₀' hρ0.ne' κ κ).trans (div_self hκ.ne')
      calc (ρ / κ + 1) * (1 - q) = 1 + ρ / κ * (1 - q) - q * 1 := by ring
        _ = 1 + ρ / κ * (1 - q) - q * (ρ / κ * (κ / ρ)) := by rw [h7]
        _ = 1 + ρ / κ * (1 - q * (κ / ρ + 1)) := by ring
    rw [h6]
    have h8 : 0 ≤ ρ / κ * (1 - q * (κ / ρ + 1)) := mul_nonneg (by positivity) (by linarith)
    linarith
  rw [h3.tsum_eq]
  have h9 := Real.exp_pos (-(κ * (|((0 : ℤ) : ℝ)| / ρ)))
  have e3 : (2 / κ + 2) * ρ = 2 * (ρ / κ) + 2 * ρ := by ring
  rw [e3]
  linarith

/-- One height: the weight times the probability.  `T` is the height in units of `ρ`, and `m` the
probability. -/
lemma one_height_le {C e U T m w : ℝ} (hC : 1 ≤ C) (he : 0 < e) (he1 : e ≤ 1) (hT : 0 ≤ T)
    (hU : Real.exp (-U) ≤ e) (m0 : 0 ≤ m) (m1 : m ≤ 1) (hs : T ≤ U → m ≤ e ^ 2)
    (h : w = Real.exp (-(2 * T)) ∨ w = Real.exp (2 * T) ∧ m ≤ C * Real.exp (-(6 * T))) :
    w * m ≤ C * e * Real.exp (-T) := by
  have p1 := Real.exp_pos (-T)
  have e2 : Real.exp (-(2 * T)) = Real.exp (-T) * Real.exp (-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have p2 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hCe : e ≤ C * e := le_mul_of_one_le_left he.le hC
  have large : ¬ T ≤ U → Real.exp (-T) ≤ e := fun hTU ↦
    (Real.exp_le_exp.2 (by linarith [not_le.1 hTU])).trans hU
  rcases h with rfl | ⟨rfl, hm⟩
  · rw [e2]
    have h1 : Real.exp (-T) * m ≤ e := by
      by_cases hTU : T ≤ U
      · have h2 := hs hTU
        have h3 : e ^ 2 ≤ e := pow_le_of_le_one he.le he1 two_ne_zero
        exact (mul_le_of_le_one_left m0 p2).trans (h2.trans h3)
      · exact (mul_le_of_le_one_right p1.le m1).trans (large hTU)
    calc Real.exp (-T) * Real.exp (-T) * m = Real.exp (-T) * m * Real.exp (-T) := by ring
      _ ≤ C * e * Real.exp (-T) := mul_le_mul_of_nonneg_right (h1.trans hCe) p1.le
  · obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-(3 * T)) := ⟨_, rfl⟩
    have E0 : 0 < E := by
      rw [hE]
      exact Real.exp_pos _
    have e6 : Real.exp (-(6 * T)) = E * E := by
      rw [hE, ← Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp (2 * T) * E = Real.exp (-T) := by
      rw [hE, ← Real.exp_add]
      congr 1
      ring
    rw [e6] at hm
    have h1 : m ≤ C * e * E := by
      by_cases h2 : E ≤ e
      · calc m ≤ C * (E * E) := hm
          _ ≤ C * (e * E) := by
            refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC)
            exact mul_le_mul_of_nonneg_right h2 E0.le
          _ = C * e * E := by ring
      · have h3 : e ≤ E := (not_le.1 h2).le
        by_cases hTU : T ≤ U
        · calc m ≤ e ^ 2 := hs hTU
            _ = 1 * e * e := by ring
            _ ≤ C * e * E := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hC he.le) h3 he.le ?_
              exact mul_nonneg (zero_le_one.trans hC) he.le
        · have h4 : E ≤ Real.exp (-T) := by
            rw [hE]
            exact Real.exp_le_exp.2 (by linarith)
          exact absurd (h4.trans (large hTU)) h2
    calc Real.exp (2 * T) * m ≤ Real.exp (2 * T) * (C * e * E) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = C * e * (Real.exp (2 * T) * E) := by ring
      _ = C * e * Real.exp (-T) := by rw [e3]

/-! ### The theorem -/

lemma place_le {S : Type} [Fintype S] (y : S → ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) (x : S) :
    |place y ρ x| ≤ (⌊(∑ x, |y x| + 1) * ρ ^ 2⌋₊ : ℤ) := by
  have h1 : |y x| ≤ ∑ x, |y x| :=
    single_le_sum (f := fun x ↦ |y x|) (fun x _ ↦ abs_nonneg (y x)) (mem_univ x)
  have hρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h2 : |((place y ρ x : ℤ) : ℝ)| ≤ (∑ x, |y x| + 1) * ρ ^ 2 := by
    have h3 : |y x * ρ ^ 2| ≤ (∑ x, |y x|) * ρ ^ 2 := by
      rw [abs_mul, abs_of_pos (one_pos.trans_le hρ2)]
      exact mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hρ2)
    have h4 := abs_le.1 h3
    have h5 := Int.floor_le (y x * ρ ^ 2)
    have h6 := Int.lt_floor_add_one (y x * ρ ^ 2)
    rw [add_mul, one_mul]
    exact abs_le.2 ⟨by unfold place; linarith [h4.1], by unfold place; linarith [h4.2]⟩
  have h7 : ((|place y ρ x|.toNat : ℕ) : ℝ) ≤ (∑ x, |y x| + 1) * ρ ^ 2 := by
    have h8 : ((|place y ρ x|.toNat : ℕ) : ℝ) = ((|place y ρ x| : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg (abs_nonneg (place y ρ x)))
    rw [h8, Int.cast_abs]
    exact h2
  have h9 := Nat.le_floor h7
  have h10 := Int.toNat_of_nonneg (abs_nonneg (place y ρ x))
  omega

/-- See `StartsControlled`. -/
theorem startsControlled : StartsControlled := by
  classical
  intro a b K S _ y hab ε hε
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = |a - b| := ⟨_, rfl⟩
  have α0 : 0 < α := by
    rw [hα]
    exact abs_pos.2 (sub_ne_zero.2 hab)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ x, |y x| + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = |a| + |b| := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have Qa : |-a| ≤ Q := by
    rw [hQ, abs_neg]
    linarith [abs_nonneg b]
  have Qb : |b| ≤ Q := by
    rw [hQ]
    linarith [abs_nonneg a]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Y * (Q * (3 * α) + (3 * α) ^ 2 / 2) + 3 * α * |K| := ⟨_, rfl⟩
  have Y0 : 0 ≤ Y := by
    rw [hY]
    positivity
  have X0 : 0 ≤ X := by
    rw [hX]
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * Real.exp X := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by
    rw [hC]
    linarith [Real.one_le_exp X0]
  have C0 : 0 < C := one_pos.trans_le C1
  have hR : 0 < C * (2 / α + 2) := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (ε / (C * (2 / α + 2))) := ⟨_, rfl⟩
  have e0 : 0 < e := by
    rw [he]
    exact lt_min one_pos (by positivity)
  have e1 : e ≤ 1 := by
    rw [he]
    exact min_le_left _ _
  have e2 : C * e * (2 / α + 2) ≤ ε := by
    have h1 : e ≤ ε / (C * (2 / α + 2)) := by
      rw [he]
      exact min_le_right _ _
    rw [le_div_iff₀ hR] at h1
    linarith
  obtain ⟨L, δ, L0, hδ, hcalm⟩ := exists_calm Q (ε := e ^ 2 / 2) (by positivity)
  have hU : Real.exp (-(1 / e)) ≤ e := by
    have h1 : 1 / e ≤ Real.exp (1 / e) := by linarith [Real.add_one_le_exp (1 / e)]
    have h2 := inv_anti₀ (show 0 < 1 / e by positivity) h1
    rwa [← Real.exp_neg, inv_div, div_one] at h2
  refine ⟨2 * (1 / e / α) + 2 * (Q + 1) + L + 2, δ, fun k ↦ (hδ k).1, fun ρ N hρ hN ↦ ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊Y * ρ ^ 2⌋₊ := ⟨_, rfl⟩
  have M1 : (M : ℝ) ≤ Y * ρ ^ 2 := by
    rw [hM]
    exact Nat.floor_le (by positivity)
  have M2 : M ≤ N := by
    rw [← hY] at hN
    exact_mod_cast M1.trans hN
  have M3 : ∀ x, |place y ρ x| ≤ M := by
    intro x
    rw [hM, hY]
    exact place_le y hρ x
  obtain ⟨Z, hZ⟩ : ∃ Z : Set Front,
      Z = Stray a b K (2 * (1 / e / α) + 2 * (Q + 1) + L + 2) δ y ρ := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨F, hF⟩ : ∃ F : Front → ℝ, F = fun h ↦ if h ∈ Z then 1 else 0 := ⟨_, rfl⟩
  have F0 : ∀ h, 0 ≤ F h := fun h ↦ by
    rw [hF]
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have F1 : ∀ h, F h ≤ 1 := fun h ↦ by
    rw [hF]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  have FZ : Z.indicator (boxWeight N (a / ρ) (b / ρ)) =
      fun h ↦ boxWeight N (a / ρ) (b / ρ) h * F h := by
    funext h
    rw [hF]
    dsimp only
    by_cases h1 : h ∈ Z
    · rw [Set.indicator_of_mem h1, if_pos h1, mul_one]
    · rw [Set.indicator_of_notMem h1, if_neg h1, mul_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℤ → ℝ, m = fun u ↦
      mean (-(a / ρ)) N fun l ↦ mean (b / ρ) N fun r ↦ F (corner u l r) := ⟨_, rfl⟩
  have key : ∀ u : ℤ, 0 ≤ m u ∧ Real.exp (-(2 * (a / ρ - b / ρ) * u)) * m u ≤
      C * e * Real.exp (-(α * (|(u : ℝ)| / ρ))) := by
    intro u
    have m0 : 0 ≤ m u := by
      rw [hm]
      exact mean_nonneg fun l _ ↦ mean_nonneg fun r _ ↦ F0 _
    have m1 : m u ≤ 1 := by
      have h1 : m u ≤ mean (-(a / ρ)) N fun _ ↦ mean (b / ρ) N fun _ ↦ 1 := by
        rw [hm]
        exact mean_mono fun l _ ↦ mean_mono fun r _ ↦ F1 _
      rwa [mean_const, mean_const] at h1
    have hu0 : 0 ≤ |(u : ℝ)| / ρ := by positivity
    have hs : α * (|(u : ℝ)| / ρ) ≤ 1 / e → m u ≤ e ^ 2 := by
      intro hsmall
      have h1 : |(u : ℝ)| ≤ 1 / e / α * ρ := by
        have h2 : |(u : ℝ)| / ρ ≤ 1 / e / α := by
          rw [le_div_iff₀ α0]
          linarith
        rwa [div_le_iff₀ hρ0] at h2
      have h3 : m u ≤ chance (-(a / ρ)) N {l | ¬ Calm Q L δ ρ l} +
          chance (b / ρ) N {l | ¬ Calm Q L δ ρ l} := by
        rw [hm]
        refine mean_pair_le (E := fun l r ↦ corner u l r ∈ Z)
          (fun l r ↦ le_of_eq (congrFun hF (corner u l r))) fun l r hl hr h4 ↦ ?_
        by_contra h5
        obtain ⟨h6, h7⟩ := not_or.1 h5
        rw [hZ] at h4
        exact h4.2 (curve_controlled hl hr hρ Q0 L0 hδ (not_not.1 h6) (not_not.1 h7) h1)
      have h4 := hcalm (-a) ρ Qa hρ0 N
      have h5 := hcalm b ρ Qb hρ0 N
      rw [neg_div] at h4
      linarith
    refine ⟨m0, one_height_le C1 e0 e1 (mul_nonneg α0.le hu0) hU m0 m1 hs ?_⟩
    have e3 : 2 * (a / ρ - b / ρ) * (u : ℝ) = 2 * ((a - b) * u / ρ) := by ring
    have e4 : α * (|(u : ℝ)| / ρ) = |(a - b) * u| / ρ := by
      rw [hα, abs_mul, mul_div_assoc]
    rw [e3, e4]
    rcases le_total 0 ((a - b) * (u : ℝ)) with hsign | hsign
    · left
      rw [abs_of_nonneg hsign]
    · right
      constructor
      · rw [abs_of_nonpos hsign]
        congr 1
        ring
      · rw [← e4]
        have h3 : m u ≤ chance (-(a / ρ)) N
              {l | ∃ n ≤ M, 2 * |(u : ℝ)| - K * ρ ≤ |(rise (l.take n) : ℝ)|} +
            chance (b / ρ) N
              {l | ∃ n ≤ M, 2 * |(u : ℝ)| - K * ρ ≤ |(rise (l.take n) : ℝ)|} := by
          rw [hm]
          refine mean_pair_le (E := fun l r ↦ corner u l r ∈ Z)
            (fun l r ↦ le_of_eq (congrFun hF (corner u l r))) fun l r hl hr h4 ↦ ?_
          rw [hZ] at h4
          obtain ⟨n, hn, h5 | h5⟩ := far_of_reaches hl hr M2 M3 hab hsign h4.1
          · exact Or.inl ⟨n, hn, h5⟩
          · exact Or.inr ⟨n, hn, h5⟩
        have h4 := chance_reaches (γ := 3 * α) hρ0 (by positivity) Q0 Qa M1 K u N
        have h5 := chance_reaches (γ := 3 * α) hρ0 (by positivity) Q0 Qb M1 K u N
        rw [← hX] at h4 h5
        have e5 : -(2 * (3 * α) * (|(u : ℝ)| / ρ)) = -(6 * (α * (|(u : ℝ)| / ρ))) := by ring
        rw [e5] at h4 h5
        rw [neg_div] at h4
        rw [hC]
        linarith
  obtain ⟨s1, s2⟩ := sum_heights α0 hρ
  have s3 : Summable fun u : ℤ ↦ Real.exp (-(2 * (a / ρ - b / ρ) * u)) * m u :=
    Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (Real.exp_pos _).le (key u).1)
      (fun u ↦ (key u).2) (s1.mul_left (C * e))
  have s4 : Summable fun h ↦ boxWeight N (a / ρ) (b / ρ) h * F h := by
    refine summable_corner ?_
    have h1 : ∀ h, |F h| = F h := fun h ↦ abs_of_nonneg (F0 h)
    simp only [h1]
    rw [hm] at s3
    exact s3
  rw [FZ]
  refine ⟨s4, ?_⟩
  rw [tsum_corner s4]
  have s5 := s3.tsum_le_tsum (fun u ↦ (key u).2) (s1.mul_left (C * e))
  rw [tsum_mul_left, hm] at s5
  refine s5.trans ?_
  have CE : 0 ≤ C * e := mul_nonneg (zero_le_one.trans C1) e0.le
  calc C * e * ∑' u : ℤ, Real.exp (-(α * (|(u : ℝ)| / ρ))) ≤ C * e * ((2 / α + 2) * ρ) :=
        mul_le_mul_of_nonneg_left s2 CE
    _ = C * e * (2 / α + 2) * ρ := by ring
    _ ≤ ε * ρ := mul_le_mul_of_nonneg_right e2 hρ0.le

end FiniteRangeExclusion.Growth.Law
