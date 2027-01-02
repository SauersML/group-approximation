/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Frame.Statement
public import FiniteRangeExclusion.Growth.Law.CornerWeights
public import FiniteRangeExclusion.Growth.Starts.Local

/-!
# Order inside the box, and how a weight carries it over to one start

If a front lies above another one inside the box, then the mean of increasing functions of the
heights in the box is larger for it (`semi_chain_le`): replace it by the maximum of the two, which
agrees with it in the box.

`le_of_weight` is the use that is made of this.  A function `u` of the front is, for most fronts
under a weight, at least `u₀` up to an error, and its mean under the weight is small.  Then `u₀` is
small.
-/

@[expose] public section


set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Starts

/-! ### The maximum of two fronts -/

/-- Two fronts differ by an even number at every site. -/
theorem even_sub (h g : Front) (x : ℤ) : (2 : ℤ) ∣ h x - g x := by
  have key : ∀ n : ℕ, (2 : ℤ) ∣ h n - g n ∧ (2 : ℤ) ∣ h (-(n : ℤ)) - g (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      have h1 := Int.even_iff.1 h.2.1
      have h2 := Int.even_iff.1 g.2.1
      have h3 : (2 : ℤ) ∣ h 0 - g 0 := by omega
      rw [Nat.cast_zero, neg_zero]
      exact ⟨h3, h3⟩
    | succ n ih =>
      have h1 := h.step n
      have h2 := g.step n
      have h3 := h.step_left (-(n : ℤ))
      have h4 := g.step_left (-(n : ℤ))
      have e1 : ((n + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
      have e2 : -(((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by push_cast; ring
      rw [e2, e1]
      exact ⟨by omega, by omega⟩
  rcases le_total 0 x with hx | hx
  · have h1 := (key x.toNat).1
    rwa [Int.toNat_of_nonneg hx] at h1
  · have h1 := (key (-x).toNat).2
    rwa [Int.toNat_of_nonneg (by omega), neg_neg] at h1

/-- The maximum of two fronts is a front. -/
def join (h g : Front) : Front :=
  ⟨fun x ↦ max (h x) (g x), by
    change Even (max (h.1 0) (g.1 0))
    rcases max_choice (h.1 0) (g.1 0) with e | e
    · rw [e]
      exact h.2.1
    · rw [e]
      exact g.2.1, fun x ↦ by
    have h1 := h.step x
    have h2 := g.step x
    have h3 := even_sub h g x
    change max (h (x + 1)) (g (x + 1)) = max (h x) (g x) + 1 ∨
      max (h (x + 1)) (g (x + 1)) = max (h x) (g x) - 1
    omega⟩

theorem le_join (h g : Front) : h ≤ join h g :=
  show h.1 ≤ (join h g).1 from fun x ↦ le_max_left (h x) (g x)

variable {N m : ℕ} {a b c k : ℝ}

/-- After some time the mean of increasing functions is an increasing function of the start. -/
theorem rising_semi_chain (hK : KeepsRising) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c)
    (hk : 0 ≤ k) {G : Front → ℝ} (hG : ∃ D, Rising D G) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, 0 ≤ p.2 ∧ ∃ D, Rising D p.1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ D, Rising D ((grow N m a b c k).semi t (chain (grow N m a b c k) l G)) := by
  obtain ⟨D, hD⟩ := Law.rising_chain (N := N) (m := m) hK ha hb hc hk hG hl
  obtain ⟨D', h⟩ := hK m (1 + c + k) D t
  exact ⟨D', (h N a b (1 + c) c k t _ _ ha hb (by linarith) (by linarith) hc (by linarith) hk
    (by linarith) ht le_rfl hD hD).1⟩

/-- **Order inside the box.**  The functions of the list and the last function are increasing and
depend on the heights in the box.  Then a start that lies above another one inside the box has the
larger mean. -/
theorem semi_chain_le (hK : KeepsRising) (hN : 0 < N) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : 0 ≤ c)
    (hk : 0 ≤ k) {G : Front → ℝ} (hG : ∃ D, Rising D G) {l : List ((Front → ℝ) × ℝ)}
    (hl : ∀ p ∈ l, 0 ≤ p.2 ∧ ∃ D, Rising D p.1)
    (hs : ∀ F ∈ G :: l.map Prod.fst, ∀ h g : Front, SameIn N h g → F h = F g) {t : ℝ}
    (ht : 0 ≤ t) {h g : Front} (hhg : ∀ x : ℤ, |x| ≤ N → h x ≤ g x) :
    (grow N m a b c k).semi t (chain (grow N m a b c k) l G) h ≤
      (grow N m a b c k).semi t (chain (grow N m a b c k) l G) g := by
  have h1 : SameIn N (join h g) g := fun x h2 h3 ↦
    max_eq_right (hhg x (abs_le.2 ⟨h2, h3⟩))
  obtain ⟨D, hD⟩ := rising_semi_chain (N := N) (m := m) hK ha hb hc hk hG hl ht
  exact (hD.mono (le_join h g)).trans
    ((boxRule N m a b (1 + c) c k).semi_congr_rel (sameIn_move hN m a b (1 + c) c k)
      (chain_sameIn hN m a b (1 + c) c k l G hs) t h1).le

/-! ### A weight and one start -/

/-- **From a weighted mean to one value.**  The weight `w` is nonnegative; `bad` is `0` or `1`, and
the bad fronts have at most the part `e` of the weight.  On all others `u` is at least `u₀ - r`.  If
`u` and `u₀` are at most `1` in absolute value, then `u₀` is at most the mean of `u`, up to `r` and
`2 * e`. -/
theorem le_of_weight {X : Type*} {w u : X → ℝ} {bad : X → Prop} [DecidablePred bad]
    {u₀ r e M : ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable w) (hu : ∀ x, |u x| ≤ 1) (hu₀ : u₀ ≤ 1)
    (hr : 0 ≤ r) (hgood : ∀ x, ¬ bad x → u₀ - r ≤ u x)
    (hbad : ∑' x, w x * (if bad x then 1 else 0) ≤ e * ∑' x, w x)
    (hM : ∑' x, w x * u x ≤ M * ∑' x, w x) (hpos : 0 < ∑' x, w x) : u₀ ≤ M + r + 2 * e := by
  have s1 : Summable fun x ↦ w x * u x :=
    Summable.of_norm_bounded hs fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_of_le_one_right (hw x) (hu x)
  have s2 : Summable fun x ↦ w x * (if bad x then (1 : ℝ) else 0) :=
    Summable.of_norm_bounded hs fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
      refine mul_le_of_le_one_right (hw x) ?_
      split_ifs <;> simp
  have h1 : ∀ x, (u₀ - r) * w x ≤ w x * u x + 2 * (w x * (if bad x then (1 : ℝ) else 0)) := by
    intro x
    by_cases hx : bad x
    · rw [if_pos hx, mul_one]
      have h2 := mul_le_mul_of_nonneg_left (abs_le.1 (hu x)).1 (hw x)
      have h3 := mul_le_mul_of_nonneg_right (by linarith : u₀ - r ≤ 1) (hw x)
      linarith
    · rw [if_neg hx, mul_zero, mul_zero, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_left (hgood x hx) (hw x)
  have h2 := Summable.tsum_le_tsum h1 (hs.mul_left _) (s1.add (s2.mul_left 2))
  rw [tsum_mul_left, s1.tsum_add (s2.mul_left 2), tsum_mul_left] at h2
  have h3 : (u₀ - r) * ∑' x, w x ≤ (M + 2 * e) * ∑' x, w x := by linarith
  have h4 := le_of_mul_le_mul_right h3 hpos
  linarith

end FiniteRangeExclusion.Growth.Starts
