import GroupApproximation.KExclusion.Both.Rows
import GroupApproximation.KExclusion.Numbers.Time

/-!
# The integral along the shift does not grow with the time, for jumps in both directions

The places in `s` have two clocks each.  One rings at the rate `p` and lowers the height, a jump to
the right, the other one rings at the rate `q` and raises it, a jump to the left (`both K p q s`).
As in `KExclusion/Numbers/Time` the time is cut at some point, and single rings pass from the later
rings to the earlier ones.  By `sum_up_le` and `sum_down_le` this lowers the mean of the integral
along the shift, up to an error from both ends.

`semi_alongBy_le`: the mean at the end is at most the mean at the start plus

`(p + q) ^ 2 * (B * (K + 1)) * T ^ 2 * (1 / (i - m) + 1 / R)`,

if `0 ≤ ψ ≤ B` and the place `j` is at least `R + 1` before `n`.  A change moves on to the next
place only when one of the two clocks there rings, so on average it goes at most `(p + q) * T`
places far (`listMean_le_speed`).  The rates enter only this error.
-/

set_option autoImplicit false

open Finset (Ico)

namespace GroupApproximation.KExclusion.Both

open Numbers Growth Growth.Rings

/-! ### K-exclusion on rows of heights -/

/-- K-exclusion with jumps in both directions, on heights.  The clock `(i, true)` rings at the rate
`p` and lowers the height at `i`, the clock `(i, false)` rings at the rate `q` and raises it. -/
noncomputable def both (K : ℕ) (p q : ℝ) (s : Finset ℤ) :
    Rings {h : ℤ → ℤ // IsRow K h} (s × Bool) where
  rate c := if c.2 then p else q
  move c h := ⟨hit (Rule.exclusion K) ((c.1 : ℤ), c.2) h.1, isRow_hit h.2 _⟩

/-- The place of a clock and its kind. -/
def label {s : Finset ℤ} (c : s × Bool) : ℤ × Bool :=
  ((c.1 : ℤ), c.2)

section Clocks

variable {K : ℕ} {p q : ℝ} {s : Finset ℤ}

theorem both_nonneg (hp : 0 ≤ p) (hq : 0 ≤ q) : (both K p q s).Nonneg := fun c ↦ by
  have h : (0 : ℝ) ≤ if c.2 then p else q := by
    split_ifs
    · exact hp
    · exact hq
  exact h

theorem coe_run_both (l : List (s × Bool)) : ∀ h : {h : ℤ → ℤ // IsRow K h},
    ((both K p q s).run h l).1 = hits (Rule.exclusion K) (l.map label) h.1 := by
  induction l with
  | nil => exact fun _ ↦ rfl
  | cons c l ih => exact fun h ↦ ih ((both K p q s).move c h)

/-- A sum over all clocks, sorted by their kinds. -/
theorem sum_kinds (A : ℤ × Bool → ℝ) : ∑ c : s × Bool, (if c.2 then p else q) * A (label c) =
    p * ∑ k ∈ s, A (k, true) + q * ∑ k ∈ s, A (k, false) := by
  have e : ∀ k : s, ∑ b : Bool, (if b then p else q) * A ((k : ℤ), b) =
      p * A ((k : ℤ), true) + q * A ((k : ℤ), false) := fun k ↦ Fintype.sum_bool _
  have e' : ∑ c : s × Bool, (if c.2 then p else q) * A (label c) =
      ∑ k : s, (p * A ((k : ℤ), true) + q * A ((k : ℤ), false)) :=
    (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun k _ ↦ e k)
  rw [e', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_coe_sort s fun k ↦ A (k, true), Finset.sum_coe_sort s fun k ↦ A (k, false)]

/-! ### How far a change goes on average -/

/-- Let a function of the list of the rings grow by at most one with each ring, and only if the ring
is at one particular place, which may depend on the rings before.  Then its mean grows at most at
the speed `p + q`. -/
theorem listMean_le_speed (hp : 0 ≤ p) (hq : 0 ≤ q) {Φ : List (s × Bool) → ℝ} (h₀ : Φ [] = 0)
    (h₁ : ∀ l, ∃ z : ℤ, ∀ c, Φ l ≤ Φ (l ++ [c]) ∧
      Φ (l ++ [c]) ≤ Φ l + if (label c).1 = z then 1 else 0) :
    (both K p q s).record.Tame Φ ∧
      ∀ {u : ℝ}, 0 ≤ u → (both K p q s).listMean u Φ ≤ (p + q) * u := by
  have hR : (both K p q s).Nonneg := both_nonneg hp hq
  have grow : ∀ l l₀ : List (s × Bool), Φ l₀ ≤ Φ (l₀ ++ l) ∧ Φ (l₀ ++ l) ≤ Φ l₀ + l.length := by
    intro l
    induction l with
    | nil =>
      intro l₀
      rw [List.append_nil, List.length_nil, Nat.cast_zero, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    | cons c l ih =>
      intro l₀
      obtain ⟨z, hz⟩ := h₁ l₀
      obtain ⟨a₁, a₂⟩ := hz c
      obtain ⟨b₁, b₂⟩ := ih (l₀ ++ [c])
      have a₃ : (if (label c).1 = z then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs
        · exact le_rfl
        · exact zero_le_one
      have e : l₀ ++ c :: l = l₀ ++ [c] ++ l := by
        rw [List.append_assoc, List.singleton_append]
      rw [e, List.length_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  have low : ∀ l, 0 ≤ Φ l := fun l ↦ by
    have h₂ := (grow l []).1
    rwa [h₀, List.nil_append] at h₂
  have tame : (both K p q s).record.Tame Φ := by
    intro l₀
    refine ⟨Φ l₀ + 1, 2, add_nonneg (low l₀) zero_le_one, zero_le_two, fun l ↦ ?_⟩
    rw [(both K p q s).run_record l l₀, abs_of_nonneg (low _)]
    have h₂ : (l.length : ℝ) ≤ 2 ^ l.length := by exact_mod_cast Nat.lt_two_pow_self.le
    have h₃ : (1 : ℝ) ≤ 2 ^ l.length := one_le_pow₀ one_le_two
    have h₄ : Φ l₀ ≤ Φ l₀ * 2 ^ l.length := le_mul_of_one_le_right (low l₀) h₃
    have h₅ := (grow l l₀).2
    rw [add_mul, one_mul]
    linarith
  have hg : ∀ l, (both K p q s).record.gen Φ l ≤ p + q := by
    intro l
    obtain ⟨z, hz⟩ := h₁ l
    have h₂ : ∑ k ∈ s, (if k = z then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact zero_le_one
    have h₃ : ∑ c : s × Bool, (if c.2 then p else q) * (if (label c).1 = z then (1 : ℝ) else 0) =
        p * ∑ k ∈ s, (if k = z then (1 : ℝ) else 0) +
          q * ∑ k ∈ s, (if k = z then (1 : ℝ) else 0) :=
      sum_kinds fun c ↦ if c.1 = z then (1 : ℝ) else 0
    have h₄ : (both K p q s).record.gen Φ l ≤
        ∑ c : s × Bool, (if c.2 then p else q) * (if (label c).1 = z then (1 : ℝ) else 0) := by
      rw [gen_apply]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have a₁ : Φ (l ++ [c]) - Φ l ≤ if (label c).1 = z then (1 : ℝ) else 0 := by
        linarith [(hz c).2]
      exact mul_le_mul_of_nonneg_left a₁ (hR c)
    have h₅ := mul_le_mul_of_nonneg_left h₂ hp
    have h₆ := mul_le_mul_of_nonneg_left h₂ hq
    linarith
  refine ⟨tame, fun {u} hu ↦ ?_⟩
  have h₂ : (both K p q s).record.semi u Φ [] ≤ Φ [] + (p + q) * u :=
    semi_le_of_gen_le (R := (both K p q s).record) (fun c ↦ hR c) hu tame hg []
  rw [h₀, zero_add] at h₂
  exact (listMean_eq _ _ _).trans_le h₂

theorem backs_concat (L : List ℤ) (k : ℤ) : ∀ f, backs (L ++ [k]) f = back k (backs L f) := by
  induction L with
  | nil => exact fun _ ↦ rfl
  | cons i L ih => exact fun f ↦ ih (back i f)

theorem places_concat (l : List (s × Bool)) (c : s × Bool) :
    ((l ++ [c]).map label).map Prod.fst = (l.map label).map Prod.fst ++ [(label c).1] := by
  rw [List.map_append, List.map_append]
  rfl

/-- **How far changes come from the two ends**, on average. -/
theorem listMean_reach_le (hp : 0 ≤ p) (hq : 0 ≤ q) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (m n : ℤ) : ((both K p q s).record.Tame fun l ↦ reach X Y m n (l.map label)) ∧
      ∀ {u : ℝ}, 0 ≤ u →
        (both K p q s).listMean u (fun l ↦ reach X Y m n (l.map label)) ≤
          (p + q) * u * (X + Y) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : List (s × Bool) → ℝ,
      Φ = fun l ↦ ((fronts ((l.map label).map Prod.fst) m - m : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : List (s × Bool) → ℝ,
      Ψ = fun l ↦ ((n - 1 - backs ((l.map label).map Prod.fst) (n - 1) : ℤ) : ℝ) := ⟨_, rfl⟩
  have e₁ : ∀ l, Φ l = ((fronts ((l.map label).map Prod.fst) m - m : ℤ) : ℝ) := congrFun hΦ
  have e₂ : ∀ l, Ψ l = ((n - 1 - backs ((l.map label).map Prod.fst) (n - 1) : ℤ) : ℝ) :=
    congrFun hΨ
  have n₁ : fronts ((([] : List (s × Bool)).map label).map Prod.fst) m = m := rfl
  have n₂ : backs ((([] : List (s × Bool)).map label).map Prod.fst) (n - 1) = n - 1 := rfl
  obtain ⟨t₁, s₁⟩ := listMean_le_speed (K := K) hp hq (Φ := Φ)
    ((e₁ []).trans (by rw [n₁, sub_self, Int.cast_zero])) fun l ↦ by
      obtain ⟨F, hF⟩ : ∃ F, F = fronts ((l.map label).map Prod.fst) m := ⟨_, rfl⟩
      refine ⟨F + 1, fun c ↦ ?_⟩
      rw [e₁, e₁, places_concat, fronts_concat, ← hF]
      by_cases hc : (label c).1 = F + 1
      · rw [if_pos hc, front, if_pos hc, hc]
        push_cast
        constructor <;> linarith
      · rw [if_neg hc, front, if_neg hc, add_zero]
        exact ⟨le_rfl, le_rfl⟩
  obtain ⟨t₂, s₂⟩ := listMean_le_speed (K := K) hp hq (Φ := Ψ)
    ((e₂ []).trans (by rw [n₂, sub_self, Int.cast_zero])) fun l ↦ by
      obtain ⟨F, hF⟩ : ∃ F, F = backs ((l.map label).map Prod.fst) (n - 1) := ⟨_, rfl⟩
      refine ⟨F - 1, fun c ↦ ?_⟩
      rw [e₂, e₂, places_concat, backs_concat, ← hF]
      by_cases hc : (label c).1 = F - 1
      · rw [if_pos hc, back, if_pos hc, hc]
        push_cast
        constructor <;> linarith
      · rw [if_neg hc, back, if_neg hc, add_zero]
        exact ⟨le_rfl, le_rfl⟩
  have e : (fun l : List (s × Bool) ↦ reach X Y m n (l.map label)) =
      fun l ↦ X * Φ l + Y * Ψ l := funext fun l ↦ by rw [reach, e₁, e₂]
  have t₁' := Variance.tame_mul_left t₁ X
  have t₂' := Variance.tame_mul_left t₂ Y
  rw [e]
  refine ⟨Variance.tame_add t₁' t₂', fun {u} hu ↦ ?_⟩
  have h₁ : (both K p q s).listMean u (fun l ↦ X * Φ l + Y * Ψ l) =
      X * (both K p q s).listMean u Φ + Y * (both K p q s).listMean u Ψ := by
    rw [listMean_eq, Variance.semi_add_fun t₁' t₂', Variance.semi_mul_left,
      Variance.semi_mul_left, ← listMean_eq, ← listMean_eq]
  have h₂ := mul_le_mul_of_nonneg_left (s₁ hu) hX
  have h₃ := mul_le_mul_of_nonneg_left (s₂ hu) hY
  rw [h₁]
  linarith

/-! ### The integral along the shift at the end and at the start -/

/-- **The integral along the shift does not grow with the time**, up to an error from both ends. -/
theorem semi_alongBy_le (hp : 0 ≤ p) (hq : 0 ≤ q) {ψ : ℤ → ℝ} (hψ : Monotone ψ)
    (h₀ : ∀ x, 0 ≤ ψ x) {B : ℝ} (hB : ∀ x, ψ x ≤ B) {i j m n R : ℤ} (hmi : m < i) (hij : i < j)
    (hR : 0 < R) (hjn : j + R + 1 ≤ n) (hs : s = Ico (m + 1) n) {T : ℝ} (hT : 0 ≤ T)
    (h : {h : ℤ → ℤ // IsRow K h}) :
    (both K p q s).semi T
        (fun g ↦ alongBy (hits (Rule.exclusion K) []) ψ i j m n g.1) h ≤
      (both K p q s).listMean T
          (fun l ↦ alongBy (hits (Rule.exclusion K) (l.map label)) ψ i j m n h.1) +
        (p + q) ^ 2 * (B * (K + 1)) * T ^ 2 * (((i - m : ℤ) : ℝ)⁻¹ + (R : ℝ)⁻¹) := by
  have hB₀ : 0 ≤ B := (h₀ 0).trans (hB 0)
  have hmn : m ≤ n := by omega
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((i - m : ℤ) : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (R : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (p + q) * (B * (K + 1)) := ⟨_, rfl⟩
  have hX₀ : 0 ≤ X := by
    rw [hX]
    exact inv_nonneg.2 (by exact_mod_cast (show (0 : ℤ) ≤ i - m by omega))
  have hY₀ : 0 ≤ Y := by
    rw [hY]
    exact inv_nonneg.2 (by exact_mod_cast hR.le)
  have hC₀ : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (add_nonneg hp hq) (mul_nonneg hB₀ (by positivity))
  obtain ⟨t₁, s₁⟩ := listMean_reach_le (K := K) (s := s) hp hq hX₀ hY₀ m n
  have h₁ : ∀ (g : {h : ℤ → ℤ // IsRow K h}) (l : List (s × Bool)),
      |alongBy (hits (Rule.exclusion K) (l.map label)) ψ i j m n g.1| ≤ B * (K + 1) := fun g l ↦ by
    rw [abs_of_nonneg (alongBy_nonneg (keeps_hits _ _) h₀)]
    exact alongBy_le_const (keeps_hits _ _) hmn g.2 hB₀ hB
  have h₂ : ∀ (g : {h : ℤ → ℤ // IsRow K h}) (l : List (s × Bool)),
      ∑ c : s × Bool, (both K p q s).rate c *
        (alongBy (hits (Rule.exclusion K) (l.map label)) ψ i j m n ((both K p q s).move c g).1 -
          alongBy (hits (Rule.exclusion K) ((c :: l).map label)) ψ i j m n g.1) ≤
            C * reach X Y m n (l.map label) := by
    intro g l
    have a₁ := sum_down_le (Rule.exclusion K) (l.map label) hψ h₀ hB hmi hij hR hjn g.2
    have a₂ := sum_up_le (Rule.exclusion K) (l.map label) hψ h₀ hB hmi hij hR hjn g.2
    rw [← hs, ← hX, ← hY] at a₁ a₂
    have a₃ := sum_kinds (s := s) (p := p) (q := q) fun c ↦
      alongBy (hits (Rule.exclusion K) (l.map label)) ψ i j m n (hit (Rule.exclusion K) c g.1) -
        alongBy (hits (Rule.exclusion K) (c :: l.map label)) ψ i j m n g.1
    have a₄ := mul_le_mul_of_nonneg_left a₁ hp
    have a₅ := mul_le_mul_of_nonneg_left a₂ hq
    refine (le_of_eq a₃).trans ((add_le_add a₄ a₅).trans (le_of_eq ?_))
    rw [hC]
    ring
  have h₃ : ∀ u, 0 ≤ u → u ≤ T → (both K p q s).listMean u
      (fun l ↦ C * reach X Y m n (l.map label)) ≤ C * ((p + q) * T * (X + Y)) := by
    intro u hu huT
    rw [listMean_mul_left]
    refine mul_le_mul_of_nonneg_left ((s₁ hu).trans ?_) hC₀
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huT (add_nonneg hp hq))
      (add_nonneg hX₀ hY₀)
  have h₄ := semi_le_listMean (both_nonneg hp hq) hT
    (Φ := fun g l ↦ alongBy (hits (Rule.exclusion K) (l.map label)) ψ i j m n g.1) h₁
    (Variance.tame_mul_left t₁ C) h₃ h₂ h
  refine h₄.trans (le_of_eq ?_)
  rw [← hX, ← hY, hC]
  ring

end Clocks

end GroupApproximation.KExclusion.Both
