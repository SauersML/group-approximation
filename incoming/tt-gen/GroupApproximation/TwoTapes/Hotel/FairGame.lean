import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# A fair game

This is Detail E of version 14 of the paper `notes/short-proof/lamps.tex`, with its proof.  Let `a i j` be real numbers
with `a j i = -a i j`.  Then there are probabilities `q i` with `∑ i, q i * a i j ≤ 0` for every `j` (`exists_fair`):
in a fair game with finitely many choices there is a way to play against which no choice gains on average.

* `gain a q j`: what the choice `j` gains on average against `q`;
* `win a q j`: the same, but `0` if the choice loses;
* `winSum a q`: the sum of the squares of all `win a q j`.

The `q` for which `winSum a q` is as small as possible is the right one.  Otherwise mix in a little of the choices that
win against `q`: they gain nothing against each other (`sum_gain_mul`), so the sum becomes smaller.

`exists_unbeaten` in `Winner.lean` is the same idea for a compact convex set in place of finitely many choices.

`Thirteen.paperGroup_theorem_as_in_text` in `PaperWeigh.lean` uses this file.  `Thirteen.paperGroup_theorem` does
not: its proof follows version 13 of the paper.
-/

namespace GroupApproximation.TwoTapes.Hotel

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- What the choice `j` gains on average against the probabilities `q`. -/
def gain (a : ι → ι → ℝ) (q : ι → ℝ) (j : ι) : ℝ := ∑ i, q i * a i j

/-- What the choice `j` gains against `q`, or `0` if it does not gain. -/
def win (a : ι → ι → ℝ) (q : ι → ℝ) (j : ι) : ℝ := max 0 (gain a q j)

/-- The sum of the squares of what the winning choices gain. -/
def winSum (a : ι → ι → ℝ) (q : ι → ℝ) : ℝ := ∑ j, win a q j ^ 2

theorem win_nonneg (a : ι → ι → ℝ) (q : ι → ℝ) (j : ι) : 0 ≤ win a q j := le_max_left _ _

theorem gain_le_win (a : ι → ι → ℝ) (q : ι → ℝ) (j : ι) : gain a q j ≤ win a q j := le_max_right _ _

/-- If a number is at most `r`, then the square of its positive part is at most `r ^ 2`. -/
theorem win_sq_le {a : ι → ι → ℝ} {q : ι → ℝ} {j : ι} {r : ℝ} (h : gain a q j ≤ r) : win a q j ^ 2 ≤ r ^ 2 := by
  rw [win]
  rcases le_total (gain a q j) 0 with h0 | h0
  · rw [max_eq_left h0, zero_pow two_ne_zero]
    exact sq_nonneg r
  · rw [max_eq_right h0]
    exact pow_le_pow_left₀ h0 h 2

/-- The equation (neutral) of the text: the choices, taken with the weights `μ`, gain nothing against each other. -/
theorem sum_gain_mul {a : ι → ι → ℝ} (skew : ∀ i j, a j i = -a i j) (μ : ι → ℝ) : ∑ j, gain a μ j * μ j = 0 := by
  have h1 : ∑ j, gain a μ j * μ j = ∑ j, ∑ i, μ i * a i j * μ j :=
    Finset.sum_congr rfl fun j _ => by rw [gain, Finset.sum_mul]
  have h2 : ∑ j, ∑ i, μ i * a i j * μ j = -∑ j, ∑ i, μ i * a i j * μ j := by
    calc ∑ j, ∑ i, μ i * a i j * μ j = ∑ i, ∑ j, μ i * a i j * μ j := Finset.sum_comm
      _ = ∑ i, ∑ j, -(μ j * a j i * μ i) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [skew i j]
            ring
      _ = -∑ j, ∑ i, μ i * a i j * μ j := by simp only [Finset.sum_neg_distrib]
  linarith

theorem gain_mix (a : ι → ι → ℝ) (q q' : ι → ℝ) (t : ℝ) (j : ι) :
    gain a (fun i => (1 - t) * q i + t * q' i) j = (1 - t) * gain a q j + t * gain a q' j := by
  simp only [gain]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_winSum (a : ι → ι → ℝ) : Continuous (winSum a) := by
  have h : winSum a = fun q => ∑ j, max 0 (∑ i, q i * a i j) ^ 2 := rfl
  rw [h]
  fun_prop

/-- **A fair game.**  If `a j i = -a i j`, then there are probabilities `q` against which no choice `j` gains on
average. -/
theorem exists_fair [Nonempty ι] {a : ι → ι → ℝ} (skew : ∀ i j, a j i = -a i j) :
    ∃ q ∈ stdSimplex ℝ ι, ∀ j, ∑ i, q i * a i j ≤ 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨q, hq, hmin⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn ⟨_, single_mem_stdSimplex ℝ i₀⟩
    (continuous_winSum a).continuousOn
  refine ⟨q, hq, ?_⟩
  by_contra hcon
  obtain ⟨j₀, h₀⟩ := not_forall.1 hcon
  have hj₀ : 0 < win a q j₀ := lt_max_of_lt_right (not_le.1 h₀)
  have hs : 0 < ∑ j, win a q j := Finset.sum_pos' (fun j _ => win_nonneg a q j) ⟨j₀, Finset.mem_univ _, hj₀⟩
  have hL : 0 < winSum a q := Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ _, pow_pos hj₀ 2⟩
  -- the probabilities that use only choices that win against `q`
  obtain ⟨s, hs'⟩ : ∃ s, s = ∑ j, win a q j := ⟨_, rfl⟩
  rw [← hs'] at hs
  obtain ⟨q', hq'⟩ : ∃ q' : ι → ℝ, ∀ i, q' i = win a q i / s := ⟨_, fun _ => rfl⟩
  have hq0 : ∀ i, 0 ≤ q' i := fun i => by
    rw [hq']
    exact div_nonneg (win_nonneg a q i) hs.le
  have hq1 : ∑ i, q' i = 1 := by
    rw [Finset.sum_congr rfl fun i _ => hq' i, ← Finset.sum_div, ← hs', div_self hs.ne']
  have hneutral : ∑ j, gain a q' j * win a q j = 0 := by
    have h1 : ∀ j, gain a q' j * win a q j = gain a (win a q) j * win a q j / s := fun j => by
      have h2 : gain a q' j = gain a (win a q) j / s := by
        rw [gain, gain, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by
          rw [hq']
          ring
      rw [h2]
      ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div, sum_gain_mul skew, zero_div]
  -- `q'` with probability `t`, and `q` otherwise
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, gain a q' j ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → winSum a q ≤ (1 - t) ^ 2 * winSum a q + t ^ 2 * B := by
    intro t ht0 ht1
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
    have hp : (fun i => (1 - t) * q i + t * q' i) ∈ stdSimplex ℝ ι := by
      refine ⟨fun i => add_nonneg (mul_nonneg h1t (hq.1 i)) (mul_nonneg ht0 (hq0 i)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, hq1]
      ring
    have h1 : winSum a q ≤ winSum a (fun i => (1 - t) * q i + t * q' i) := isMinOn_iff.1 hmin _ hp
    have h2 : winSum a (fun i => (1 - t) * q i + t * q' i) ≤ ∑ j, ((1 - t) * win a q j + t * gain a q' j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => win_sq_le ?_
      rw [gain_mix]
      linarith [mul_le_mul_of_nonneg_left (gain_le_win a q j) h1t]
    have h3 : ∑ j, ((1 - t) * win a q j + t * gain a q' j) ^ 2 =
        (1 - t) ^ 2 * ∑ j, win a q j ^ 2 + 2 * (1 - t) * t * ∑ j, gain a q' j * win a q j
          + t ^ 2 * ∑ j, gain a q' j ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hneutral, ← hB, mul_zero, add_zero] at h3
    exact h1.trans (h2.trans_eq h3)
  -- for a small `t` the sum is smaller
  have hLB : 0 < winSum a q + B := add_pos_of_pos_of_nonneg hL hB0
  obtain ⟨t, ht⟩ : ∃ t, t = winSum a q / (winSum a q + B) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact div_pos hL hLB
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hLB]
    linarith
  have ht2 : t * (winSum a q + B) = winSum a q := by
    rw [ht]
    exact div_mul_cancel₀ _ hLB.ne'
  have h4 := key t ht0.le ht1
  have h5 : (1 - t) ^ 2 * winSum a q + t ^ 2 * B =
      winSum a q - 2 * t * winSum a q + t * (t * (winSum a q + B)) := by ring
  rw [h5, ht2] at h4
  linarith [mul_pos ht0 hL]

end

end GroupApproximation.TwoTapes.Hotel
