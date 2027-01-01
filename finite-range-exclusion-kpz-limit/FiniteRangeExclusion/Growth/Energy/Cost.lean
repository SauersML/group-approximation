/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Energy.Lift

/-!
# The end value for functions of finitely many heights

`G` is `1` if finitely many heights are all at least `z + k`, and `0` if they are all at most `z - k`.
Along the lifts of a state by `2 * u` it is therefore equal to the indicator that the height at the
origin was at least `z₀`, except for few integers `u`: at most `1 + k + m`, if `m` is the largest
displacement of the heights beyond `z - z₀` (`count_flat`).  With the weights `exp (-2 * θ * u)` the
sum over the exceptional `u` is a geometric series (`count_tilted`).  Summing over the starts and the
rings gives `costFlat` and `costTilted`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Energy

variable {Ω I J : Type*} {up : Equiv.Perm Ω} {ht : J → Ω → ℤ}

theorem height_cast (hh : ∀ j x, ht j (up x) = ht j x + 2) (j : J) (u : ℤ) (x : Ω) :
    (ht j ((up ^ u) x) : ℝ) = ht j x + 2 * u := by
  rw [height_zpow (hh j)]
  push_cast
  ring

theorem above_mem (h : Ω → ℤ) (z : ℝ) (x : Ω) : above h z x = 0 ∨ above h z x = 1 := by
  unfold above
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem above_eq_one {h : Ω → ℤ} {z : ℝ} {x : Ω} (hx : z ≤ (h x : ℝ)) : above h z x = 1 :=
  if_pos hx

theorem above_eq_zero {h : Ω → ℤ} {z : ℝ} {x : Ω} (hx : (h x : ℝ) < z) : above h z x = 0 :=
  if_neg (not_le.2 hx)

/-! ### Counting, all lifts with the same weight -/

/-- An open interval of length `q - p` contains at most `q - p + 1` integers. -/
theorem card_between {p q : ℝ} (hpq : p ≤ q) :
    ((#(Icc (⌊p⌋ + 1) (⌈q⌉ - 1)) : ℕ) : ℝ) ≤ q - p + 1 := by
  have h1 : ((#(Icc (⌊p⌋ + 1) (⌈q⌉ - 1)) : ℕ) : ℤ) ≤ ⌈q⌉ - ⌊p⌋ - 1 ∨
      #(Icc (⌊p⌋ + 1) (⌈q⌉ - 1)) = 0 := by
    rw [Int.card_Icc]
    omega
  rcases h1 with h1 | h1
  · have h2 : ((#(Icc (⌊p⌋ + 1) (⌈q⌉ - 1)) : ℕ) : ℝ) ≤ (⌈q⌉ : ℝ) - ⌊p⌋ - 1 := by
      exact_mod_cast h1
    linarith [Int.ceil_lt_add_one q, Int.lt_floor_add_one p]
  · rw [h1, Nat.cast_zero]
    linarith

theorem count_flat (hh : ∀ j x, ht j (up x) = ht j x + 2) {places : Finset J} {z z₀ k m : ℝ}
    {G : Ω → ℝ} (hG : IsTest ht places z k G) (hk : 0 ≤ k) (hm0 : 0 ≤ m) (o : J) (x y : Ω)
    (hm : ∀ j ∈ places, |(ht j y : ℝ) - z - (ht o x - z₀)| ≤ m) :
    ∑' u : ℤ, ENNReal.ofReal |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| ≤
      ENNReal.ofReal (1 + k + m) := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = z₀ - ht o x := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ,
      s = Icc (⌊(a - m - k) / 2⌋ + 1) (⌈(a + m + k) / 2⌉ - 1) := ⟨_, rfl⟩
  have hhigh : ∀ u : ℤ, a + m + k ≤ 2 * u → G ((up ^ u) y) = 1 := by
    intro u hu
    refine hG.one _ fun j hj ↦ ?_
    rw [height_cast hh]
    linarith [(abs_le.1 (hm j hj)).1]
  have hlow : ∀ u : ℤ, 2 * (u : ℝ) ≤ a - m - k → G ((up ^ u) y) = 0 := by
    intro u hu
    refine hG.zero _ fun j hj ↦ ?_
    rw [height_cast hh]
    linarith [(abs_le.1 (hm j hj)).2]
  have h0 : ∀ u ∉ s, ENNReal.ofReal |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| = 0 := by
    intro u hu
    have h1 : u ≤ ⌊(a - m - k) / 2⌋ ∨ ⌈(a + m + k) / 2⌉ ≤ u := by
      rw [hs, mem_Icc] at hu
      omega
    have h2 : G ((up ^ u) y) = above (ht o) z₀ ((up ^ u) x) := by
      by_cases h3 : a + m + k ≤ 2 * u
      · rw [hhigh u h3, above_eq_one]
        rw [height_cast hh]
        linarith
      · have h4 : 2 * (u : ℝ) ≤ a - m - k := by
          rcases h1 with h1 | h1
          · have h5 : (u : ℝ) ≤ (a - m - k) / 2 := Int.le_floor.1 h1
            linarith
          · have h5 : (a + m + k) / 2 ≤ (u : ℝ) := Int.ceil_le.1 h1
            exact absurd (by linarith) h3
        rw [hlow u h4, above_eq_zero]
        rw [height_cast hh]
        push Not at h3
        linarith
    rw [h2, sub_self, abs_zero, ENNReal.ofReal_zero]
  have hterm : ∀ u ∈ s, ENNReal.ofReal |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| ≤ 1 := by
    intro u _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (abs_sub_mem (hG.bounds _) (above_mem (ht o) z₀ ((up ^ u) x))).2
  have hcard : ((#s : ℕ) : ℝ) ≤ 1 + k + m := by
    rw [hs]
    have h1 := card_between (p := (a - m - k) / 2) (q := (a + m + k) / 2) (by linarith)
    linarith
  rw [tsum_eq_sum h0]
  calc ∑ u ∈ s, ENNReal.ofReal |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|
      ≤ ∑ _u ∈ s, (1 : ℝ≥0∞) := sum_le_sum hterm
    _ = ((#s : ℕ) : ℝ≥0∞) := by rw [sum_const, nsmul_one]
    _ = ENNReal.ofReal ((#s : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcard

/-! ### Counting with exponential weights -/

/-- A geometric series: the sum of `exp (2 * q * u)` over the integers `u` with `2 * u ≤ b`. -/
theorem tsum_exp_le {q : ℝ} (hq : 0 < q) (b : ℝ) :
    ∑' u : ℤ, (if 2 * (u : ℝ) ≤ b then ENNReal.ofReal (Real.exp (2 * q * u)) else 0) ≤
      ENNReal.ofReal ((1 + 1 / (2 * q)) * Real.exp (q * b)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊b / 2⌋ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-(2 * q)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact Real.exp_pos _
  have hr1 : r * (1 + 2 * q) ≤ 1 := by
    have h1 : r * Real.exp (2 * q) = 1 := by
      rw [hr, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc r * (1 + 2 * q) ≤ r * Real.exp (2 * q) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * q)]) hr0.le
      _ = 1 := h1
  have hr2 : r < 1 := by nlinarith [mul_pos hr0 hq]
  have hinj : Function.Injective fun j : ℕ ↦ n - (j : ℤ) := fun i j hij ↦ by
    have h1 : n - (i : ℤ) = n - (j : ℤ) := hij
    omega
  have hsupp : Function.support (fun u : ℤ ↦
      if 2 * (u : ℝ) ≤ b then ENNReal.ofReal (Real.exp (2 * q * u)) else 0) ⊆
      Set.range fun j : ℕ ↦ n - (j : ℤ) := by
    intro u hu
    have h1 : 2 * (u : ℝ) ≤ b := by
      by_contra h2
      exact hu (if_neg h2)
    have h2 : u ≤ n := by
      rw [hn]
      exact Int.le_floor.2 (by linarith)
    refine ⟨(n - u).toNat, ?_⟩
    show n - ((n - u).toNat : ℤ) = u
    omega
  have hterm : ∀ j : ℕ, (if 2 * ((n - (j : ℤ) : ℤ) : ℝ) ≤ b then
      ENNReal.ofReal (Real.exp (2 * q * ((n - (j : ℤ) : ℤ) : ℝ))) else 0) ≤
        ENNReal.ofReal (Real.exp (q * b) * r ^ j) := by
    intro j
    split_ifs
    · refine ENNReal.ofReal_le_ofReal ?_
      have h1 : r ^ j = Real.exp (-(2 * q) * j) := by
        rw [hr, ← Real.exp_nat_mul]
        congr 1
        ring
      have h2 : (n : ℝ) ≤ b / 2 := by
        rw [hn]
        exact Int.floor_le _
      rw [h1, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    · exact zero_le
  have hsum : HasSum (fun j : ℕ ↦ Real.exp (q * b) * r ^ j) (Real.exp (q * b) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0.le hr2).mul_left _
  have hinv : (1 - r)⁻¹ ≤ 1 + 1 / (2 * q) := by
    have h1 : 0 < 1 - r := by linarith
    have h2 : 1 + 1 / (2 * q) = (1 + 2 * q) / (2 * q) := by
      field_simp
      ring
    rw [h2, inv_eq_one_div, div_le_div_iff₀ h1 (by linarith)]
    nlinarith
  rw [← hinj.tsum_eq hsupp]
  calc _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (q * b) * r ^ j) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (Real.exp (q * b) * (1 - r)⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j ↦ mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0.le j)) hsum.summable, hsum.tsum_eq]
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le

/-- The sum over the integers at which one of finitely many upper bounds holds. -/
theorem tsum_active_le {q : ℝ} (hq : 0 < q) (places : Finset J) (a : ℝ) (b : J → ℝ) (v : ℤ → ℝ)
    (hv : ∀ u, 0 ≤ v u ∧ v u ≤ 1)
    (h0 : ∀ u : ℤ, a < 2 * u → (∀ j ∈ places, b j < 2 * u) → v u = 0) :
    ∑' u : ℤ, ENNReal.ofReal (Real.exp (2 * q * u) * v u) ≤
      ENNReal.ofReal (1 + 1 / (2 * q)) * (ENNReal.ofReal (Real.exp (q * a)) +
        ∑ j ∈ places, ENNReal.ofReal (Real.exp (q * b j))) := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℤ → ℝ≥0∞, ∀ c u, E c u =
      if 2 * (u : ℝ) ≤ c then ENNReal.ofReal (Real.exp (2 * q * u)) else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hC : 0 ≤ 1 + 1 / (2 * q) := by positivity
  have hEc : ∀ c, ∑' u, E c u ≤
      ENNReal.ofReal (1 + 1 / (2 * q)) * ENNReal.ofReal (Real.exp (q * c)) := by
    intro c
    rw [← ENNReal.ofReal_mul hC, tsum_congr (hE c)]
    exact tsum_exp_le hq c
  have hle : ∀ (c : ℝ) (u : ℤ), 2 * (u : ℝ) ≤ c →
      ENNReal.ofReal (Real.exp (2 * q * u) * v u) ≤ E c u := by
    intro c u hc
    rw [hE, if_pos hc]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le (hv u).2)
  have h1 : ∀ u : ℤ, ENNReal.ofReal (Real.exp (2 * q * u) * v u) ≤
      E a u + ∑ j ∈ places, E (b j) u := by
    intro u
    by_cases h2 : 2 * (u : ℝ) ≤ a
    · exact (hle a u h2).trans le_self_add
    · by_cases h3 : ∃ j ∈ places, 2 * (u : ℝ) ≤ b j
      · obtain ⟨j, hj, h4⟩ := h3
        have h5 : E (b j) u ≤ ∑ j ∈ places, E (b j) u :=
          single_le_sum (f := fun j ↦ E (b j) u) (fun _ _ ↦ zero_le) hj
        exact ((hle (b j) u h4).trans h5).trans le_add_self
      · have h4 : v u = 0 := h0 u (not_le.1 h2) fun j hj ↦
          not_le.1 fun h5 ↦ h3 ⟨j, hj, h5⟩
        rw [h4, mul_zero, ENNReal.ofReal_zero]
        exact zero_le
  calc _ ≤ ∑' u, (E a u + ∑ j ∈ places, E (b j) u) := ENNReal.tsum_le_tsum h1
    _ = ∑' u, E a u + ∑ j ∈ places, ∑' u, E (b j) u := by
      rw [ENNReal.tsum_add, sum_tsum_comm]
    _ ≤ ENNReal.ofReal (1 + 1 / (2 * q)) * ENNReal.ofReal (Real.exp (q * a)) +
        ∑ j ∈ places, ENNReal.ofReal (1 + 1 / (2 * q)) * ENNReal.ofReal (Real.exp (q * b j)) :=
      add_le_add (hEc a) (sum_le_sum fun j _ ↦ hEc (b j))
    _ = _ := by rw [mul_add, mul_sum]

theorem count_tilted (hh : ∀ j x, ht j (up x) = ht j x + 2) {places : Finset J} {z z₀ k θ : ℝ}
    {G : Ω → ℝ} (hG : IsTest ht places z k G) (hθ : θ ≠ 0) (o : J) (x y : Ω) :
    ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(2 * θ) * u) *
        |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|) ≤
      ENNReal.ofReal (1 + 1 / (2 * |θ|)) * (ENNReal.ofReal (Real.exp (θ * (ht o x - z₀))) +
        ENNReal.ofReal (Real.exp (|θ| * k)) *
          ∑ j ∈ places, ENNReal.ofReal (Real.exp (θ * (ht j y - z)))) := by
  have hv : ∀ u : ℤ, 0 ≤ |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| ∧
      |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| ≤ 1 := fun u ↦
    abs_sub_mem (hG.bounds _) (above_mem (ht o) z₀ _)
  have hsplit : ENNReal.ofReal (Real.exp (|θ| * k)) *
      ∑ j ∈ places, ENNReal.ofReal (Real.exp (θ * (ht j y - z))) =
      ∑ j ∈ places, ENNReal.ofReal (Real.exp (|θ| * k + θ * (ht j y - z))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hsplit]
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have hq : 0 < |θ| := abs_pos.2 hθ
    have hqθ : |θ| = -θ := abs_of_neg hneg
    have h1 := tsum_active_le hq places (z₀ - ht o x) (fun j ↦ z + k - ht j y)
      (fun u ↦ |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|) hv (by
        intro u hu hj
        have e1 : above (ht o) z₀ ((up ^ u) x) = 1 := above_eq_one (by
          rw [height_cast hh]
          linarith)
        have e2 : G ((up ^ u) y) = 1 := hG.one _ fun j hj' ↦ by
          have h2 : z + k - ht j y < 2 * (u : ℝ) := hj j hj'
          rw [height_cast hh]
          linarith
        show |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| = 0
        rw [e1, e2, sub_self, abs_zero])
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · refine tsum_congr fun u ↦ ?_
      rw [hqθ]
      congr 3
      ring
    · have e1 : |θ| * (z₀ - ht o x) = θ * (ht o x - z₀) := by
        rw [hqθ]
        ring
      have e2 : ∀ j, |θ| * (z + k - ht j y) = |θ| * k + θ * (ht j y - z) := fun j ↦ by
        rw [hqθ]
        ring
      simp only [e1, e2]
  · have hq : 0 < |θ| := abs_pos.2 hθ
    have hqθ : |θ| = θ := abs_of_pos hpos
    have h1 := tsum_active_le hq places (ht o x - z₀) (fun j ↦ ht j y + k - z)
      (fun u ↦ |G ((up ^ (-u)) y) - above (ht o) z₀ ((up ^ (-u)) x)|) (fun u ↦ hv (-u)) (by
        intro u hu hj
        have e1 : above (ht o) z₀ ((up ^ (-u)) x) = 0 := above_eq_zero (by
          rw [height_cast hh]
          push_cast
          linarith)
        have e2 : G ((up ^ (-u)) y) = 0 := hG.zero _ fun j hj' ↦ by
          have h2 : ht j y + k - z < 2 * (u : ℝ) := hj j hj'
          rw [height_cast hh]
          push_cast
          linarith
        show |G ((up ^ (-u)) y) - above (ht o) z₀ ((up ^ (-u)) x)| = 0
        rw [e1, e2, sub_self, abs_zero])
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · rw [← (Equiv.neg ℤ).tsum_eq fun u : ℤ ↦ ENNReal.ofReal (Real.exp (-(2 * θ) * u) *
        |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|)]
      refine tsum_congr fun u ↦ ?_
      rw [hqθ, Equiv.neg_apply]
      congr 3
      push_cast
      ring
    · have e2 : ∀ j, |θ| * (ht j y + k - z) = |θ| * k + θ * (ht j y - z) := fun j ↦ by
        rw [hqθ]
        ring
      have e1 : |θ| * (ht o x - z₀) = θ * (ht o x - z₀) := by rw [hqθ]
      simp only [e1, e2]

/-! ### The sum over the starts and the rings -/

variable [Fintype I] {R : Rings Ω I} {μ : Ω → ℝ} {θ : ℝ}

theorem startMean_eq (hμ : ∀ x, 0 ≤ μ x) (h : Ω → ℤ) (f : Ω → ℝ) :
    startMean μ h f = ∑' x, if h x = 0 ∨ h x = 1 then
      ENNReal.ofReal (μ x) * ENNReal.ofReal (f x) else 0 := by
  refine tsum_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (hμ x)]

/-- A sum over starts and rings of a function of the start. -/
theorem tsum_starts (hR : R.Nonneg) (hμ : ∀ x, 0 ≤ μ x) {t : ℝ} (ht0 : 0 ≤ t) (h : Ω → ℤ)
    (f : Ω → ℝ) : ∑' l : List I, ∑' x, (if h x = 0 ∨ h x = 1 then
      ENNReal.ofReal (μ x * R.weight t l) * ENNReal.ofReal (f x) else 0) = startMean μ h f := by
  rw [startMean_eq hμ, ENNReal.tsum_comm]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : h x = 0 ∨ h x = 1
  · simp only [if_pos hx]
    have h1 := (R.hasSum_weight t).mul_left (μ x)
    rw [mul_one] at h1
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
      (fun l ↦ mul_nonneg (hμ x) (Rings.weight_nonneg hR ht0 l)) h1.summable, h1.tsum_eq]
  · simp only [if_neg hx, tsum_zero]

theorem pathMean_eq (hR : R.Nonneg) (hμ : ∀ x, 0 ≤ μ x) {t : ℝ} (ht0 : 0 ≤ t) (h : Ω → ℤ)
    (φ : Ω → Ω → ℝ) : pathMean R μ h t φ = ∑' l : List I, ∑' x, if h x = 0 ∨ h x = 1 then
      ENNReal.ofReal (μ x * R.weight t l) * ENNReal.ofReal (φ x (R.run x l)) else 0 := by
  refine tsum_congr fun l ↦ tsum_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (hμ x) (Rings.weight_nonneg hR ht0 l))]

/-- The cost is a sum over the starts, the rings and the lifts. -/
theorem cost_le (hR : R.Nonneg) (hμ : ∀ x, 0 ≤ μ x) {o : J} (hL : Lifts R μ ht up θ) {t : ℝ}
    (ht0 : 0 ≤ t) {G α : Ω → ℝ} (hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1) (hα : ∀ x, α x = 0 ∨ α x = 1)
    (B : Ω → Ω → ℝ≥0∞)
    (hB : ∀ x y, ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(2 * θ) * u) *
      |G ((up ^ u) y) - α ((up ^ u) x)|) ≤ B x y) :
    cost R μ α t G ≤ ∑' l : List I, ∑' x, if ht o x = 0 ∨ ht o x = 1 then
      ENNReal.ofReal (μ x * R.weight t l) * B x (R.run x l) else 0 := by
  have h1 : cost R μ α t G = ∑' l : List I, ∑' x,
      ENNReal.ofReal (μ x * R.weight t l * |G (R.run x l) - α x|) := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x ↦ ?_
    have s1 := ((Rings.tame_of_bounded (R := R) fun y ↦
      abs_le_one_of_mem (abs_sub_mem (hG y) (hα x))).summable t x).hasSum.mul_left (μ x)
    have e : μ x * R.semi t (fun y ↦ |G y - α x|) x =
        ∑' l : List I, μ x * (R.weight t l * |G (R.run x l) - α x|) := s1.tsum_eq.symm
    rw [e, ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (hμ x)
      (mul_nonneg (Rings.weight_nonneg hR ht0 l) (abs_nonneg _))) s1.summable]
    exact tsum_congr fun l ↦ by rw [mul_assoc]
  rw [h1]
  refine ENNReal.tsum_le_tsum fun l ↦ ?_
  rw [tsum_unfold (hL.height o) fun x ↦
    ENNReal.ofReal (μ x * R.weight t l * |G (R.run x l) - α x|)]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  by_cases hx : ht o x = 0 ∨ ht o x = 1
  · simp only [if_pos hx]
    have e : ∀ u : ℤ, ENNReal.ofReal (μ ((up ^ u) x) * R.weight t l *
        |G (R.run ((up ^ u) x) l) - α ((up ^ u) x)|) =
        ENNReal.ofReal (μ x * R.weight t l) * ENNReal.ofReal (Real.exp (-(2 * θ) * u) *
          |G ((up ^ u) (R.run x l)) - α ((up ^ u) x)|) := by
      intro u
      rw [← ENNReal.ofReal_mul (mul_nonneg (hμ x) (Rings.weight_nonneg hR ht0 l)),
        factor_zpow hL.weight u x, run_zpow hL.move u l x]
      congr 1
      ring
    rw [tsum_congr e, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hB x (R.run x l))
  · simp only [if_neg hx, le_refl]

/-- **Weights that do not change when all heights are raised.** -/
theorem costFlat (hR : R.Nonneg) (hμ : ∀ x, 0 ≤ μ x) (hL : Lifts R μ ht up 0) (o : J) :
    CostFlat R μ ht o := by
  intro places z z₀ k G osc hk hG hosc0 hosc t ht0
  have hB : ∀ x y, ∑' u : ℤ, ENNReal.ofReal (Real.exp (-(2 * 0) * u) *
      |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|) ≤
      ENNReal.ofReal (1 + k) * ENNReal.ofReal 1 +
        ENNReal.ofReal |(ht o y : ℝ) - ht o x - (z - z₀)| + ENNReal.ofReal (osc y) := by
    intro x y
    have h1 : ∀ u : ℤ, ENNReal.ofReal (Real.exp (-(2 * 0) * u) *
        |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)|) =
        ENNReal.ofReal |G ((up ^ u) y) - above (ht o) z₀ ((up ^ u) x)| := fun u ↦ by
      rw [mul_zero, neg_zero, zero_mul, Real.exp_zero, one_mul]
    have h2 := count_flat hL.height (z₀ := z₀) (m := |(ht o y : ℝ) - ht o x - (z - z₀)| + osc y)
      hG hk (add_nonneg (abs_nonneg _) (hosc0 y)) o x y (by
        intro j hj
        have e : (ht j y : ℝ) - z - (ht o x - z₀) =
            ((ht o y : ℝ) - ht o x - (z - z₀)) + (ht j y - ht o y) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (hosc y j hj)))
    rw [tsum_congr h1]
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add (by linarith) (abs_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (by linarith) (abs_nonneg _)) (hosc0 y), ← add_assoc]
  refine (cost_le (o := o) hR hμ hL ht0 hG.bounds (above_mem (ht o) z₀) _ hB).trans (le_of_eq ?_)
  rw [pathMean_eq hR hμ ht0, pathMean_eq hR hμ ht0, ← tsum_starts hR hμ ht0 (ht o) fun _ ↦ 1,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun l ↦ ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : ht o x = 0 ∨ ht o x = 1
  · simp only [if_pos hx]
    ring
  · simp only [if_neg hx, mul_zero, add_zero]

/-- **Weights with a factor `exp (-θ * height)`.** -/
theorem costTilted (hR : R.Nonneg) (hμ : ∀ x, 0 ≤ μ x) (hL : Lifts R μ ht up θ) (hθ : θ ≠ 0)
    (o : J) : CostTilted R μ ht o θ := by
  intro places z z₀ k G hG t ht0
  refine (cost_le (o := o) hR hμ hL ht0 hG.bounds (above_mem (ht o) z₀) _
    fun x y ↦ count_tilted hL.height hG hθ o x y).trans (le_of_eq ?_)
  have h1 : ∀ j, pathMean R μ (ht o) t (fun _ y ↦ Real.exp (θ * (ht j y - z))) =
      ∑' l : List I, ∑' x, if ht o x = 0 ∨ ht o x = 1 then ENNReal.ofReal (μ x * R.weight t l) *
        ENNReal.ofReal (Real.exp (θ * (ht j (R.run x l) - z))) else 0 := fun j ↦
    pathMean_eq hR hμ ht0 (ht o) fun _ y ↦ Real.exp (θ * (ht j y - z))
  rw [sum_congr rfl fun j _ ↦ h1 j,
    ← tsum_starts hR hμ ht0 (ht o) fun x ↦ Real.exp (θ * (ht o x - z₀)), sum_tsum_comm,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [sum_tsum_comm, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : ht o x = 0 ∨ ht o x = 1
  · simp only [if_pos hx]
    rw [← mul_sum]
    ring
  · simp only [if_neg hx, sum_const_zero, mul_zero, add_zero]

end FiniteRangeExclusion.Growth.Energy
