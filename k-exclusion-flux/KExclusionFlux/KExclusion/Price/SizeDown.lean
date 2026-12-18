/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Noise
public import KExclusionFlux.Growth.Rings.Tails
public import KExclusionFlux.KExclusion.Price.Nearly
public import KExclusionFlux.KExclusion.Price.RoughRows
public import KExclusionFlux.KExclusion.Rough
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# If the rows are rough, the excess is hardly smaller than the square root of the time

Let the rows of K-exclusion be rough (`RoughRows K p`), and let `lo < hi` be any two numbers.  Then
for every `ε` with `0 < ε ≤ 1` and every large `n` there is a direction in the middle half of
`[lo, hi]` for which the mean square of the excess after the time `n` is at least `n ^ (1 - ε)`
(`HeightsArePrices.exists_size_ge_of_le_one`).  `HeightsArePrices.exists_size_ge` is the form that
`Cone` asks for.

*Proof.*  Start with the straight heights of the slope `p` and wait for a time `T`.  Take the row at
this time as a new start and wait for another time `n`.  Let `z` be a place.  The height at `x` is
now at most the old height at `z`, plus `p * (x - z)`, plus `w * n`, plus the excess of the best way
from `z` to `x`.  So the difference `Δ x` of the two sides without the excess is at most the excess.
The time `T` can be chosen as late as one likes and such that the mean of `Δ x` is at least `-1`
(`exists_late`).  So the mean of `|Δ x|` is at most twice the mean of the positive part of the
excess plus one.  This holds for `x = 0` and for `x = l`.  But `Δ l - Δ 0` is the difference of the
new heights at `l` and at `0`, minus `p * l`.  Its mean square is at least `l ^ (1 - ε)`, as the
rows are rough, and the mean of its fourth power is at most a constant times `l ^ 2`.  So the mean
of its absolute value is at least about `l ^ (1 / 2 - 2 * ε)`.  Now let `l` be a small multiple of
`n`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

open Growth Growth.Rings

/-! ### Means of combinations -/

theorem semi_le_combination {Ω I : Type*} [Fintype I] {R : Rings Ω I} (hR : R.Nonneg) {t : ℝ}
    (ht : 0 ≤ t) {F F₁ F₂ F₃ : Ω → ℝ} (hF : R.Tame F) (h₁ : R.Tame F₁) (h₂ : R.Tame F₂)
    (h₃ : R.Tame F₃) {x : Ω} (a b c d : ℝ) (h : ∀ l : List I, F (R.run x l) ≤
      a * F₁ (R.run x l) + b * F₂ (R.run x l) + c * F₃ (R.run x l) + d) :
    R.semi t F x ≤ a * R.semi t F₁ x + b * R.semi t F₂ x + c * R.semi t F₃ x + d := by
  have k₁ := (h₁.summable t x).hasSum.mul_left a
  have k₂ := (h₂.summable t x).hasSum.mul_left b
  have k₃ := (h₃.summable t x).hasSum.mul_left c
  have k₄ := (R.hasSum_weight t).mul_right d
  rw [one_mul] at k₄
  refine hasSum_le (fun l ↦ ?_) (hF.summable t x).hasSum (((k₁.add k₂).add k₃).add k₄)
  have h5 := mul_le_mul_of_nonneg_left (h l) (weight_nonneg hR ht l)
  have h6 : R.weight t l * (a * F₁ (R.run x l) + b * F₂ (R.run x l) + c * F₃ (R.run x l) + d) =
      a * (R.weight t l * F₁ (R.run x l)) + b * (R.weight t l * F₂ (R.run x l)) +
        c * (R.weight t l * F₃ (R.run x l)) + R.weight t l * d := by ring
  rw [h6] at h5
  exact h5

theorem tame_abs {Ω I : Type*} {R : Rings Ω I} {f : Ω → ℝ} (hf : R.Tame f) :
    R.Tame fun y ↦ |f y| :=
  tame_of_abs_le (tame_abs_pow hf 1) fun y ↦ by rw [pow_one, abs_abs]

theorem tame_pos {Ω I : Type*} {R : Rings Ω I} {f : Ω → ℝ} (hf : R.Tame f) :
    R.Tame fun y ↦ max (f y) 0 :=
  tame_of_abs_le (tame_abs hf) fun y ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)

variable {K p : ℝ} {g : ℤ → ℝ} {s : Finset ℤ}

/-! ### A late time -/

/-- There are arbitrarily late times after which the mean height rises by nearly `n * speed K p` in
the next `n` units of time. -/
theorem exists_late (hp : 0 ≤ p) (hpK : p ≤ K) (n T₀ : ℕ) : ∃ T : ℕ, T₀ ≤ T ∧
    n * speed K p - 1 ≤ lineMean K ((T + n : ℕ) : ℝ) p - lineMean K (T : ℝ) p := by
  by_contra h
  have h1 : ∀ T : ℕ, T₀ ≤ T →
      lineMean K ((T + n : ℕ) : ℝ) p - lineMean K (T : ℝ) p < n * speed K p - 1 :=
    fun T hT ↦ not_le.1 fun h2 ↦ h ⟨T, hT, h2⟩
  have h2 : ∀ j : ℕ, lineMean K ((T₀ + j * n : ℕ) : ℝ) p ≤
      lineMean K (T₀ : ℝ) p + j * (n * speed K p - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 := h1 (T₀ + j * n) (Nat.le_add_right _ _)
      have h4 : T₀ + (j + 1) * n = T₀ + j * n + n := by ring
      have h5 : ((j + 1 : ℕ) : ℝ) = j + 1 := Nat.cast_succ j
      rw [h4, h5]
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (lineMean K (T₀ : ℝ) p)
  have h3 := mul_speed_le hp hpK (Nat.cast_nonneg (α := ℝ) (T₀ + j * n))
  have h4 := h2 j
  have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) T₀) (speed_nonneg hp hpK)
  have h6 : ((T₀ + j * n : ℕ) : ℝ) = T₀ + j * n := by rw [Nat.cast_add, Nat.cast_mul]
  rw [h6] at h3 h4
  linarith

/-! ### The row at a late time as a new start -/

theorem le_steep_add (hg : Admissible K g) (z : ℤ) : g ≤ fun y ↦ steep K z y + g z := by
  intro y
  change g y ≤ steep K z y + g z
  rcases le_total y z with h | h
  · have h1 : g y ≤ g z := hg.up h
    have h2 : 0 ≤ steep K z y := le_max_right _ _
    linarith
  · have h1 : K * (z : ℝ) - g z ≤ K * (y : ℝ) - g y := hg.room h
    have h2 : K * ((y : ℝ) - z) ≤ steep K z y := le_max_left _ _
    linarith

/-- The part of the height at `x` above `g z + c` is largest for the steepest start from `z`. -/
theorem semi_pos_le (hg : Admissible K g) {t : ℝ} (ht : 0 ≤ t) (z x : ℤ) (c : ℝ) :
    (box K s).semi t (fun h ↦ max (h x - (g z + c)) 0) g ≤
      (box K s).semi t (fun h ↦ max (h x - c) 0) (steep K z) := by
  have h1 := semi_mono (R := box K s) (box_nonneg K s) (fun _ _ _ h ↦ ringAt_mono h) ht
    (tame_pos (tame_sub_const (tame_height K s x) (g z + c)))
    (fun _ _ h ↦ max_le_max (sub_le_sub_right (h x) _) le_rfl) (le_steep_add hg z)
  have h2 := semi_comm (R := box K s) (σ := fun h y ↦ h y + g z)
    (fun i h ↦ ringAt_add_const K i h (g z)) t (fun h ↦ max (h x - (g z + c)) 0) (steep K z)
  have h3 : (fun h : ℤ → ℝ ↦ max (h x + g z - (g z + c)) 0) = fun h ↦ max (h x - c) 0 := by
    funext h
    have e : h x + g z - (g z + c) = h x - c := by ring
    rw [e]
  exact h1.trans (h2.trans (congrArg (fun F ↦ (box K s).semi t F (steep K z)) h3)).le

/-- The mean of the distance of the height at `x` from `g z + c`. -/
theorem semi_abs_sub_le (hg : Admissible K g) {t : ℝ} (ht : 0 ≤ t) (z x : ℤ) (c : ℝ) :
    (box K s).semi t (fun h ↦ |h x - (g z + c)|) g ≤
      2 * (box K s).semi t (fun h ↦ max (h x - c) 0) (steep K z) - meanHeight K s t x g +
        (g z + c) := by
  have h1 := semi_le_combination (R := box K s) (box_nonneg K s) ht (x := g)
    (tame_abs (tame_sub_const (tame_height K s x) (g z + c)))
    (tame_pos (tame_sub_const (tame_height K s x) (g z + c))) (tame_height K s x) (tame_const 0)
    2 (-1) 0 (g z + c) fun l ↦ by
      rcases le_total 0 ((box K s).run g l x - (g z + c)) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]
        linarith
      · rw [abs_of_nonpos h, max_eq_right h]
        linarith
  have h2 := semi_pos_le (s := s) hg ht z x c
  have h3 : (box K s).semi t (fun h ↦ h x) g = meanHeight K s t x g := rfl
  rw [h3] at h1
  linarith

/-- **The row at the time `T` as a new start.** -/
theorem semi_abs_diff_le (hp : 0 ≤ p) (hpK : p ≤ K) {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S) (z l : ℤ)
    (w : ℝ) : (box K s).semi (T + S) (fun h ↦ |h l - h 0 - p * l|) (line p) ≤
      2 * (box K s).semi S (fun h ↦ max (h 0 - (p * (((0 : ℤ) : ℝ) - z) + w)) 0) (steep K z) +
        2 * (box K s).semi S (fun h ↦ max (h l - (p * ((l : ℝ) - z) + w)) 0) (steep K z) -
          meanHeight K s (T + S) 0 (line p) - meanHeight K s (T + S) l (line p) +
            2 * meanHeight K s T z (line p) + (p * (((0 : ℤ) : ℝ) - z) + w) +
              (p * ((l : ℝ) - z) + w) := by
  have hK : 0 ≤ K := hp.trans hpK
  have hY : (box K s).Tame fun h : ℤ → ℝ ↦ |h l - h 0 - p * l| :=
    tame_abs (tame_sub_const (tame_sub (tame_height K s l) (tame_height K s 0)) (p * l))
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = p * (((0 : ℤ) : ℝ) - z) + w := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = p * ((l : ℝ) - z) + w := ⟨_, rfl⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P₀, P₀ = (box K s).semi S (fun h ↦ max (h 0 - c₀) 0) (steep K z) :=
    ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁, P₁ = (box K s).semi S (fun h ↦ max (h l - c₁) 0) (steep K z) :=
    ⟨_, rfl⟩
  have hc : c₁ - c₀ = p * l := by
    rw [hc₀, hc₁, Int.cast_zero]
    ring
  rw [← hc₀, ← hc₁, ← hP₀, ← hP₁, semi_add hY T S]
  have e : ∀ x : ℤ, meanHeight K s (T + S) x (line p) =
      (box K s).semi T (meanHeight K s S x) (line p) := fun x ↦
    congrFun (semi_add (tame_height K s x) T S) (line p)
  rw [e, e]
  -- the second step, for any row
  have h1 : ∀ g, Admissible K g → (box K s).semi S (fun h ↦ |h l - h 0 - p * l|) g ≤
      -1 * meanHeight K s S 0 g + -1 * meanHeight K s S l g + 2 * g z +
        (2 * P₀ + 2 * P₁ + c₀ + c₁) := by
    intro g hg
    have h2 := semi_le_combination (R := box K s) (box_nonneg K s) hS (x := g) hY
      (tame_abs (tame_sub_const (tame_height K s l) (g z + c₁)))
      (tame_abs (tame_sub_const (tame_height K s 0) (g z + c₀))) (tame_const 0) 1 1 0 0
      fun k ↦ by
        have h3 := abs_sub ((box K s).run g k l - (g z + c₁)) ((box K s).run g k 0 - (g z + c₀))
        have h4 : (box K s).run g k l - (g z + c₁) - ((box K s).run g k 0 - (g z + c₀)) =
            (box K s).run g k l - (box K s).run g k 0 - p * l := by
          rw [← hc]
          ring
        rw [h4] at h3
        linarith
    have h3 := semi_abs_sub_le (s := s) hg hS z l c₁
    have h4 := semi_abs_sub_le (s := s) hg hS z 0 c₀
    rw [← hP₁] at h3
    rw [← hP₀] at h4
    linarith
  have h2 := semi_le_combination (R := box K s) (box_nonneg K s) hT (x := line p) (hY.semi S)
    ((tame_height K s 0).semi S) ((tame_height K s l).semi S) (tame_height K s z) (-1) (-1) 2
    (2 * P₀ + 2 * P₁ + c₀ + c₁) fun k ↦ h1 _ ((admissible_line hp hpK).run_box hK k)
  have h3 : ∀ x : ℤ, (box K s).semi T ((box K s).semi S fun h ↦ h x) (line p) =
      (box K s).semi T (meanHeight K s S x) (line p) := fun _ ↦ rfl
  have h4 : (box K s).semi T (fun h ↦ h z) (line p) = meanHeight K s T z (line p) := rfl
  rw [h3, h3, h4] at h2
  linarith

/-! ### Large boxes -/

theorem HeightsArePrices.tendsto_pos (H : HeightsArePrices K p) (hp : 0 ≤ p) (hpK : p ≤ K)
    (n : ℕ) (z x : ℤ) (w : ℝ) : Tendsto (fun m : ℕ ↦ (box K (wide m)).semi n
      (fun h ↦ max (h x - (p * ((x : ℝ) - z) + w * n)) 0) (steep K z)) atTop
        (𝓝 (∫ ω, max (excess (K - p) p w ω 0 n z x) 0 ∂blockLaw)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = p * ((x : ℝ) - z) + w * n := ⟨_, rfl⟩
  have h1 := H (steep K z) (admissible_steep (hp.trans hpK) z) n x (fun r ↦ max (r - c) 0)
    ((continuous_id.sub continuous_const).max continuous_const) ⟨1, |c| + 1, fun r ↦ by
      have h2 : |max (r - c) 0| ≤ |r| + |c| := by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (add_nonneg (abs_nonneg r) (abs_nonneg c))
        have h3 := le_abs_self r
        have h4 := neg_abs_le c
        linarith
      have h3 : |r| + 1 ≤ Real.exp (1 * |r|) := by
        rw [one_mul]
        exact Real.add_one_le_exp _
      have h4 := mul_le_mul_of_nonneg_left h3 (add_nonneg (abs_nonneg c) zero_le_one)
      have h5 := mul_nonneg (abs_nonneg c) (abs_nonneg r)
      linarith⟩
  have h2 : ∫ ω, max (heightAt K p (steep K z) ω n x - c) 0 ∂blockLaw =
      ∫ ω, max (excess (K - p) p w ω 0 n z x) 0 ∂blockLaw := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change max (heightAt K p (steep K z) ω n x - c) 0 = max (excess (K - p) p w ω 0 n z x) 0
    unfold excess
    rw [heightAt_steep hp hpK, hc, add_sub_add_left_eq_sub]
  rw [← hc, ← h2]
  exact h1

/-- **Rough rows need an excess.**  For every `a > 0` the roughness at the distance `l` is at most
`a` times the means of the positive parts of two excesses, plus a term from the fourth moment. -/
theorem HeightsArePrices.rough_le {K : ℕ} (H : HeightsArePrices K p) (hr : RoughRows K p)
    (hp : 0 ≤ p) (hpK : p ≤ K) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l : ℕ in atTop,
      ∀ (n : ℕ) (z : ℤ) (a : ℝ), 0 < a → (l : ℝ) ^ (1 - ε) ≤
        a * (2 * ∫ ω, max (excess (K - p) p (speed K p) ω 0 n z 0) 0 ∂blockLaw +
          2 * ∫ ω, max (excess (K - p) p (speed K p) ω 0 n z l) 0 ∂blockLaw + 2) +
            C * (l : ℝ) ^ 2 / a ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_eventually_rough K
  refine ⟨C, hC, ?_⟩
  filter_upwards [hr ε hε, eventually_ge_atTop 1] with l hl hl1 n z a ha
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hl
  obtain ⟨T, hTT, hT1⟩ := exists_late hp hpK n T₀
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hTN := hT₀ (T + n) (hTT.trans (Nat.le_add_right T n))
  rw [Nat.cast_add] at hT1 hTN
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTn : (0 : ℝ) ≤ T + n := add_nonneg hT hn0
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, Q₀ = ∫ ω, max (excess (K - p) p (speed K p) ω 0 n z 0) 0 ∂blockLaw :=
    ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = ∫ ω, max (excess (K - p) p (speed K p) ω 0 n z l) 0 ∂blockLaw :=
    ⟨_, rfl⟩
  have k₀ := H.tendsto_pos hp hpK n z 0 (speed K p)
  have k₁ := H.tendsto_pos hp hpK n z l (speed K p)
  have k₂ := tendsto_line hp hpK hTn 0
  have k₃ := tendsto_line hp hpK hTn l
  have k₄ := tendsto_line hp hpK hT z
  rw [← hQ₀] at k₀
  rw [← hQ₁] at k₁
  rw [← hQ₀, ← hQ₁]
  have k₅ := ((((((((k₀.const_mul 2).add (k₁.const_mul 2)).sub k₂).sub k₃).add
    (k₄.const_mul 2)).add_const (p * (((0 : ℤ) : ℝ) - z) + speed K p * n)).add_const
      (p * (((l : ℤ) : ℝ) - z) + speed K p * n)).const_mul a).add_const (C * (l : ℝ) ^ 2 / a ^ 2)
  have h2 := ge_of_tendsto k₅ (b := (l : ℝ) ^ (1 - ε)) ?_
  · refine h2.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ ha.le) _)
    rw [Int.cast_zero]
    linarith
  · filter_upwards [hTN, h1 p hp hpK (T + n) l] with m hm hm'
    have h3 := semi_abs_diff_le (s := wide m) hp hpK hT hn0 z l (speed K p * n)
    have h4 := (hm' (T + n) ⟨hTn, le_rfl⟩ 0 (by rw [abs_zero]; exact Nat.cast_nonneg l) l hl1
      le_rfl).2
    simp only [zero_add] at h4
    have ht : (box (K : ℝ) (wide m)).Tame fun h : ℤ → ℝ ↦ h l - h 0 - p * ((l : ℤ) : ℝ) :=
      tame_sub_const (tame_sub (tame_height K (wide m) l) (tame_height K (wide m) 0)) _
    have h5 := semi_le_combination (R := box (K : ℝ) (wide m)) (box_nonneg K (wide m)) hTn
      (x := line p) (F := fun h : ℤ → ℝ ↦ (h l - h 0 - p * ((l : ℤ) : ℝ)) ^ 2)
      (tame_of_abs_le (tame_abs_pow ht 2) fun h ↦ by rw [abs_pow]) (tame_abs ht)
      (tame_abs_pow ht 4) (tame_const 0) a (1 / a ^ 2) 0 0 fun k ↦ by
        obtain ⟨y, hy⟩ : ∃ y, y = (box (K : ℝ) (wide m)).run (line p) k l -
          (box (K : ℝ) (wide m)).run (line p) k 0 - p * ((l : ℤ) : ℝ) := ⟨_, rfl⟩
        rw [← hy, mul_zero, add_zero, add_zero, ← sq_abs y]
        have ha2 : 0 < a ^ 2 := pow_pos ha 2
        rcases le_total |y| a with h | h
        · have h6 := mul_le_mul_of_nonneg_right h (abs_nonneg y)
          have h7 : 0 ≤ 1 / a ^ 2 * |y| ^ 4 :=
            mul_nonneg (one_div_nonneg.2 ha2.le) (pow_nonneg (abs_nonneg y) 4)
          rw [sq]
          linarith
        · have h6 : |y| ^ 2 ≤ 1 / a ^ 2 * |y| ^ 4 := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ ha2]
            have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h 2) (sq_nonneg |y|)
            have h8 : |y| ^ 2 * |y| ^ 2 = |y| ^ 4 := by rw [← pow_add]
            rwa [h8] at h7
          have h7 := mul_nonneg ha.le (abs_nonneg y)
          linarith
    have h6 := mul_le_mul_of_nonneg_left h3 ha.le
    have h7 := mul_le_mul_of_nonneg_left h4 (one_div_nonneg.2 (pow_pos ha 2).le)
    have h8 : 1 / a ^ 2 * (C * (l : ℝ) ^ 2) = C * (l : ℝ) ^ 2 / a ^ 2 := one_div_mul_eq_div _ _
    rw [h8] at h7
    refine hm.trans (h5.trans ?_)
    rw [zero_mul, add_zero, add_zero]
    exact add_le_add h6 h7

/-! ### The size from below -/

/-- All places are alike. -/
theorem integral_sq_excess_shift (a b w : ℝ) (n : ℕ) (x y u : ℤ) :
    ∫ ω, excess a b w ω 0 n (x + u) (y + u) ^ 2 ∂blockLaw =
      ∫ ω, excess a b w ω 0 n x y ^ 2 ∂blockLaw := by
  have hm : Measurable (shift u 0) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1 + u, e.2 + 0)
  have h1 := integral_map (μ := blockLaw) hm.aemeasurable
    (((measurable_price a b Set.univ 0 n x y).sub_const (w * n)).pow_const 2).aestronglyMeasurable
  rw [map_shift] at h1
  refine Eq.trans ?_ h1.symm
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change (price a b Set.univ ω 0 n (x + u) (y + u) - w * n) ^ 2 =
    (price a b Set.univ (shift u 0 ω) 0 n x y - w * n) ^ 2
  rw [show price a b Set.univ (shift u 0 ω) 0 n x y = price a b Set.univ ω 0 n (x + u) (y + u) from
    price_shift a b Set.univ ω u 0 0 n x y]

theorem integral_pos_excess_le (hp : 0 ≤ p) (hpK : p ≤ K) (w : ℝ) (n : ℕ) (x y : ℤ) {b : ℝ}
    (hb : 0 < b) (h : ∫ ω, excess (K - p) p w ω 0 n x y ^ 2 ∂blockLaw ≤ b ^ 2) :
    ∫ ω, max (excess (K - p) p w ω 0 n x y) 0 ∂blockLaw ≤ b := by
  have hi : Integrable (fun ω ↦ excess (K - p) p w ω 0 n x y ^ 2) blockLaw := by
    refine (integrable_abs_price_sub_pow hp hpK n x y (w * n) 2).congr (ae_of_all _ fun ω ↦ ?_)
    change |price (K - p) p Set.univ ω 0 n x y - w * n| ^ 2 = excess (K - p) p w ω 0 n x y ^ 2
    rw [sq_abs]
    rfl
  have h1 : ∫ ω, max (excess (K - p) p w ω 0 n x y) 0 ∂blockLaw ≤
      ∫ ω, (b / 2 + excess (K - p) p w ω 0 n x y ^ 2 / (2 * b)) ∂blockLaw := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _)
      ((integrable_const _).add (hi.div_const _)) (ae_of_all _ fun ω ↦ ?_)
    change max (excess (K - p) p w ω 0 n x y) 0 ≤
      b / 2 + excess (K - p) p w ω 0 n x y ^ 2 / (2 * b)
    have h2 : 0 ≤ excess (K - p) p w ω 0 n x y ^ 2 / (2 * b) :=
      div_nonneg (sq_nonneg _) (by linarith)
    refine max_le ?_ (by linarith)
    have h3 : excess (K - p) p w ω 0 n x y - b / 2 ≤
        excess (K - p) p w ω 0 n x y ^ 2 / (2 * b) := by
      rw [le_div_iff₀ (by linarith)]
      have h4 := sq_nonneg (excess (K - p) p w ω 0 n x y - b)
      linarith
    linarith
  rw [integral_add (integrable_const _) (hi.div_const _), integral_const, probReal_univ, one_smul,
    integral_div] at h1
  have h2 : (∫ ω, excess (K - p) p w ω 0 n x y ^ 2 ∂blockLaw) / (2 * b) ≤ b / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **The size of the excess from below,** for an exponent up to one. -/
theorem HeightsArePrices.exists_size_ge_of_le_one {K : ℕ} (H : HeightsArePrices K p)
    (hr : RoughRows K p) (hp : 0 ≤ p) (hpK : p ≤ K) {lo hi : ℝ} (hlt : lo < hi) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ n : ℕ in atTop, ∃ y : ℤ, 1 ≤ n ∧ Inner lo hi (y / n) ∧
      (n : ℝ) ^ (1 - ε) ≤ ∫ ω, excess (K - p) p (speed K p) ω 0 n 0 y ^ 2 ∂blockLaw := by
  obtain ⟨C, hC, h1⟩ := H.rough_le hr hp hpK (ε := ε / 6) (by linarith)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = hi - lo := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact sub_pos.2 hlt
  obtain ⟨V, hV⟩ : ∃ V, V = (lo + hi) / 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * C + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  -- the two exponents, and the constant that the time has to beat
  obtain ⟨α, hα⟩ : ∃ α, α = 1 / 2 - ε / 4 := ⟨_, rfl⟩
  have hα0 : 0 < α := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (δ / 16) ^ α := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact Real.rpow_pos_of_pos (by linarith) α
  have hfl : Tendsto (fun n : ℕ ↦ ⌊δ / 8 * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by linarith))
  have hbig : ∀ᶠ n : ℕ in atTop, 12 * A / c < (n : ℝ) ^ (ε / 4) :=
    ((tendsto_rpow_atTop (by linarith : 0 < ε / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop _
  filter_upwards [hfl.eventually h1, hbig, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (16 / δ)] with n h2 h3 hn hn16
  obtain ⟨l, hl⟩ : ∃ l, l = ⌊δ / 8 * (n : ℝ)⌋₊ := ⟨_, rfl⟩
  rw [← hl] at h2
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have hδn : 16 ≤ δ * n := by
    rw [div_le_iff₀ hδ0] at hn16
    linarith
  have hl1 : (l : ℝ) ≤ δ / 8 * n := by
    rw [hl]
    exact Nat.floor_le (mul_nonneg (by linarith) hn0.le)
  have hl2 : δ / 16 * n ≤ l := by
    have h4 : δ / 8 * n < l + 1 := by
      rw [hl]
      exact Nat.lt_floor_add_one _
    linarith
  have hl0 : (0 : ℝ) < l := (mul_pos (by linarith) hn0).trans_le hl2
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = ⌊V * n⌋ := ⟨_, rfl⟩
  have hz1 : (z : ℝ) ≤ V * n := by
    rw [hz]
    exact Int.floor_le _
  have hz2 : V * n < z + 1 := by
    rw [hz]
    exact Int.lt_floor_add_one _
  -- both directions lie in the middle half
  have hin : ∀ y : ℤ, |(y : ℝ) - V * n| ≤ δ / 4 * n → Inner lo hi (y / n) := by
    intro y hy
    have h4 : (y : ℝ) / n - (lo + hi) / 2 = ((y : ℝ) - V * n) / n := by
      rw [sub_div, mul_div_cancel_right₀ _ hn0.ne', hV]
    unfold Inner
    rw [h4, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, ← hδ]
    exact hy
  have hin0 : Inner lo hi (z / n) := hin z (abs_le.2 ⟨by linarith, by linarith⟩)
  have hin1 : Inner lo hi (((z + l : ℤ) : ℝ) / n) := hin (z + l) (by
    rw [Int.cast_add, Int.cast_natCast]
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  by_contra hno
  have hno' : ∀ y : ℤ, Inner lo hi (y / n) →
      ∫ ω, excess (K - p) p (speed K p) ω 0 n 0 y ^ 2 ∂blockLaw < (n : ℝ) ^ (1 - ε) :=
    fun y hy ↦ not_le.1 fun h4 ↦ hno ⟨y, hn, hy, h4⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (n : ℝ) ^ (1 / 2 - ε / 2) := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb]
    exact Real.one_le_rpow hn1 (by linarith)
  have hb2 : b ^ 2 = (n : ℝ) ^ (1 - ε) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  have k₀ : ∫ ω, max (excess (K - p) p (speed K p) ω 0 n (-z) 0) 0 ∂blockLaw ≤ b := by
    refine integral_pos_excess_le hp hpK _ n _ _ (one_pos.trans_le hb1) ?_
    have h4 := integral_sq_excess_shift (K - p) p (speed K p) n 0 z (-z)
    rw [zero_add, add_neg_cancel] at h4
    rw [h4, hb2]
    exact (hno' z hin0).le
  have k₁ : ∫ ω, max (excess (K - p) p (speed K p) ω 0 n (-z) l) 0 ∂blockLaw ≤ b := by
    refine integral_pos_excess_le hp hpK _ n _ _ (one_pos.trans_le hb1) ?_
    have h4 := integral_sq_excess_shift (K - p) p (speed K p) n 0 (z + l) (-z)
    rw [zero_add, add_neg_cancel_comm] at h4
    rw [h4, hb2]
    exact (hno' (z + l) hin1).le
  -- the choice of `a`
  obtain ⟨t, ht⟩ : ∃ t, t = (l : ℝ) ^ (1 / 2 + ε / 12) := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    exact Real.rpow_pos_of_pos hl0 _
  obtain ⟨r, hr'⟩ : ∃ r, r = (l : ℝ) ^ α := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr']
    exact Real.rpow_pos_of_pos hl0 _
  have e₁ : (l : ℝ) ^ (1 - ε / 6) = t * r := by
    rw [ht, hr', ← Real.rpow_add hl0, hα]
    congr 1
    ring
  have e₂ : (l : ℝ) ^ 2 = t * r * t ^ 2 := by
    rw [← e₁, ht, ← Real.rpow_natCast ((l : ℝ) ^ (1 / 2 + ε / 12)) 2, ← Real.rpow_mul hl0.le,
      ← Real.rpow_add hl0, ← Real.rpow_natCast (l : ℝ) 2]
    congr 1
    push_cast
    ring
  have h4 := h2 n (-z) (A * t) (mul_pos hA0 ht0)
  rw [e₁, e₂] at h4
  have h5 : C * (t * r * t ^ 2) / (A * t) ^ 2 ≤ t * r / 2 := by
    rw [div_le_iff₀ (pow_pos (mul_pos hA0 ht0) 2)]
    have h6 : 2 * C ≤ A ^ 2 := by
      have h7 : A ≤ A ^ 2 := le_self_pow₀ hA1 (by norm_num)
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6
      (mul_nonneg (mul_nonneg ht0.le hr0.le) (sq_nonneg t))
    have h8 : t * r / 2 * (A * t) ^ 2 = A ^ 2 * (t * r * t ^ 2) / 2 := by ring
    rw [h8]
    linarith
  have h6 : r ≤ 12 * A * b := by
    have h7 : A * t * (2 * ∫ ω, max (excess (K - p) p (speed K p) ω 0 n (-z) 0) 0 ∂blockLaw +
        2 * ∫ ω, max (excess (K - p) p (speed K p) ω 0 n (-z) l) 0 ∂blockLaw + 2) ≤
          A * t * (6 * b) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hA0 ht0).le
    refine le_of_mul_le_mul_left ?_ ht0
    linarith
  -- the distance is a multiple of the time
  have h7 : c * (n : ℝ) ^ α ≤ r := by
    rw [hc, hr', ← Real.mul_rpow (by linarith) hn0.le]
    exact Real.rpow_le_rpow (mul_nonneg (by linarith) hn0.le) hl2 hα0.le
  have h8 : (n : ℝ) ^ α = (n : ℝ) ^ (ε / 4) * b := by
    rw [hb, ← Real.rpow_add hn0, hα]
    congr 1
    ring
  rw [div_lt_iff₀ hc0] at h3
  have h9 := mul_lt_mul_of_pos_right h3 (one_pos.trans_le hb1)
  rw [h8] at h7
  linarith

/-- **The size of the excess from below.** -/
theorem HeightsArePrices.exists_size_ge {K : ℕ} (H : HeightsArePrices K p) (hr : RoughRows K p)
    (hp : 0 ≤ p) (hpK : p ≤ K) {lo hi : ℝ} (hlt : lo < hi) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (y : ℤ), 1 ≤ m ∧ m ≤ n ∧ Inner lo hi (y / m) ∧
      (n : ℝ) ^ (1 - ε) ≤ ∫ ω, excess (K - p) p (speed K p) ω 0 m 0 y ^ 2 ∂blockLaw := by
  filter_upwards [H.exists_size_ge_of_le_one hr hp hpK hlt (ε := min ε 1) (lt_min hε one_pos)
    (min_le_right ε 1)] with n hn
  obtain ⟨y, h1, h2, h3⟩ := hn
  refine ⟨n, y, h1, le_rfl, h2, le_trans ?_ h3⟩
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 h1)
    (sub_le_sub_left (min_le_left ε 1) 1)

end KExclusionFlux.KExclusion.Price
