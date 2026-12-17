/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Many hyperplanes separate two pairs of points that are not on one line

A pair `(n, t)` of a vector `n` with `‖n‖ ≤ 1` and a number `t` stands for the hyperplane `{p | ⟪n,
p⟫ = t}`. Let `b, y` be two points at distance about `A * D`, let `z` have distance at least `h > 0`
from the line through `b` and `y`, and let `z'` have distance `D` from `z`. Then the set of `(n, t)`
that separate `b` from `y` and also `z` from `z'` has measure at least `c * h ^ 2 / D`
(`exists_measure_cuts_ge`). The constant `c` depends on `A` and on the space only.

This is the place of Lemma 3.3 in C. J. Bishop, *The traveling salesman theorem for Jordan curves*,
Adv. Math. 404 (2022), with another proof. A normal `n` is *good* if `⟪n, z⟫` lies well between `⟪n,
b⟫` and `⟪n, y⟫` and `⟪n, z⟫` is not close to `⟪n, z'⟫`. For a good normal the numbers `t` that
separate both pairs fill an interval of length about `h`. The good normals have measure at least `c
* h / D`, because a fixed ball is covered by about `D / h` translates of them (`exists_good_ge`):
given `n` in the ball, a shift along `y - b` puts `⟪n, z⟫` between the other two values. If then
`⟪n, z⟫` is close to `⟪n, z'⟫`, one more small shift along `z' - z` moves them apart.
-/

@[expose] public section

open Metric Set MeasureTheory

namespace LightRoadNetworks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normals `n` with `‖n‖ ≤ 1` for which `⟪n, a⟫` lies between `0` and `⟪n, v⟫`, with a margin
`m` on both sides, and `⟪n, g⟫` is not closer to `0` than `m`. -/
def good (a v g : E) (m : ℝ) : Set E :=
  {n | ‖n‖ ≤ 1 ∧ m ≤ inner ℝ n a ∧ inner ℝ n a + m ≤ inner ℝ n v ∧ m ≤ |inner ℝ n g|}

/-- The hyperplanes `(n, t)` with `‖n‖ ≤ 1` that separate `b` from `y` and `z` from `z'`. -/
def cuts (b y z z' : E) : Set (E × ℝ) :=
  {x | ‖x.1‖ ≤ 1 ∧ (inner ℝ x.1 b - x.2) * (inner ℝ x.1 y - x.2) < 0 ∧
    (inner ℝ x.1 z - x.2) * (inner ℝ x.1 z' - x.2) < 0}

/-- A shift of a normal along the line makes it good, perhaps after one more small shift along `g`.
Here `P` stands for `A * D` and `η` for `h / (200000 * P)`. -/
theorem exists_shift_mem_good {A D h l s ρ σ P η : ℝ} {e f g n : E} (hA : 1 ≤ A) (hD : 0 < D)
    (hh : 0 < h) (hP : P = A * D) (hη : η = h / (200000 * P)) (hhP : h ≤ 3 * P)
    (hl1 : P / 2 ≤ l) (hl2 : l ≤ 4 * P) (hs : |s| ≤ 3 * P) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : inner ℝ e f = 0) (hg : ‖g‖ = D) (hρ1 : 1 / 4 ≤ ρ) (hρ2 : ρ ≤ 3 / 4)
    (hq1 : l / 4 ≤ |ρ * l - s|) (hσ : σ = 1 ∨ σ = -1) (hσq : ρ * l - s = σ * |ρ * l - s|)
    (hn : n ∈ closedBall ((σ / 50) • f) (1 / 100)) :
    ∃ i : ℤ, |(i : ℝ) * η| ≤ 1 ∧ ∃ x : E, (x = 0 ∨ x = (h / (200000 * A * D ^ 2)) • g) ∧
      n + (((i : ℝ) * η) • e + x) ∈ good (s • e + h • f) (l • e) g (h / (400000 * A)) := by
  have hA0 : 0 < A := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηP : η * P = h / 200000 := by rw [hη]; field_simp
  have hη1 : η ≤ 1 / 1000 := by
    rw [hη, div_le_iff₀ (by positivity)]
    linarith
  have hσσ : σ * σ = 1 := by rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hff : inner ℝ f f = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hf]; norm_num
  -- the two coordinates of `n`
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = inner ℝ n f := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = inner ℝ n e := ⟨_, rfl⟩
  have hn1 : ‖n - (σ / 50) • f‖ ≤ 1 / 100 := by
    rw [← dist_eq_norm]
    exact mem_closedBall.1 hn
  have hn2 : ‖n‖ ≤ 3 / 100 := by
    have h1 : ‖(σ / 50) • f‖ = 1 / 50 := by
      rw [norm_smul, hf, Real.norm_eq_abs, abs_div, hσa]
      norm_num
    have h2 : ‖n‖ ≤ ‖n - (σ / 50) • f‖ + ‖(σ / 50) • f‖ := by
      have h3 := norm_add_le (n - (σ / 50) • f) ((σ / 50) • f)
      rwa [sub_add_cancel] at h3
    rw [h1] at h2
    linarith
  have hαb : |α| ≤ 3 / 100 := by
    have h1 := abs_real_inner_le_norm n e
    rw [he, mul_one, ← hα] at h1
    linarith
  have hνb : |ν - σ / 50| ≤ 1 / 100 := by
    have h1 := abs_real_inner_le_norm (n - (σ / 50) • f) f
    rw [hf, mul_one, inner_sub_left, real_inner_smul_left, hff, mul_one, ← hν] at h1
    linarith
  have hν1 : 1 / 100 ≤ σ * ν ∧ σ * ν ≤ 3 / 100 := by
    obtain ⟨h1, h2⟩ := abs_le.1 hνb
    rcases hσ with h3 | h3
    · rw [h3] at h1 h2 ⊢
      constructor <;> linarith
    · rw [h3] at h1 h2 ⊢
      constructor <;> linarith
  -- the right value for the coordinate along `e`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = |ρ * l - s| := ⟨_, rfl⟩
  rw [← hq] at hq1 hσq
  have hl0 : 0 < l := by linarith
  have hq0 : 0 < q := by linarith
  have hρl1 : 1 / 4 * l ≤ ρ * l := mul_le_mul_of_nonneg_right hρ1 hl0.le
  have hρl2 : ρ * l ≤ 3 / 4 * l := mul_le_mul_of_nonneg_right hρ2 hl0.le
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have hq2 : q ≤ 7 * P := by
    rw [hq]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = h * (σ * ν) / q := ⟨_, rfl⟩
  have hqτ : q * τ = h * (σ * ν) := by rw [hτ, mul_div_cancel₀ _ hq0.ne']
  have hτ1 : (ρ * l - s) * τ = h * ν := by
    calc (ρ * l - s) * τ = σ * (q * τ) := by rw [hσq]; ring
      _ = (σ * σ) * (h * ν) := by rw [hqτ]; ring
      _ = h * ν := by rw [hσσ, one_mul]
  have hhν1 : h * (1 / 100) ≤ h * (σ * ν) := mul_le_mul_of_nonneg_left hν1.1 hh.le
  have hhν2 : h * (σ * ν) ≤ h * (3 / 100) := mul_le_mul_of_nonneg_left hν1.2 hh.le
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos (by linarith) hq0
  have hτ2 : τ ≤ 3 / 4 := by
    rw [hτ, div_le_iff₀ hq0]
    linarith
  have hτ3 : h / 700 ≤ P * τ := by
    have h1 : q * τ ≤ 7 * P * τ := mul_le_mul_of_nonneg_right hq2 hτ0.le
    linarith
  have hτ4 : h / 1400 ≤ l * τ := by
    have h1 : P / 2 * τ ≤ l * τ := mul_le_mul_of_nonneg_right hl1 hτ0.le
    linarith
  have hlτ : 0 < l * τ := mul_pos hl0 hτ0
  have hρlτ1 : 1 / 4 * (l * τ) ≤ ρ * (l * τ) := mul_le_mul_of_nonneg_right hρ1 hlτ.le
  have hρlτ2 : ρ * (l * τ) ≤ 3 / 4 * (l * τ) := mul_le_mul_of_nonneg_right hρ2 hlτ.le
  -- the shift along `e`
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = round ((τ - α) / η) := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = (i : ℝ) * η - (τ - α) := ⟨_, rfl⟩
  have hξ1 : |ξ| ≤ η / 2 := by
    have h1 := abs_sub_round ((τ - α) / η)
    rw [← hi] at h1
    have h2 : ξ = -(((τ - α) / η - (i : ℝ)) * η) := by
      rw [hξ, sub_mul, div_mul_cancel₀ _ hη0.ne']
      ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hη0]
    have h3 := mul_le_mul_of_nonneg_right h1 hη0.le
    linarith
  obtain ⟨hξ2, hξ3⟩ := abs_le.1 hξ1
  obtain ⟨hα1, hα2⟩ := abs_le.1 hαb
  have hiη : |(i : ℝ) * η| ≤ 4 / 5 := by
    have h1 : (i : ℝ) * η = ξ + (τ - α) := by rw [hξ]; ring
    rw [h1]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨i, by linarith, ?_⟩
  -- products of small numbers
  have hsξ : |s * ξ| ≤ 3 * P * (η / 2) := by
    rw [abs_mul]
    exact mul_le_mul hs hξ1 (abs_nonneg _) (by positivity)
  have hlξ : |l * ξ| ≤ 4 * P * (η / 2) := by
    rw [abs_mul, abs_of_pos hl0]
    exact mul_le_mul hl2 hξ1 (abs_nonneg _) (by positivity)
  obtain ⟨hsξ1, hsξ2⟩ := abs_le.1 hsξ
  obtain ⟨hlξ1, hlξ2⟩ := abs_le.1 hlξ
  have hm : h / (400000 * A) ≤ h / 400000 := by
    apply div_le_div_of_nonneg_left hh.le (by norm_num)
    linarith
  -- after the first shift, and any second one of length at most `η`
  have key : ∀ x : E, ‖x‖ ≤ η →
      ‖n + (((i : ℝ) * η) • e + x)‖ ≤ 1 ∧
      h / (400000 * A) ≤ inner ℝ (n + (((i : ℝ) * η) • e + x)) (s • e + h • f) ∧
      inner ℝ (n + (((i : ℝ) * η) • e + x)) (s • e + h • f) + h / (400000 * A) ≤
        inner ℝ (n + (((i : ℝ) * η) • e + x)) (l • e) := by
    intro x hx
    have h1 : ‖((i : ℝ) * η) • e‖ ≤ 4 / 5 := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      exact hiη
    have h2 : ‖s • e + h • f‖ ≤ 6 * P := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, he, hf, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hh]
      linarith
    have h3 : ‖l • e‖ ≤ 4 * P := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hl0]
      exact hl2
    have h4 : |inner ℝ x (s • e + h • f)| ≤ η * (6 * P) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hx h2 (norm_nonneg _) hη0.le)
    have h5 : |inner ℝ x (l • e)| ≤ η * (4 * P) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul hx h3 (norm_nonneg _) hη0.le)
    obtain ⟨h6, h7⟩ := abs_le.1 h4
    obtain ⟨h8, h9⟩ := abs_le.1 h5
    have h10 : inner ℝ (n + (((i : ℝ) * η) • e + x)) (s • e + h • f) =
        ρ * (l * τ) + s * ξ + inner ℝ x (s • e + h • f) := by
      have h11 : inner ℝ (n + (((i : ℝ) * η) • e + x)) (s • e + h • f) =
          s * (α + (i : ℝ) * η) + h * ν + inner ℝ x (s • e + h • f) := by
        rw [inner_add_left, inner_add_left, inner_add_right n, inner_add_right (((i : ℝ) * η) • e),
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, hee, hef, ← hν, ← hα]
        ring
      have h12 : α + (i : ℝ) * η = τ + ξ := by rw [hξ]; ring
      rw [h11, h12, ← hτ1]
      ring
    have h13 : inner ℝ (n + (((i : ℝ) * η) • e + x)) (l • e) =
        l * τ + l * ξ + inner ℝ x (l • e) := by
      have h14 : inner ℝ (n + (((i : ℝ) * η) • e + x)) (l • e) =
          l * (α + (i : ℝ) * η) + inner ℝ x (l • e) := by
        rw [inner_add_left, inner_add_left, real_inner_smul_right n,
          real_inner_smul_right (((i : ℝ) * η) • e), real_inner_smul_left, hee, ← hα]
        ring
      have h12 : α + (i : ℝ) * η = τ + ξ := by rw [hξ]; ring
      rw [h14, h12]
      ring
    refine ⟨?_, ?_, ?_⟩
    · have h15 := norm_add_le n (((i : ℝ) * η) • e + x)
      have h16 := norm_add_le (((i : ℝ) * η) • e) x
      linarith
    · rw [h10]
      linarith
    · rw [h10, h13]
      linarith
  -- the second shift, if it is needed
  by_cases h1 : h / (400000 * A) ≤ |inner ℝ (n + (((i : ℝ) * η) • e + 0)) g|
  · obtain ⟨h2, h3, h4⟩ := key 0 (by rw [norm_zero]; exact hη0.le)
    exact ⟨0, Or.inl rfl, h2, h3, h4, h1⟩
  · have h2 : ‖(h / (200000 * A * D ^ 2)) • g‖ ≤ η := by
      rw [norm_smul, hg, Real.norm_eq_abs, abs_of_pos (by positivity), hη, hP]
      apply le_of_eq
      field_simp
    obtain ⟨h3, h4, h5⟩ := key _ h2
    refine ⟨_, Or.inr rfl, h3, h4, h5, ?_⟩
    have h6 : inner ℝ (n + (((i : ℝ) * η) • e + (h / (200000 * A * D ^ 2)) • g)) g =
        inner ℝ (n + (((i : ℝ) * η) • e + 0)) g + 2 * (h / (400000 * A)) := by
      rw [add_zero, ← add_assoc, inner_add_left _ ((h / (200000 * A * D ^ 2)) • g),
        real_inner_smul_left, real_inner_self_eq_norm_sq, hg]
      congr 1
      field_simp
      ring
    rw [h6]
    have h7 := (abs_lt.1 (not_le.1 h1)).1
    refine le_trans ?_ (le_abs_self _)
    linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem measurableSet_good (a v g : E) (m : ℝ) : MeasurableSet (good a v g m) := by
  have h1 : IsClosed {n : E | ‖n‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {n : E | m ≤ inner ℝ n a} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {n : E | inner ℝ n a + m ≤ inner ℝ n v} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h4 : IsClosed {n : E | m ≤ |inner ℝ n g|} := isClosed_le (by fun_prop) (by fun_prop)
  exact (h1.inter (h2.inter (h3.inter h4))).measurableSet

omit [FiniteDimensional ℝ E] in
theorem measurableSet_cuts (b y z z' : E) : MeasurableSet (cuts b y z z') := by
  have h1 : IsClosed {x : E × ℝ | ‖x.1‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  have h2 : ∀ p q : E,
      IsOpen {x : E × ℝ | (inner ℝ x.1 p - x.2) * (inner ℝ x.1 q - x.2) < 0} := fun p q =>
    isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.measurableSet.inter ((h2 b y).measurableSet.inter (h2 z z').measurableSet)

variable (E) in
/-- **The good normals have measure at least `c * h / D`.** -/
theorem exists_good_ge (A : ℝ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D h l s : ℝ) (e f g : E), 0 < D → 0 < h → h ≤ 3 * (A * D) →
      A * D / 2 ≤ l → l ≤ 4 * (A * D) → |s| ≤ 3 * (A * D) → ‖e‖ = 1 → ‖f‖ = 1 →
      inner ℝ e f = 0 → ‖g‖ = D →
      ENNReal.ofReal (c * (h / D)) ≤
        volume (good (s • e + h • f) (l • e) g (h / (400000 * A))) := by
  classical
  have hA0 : 0 < A := by linarith
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume (closedBall (0 : E) (1 / 100))).toReal := ⟨_, rfl⟩
  have hVtop : volume (closedBall (0 : E) (1 / 100)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hV0 : 0 < V := by
    rw [hV]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume 0 (by norm_num)).ne' hVtop
  refine ⟨V / (1200000 * A), by positivity, ?_⟩
  intro D h l s e f g hD hh hhP hl1 hl2 hs he hf hef hg
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = A * D := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  rw [← hP] at hhP hl1 hl2 hs
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = h / (200000 * P) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_iff₀ (by positivity)]
    linarith
  have hl0 : 0 < l := by linarith
  -- a point between `b` and `y` that is not close to the foot of `z`
  obtain ⟨ρ, hρ1, hρ2, hq1⟩ : ∃ ρ : ℝ, 1 / 4 ≤ ρ ∧ ρ ≤ 3 / 4 ∧ l / 4 ≤ |ρ * l - s| := by
    by_cases h1 : l / 4 ≤ |1 / 4 * l - s|
    · exact ⟨1 / 4, le_rfl, by norm_num, h1⟩
    · obtain ⟨h2, h3⟩ := abs_lt.1 (not_le.1 h1)
      refine ⟨3 / 4, by norm_num, le_rfl, le_trans ?_ (le_abs_self _)⟩
      linarith
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ρ * l - s = σ * |ρ * l - s| := by
    rcases le_total 0 (ρ * l - s) with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h1, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h1]; ring⟩
  obtain ⟨G, hG⟩ : ∃ G : Set E, G = good (s • e + h • f) (l • e) g (h / (400000 * A)) := ⟨_, rfl⟩
  rw [← hG]
  -- the ball is covered by translates
  let N : ℤ := ⌊1 / η⌋
  let k : E := (h / (200000 * A * D ^ 2)) • g
  let J : Finset (ℤ × Bool) := Finset.Icc (-N) N ×ˢ Finset.univ
  let S : ℤ × Bool → E := fun j => ((j.1 : ℝ) * η) • e + cond j.2 k 0
  have hcov : closedBall ((σ / 50) • f) (1 / 100) ⊆ ⋃ j ∈ J, (fun n => n + S j) ⁻¹' G := by
    intro n hn
    obtain ⟨i, hi, x, hx, h1⟩ := exists_shift_mem_good hA hD hh hP hη hhP hl1 hl2 hs he hf hef hg
      hρ1 hρ2 hq1 hσ hσq hn
    rw [← hG] at h1
    rw [abs_mul, abs_of_pos hη0] at hi
    have h2 : |(i : ℝ)| ≤ 1 / η := (le_div_iff₀ hη0).2 hi
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    have h5 : i ≤ N := Int.le_floor.2 h4
    have h6 : -i ≤ N := Int.le_floor.2 (by push_cast; linarith)
    have h7 : i ∈ Finset.Icc (-N) N := Finset.mem_Icc.2 ⟨by omega, h5⟩
    rcases hx with hx | hx
    · refine mem_iUnion₂.2 ⟨(i, false), Finset.mem_product.2 ⟨h7, Finset.mem_univ _⟩, ?_⟩
      rw [hx] at h1
      exact h1
    · refine mem_iUnion₂.2 ⟨(i, true), Finset.mem_product.2 ⟨h7, Finset.mem_univ _⟩, ?_⟩
      rw [hx] at h1
      exact h1
  have hmeas : volume (closedBall (0 : E) (1 / 100)) ≤ (J.card : ENNReal) * volume G := by
    calc volume (closedBall (0 : E) (1 / 100))
        = volume (closedBall ((σ / 50) • f) (1 / 100)) :=
          (Measure.addHaar_closedBall_center volume _ _).symm
      _ ≤ volume (⋃ j ∈ J, (fun n => n + S j) ⁻¹' G) := measure_mono hcov
      _ ≤ ∑ j ∈ J, volume ((fun n => n + S j) ⁻¹' G) := measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ J, volume G :=
          Finset.sum_congr rfl fun j _ => measure_preimage_add_right volume (S j) G
      _ = (J.card : ENNReal) * volume G := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the number of translates
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (by positivity)
  have hNle : (N : ℝ) ≤ 1 / η := Int.floor_le _
  have hJ : (J.card : ℝ) ≤ 6 / η := by
    have h1 : J.card = (N + 1 - -N).toNat * 2 := by
      change (Finset.Icc (-N) N ×ˢ (Finset.univ : Finset Bool)).card = _
      rw [Finset.card_product, Int.card_Icc, Finset.card_univ, Fintype.card_bool]
    have h2 : (J.card : ℤ) = (2 * N + 1) * 2 := by
      have h6 : ((N + 1 - -N).toNat : ℤ) = N + 1 - -N := Int.toNat_of_nonneg (by omega)
      rw [h1, Nat.cast_mul, h6]
      push_cast
      ring
    have h3 : (J.card : ℝ) = (2 * (N : ℝ) + 1) * 2 := by exact_mod_cast h2
    have h4 : 1 ≤ 1 / η := (le_div_iff₀ hη0).2 (by linarith)
    have h5 : 6 / η = 6 * (1 / η) := by ring
    rw [h3, h5]
    linarith
  have hGtop : volume G ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : E)) (r := 1)).ne
      (measure_mono fun n hn => ?_)
    rw [hG] at hn
    exact mem_closedBall_zero_iff.2 hn.1
  have h1 : V ≤ (J.card : ℝ) * (volume G).toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hGtop) hmeas
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← hV] at h2
  have h2 : V ≤ 6 / η * (volume G).toReal :=
    h1.trans (mul_le_mul_of_nonneg_right hJ ENNReal.toReal_nonneg)
  refine (ENNReal.ofReal_le_iff_le_toReal hGtop).2 ?_
  have h3 : V / (1200000 * A) * (h / D) = V * (η / 6) := by
    rw [hη, hP]
    field_simp
    ring
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η / 6)
  have h5 : 6 / η * (volume G).toReal * (η / 6) = (volume G).toReal := by
    field_simp
  rwa [h5] at h4

variable (E) in
/-- **Many hyperplanes separate two pairs of points that are not on one line.** -/
theorem exists_measure_cuts_ge (A : ℝ) (hA : 1 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D h : ℝ) (b y z z' : E), 0 < D → 0 < h →
      (∀ t : ℝ, h ≤ ‖z - b - t • (y - b)‖) → A * D / 2 ≤ ‖y - b‖ → ‖y - b‖ ≤ 4 * (A * D) →
      ‖z - b‖ ≤ 3 * (A * D) → ‖z' - z‖ = D →
      ENNReal.ofReal (c * (h ^ 2 / D)) ≤ volume (cuts b y z z') := by
  obtain ⟨c, hc, hgood⟩ := exists_good_ge E A hA
  have hA0 : 0 < A := by linarith
  refine ⟨c / (400000 * A), by positivity, ?_⟩
  intro D h b y z z' hD hh hline hl1 hl2 hz hz'
  have hP0 : 0 < A * D := by positivity
  -- unit vectors along the line and across it
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ‖y - b‖ := ⟨_, rfl⟩
  rw [← hl] at hl1 hl2
  have hl0 : 0 < l := by linarith
  obtain ⟨e, he⟩ : ∃ e : E, e = l⁻¹ • (y - b) := ⟨_, rfl⟩
  have hle : l • e = y - b := by rw [he, smul_inv_smul₀ hl0.ne']
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hl0, ← hl, inv_mul_cancel₀ hl0.ne']
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = inner ℝ (z - b) e := ⟨_, rfl⟩
  have hs1 : |s| ≤ 3 * (A * D) := by
    have h1 := abs_real_inner_le_norm (z - b) e
    rw [he1, mul_one, ← hs] at h1
    exact h1.trans hz
  obtain ⟨p, hp⟩ : ∃ p : E, p = z - b - s • e := ⟨_, rfl⟩
  have hpe : inner ℝ p e = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, hee, ← hs]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ‖p‖ := ⟨_, rfl⟩
  have hhk : h ≤ k := by
    have h1 := hline (s * l⁻¹)
    rwa [mul_smul, ← he, ← hp, ← hk] at h1
  have hk0 : 0 < k := lt_of_lt_of_le hh hhk
  have hk1 : k ≤ 3 * (A * D) := by
    have h1 : k * k = inner ℝ p (z - b) := by
      have h2 : z - b = p + s • e := by rw [hp]; abel
      rw [h2, inner_add_right, real_inner_smul_right, hpe, real_inner_self_eq_norm_sq, ← hk]
      ring
    have h2 : k * k ≤ k * ‖z - b‖ := by
      rw [h1, hk]
      exact real_inner_le_norm _ _
    exact (le_of_mul_le_mul_left h2 hk0).trans hz
  obtain ⟨f, hf⟩ : ∃ f : E, f = k⁻¹ • p := ⟨_, rfl⟩
  have hkf : k • f = p := by rw [hf, smul_inv_smul₀ hk0.ne']
  have hf1 : ‖f‖ = 1 := by
    rw [hf, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk0, ← hk, inv_mul_cancel₀ hk0.ne']
  have hef : inner ℝ e f = 0 := by
    rw [hf, real_inner_smul_right, real_inner_comm, hpe, mul_zero]
  have ha : s • e + k • f = z - b := by rw [hkf, hp]; abel
  have hG := hgood D k l s e f (z' - z) hD hk0 hk1 hl1 hl2 hs1 he1 hf1 hef hz'
  rw [ha, hle] at hG
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = k / (400000 * A) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  rw [← hm] at hG
  -- for each good normal the values `t` fill an interval of length `m`
  have hint : ∀ n ∈ good (z - b) (y - b) (z' - z) m,
      ENNReal.ofReal m ≤ volume (Prod.mk n ⁻¹' cuts b y z z') := by
    rintro n ⟨h1, h2, h3, h4⟩
    rw [inner_sub_right] at h2
    rw [inner_sub_right, inner_sub_right] at h3
    rw [inner_sub_right] at h4
    rcases le_abs.1 h4 with h5 | h5
    · have h6 : Ioo (inner ℝ n z) (inner ℝ n z + m) ⊆ Prod.mk n ⁻¹' cuts b y z z' := by
        rintro t ⟨h7, h8⟩
        exact ⟨h1, mul_neg_of_neg_of_pos (by linarith) (by linarith),
          mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
      refine le_trans (le_of_eq ?_) (measure_mono h6)
      rw [Real.volume_Ioo, add_sub_cancel_left]
    · have h6 : Ioo (inner ℝ n z - m) (inner ℝ n z) ⊆ Prod.mk n ⁻¹' cuts b y z z' := by
        rintro t ⟨h7, h8⟩
        exact ⟨h1, mul_neg_of_neg_of_pos (by linarith) (by linarith),
          mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
      refine le_trans (le_of_eq ?_) (measure_mono h6)
      rw [Real.volume_Ioo, sub_sub_cancel]
  calc ENNReal.ofReal (c / (400000 * A) * (h ^ 2 / D))
      ≤ ENNReal.ofReal (m * (c * (k / D))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : m * (c * (k / D)) = c / (400000 * A) * (k ^ 2 / D) := by
          rw [hm]
          field_simp
        rw [h1]
        gcongr
    _ = ENNReal.ofReal m * ENNReal.ofReal (c * (k / D)) := ENNReal.ofReal_mul hm0.le
    _ ≤ ENNReal.ofReal m * volume (good (z - b) (y - b) (z' - z) m) := by gcongr
    _ = ∫⁻ _n in good (z - b) (y - b) (z' - z) m, ENNReal.ofReal m := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ n in good (z - b) (y - b) (z' - z) m, volume (Prod.mk n ⁻¹' cuts b y z z') :=
        setLIntegral_mono' (measurableSet_good _ _ _ _) hint
    _ ≤ ∫⁻ n, volume (Prod.mk n ⁻¹' cuts b y z z') := setLIntegral_le_lintegral _ _
    _ = volume (cuts b y z z') := by
        rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_cuts b y z z')]

end LightRoadNetworks
