/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.LinePoint
public import FiniteRangeExclusion.Growth.Exact.OneHeightStatement

/-!
# The law of one height difference hardly depends on the asymmetry: proof

`flatten Q` is the square between `-Q` and `Q` and goes on linearly outside.  It is the largest of
the linear functions `2 * q * y - q ^ 2` with `|q| ≤ Q`, so it is convex.  If the second differences
of `φ` are at most `B`, then `B / 4 * flatten Q + φ` and `B / 4 * flatten Q - φ` are convex as well,
and after a linear function has been subtracted both are a `Bowl`.  The linear function has the same
mean for all asymmetries.  For `Q → ∞` the function `flatten Q` becomes the square.
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Topology

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

/-! ### The square, with linear ends -/

/-- The point between `-Q` and `Q` next to `y`. -/
noncomputable def nearest (Q y : ℝ) : ℝ :=
  max (-Q) (min Q y)

/-- The square between `-Q` and `Q`, and its tangents outside. -/
noncomputable def flatten (Q y : ℝ) : ℝ :=
  2 * nearest Q y * y - nearest Q y ^ 2

section Flatten

variable {Q : ℝ}

theorem nearest_mem (hQ : 0 ≤ Q) (y : ℝ) : -Q ≤ nearest Q y ∧ nearest Q y ≤ Q :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem nearest_right (hQ : 0 ≤ Q) {y : ℝ} (hy : Q ≤ y) : nearest Q y = Q := by
  rw [nearest, min_eq_left hy, max_eq_right (by linarith)]

theorem nearest_left (hQ : 0 ≤ Q) {y : ℝ} (hy : y ≤ -Q) : nearest Q y = -Q := by
  rw [nearest, min_eq_right (by linarith), max_eq_left hy]

theorem nearest_mid {y : ℝ} (h1 : -Q ≤ y) (h2 : y ≤ Q) : nearest Q y = y := by
  rw [nearest, min_eq_right h2, max_eq_right h1]

theorem flatten_mid {y : ℝ} (h1 : -Q ≤ y) (h2 : y ≤ Q) : flatten Q y = y ^ 2 := by
  rw [flatten, nearest_mid h1 h2]
  ring

/-- `flatten` lies above its tangents. -/
theorem tangent_le (hQ : 0 ≤ Q) {q : ℝ} (h1 : -Q ≤ q) (h2 : q ≤ Q) (y : ℝ) :
    2 * q * y - q ^ 2 ≤ flatten Q y := by
  unfold flatten
  rcases le_total Q y with h3 | h3
  · rw [nearest_right hQ h3]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3), sq_nonneg (Q - q)]
  rcases le_total y (-Q) with h4 | h4
  · rw [nearest_left hQ h4]
    nlinarith [mul_nonneg (by linarith : 0 ≤ q + Q) (by linarith : 0 ≤ -Q - y), sq_nonneg (Q + q)]
  · rw [nearest_mid h4 h3]
    nlinarith [sq_nonneg (y - q)]

theorem flatten_nonneg (hQ : 0 ≤ Q) (y : ℝ) : 0 ≤ flatten Q y := by
  have h := tangent_le hQ (q := 0) (by linarith) hQ y
  linarith

theorem flatten_le (Q y : ℝ) : flatten Q y ≤ y ^ 2 := by
  unfold flatten
  nlinarith [sq_nonneg (y - nearest Q y)]

/-- `flatten` is convex, for the points `y`, `y + 1`, `y + 2` and `y + 3`. -/
theorem flatten_convex (hQ : 0 ≤ Q) (y : ℝ) :
    0 ≤ flatten Q y - flatten Q (y + 1) - flatten Q (y + 2) + flatten Q (y + 3) := by
  obtain ⟨p, hp⟩ : ∃ p, p = nearest Q (y + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = nearest Q (y + 2) := ⟨_, rfl⟩
  have p1 := nearest_mem hQ (y + 1)
  have q1 := nearest_mem hQ (y + 2)
  have e1 : flatten Q (y + 1) = 2 * p * (y + 1) - p ^ 2 := by rw [flatten, ← hp]
  have e2 : flatten Q (y + 2) = 2 * q * (y + 2) - q ^ 2 := by rw [flatten, ← hq]
  rw [← hp] at p1
  rw [← hq] at q1
  have a1 := tangent_le hQ p1.1 p1.2 y
  have a2 := tangent_le hQ p1.1 p1.2 (y + 3)
  have b1 := tangent_le hQ q1.1 q1.2 y
  have b2 := tangent_le hQ q1.1 q1.2 (y + 3)
  rw [e1, e2]
  linarith

/-- Fourth powers pay for the difference between `flatten` and the square. -/
theorem sq_sub_le_flatten (hQ : 0 < Q) (y : ℝ) : y ^ 2 - y ^ 4 / Q ^ 2 ≤ flatten Q y := by
  have hQ2 : 0 < Q ^ 2 := by positivity
  by_cases h : |y| ≤ Q
  · obtain ⟨h1, h2⟩ := abs_le.1 h
    rw [flatten_mid h1 h2]
    have h3 : 0 ≤ y ^ 4 / Q ^ 2 := by positivity
    linarith
  · have h1 : Q ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hQ.le (not_le.1 h).le 2
    have h2 : y ^ 2 ≤ y ^ 4 / Q ^ 2 := by
      rw [le_div_iff₀ hQ2]
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
      have e : y ^ 2 * y ^ 2 = y ^ 4 := by ring
      linarith
    have h3 := flatten_nonneg hQ.le y
    linarith

end Flatten

/-! ### More mild functions -/

theorem mild_of_abs_le {f g : ℤ → ℝ} (hg : Mild g) (h : ∀ u, |f u| ≤ |g u|) : Mild f := by
  obtain ⟨A, B, hA, hB, h1⟩ := exists_growth hg
  exact mild_of_growth hA hB fun u ↦ (h u).trans (h1 u)

theorem mild_fourth : Mild fun u : ℤ ↦ (u : ℝ) ^ 4 := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_growth (mild_sq 0)
  refine mild_of_growth (mul_nonneg hA hA) (add_nonneg hB hB) fun u ↦ ?_
  have h1 := h u
  have h2 := mul_le_mul h1 h1 (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
  have e1 : |((u : ℝ) - 0) ^ 2| * |((u : ℝ) - 0) ^ 2| = |(u : ℝ) ^ 4| := by
    rw [← abs_mul]
    exact congrArg abs (by ring)
  have e2 : A * Real.exp (B * |(u : ℝ)|) * (A * Real.exp (B * |(u : ℝ)|)) =
      A * A * Real.exp ((B + B) * |(u : ℝ)|) := by
    rw [add_mul, Real.exp_add]
    ring
  rw [e1, e2] at h2
  exact h2

theorem mild_flatten {Q : ℝ} (hQ : 0 ≤ Q) : Mild fun u : ℤ ↦ flatten Q u :=
  mild_of_abs_le (mild_sq 0) fun u ↦ by
    rw [abs_of_nonneg (flatten_nonneg hQ _), abs_of_nonneg (sq_nonneg _), sub_zero]
    exact flatten_le Q u

/-- A function that is zero outside a bounded set is mild. -/
theorem mild_of_support {φ : ℤ → ℝ} {K : ℤ} (h : ∀ y, K ≤ |y| → φ y = 0) : Mild φ := by
  refine mild_of_growth (a := ∑ y ∈ Icc (-K) K, |φ y|) (b := 0)
    (sum_nonneg fun _ _ ↦ abs_nonneg _) le_rfl fun u ↦ ?_
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases hu : K ≤ |u|
  · rw [h u hu, abs_zero]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _
  · obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 hu)
    exact single_le_sum (f := fun y ↦ |φ y|) (fun _ _ ↦ abs_nonneg _)
      (mem_Icc.2 ⟨h1.le, h2.le⟩)

/-! ### The two convex functions -/

/-- `B / 4 * flatten Q + φ`, minus a linear function. -/
noncomputable def bowl (B : ℝ) (Q : ℤ) (φ : ℤ → ℝ) (y : ℤ) : ℝ :=
  B / 4 * flatten Q y + (φ y + (-(B / 2 * Q) * (y : ℝ) + B / 4 * (Q : ℝ) ^ 2))

section Two

variable {φ : ℤ → ℝ} {K Q : ℤ} {B : ℝ}

theorem bowl_isBowl (hB : 0 < B) (hφ : ∀ y, K ≤ |y| → φ y = 0)
    (h2 : ∀ y, |φ y - φ (y + 1) - φ (y + 2) + φ (y + 3)| ≤ B) (hQ : 0 ≤ Q) (hK : K + 4 ≤ Q) :
    Bowl (Q + 2) (2 * B * Q) (bowl B Q φ) := by
  have hQ' : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
  have zero_right : ∀ y, K ≤ y → φ y = 0 := fun y hy ↦ hφ y (hy.trans (le_abs_self y))
  have zero_left : ∀ y, y ≤ -K → φ y = 0 := fun y hy ↦
    hφ y ((by omega : K ≤ -y).trans (neg_le_abs y))
  constructor
  · intro y
    have h3 := flatten_convex hQ' (y : ℝ)
    unfold bowl
    push_cast
    by_cases h4 : -Q ≤ y ∧ y + 3 ≤ Q
    · have c1 : -(Q : ℝ) ≤ y := by exact_mod_cast h4.1
      have c2 : (y : ℝ) + 3 ≤ Q := by exact_mod_cast h4.2
      rw [flatten_mid c1 (by linarith), flatten_mid (y := (y : ℝ) + 1) (by linarith) (by linarith),
        flatten_mid (y := (y : ℝ) + 2) (by linarith) (by linarith),
        flatten_mid (y := (y : ℝ) + 3) (by linarith) c2]
      have h5 := (abs_le.1 (h2 y)).1
      linarith
    · have h5 : φ y = 0 ∧ φ (y + 1) = 0 ∧ φ (y + 2) = 0 ∧ φ (y + 3) = 0 := by
        rcases not_and_or.1 h4 with h6 | h6
        · exact ⟨zero_left _ (by omega), zero_left _ (by omega), zero_left _ (by omega),
            zero_left _ (by omega)⟩
        · exact ⟨zero_right _ (by omega), zero_right _ (by omega), zero_right _ (by omega),
            zero_right _ (by omega)⟩
      rw [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2]
      have h7 := mul_nonneg (by linarith : 0 ≤ B / 4) h3
      linarith
  · intro y hy
    have c1 : (Q : ℝ) ≤ y := by exact_mod_cast (by omega : Q ≤ y)
    rw [bowl, zero_right y (by omega), flatten, nearest_right hQ' c1]
    ring
  · intro y hy
    have c1 : (y : ℝ) ≤ -Q := by exact_mod_cast (by omega : y ≤ -Q)
    have c2 : ((y + 2 : ℤ) : ℝ) ≤ -Q := by exact_mod_cast (by omega : y + 2 ≤ -Q)
    rw [bowl, bowl, zero_left y (by omega), zero_left (y + 2) (by omega), flatten, flatten,
      nearest_left hQ' c1, nearest_left hQ' c2]
    push_cast
    ring

theorem mild_bowl (hφ : Mild φ) (hQ : 0 ≤ Q) : Mild (bowl B Q φ) :=
  mild_add (mild_mul_left (mild_flatten (by exact_mod_cast hQ)) _)
    (mild_add hφ (mild_add (mild_mul_left mild_id _) (mild_const _)))

theorem lineMean_bowl {c T : ℝ} {x z : ℤ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hφ : Mild φ) (hQ : 0 ≤ Q) :
    lineMean c T x z (bowl B Q φ) = B / 4 * lineMean c T x z (fun u ↦ flatten Q u) +
      (lineMean c T x z φ + (-(B / 2 * Q) * lineMean c T x z (fun u ↦ (u : ℝ)) +
        B / 4 * (Q : ℝ) ^ 2)) := by
  have m1 : Mild fun u : ℤ ↦ flatten Q u := mild_flatten (by exact_mod_cast hQ)
  have m2 := mild_mul_left m1 (B / 4)
  have m3 := mild_mul_left mild_id (-(B / 2 * (Q : ℝ)))
  have m4 := mild_const (B / 4 * (Q : ℝ) ^ 2)
  have e : bowl B Q φ = fun u : ℤ ↦ B / 4 * flatten Q u +
      (φ u + (-(B / 2 * Q) * (u : ℝ) + B / 4 * (Q : ℝ) ^ 2)) := rfl
  rw [e, lineMean_add hc hT m2 (mild_add hφ (mild_add m3 m4)), lineMean_mul_left hc hT m1,
    lineMean_add hc hT hφ (mild_add m3 m4), lineMean_add hc hT m3 m4,
    lineMean_mul_left hc hT mild_id, lineMean_const hc hT]

end Two

/-! ### The result -/

/-- The order in boxes passes to the line. -/
theorem lineMean_bowl_le (hO : BoxOrder) {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (x z : ℤ) {K : ℤ}
    {S : ℝ} {ψ : ℤ → ℝ} (hS : 0 < S) (hm : Mild ψ) (h : Bowl K S ψ) :
    lineMean 0 T x z ψ ≤ lineMean c T x z ψ :=
  le_of_tendsto_of_tendsto' (tendsto_gapMean hm le_rfl hT 0) (tendsto_gapMean hm hc hT 0) fun L ↦
    hO L.succ_pos hc hT x z hS hm h

/-- See `OneHeight`. -/
theorem oneHeight_of (hO : BoxOrder) : OneHeight := by
  intro c T hc hT x z φ K B hB hφ h2 k
  have mφ := mild_of_support hφ
  -- the second moments around `0` instead of `k`
  have e1 := lineMean_id hc hT x z
  have e2 : lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) -
      lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) =
        lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) -
          lineMean 0 T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := by
    rw [lineMean_sq_eq hc hT x z k, lineMean_sq_eq le_rfl hT x z k, e1]
    ring
  rw [e2]
  obtain ⟨V, hV⟩ : ∃ V, V = lineMean c T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = lineMean 0 T x z (fun u ↦ ((u : ℝ) - 0) ^ 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = lineMean 0 T x z (fun u ↦ (u : ℝ) ^ 4) := ⟨_, rfl⟩
  rw [← hV, ← hV₀]
  -- a function and its negative
  have key : ∀ Q : ℤ, 0 < Q → K + 4 ≤ Q → ∀ χ : ℤ → ℝ, (∀ y, K ≤ |y| → χ y = 0) →
      (∀ y, |χ y - χ (y + 1) - χ (y + 2) + χ (y + 3)| ≤ B) →
        lineMean 0 T x z χ - lineMean c T x z χ ≤ B / 4 * (V - V₀ + E / (Q : ℝ) ^ 2) := by
    intro Q hQ hK χ h3 h4
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have mχ := mild_of_support h3
    have m1 : Mild fun u : ℤ ↦ flatten Q u := mild_flatten hQ'.le
    have h5 := lineMean_bowl_le hO hc hT x z (by positivity : 0 < 2 * B * (Q : ℝ))
      (mild_bowl mχ hQ.le) (bowl_isBowl hB h3 h4 hQ.le hK)
    rw [lineMean_bowl le_rfl hT mχ hQ.le, lineMean_bowl hc hT mχ hQ.le, e1] at h5
    have h6 : lineMean c T x z (fun u ↦ flatten Q u) ≤ V := by
      rw [hV]
      refine lineMean_mono hc hT m1 (mild_sq 0) fun u ↦ ?_
      rw [sub_zero]
      exact flatten_le Q u
    have h7 : V₀ - E / (Q : ℝ) ^ 2 ≤ lineMean 0 T x z (fun u ↦ flatten Q u) := by
      have m2 := mild_mul_left mild_fourth (-(1 / (Q : ℝ) ^ 2))
      have h8 := lineMean_mono (x := x) (z := z) le_rfl hT (mild_add (mild_sq 0) m2) m1 fun u ↦ by
        have h9 := sq_sub_le_flatten hQ' (u : ℝ)
        rw [sub_zero]
        have e : (u : ℝ) ^ 4 / (Q : ℝ) ^ 2 = 1 / (Q : ℝ) ^ 2 * (u : ℝ) ^ 4 := by ring
        rw [e] at h9
        linarith
      rw [lineMean_add le_rfl hT (mild_sq 0) m2, lineMean_mul_left le_rfl hT mild_fourth, ← hV₀,
        ← hE] at h8
      have e : E / (Q : ℝ) ^ 2 = 1 / (Q : ℝ) ^ 2 * E := by ring
      rw [e]
      linarith
    have h8 := mul_le_mul_of_nonneg_left (sub_le_sub h6 h7) (by linarith : 0 ≤ B / 4)
    linarith
  have hE0 : 0 ≤ E := by
    have h3 := lineMean_mono (x := x) (z := z) le_rfl hT (mild_const 0) mild_fourth fun u ↦ by
      positivity
    rwa [lineMean_const le_rfl hT, ← hE] at h3
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- a flat part that is long enough
  obtain ⟨n, hn⟩ := exists_nat_ge (B * E / ε)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = max (K + 4) (n + 1) := ⟨_, rfl⟩
  have q1 : K + 4 ≤ Q := by
    rw [hQ]
    exact le_max_left _ _
  have q2 : (n : ℤ) + 1 ≤ Q := by
    rw [hQ]
    exact le_max_right _ _
  have q3 : (n : ℝ) + 1 ≤ Q := by exact_mod_cast q2
  have q4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have small : B / 4 * (E / (Q : ℝ) ^ 2) ≤ ε := by
    have h3 : 0 < (Q : ℝ) ^ 2 := by
      have h4 : 0 < (Q : ℝ) := by linarith
      positivity
    rw [← mul_div_assoc, div_le_iff₀ h3]
    have h4 := (div_le_iff₀ hε).1 hn
    have h5 : (n : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h8 := mul_nonneg (by linarith : 0 ≤ (Q : ℝ) - 1) (by linarith : 0 ≤ (Q : ℝ))
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hε.le
    have h7 := mul_nonneg hB.le hE0
    linarith
  have a1 := key Q (by omega) q1 φ hφ h2
  have a2 := key Q (by omega) q1 (fun y ↦ -1 * φ y) (fun y hy ↦ by rw [hφ y hy, mul_zero])
    fun y ↦ by
      have h3 : -1 * φ y - -1 * φ (y + 1) - -1 * φ (y + 2) + -1 * φ (y + 3) =
        -(φ y - φ (y + 1) - φ (y + 2) + φ (y + 3)) := by ring
      rw [h3, abs_neg]
      exact h2 y
  rw [lineMean_mul_left le_rfl hT mφ, lineMean_mul_left hc hT mφ] at a2
  rw [mul_add] at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- See `OneHeightBound`. -/
theorem oneHeightBound_of (hO : BoxOrder) : OneHeightBound := by
  intro c T hc hT x z φ K B hB hφ h2 k V hV R hR
  refine (oneHeight_of hO hc hT x z hB hφ h2 k).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith : 0 ≤ B / 4))
  obtain ⟨W, hW⟩ : ∃ W, W = lineMean c T x z (fun u ↦ ((u : ℝ) - k) ^ 2) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = lineMean 0 T x z (fun u ↦ ((u : ℝ) - k) ^ 2) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * √(R : ℝ) + √(4 * c * T / R) := ⟨_, rfl⟩
  have h3 := ((linePoint hc hT x z).2 k).2 R hR
  have h4 := lineMean_mono (x := x) (z := z) le_rfl hT (mild_const 0) (mild_sq k) fun u ↦
    sq_nonneg _
  rw [lineMean_const le_rfl hT, ← hW₀] at h4
  rw [← hW₀] at hV
  rw [← hW, ← hW₀, add_assoc, ← hδ] at h3
  rw [← hW, ← hW₀, ← hδ]
  have d0 : 0 ≤ δ := by
    rw [hδ]
    positivity
  have h5 := Real.sqrt_nonneg W₀
  have h6 := Real.sqrt_le_sqrt hV
  have h7 : W ≤ (√W₀ + δ) ^ 2 := (Real.sqrt_le_left (add_nonneg h5 d0)).1 h3
  have h8 := Real.sq_sqrt h4
  have h9 := mul_le_mul_of_nonneg_left h6 d0
  nlinarith [h7, h8, h9]

end FiniteRangeExclusion.Growth.Exact
