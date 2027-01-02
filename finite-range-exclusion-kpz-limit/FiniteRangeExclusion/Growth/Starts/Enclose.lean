/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Starts.Statement
public import FiniteRangeExclusion.Growth.Starts.Weight
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A given start can be enclosed by corners: proof

The corner is a height and two walks (`Corner.lean`).  Its weight is the product of a tent for the
height, the weights of a tube on each side (`Weight.lean`) and cut-offs that are `1` on all corners
that stand for the start.  If both walks behave, then the corner stands for the start
(`stands_for`, from `Side.lean`), and under the weight nearly all walks behave (`tube_ok`).  This
holds for each height `2 * u` at the site `0`, with the same constants, so it holds for the sum over
all heights as well.
-/

@[expose] public section


set_option autoImplicit false

open Filter Finset
open scoped NNReal

namespace FiniteRangeExclusion.Growth.Starts

open Walk Law

/-! ### Two independent walks -/

/-- The mean over two independent walks. -/
noncomputable def avg (q : ℝ) (N : ℕ) (G : List Bool → List Bool → ℝ) : ℝ :=
  mean q N fun l ↦ mean q N fun r ↦ G l r

theorem avg_mono {q : ℝ} {N : ℕ} {F G : List Bool → List Bool → ℝ}
    (h : ∀ l r, l.length = N → r.length = N → F l r ≤ G l r) : avg q N F ≤ avg q N G :=
  mean_mono fun l hl ↦ mean_mono fun r hr ↦ h l r hl hr

theorem avg_add (q : ℝ) (N : ℕ) (F G : List Bool → List Bool → ℝ) :
    avg q N (fun l r ↦ F l r + G l r) = avg q N F + avg q N G := by
  unfold avg
  rw [← mean_add]
  exact mean_congr fun l _ ↦ mean_add q N _ _

theorem avg_const_mul (q : ℝ) (N : ℕ) (c : ℝ) (F : List Bool → List Bool → ℝ) :
    avg q N (fun l r ↦ c * F l r) = c * avg q N F := by
  unfold avg
  rw [← mean_const_mul]
  exact mean_congr fun l _ ↦ mean_const_mul q N c _

theorem avg_prod (q : ℝ) (N : ℕ) (F G : List Bool → ℝ) :
    avg q N (fun l r ↦ F r * G l) = mean q N F * mean q N G := by
  unfold avg
  rw [← mean_const_mul]
  refine mean_congr fun l _ ↦ ?_
  rw [mul_comm, ← mean_const_mul]
  exact mean_congr fun r _ ↦ mul_comm _ _

theorem avg_zero (q : ℝ) (N : ℕ) : avg q N (fun _ _ ↦ 0) = 0 := by
  unfold avg
  simp only [mean_const]

/-- The estimate for one height of the corner.  `R` and `R'` are the weights of the two tubes, `b`
and `b'` are zero on the walks that behave, `g` is the weight of the corner and `bad` is zero on the
corners that stand for the start. -/
theorem one_height {q ε t : ℝ} {N : ℕ} {R R' b b' : List Bool → ℝ}
    {g bad : List Bool → List Bool → ℝ} (ht : 0 ≤ t) (hR : 0 ≤ mean q N R) (hR' : 0 ≤ mean q N R')
    (h1 : ∀ l r, l.length = N → r.length = N →
      g l r * bad l r ≤ t * (R r * b r * R' l + R r * (R' l * b' l)))
    (h2 : ∀ l r, l.length = N → r.length = N →
      t * (R r * R' l) ≤ g l r + t * (R r * b r * R' l + R r * (R' l * b' l)))
    (hb : mean q N (fun r ↦ R r * b r) ≤ ε * mean q N R)
    (hb' : mean q N (fun l ↦ R' l * b' l) ≤ ε * mean q N R') :
    avg q N (fun l r ↦ g l r * bad l r) ≤ 2 * ε * (t * (mean q N R * mean q N R')) ∧
      (1 - 2 * ε) * (t * (mean q N R * mean q N R')) ≤ avg q N g := by
  have e1 : avg q N (fun l r ↦ t * (R r * b r * R' l + R r * (R' l * b' l))) =
      t * (mean q N (fun r ↦ R r * b r) * mean q N R' +
        mean q N R * mean q N fun l ↦ R' l * b' l) := by
    rw [avg_const_mul, avg_add, avg_prod q N (fun r ↦ R r * b r) R',
      avg_prod q N R fun l ↦ R' l * b' l]
  have e2 : avg q N (fun l r ↦ t * (R r * R' l)) = t * (mean q N R * mean q N R') := by
    rw [avg_const_mul, avg_prod]
  have h3 := mul_le_mul_of_nonneg_right hb hR'
  have h4 := mul_le_mul_of_nonneg_left hb' hR
  have h5 : t * (mean q N (fun r ↦ R r * b r) * mean q N R' +
      mean q N R * mean q N fun l ↦ R' l * b' l) ≤ t * (2 * ε * (mean q N R * mean q N R')) :=
    mul_le_mul_of_nonneg_left (by linarith) ht
  have h6 := avg_mono (q := q) h1
  have h7 := avg_mono (q := q) h2
  rw [e1] at h6
  rw [e2, avg_add, e1] at h7
  exact ⟨by linarith, by linarith⟩

/-! ### The sum over the heights -/

theorem mem_heights {c D ρ : ℝ} (hρ : 0 < ρ) (hD : 0 < D) {u : ℤ}
    (h : tent ((2 * (u : ℝ) / ρ - c) / D) ≠ 0) :
    u ∈ Icc ⌈ρ * (c - D) / 2⌉ ⌊ρ * (c + D) / 2⌋ := by
  have h1 := abs_lt_of_tent_ne h
  rw [abs_div, abs_of_pos hD, div_lt_one hD] at h1
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have h4 : c - D < 2 * (u : ℝ) / ρ := by linarith
  have h5 : 2 * (u : ℝ) / ρ < c + D := by linarith
  rw [lt_div_iff₀ hρ] at h4
  rw [div_lt_iff₀ hρ] at h5
  exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

/-- Only finitely many heights have a weight. -/
theorem summable_heights {c D ρ : ℝ} (hρ : 0 < ρ) (hD : 0 < D) {F : ℤ → ℝ}
    (h : ∀ u : ℤ, tent ((2 * (u : ℝ) / ρ - c) / D) = 0 → F u = 0) : Summable F := by
  refine summable_of_ne_finset_zero (s := Icc ⌈ρ * (c - D) / 2⌉ ⌊ρ * (c + D) / 2⌋) fun u hu ↦ ?_
  by_contra h1
  exact hu (mem_heights hρ hD fun h2 ↦ h1 (h u h2))

/-- The total weight of the heights is of the order `ρ`. -/
theorem heights_lower (c : ℝ) {D Q : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q) : ∃ p : ℝ, 0 < p ∧
    ∀ᶠ ρ : ℝ in atTop, p * ρ ≤ ∑' u : ℤ, Real.exp (4 * (Q / ρ) * u) *
      tent ((2 * (u : ℝ) / ρ - c) / D) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * Q * (|c| + D) := ⟨_, rfl⟩
  refine ⟨D * Real.exp (-C) / 8, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 / D)] with ρ hρ hρD
  have hρD' : 4 ≤ ρ * D := (div_le_iff₀ hD).1 hρD
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ⌈ρ * (c - D / 2) / 2⌉ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊ρ * (c + D / 2) / 2⌋ := ⟨_, rfl⟩
  have hi1 : (i : ℝ) < ρ * (c - D / 2) / 2 + 1 := by
    rw [hi]
    exact Int.ceil_lt_add_one _
  have hj1 : ρ * (c + D / 2) / 2 < (j : ℝ) + 1 := by
    rw [hj]
    exact Int.lt_floor_add_one _
  have hcard : ρ * D / 4 ≤ (#(Icc i j) : ℝ) := by
    have h1 := (Int.cast_le (R := ℝ)).2 (Int.self_le_toNat (j + 1 - i))
    rw [Int.cast_natCast, Int.cast_sub, Int.cast_add, Int.cast_one] at h1
    rw [Int.card_Icc]
    linarith
  have hterm : ∀ u ∈ Icc i j, Real.exp (-C) / 2 ≤
      Real.exp (4 * (Q / ρ) * u) * tent ((2 * (u : ℝ) / ρ - c) / D) := by
    intro u hu
    obtain ⟨h1, h2⟩ := mem_Icc.1 hu
    have h1' : ρ * (c - D / 2) / 2 ≤ u := by
      rw [hi] at h1
      exact Int.ceil_le.1 h1
    have h2' : (u : ℝ) ≤ ρ * (c + D / 2) / 2 := by
      rw [hj] at h2
      exact Int.le_floor.1 h2
    have h3 : c - D / 2 ≤ 2 * (u : ℝ) / ρ := (le_div_iff₀ hρ).2 (by linarith)
    have h4 : 2 * (u : ℝ) / ρ ≤ c + D / 2 := (div_le_iff₀ hρ).2 (by linarith)
    have h5 : 1 / 2 ≤ tent ((2 * (u : ℝ) / ρ - c) / D) := by
      refine half_le_tent ?_
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : Real.exp (-C) ≤ Real.exp (4 * (Q / ρ) * u) := by
      refine Real.exp_le_exp.2 ?_
      have e : 4 * (Q / ρ) * (u : ℝ) = 2 * Q * (2 * (u : ℝ) / ρ) := by ring
      have h7 : 2 * Q * (-(|c| + D)) ≤ 2 * Q * (2 * (u : ℝ) / ρ) :=
        mul_le_mul_of_nonneg_left (by linarith [neg_abs_le c]) (by linarith)
      rw [e, hC]
      linarith
    have h7 := mul_le_mul h6 h5 (by norm_num) (Real.exp_pos _).le
    linarith
  have hs : Summable fun u : ℤ ↦ Real.exp (4 * (Q / ρ) * u) *
      tent ((2 * (u : ℝ) / ρ - c) / D) :=
    summable_heights (c := c) hρ hD fun u h ↦ by rw [h, mul_zero]
  have h1 := card_nsmul_le_sum (Icc i j) _ _ hterm
  rw [nsmul_eq_mul] at h1
  have h2 := hs.sum_le_tsum (Icc i j) fun u _ ↦ mul_nonneg (Real.exp_pos _).le (tent_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ Real.exp (-C) / 2)
  linarith

/-! ### The function that is followed -/

theorem exists_follow {ψ : ℝ → ℝ} (hψ : Continuous ψ) (R : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ (M : ℝ≥0) (φ : ℝ → ℝ), LipschitzWith M φ ∧ ∀ t, |t| ≤ R → |φ t - ψ t| ≤ D := by
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-R) R ψ hψ.continuousOn D hD
  have e : (fun x : ℝ ↦ P.eval x) = fun x ↦ Polynomial.aeval x P :=
    funext fun x ↦ (congrFun (Polynomial.coe_aeval_eq_eval x) P).symm
  have h1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ P.eval x) (Set.Icc (-R) R) := by
    rw [e]
    exact (Polynomial.contDiff_aeval (𝕜 := ℝ) P 1).contDiffOn
  obtain ⟨M, hM⟩ := h1.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨φ, hφ, h2⟩ := hM.extend_real
  refine ⟨M, φ, hφ, fun t ht ↦ ?_⟩
  have h3 : t ∈ Set.Icc (-R) R := ⟨(abs_le.1 ht).1, (abs_le.1 ht).2⟩
  have h4 : P.eval t = φ t := h2 h3
  rw [← h4]
  exact (hP t h3).le

/-! ### When both walks behave -/

section Stands

variable {A M D L H ρ d B : ℝ} {b K N : ℕ} {f φ : ℝ → ℝ} {h : Front} {s : Bool} {u : ℤ}
  {l r : List Bool}

/-- What is followed on both sides together. -/
noncomputable def bowl (s : Bool) (D H : ℝ) (b : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sgn s * f t + 6 * D + H * max 0 (|t| - b)

theorem side_of (hfA : ∀ x, |f x| ≤ A * (1 + |x|)) (hφM : ∀ x y, |φ x - φ y| ≤ M * |x - y|)
    (hφ : ∀ t : ℝ, |t| ≤ b + 2 → |φ t - bowl s D H b f t| ≤ D) (hh : IsNear A D (b + 2) ρ f h)
    (p : Bool) :
    Side A M D H ρ b K (fun t ↦ sgn s * f (sgn p * t)) (fun t ↦ φ (sgn p * t))
      (fun x ↦ sgn s * h (out p x)) (mark p K ρ) where
  F_le t ht := by
    have h1 := hfA (sgn p * t)
    rw [abs_sgn_mul, abs_of_nonneg ht] at h1
    rw [abs_sgn_mul]
    exact h1
  φ_lip x y := by
    have h1 := hφM (sgn p * x) (sgn p * y)
    rw [← mul_sub, abs_sgn_mul] at h1
    exact h1
  φ_near t ht ht' := by
    have h1 := hφ (sgn p * t) (by rwa [abs_sgn_mul, abs_of_nonneg ht])
    unfold bowl at h1
    rw [abs_sgn_mul, abs_of_nonneg ht] at h1
    exact h1
  k_near x hx := by
    have h1 := hh.near (out p x) (by rwa [abs_cast_out])
    rw [cast_out, mul_div_assoc] at h1
    rw [mul_div_assoc, ← mul_sub, abs_sgn_mul]
    exact h1
  k_le x := by
    have h1 := hh.growth (out p x)
    rw [abs_cast_out] at h1
    rw [abs_sgn_mul]
    exact h1
  mono := mark_mono p K ρ
  zero := mark_zero p K ρ
  near := mark_near p K ρ

theorem abs_out (p : Bool) (n : ℕ) : |out p n| = (n : ℤ) := by
  have h1 : ((|out p n| : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by
    rw [Int.cast_abs, abs_cast_out, Int.cast_natCast]
  exact_mod_cast h1

/-- **If both walks behave, then the corner stands for the start.** -/
theorem stands_for (hN : Numbers A M D L H ρ b K) (hfA : ∀ x, |f x| ≤ A * (1 + |x|))
    (hφM : ∀ x y, |φ x - φ y| ≤ M * |x - y|)
    (hφ : ∀ t : ℝ, |t| ≤ b + 2 → |φ t - bowl s D H b f t| ≤ D) (hh : IsNear A D (b + 2) ρ f h)
    (hd : 12 * D ≤ d) (hB : B ≤ b) (hJ : ∀ p, mark p K ρ ((b + 1) * K) ≤ N) (hl : l.length = N)
    (hr : r.length = N) (hc : core b K φ D (D / ((b + 1 : ℕ) * K)) ρ u l r ≠ 0)
    (hE : ∀ p, Behaves (Ends A L ρ) ρ D (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ))
      (arm p l r)) :
    StandsFor s N (growthOf A + 1) d B ρ h (turn s u l r) := by
  have hρ : 0 < ρ := by linarith [hN.ρ2]
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hD := hN.D0
  have hA := hN.A0
  have hgA : 0 ≤ growthOf A := by
    unfold growthOf
    positivity
  unfold core at hc
  have h0 : tent ((2 * (u : ℝ) / ρ - φ 0) / D) ≠ 0 := left_ne_zero_of_mul hc
  have h1 := right_ne_zero_of_mul hc
  have hT : ∀ p, tube ρ (D / ((b + 1 : ℕ) * K))
      (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ)) (arm p l r) ≠ 0 := by
    intro p
    cases p
    · exact right_ne_zero_of_mul h1
    · exact left_ne_zero_of_mul h1
  have hv : ∀ p, |2 * (u : ℝ) / ρ - (fun t ↦ φ (sgn p * t)) 0| ≤ D := by
    intro p
    have h2 := abs_lt_of_tent_ne h0
    rw [abs_div, abs_of_pos hD, div_lt_one hD] at h2
    dsimp only
    rw [mul_zero]
    exact h2.le
  have key : ∀ (p : Bool) (x : ℕ), x ≤ N →
      sgn s * (h (out p x) : ℝ) ≤ sgn s * (turn s u l r (out p x) : ℝ) ∧
        ((x : ℝ) ≤ b * ρ ^ 2 → sgn s * (turn s u l r (out p x) : ℝ) ≤
          sgn s * (h (out p x) : ℝ) + 12 * D * ρ) ∧
        |(turn s u l r (out p x) : ℝ)| ≤ growthOf A * ρ * (1 + x / ρ ^ 2) := by
    intro p x hx
    have h2 := above_start (v := 2 * (u : ℝ)) hN (side_of (s := s) hfA hφM hφ hh p) (hT p) (hE p)
      (hv p) (x := x) (by rwa [length_arm hl hr])
    rw [← turn_out hl hr s p u hx, abs_sgn_mul] at h2
    exact h2
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨p, n, rfl⟩ := exists_out x
    rw [abs_out] at hx
    exact (key p n (by exact_mod_cast hx)).1
  · obtain ⟨p, n, rfl⟩ := exists_out x
    rw [abs_cast_out] at hx
    have h2 : (n : ℝ) ≤ b * ρ ^ 2 := hx.trans (mul_le_mul_of_nonneg_right hB hρ2.le)
    have h3 : n ≤ N := by
      have h4 := (abs_le.1 (mark_near p K ρ ((b + 1) * K))).1
      have hK : (0 : ℝ) < K := by exact_mod_cast hN.K0
      have h5 : (((b + 1) * K : ℕ) : ℝ) * (ρ ^ 2 / K) = (b + 1) * ρ ^ 2 := by
        have h6 : (K : ℝ) * (ρ ^ 2 / K) = ρ ^ 2 := by
          rw [← mul_div_assoc, mul_comm, mul_div_assoc, div_self hK.ne', mul_one]
        push_cast
        linear_combination (b + 1) * h6
      have h6 : (mark p K ρ ((b + 1) * K) : ℝ) ≤ N := by exact_mod_cast hJ p
      have h7 : 2 * 2 ≤ ρ * ρ := mul_le_mul hN.ρ2 hN.ρ2 zero_le_two hρ.le
      have h8 : (n : ℝ) ≤ N := by
        rw [h5] at h4
        rw [sq] at h2 h4
        linarith
      exact_mod_cast h8
    obtain ⟨h4, h5, -⟩ := key p n h3
    have h6 := h5 h2
    have h7 := mul_le_mul_of_nonneg_right hd hρ.le
    rw [← abs_sgn_mul s, mul_sub]
    exact abs_le.2 ⟨by linarith [mul_nonneg hD.le hρ.le], by linarith⟩
  · obtain ⟨p, n, rfl⟩ := exists_out x
    rw [abs_cast_out]
    have hn : 0 ≤ (n : ℝ) / ρ ^ 2 := by positivity
    have hn' := mul_nonneg hρ.le hn
    rcases le_total n N with h2 | h2
    · refine (key p n h2).2.2.trans ?_
      linarith
    · have h3 := (key p N le_rfl).2.2
      have h4 := turn_far hl hr s p u h2
      have h5 : |(turn s u l r (out p n) : ℝ)| ≤ |(turn s u l r (out p N) : ℝ)| + 1 := by
        have h6 := abs_sub_abs_le_abs_sub (turn s u l r (out p n) : ℝ) (turn s u l r (out p N))
        linarith
      have h6 : (N : ℝ) / ρ ^ 2 ≤ n / ρ ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast h2) hρ2.le
      have h7 : growthOf A * ρ * (1 + N / ρ ^ 2) ≤ growthOf A * ρ * (1 + n / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hgA hρ.le)
      have h8 := hN.ρ2
      linarith

end Stands

/-! ### The proof -/

/-- The sites that are read lie in a fixed multiple of `ρ ^ 2`. -/
theorem abs_site_le {S : Type} [Fintype S] (y : S → ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) (i : S) :
    |(place y ρ i : ℝ)| / ρ ^ 2 ≤ ∑ i, |y i| + 1 := by
  have h1 : |y i| ≤ ∑ i, |y i| :=
    single_le_sum (f := fun i ↦ |y i|) (fun i _ ↦ abs_nonneg (y i)) (mem_univ i)
  have h0 : 1 ≤ ρ ^ 2 := one_le_pow₀ hρ
  have h2 : |y i * ρ ^ 2| ≤ (∑ i, |y i|) * ρ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ρ)
  have h4 : (place y ρ i : ℝ) ≤ y i * ρ ^ 2 := Int.floor_le _
  have h5 : y i * ρ ^ 2 < place y ρ i + 1 := Int.lt_floor_add_one _
  obtain ⟨h6, h7⟩ := abs_le.1 h2
  rw [div_le_iff₀ (by linarith), add_mul, one_mul]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- See `Encloses`. -/
theorem encloses : Encloses := by
  classical
  intro A hA
  refine ⟨growthOf A + 1, ?_⟩
  intro f hf hfA s d B e hd he S _ y
  have hgA : 0 ≤ growthOf A := by
    unfold growthOf
    positivity
  -- the precision and the length of the tube
  obtain ⟨D, hD0, hD1, hDd⟩ : ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧ 12 * D ≤ d :=
    ⟨min 1 (d / 12), lt_min one_pos (by positivity), min_le_left _ _, by
      linarith [min_le_right 1 (d / 12)]⟩
  obtain ⟨ε, hε0, hε1, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 4 * ε ≤ e :=
    ⟨min (1 / 4) (e / 4), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      linarith [min_le_right (1 / 4) (e / 4)]⟩
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ 2 * Real.exp (-L) ≤ ε / 2 := by
    refine ⟨4 / ε, by positivity, ?_⟩
    have h1 : 4 / ε ≤ Real.exp (4 / ε) := by linarith [Real.add_one_le_exp (4 / ε)]
    have h2 : 0 < Real.exp (4 / ε) := Real.exp_pos _
    rw [div_le_iff₀ hε0] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ h2]
    linarith
  obtain ⟨b, hbB, hbL⟩ : ∃ b : ℕ, B ≤ b ∧ L ≤ b :=
    ⟨⌈max B L⌉₊, (le_max_left _ _).trans (Nat.le_ceil _), (le_max_right _ _).trans (Nat.le_ceil _)⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = 4 * A * (b + 3) + 2 * L := ⟨_, rfl⟩
  -- the function that is followed
  have hψ : Continuous (bowl s D H b f) := by
    change Continuous fun t ↦ sgn s * f t + 6 * D + H * max 0 (|t| - b)
    exact ((continuous_const.mul hf).add continuous_const).add
      (continuous_const.mul (continuous_const.max (continuous_abs.sub continuous_const)))
  obtain ⟨M, φ, hφ, hφψ⟩ := exists_follow hψ (b + 2) hD0
  have hφM : ∀ x y, |φ x - φ y| ≤ M * |x - y| := fun x y ↦ by
    have h1 := hφ.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at h1
  have hM0 : (0 : ℝ) ≤ M := M.2
  -- the cells
  obtain ⟨K, hK, hK0, htube⟩ := tube_ok (R := b + 1) hA hM0 hD0 hD1 (half_pos hε0) (Nat.succ_pos b)
    ⌈2 * (M : ℝ) / D⌉₊
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hMK : (M : ℝ) / K ≤ D / 2 := by
    have h1 : 2 * (M : ℝ) / D ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast hK)
    rw [div_le_iff₀ hD0] at h1
    rw [div_le_iff₀ hKr]
    linarith
  have hinc : ∀ (p : Bool) (j : ℕ), |φ (sgn p * ((j + 1 : ℕ) / K)) - φ (sgn p * ((j : ℕ) / K))| ≤
      M / K := by
    intro p j
    refine (hφM _ _).trans (le_of_eq ?_)
    have e1 : sgn p * (((j + 1 : ℕ) : ℝ) / K) - sgn p * ((j : ℝ) / K) = sgn p * (1 / K) := by
      rw [Nat.cast_add_one]
      ring
    rw [e1, abs_sgn_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / K), mul_one_div]
  have htube' : ∀ p : Bool, ∃ P : ℝ, 0 < P ∧ ∀ᶠ ρ : ℝ in atTop, ∀ N : ℕ,
      mark p K ρ ((b + 1) * K) ≤ N →
        P ≤ mean ((A + 1) / ρ) N (tube ρ (D / ((b + 1 : ℕ) * K))
          (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ))) ∧
        mean ((A + 1) / ρ) N (fun l ↦ tube ρ (D / ((b + 1 : ℕ) * K))
          (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ)) l *
            if Behaves (Ends A L ρ) ρ D (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ)) l
              then 0 else 1) ≤
          ε * mean ((A + 1) / ρ) N (tube ρ (D / ((b + 1 : ℕ) * K))
            (sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ))) := by
    intro p
    obtain ⟨P, hP, h1⟩ := htube (fun j ↦ φ (sgn p * ((j : ℕ) / K))) fun j _ ↦ hinc p j
    refine ⟨P, hP, ?_⟩
    filter_upwards [h1] with ρ h1 N hN
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = N - mark p K ρ ((b + 1) * K) := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : List (ℕ × ℝ),
        C = sideCells b K (fun t ↦ φ (sgn p * t)) (mark p K ρ) := ⟨_, rfl⟩
    have h2 : P ≤ mean ((A + 1) / ρ) (steps m C) (tube ρ (D / (((b + 1 : ℕ) : ℝ) * K)) C) ∧
        mean ((A + 1) / ρ) (steps m C) (fun l ↦ tube ρ (D / (((b + 1 : ℕ) : ℝ) * K)) C l *
          if Behaves (Ends A L ρ) ρ D C l then 0 else 1) ≤ (ε / 2 + 2 * Real.exp (-L)) *
            mean ((A + 1) / ρ) (steps m C) (tube ρ (D / (((b + 1 : ℕ) : ℝ) * K)) C) := by
      rw [hC]
      exact h1 (mark p K ρ) (mark_mono p K ρ) (mark_step p K ρ) m L
    have e1 : steps m C = N := by
      have h3 : mark p K ρ 0 + steps m C = mark p K ρ (0 + (b + 1) * K) + m := by
        rw [hC]
        exact steps_cells (mark_mono p K ρ) m 0 ((b + 1) * K)
      rw [mark_zero, Nat.zero_add, Nat.zero_add] at h3
      rw [h3, hm]
      omega
    rw [e1] at h2
    rw [← hC]
    exact ⟨h2.1, h2.2.trans (mul_le_mul_of_nonneg_right (by linarith) (mean_nonneg fun l _ ↦
      tube_nonneg _ _ _ _))⟩
  obtain ⟨P₁, hP₁, h₁⟩ := htube' true
  obtain ⟨P₀, hP₀, h₀⟩ := htube' false
  obtain ⟨p, hp, hsum⟩ := heights_lower (φ 0) hD0 (by linarith : 0 ≤ A + 1)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = D / (((b + 1 : ℕ) : ℝ) * K) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  rw [← hη] at h₁ h₀
  -- the cut-offs
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ i, |Sum.elim (spot K ((b + 1) * K)) y i| := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (growthOf A + 1) * (1 + (Y + 1)) := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    positivity
  refine ⟨Bool × Fin ((b + 1) * K + 1), inferInstance, ⟨(true, 0)⟩, spot K ((b + 1) * K),
    total K ((b + 1) * K) φ D η W s, D, b + 2, p * (P₁ * P₀) / 2, lipschitz_total hD0 hη0 hW0 s,
    compact_total hW0 s, fun z ↦ ((soft_total hD0 hη0 hW0 s).1 z).1, hD0, by positivity, ?_⟩
  filter_upwards [h₁, h₀, hsum, eventually_ge_atTop 2, eventually_ge_atTop (2 * (M : ℝ) / D)]
    with ρ h₁ h₀ hsum hρ2 hρM
  filter_upwards [eventually_ge_atTop (mark true K ρ ((b + 1) * K)),
    eventually_ge_atTop (mark false K ρ ((b + 1) * K))] with N hN₁ hN₀ h hh
  have hρ : 0 < ρ := by linarith
  have hNum : Numbers A M D L H ρ b K := by
    refine ⟨hA, hD0, hD1, hL0, hbL, hH, hK0, hM0, ?_, hρ2⟩
    have h1 : (M : ℝ) / ρ ^ 2 ≤ D / 2 := by
      rw [div_le_iff₀ hD0] at hρM
      rw [div_le_iff₀ (pow_pos hρ 2)]
      have h2 : D * ρ * 1 ≤ D * ρ * ρ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [sq]
      linarith
    rw [mul_add, mul_one_div, mul_one_div]
    linarith
  have hJ : ∀ p, mark p K ρ ((b + 1) * K) ≤ N := by
    intro p
    cases p
    · exact hN₀
    · exact hN₁
  obtain ⟨h₁P, h₁b⟩ := h₁ N hN₁
  obtain ⟨h₀P, h₀b⟩ := h₀ N hN₀
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (A + 1) / ρ := ⟨_, rfl⟩
  rw [← hq] at h₁P h₁b h₀P h₀b hsum
  -- names for the four functions of the walks
  obtain ⟨R, hR⟩ : ∃ R : List Bool → ℝ, R = tube ρ η
    (sideCells b K (fun t ↦ φ (sgn true * t)) (mark true K ρ)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : List Bool → ℝ, R' = tube ρ η
    (sideCells b K (fun t ↦ φ (sgn false * t)) (mark false K ρ)) := ⟨_, rfl⟩
  have hR0 : ∀ l, 0 ≤ R l := fun l ↦ by
    rw [hR]
    exact tube_nonneg _ _ _ _
  have hR0' : ∀ l, 0 ≤ R' l := fun l ↦ by
    rw [hR']
    exact tube_nonneg _ _ _ _
  rw [← hR] at h₁P h₁b
  rw [← hR'] at h₀P h₀b
  -- the weight and what is bad, as functions of the corner
  obtain ⟨G, hG⟩ : ∃ G : Front → ℝ, G = onFront
    (place (Sum.elim (spot K ((b + 1) * K)) y) ρ) ρ 0 (total K ((b + 1) * K) φ D η W s) := ⟨_, rfl⟩
  obtain ⟨bad, hbad⟩ : ∃ bad : Front → ℝ, bad = fun V ↦
    if StandsFor s N (growthOf A + 1) d B ρ h V then 0 else 1 := ⟨_, rfl⟩
  have hbad01 : ∀ V, 0 ≤ bad V ∧ bad V ≤ 1 := fun V ↦ by
    rw [hbad]
    dsimp only
    split_ifs <;> norm_num
  obtain ⟨t, ht⟩ : ∃ t : ℤ → ℝ, t = fun u : ℤ ↦ tent ((2 * (u : ℝ) / ρ - φ 0) / D) := ⟨_, rfl⟩
  have ht0 : ∀ u, 0 ≤ t u := fun u ↦ by
    rw [ht]
    exact tent_nonneg _
  have hcore : ∀ (u : ℤ) (l r : List Bool),
      core b K φ D η ρ u l r = t u * (R r * R' l) := fun u l r ↦ by
    rw [ht, hR, hR']
    rfl
  have hGle : ∀ (u : ℤ) (l r : List Bool), l.length = N → r.length = N →
      0 ≤ G (turn s u l r) ∧ G (turn s u l r) ≤ t u * (R r * R' l) ∧
        (StandsFor s N (growthOf A + 1) d B ρ h (turn s u l r) →
          G (turn s u l r) = t u * (R r * R' l)) := by
    intro u l r hl hr
    have e1 : G (turn s u l r) = core b K φ D η ρ u l r * ∏ i, cut W
        ((turn s u l r (place (Sum.elim (spot K ((b + 1) * K)) y) ρ i) : ℝ) / ρ) := by
      rw [hG]
      exact total_turn y hl hr s u hJ
    have h1 : 0 ≤ t u * (R r * R' l) := mul_nonneg (ht0 u) (mul_nonneg (hR0 r) (hR0' l))
    rw [e1, hcore]
    refine ⟨mul_nonneg h1 (prod_nonneg fun i _ ↦ cut_nonneg _ _), mul_le_of_le_one_right h1
      (prod_le_one (fun i _ ↦ cut_nonneg _ _) fun i _ ↦ cut_le_one _ _), fun h2 ↦ ?_⟩
    have h3 : ∏ i, cut W
        ((turn s u l r (place (Sum.elim (spot K ((b + 1) * K)) y) ρ i) : ℝ) / ρ) = 1 := by
      refine prod_eq_one fun i _ ↦ cut_eq_one hW0 ?_
      have h4 := h2.growth (place (Sum.elim (spot K ((b + 1) * K)) y) ρ i)
      have h5 := abs_site_le (Sum.elim (spot K ((b + 1) * K)) y) (by linarith : 1 ≤ ρ) i
      rw [← hY] at h5
      have h6 : (growthOf A + 1) * ρ *
          (1 + |(place (Sum.elim (spot K ((b + 1) * K)) y) ρ i : ℝ)| / ρ ^ 2) ≤
            (growthOf A + 1) * ρ * (1 + (Y + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ, hW]
      linarith
    rw [h3, mul_one]
  -- a corner that does not stand for the start has a walk that does not behave
  obtain ⟨β, hβ⟩ : ∃ β : List Bool → ℝ, β = fun l ↦ if Behaves (Ends A L ρ) ρ D
    (sideCells b K (fun t ↦ φ (sgn true * t)) (mark true K ρ)) l then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : List Bool → ℝ, β' = fun l ↦ if Behaves (Ends A L ρ) ρ D
    (sideCells b K (fun t ↦ φ (sgn false * t)) (mark false K ρ)) l then 0 else 1 := ⟨_, rfl⟩
  have hβ0 : ∀ l, 0 ≤ β l := fun l ↦ by
    rw [hβ]
    dsimp only
    split_ifs <;> norm_num
  have hβ0' : ∀ l, 0 ≤ β' l := fun l ↦ by
    rw [hβ']
    dsimp only
    split_ifs <;> norm_num
  have h₁b' : mean q N (fun l ↦ R l * β l) ≤ ε * mean q N R := by
    rw [hβ]
    exact h₁b
  have h₀b' : mean q N (fun l ↦ R' l * β' l) ≤ ε * mean q N R' := by
    rw [hβ']
    exact h₀b
  have hE0 : ∀ (u : ℤ) (l r : List Bool),
      0 ≤ t u * (R r * β r * R' l + R r * (R' l * β' l)) := fun u l r ↦
    mul_nonneg (ht0 u) (add_nonneg (mul_nonneg (mul_nonneg (hR0 r) (hβ0 r)) (hR0' l))
      (mul_nonneg (hR0 r) (mul_nonneg (hR0' l) (hβ0' l))))
  have hdich : ∀ (u : ℤ) (l r : List Bool), l.length = N → r.length = N →
      ¬ StandsFor s N (growthOf A + 1) d B ρ h (turn s u l r) →
        t u * (R r * R' l) ≤ t u * (R r * β r * R' l + R r * (R' l * β' l)) := by
    intro u l r hl hr hn
    by_cases hB₁ : Behaves (Ends A L ρ) ρ D
        (sideCells b K (fun t ↦ φ (sgn true * t)) (mark true K ρ)) r
    · by_cases hB₀ : Behaves (Ends A L ρ) ρ D
          (sideCells b K (fun t ↦ φ (sgn false * t)) (mark false K ρ)) l
      · have h2 : core b K φ D η ρ u l r = 0 := by
          by_contra h3
          have h4 : core b K φ D (D / (((b + 1 : ℕ) : ℝ) * K)) ρ u l r ≠ 0 := by
            rw [← hη]
            exact h3
          refine hn (stands_for hNum hfA hφM hφψ hh hDd hbB hJ hl hr h4 fun p ↦ ?_)
          cases p
          · exact hB₀
          · exact hB₁
        rw [← hcore, h2]
        exact hE0 u l r
      · have h2 : β' l = 1 := by
          rw [hβ']
          exact if_neg hB₀
        refine mul_le_mul_of_nonneg_left ?_ (ht0 u)
        rw [h2, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (hR0 r) (hβ0 r)) (hR0' l))
    · have h2 : β r = 1 := by
        rw [hβ]
        exact if_neg hB₁
      refine mul_le_mul_of_nonneg_left ?_ (ht0 u)
      rw [h2, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (hR0 r) (mul_nonneg (hR0' l) (hβ0' l)))
  -- the two means for one height
  have hT : 0 ≤ mean q N R := hP₁.le.trans h₁P
  have hT' : 0 ≤ mean q N R' := hP₀.le.trans h₀P
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = mean q N R * mean q N R' := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg hT hT'
  have hXP : P₁ * P₀ ≤ X := by
    rw [hX]
    exact mul_le_mul h₁P h₀P hP₀.le hT
  have hone : ∀ u : ℤ,
      avg q N (fun l r ↦ G (turn s u l r) * bad (turn s u l r)) ≤ 2 * ε * (t u * X) ∧
        (1 - 2 * ε) * (t u * X) ≤ avg q N fun l r ↦ G (turn s u l r) := by
    intro u
    rw [hX]
    refine one_height (ht0 u) hT hT' (b := β) (b' := β') (fun l r hl hr ↦ ?_)
      (fun l r hl hr ↦ ?_) h₁b' h₀b'
    · obtain ⟨g0, g1, -⟩ := hGle u l r hl hr
      by_cases h1 : StandsFor s N (growthOf A + 1) d B ρ h (turn s u l r)
      · have h2 : bad (turn s u l r) = 0 := by
          rw [hbad]
          exact if_pos h1
        rw [h2, mul_zero]
        exact hE0 u l r
      · exact ((mul_le_of_le_one_right g0 (hbad01 _).2).trans g1).trans (hdich u l r hl hr h1)
    · obtain ⟨g0, -, g2⟩ := hGle u l r hl hr
      by_cases h1 : StandsFor s N (growthOf A + 1) d B ρ h (turn s u l r)
      · rw [g2 h1]
        exact le_add_of_nonneg_right (hE0 u l r)
      · exact (hdich u l r hl hr h1).trans (le_add_of_nonneg_left g0)
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ, a = fun u ↦ avg q N fun l r ↦ G (turn s u l r) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℝ,
      c = fun u ↦ avg q N fun l r ↦ G (turn s u l r) * bad (turn s u l r) := ⟨_, rfl⟩
  have hc1 : ∀ u, c u ≤ 2 * ε * (t u * X) := fun u ↦ by
    rw [hc]
    exact (hone u).1
  have ha1 : ∀ u, (1 - 2 * ε) * (t u * X) ≤ a u := fun u ↦ by
    rw [ha]
    exact (hone u).2
  have ha2 : ∀ u, a u ≤ t u * X := fun u ↦ by
    have h1 : avg q N (fun l r ↦ G (turn s u l r)) ≤ avg q N fun l r ↦ t u * (R r * R' l) :=
      avg_mono fun l r hl hr ↦ (hGle u l r hl hr).2.1
    rw [avg_const_mul, avg_prod, ← hX] at h1
    rw [ha]
    exact h1
  have ha0 : ∀ u, 0 ≤ a u := fun u ↦ by
    have h1 : avg q N (fun _ _ ↦ 0) ≤ avg q N fun l r ↦ G (turn s u l r) :=
      avg_mono fun l r hl hr ↦ (hGle u l r hl hr).1
    rw [avg_zero] at h1
    rw [ha]
    exact h1
  have hc0 : ∀ u, 0 ≤ c u := fun u ↦ by
    have h1 : avg q N (fun _ _ ↦ 0) ≤
        avg q N fun l r ↦ G (turn s u l r) * bad (turn s u l r) :=
      avg_mono fun l r hl hr ↦ mul_nonneg (hGle u l r hl hr).1 (hbad01 _).1
    rw [avg_zero] at h1
    rw [hc]
    exact h1
  have htX : ∀ u, 0 ≤ t u * X := fun u ↦ mul_nonneg (ht0 u) hX0
  have ha3 : ∀ u, t u * (X / 2) ≤ a u := fun u ↦ by
    have h1 := mul_le_mul_of_nonneg_right hε1 (htX u)
    linarith [ha1 u]
  have hca : ∀ u, c u ≤ e * a u := fun u ↦ by
    have h1 := mul_le_mul_of_nonneg_left (ha3 u) (by linarith : 0 ≤ 4 * ε)
    have h2 := mul_le_mul_of_nonneg_right hεe (ha0 u)
    linarith [hc1 u]
  -- the sums over the heights converge
  have hzero : ∀ u : ℤ, tent ((2 * (u : ℝ) / ρ - φ 0) / D) = 0 → t u = 0 := fun u h1 ↦ by
    rw [ht]
    exact h1
  have s0 : Summable fun u : ℤ ↦ Real.exp (4 * q * u) * t u :=
    summable_heights (c := φ 0) hρ hD0 fun u h1 ↦ by rw [hzero u h1, mul_zero]
  have s1 : Summable fun u : ℤ ↦ Real.exp (4 * q * u) * a u :=
    summable_heights (c := φ 0) hρ hD0 fun u h1 ↦ by
      have h2 := ha2 u
      rw [hzero u h1, zero_mul] at h2
      rw [le_antisymm h2 (ha0 u), mul_zero]
  have s2 : Summable fun u : ℤ ↦ Real.exp (4 * q * u) * c u :=
    summable_heights (c := φ 0) hρ hD0 fun u h1 ↦ by
      have h2 := hc1 u
      rw [hzero u h1, zero_mul, mul_zero] at h2
      rw [le_antisymm h2 (hc0 u), mul_zero]
  -- back to sums over all corners
  have S1 : Summable fun V ↦ boxWeight N (-(sgn s * q)) (sgn s * q) V * G V := by
    refine summable_turn s ((summable_congr fun u ↦ ?_).2 s1)
    have h1 : (mean q N fun l ↦ mean q N fun r ↦ |G (turn s u l r)|) = a u := by
      rw [ha]
      change _ = mean q N fun l ↦ mean q N fun r ↦ G (turn s u l r)
      exact mean_congr fun l hl ↦ mean_congr fun r hr ↦ abs_of_nonneg (hGle u l r hl hr).1
    rw [h1]
  have S2 : Summable fun V ↦ boxWeight N (-(sgn s * q)) (sgn s * q) V * (G V * bad V) := by
    refine summable_turn (F := fun V ↦ G V * bad V) s ((summable_congr fun u ↦ ?_).2 s2)
    have h1 : (mean q N fun l ↦ mean q N fun r ↦ |G (turn s u l r) * bad (turn s u l r)|) =
        c u := by
      rw [hc]
      change _ = mean q N fun l ↦ mean q N fun r ↦ G (turn s u l r) * bad (turn s u l r)
      exact mean_congr fun l hl ↦ mean_congr fun r hr ↦
        abs_of_nonneg (mul_nonneg (hGle u l r hl hr).1 (hbad01 _).1)
    rw [h1]
  have E1 : ∑' V, boxWeight N (-(sgn s * q)) (sgn s * q) V * G V =
      ∑' u : ℤ, Real.exp (4 * q * u) * a u := by
    rw [tsum_turn s S1, ha]
    rfl
  have E2 : ∑' V, boxWeight N (-(sgn s * q)) (sgn s * q) V * (G V * bad V) =
      ∑' u : ℤ, Real.exp (4 * q * u) * c u := by
    rw [tsum_turn (F := fun V ↦ G V * bad V) s S2, hc]
    rfl
  have e1 : -(sgn s * (A + 1)) / ρ = -(sgn s * q) := by
    rw [hq]
    ring
  have e2 : sgn s * (A + 1) / ρ = sgn s * q := by
    rw [hq]
    ring
  have lower : p * (P₁ * P₀) / 2 * ρ ≤ ∑' u : ℤ, Real.exp (4 * q * u) * a u := by
    have h1 : ∑' u : ℤ, Real.exp (4 * q * u) * t u * (X / 2) ≤
        ∑' u : ℤ, Real.exp (4 * q * u) * a u := by
      refine Summable.tsum_le_tsum (fun u ↦ ?_) (s0.mul_right _) s1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ha3 u) (Real.exp_pos _).le
    rw [tsum_mul_right] at h1
    have h2 : p * ρ ≤ ∑' u : ℤ, Real.exp (4 * q * u) * t u := by
      rw [ht]
      exact hsum
    have h3 : p * ρ * (P₁ * P₀ / 2) ≤ (∑' u : ℤ, Real.exp (4 * q * u) * t u) * (X / 2) :=
      mul_le_mul h2 (by linarith) (by positivity) ((mul_pos hp hρ).le.trans h2)
    linarith
  have upper : ∑' u : ℤ, Real.exp (4 * q * u) * c u ≤
      e * ∑' u : ℤ, Real.exp (4 * q * u) * a u := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun u ↦ ?_) s2 (s1.mul_left _)
    have h1 := mul_le_mul_of_nonneg_left (hca u) (Real.exp_pos (4 * q * u)).le
    linarith
  rw [← E1] at lower
  rw [← E1, ← E2, hbad] at upper
  rw [hG] at S1 lower upper
  rw [← e1, ← e2] at S1 lower upper
  exact ⟨S1, lower, upper⟩

end FiniteRangeExclusion.Growth.Starts
