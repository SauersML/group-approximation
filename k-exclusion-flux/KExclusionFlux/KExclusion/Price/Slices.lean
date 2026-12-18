/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Rows
public import KExclusionFlux.KExclusion.Price.Straight
public import KExclusionFlux.KExclusion.Price.Tubes

/-!
# Along an end of the cone a tube has hardly any excess

Let `e` be an end of the cone.  Consider tubes along the direction `e` whose width is a small, but
fixed, share `r` of their length `n`.  Cut the least excess of a way through the tube, in units of
`R n`, off at `-s` and `s`.  Then its mean is at most `η`, for every `η > 0`, if first `s` is large,
then `r` is small and then `n` is large (`Cone.exists_slices`).

Take a nearly best way in the direction `e` through `N` slices of time of the length `n`, for `N`
much larger than everything else.  Its excess is small compared with `N`.  By `exists_straight` it
is nearly straight: in nearly all slices it stays near the line of direction `e` through the place
where it enters the slice, and so in one of a few tubes.  In such a *calm* slice it pays at least
what the tube costs.  In the others, and for very low tubes, it pays at least minus the dip of the
slab, and slow ways do not meet many large dips.  The way changes its tube so rarely that the sum of
the prices of its tubes is about its mean (`real_exists_way_le`).  So this mean is small.

Two ideas are taken from the work on first passage percolation: a very long best way along an end of
the cone, which has to keep to its row, and the comparison of the prices of its pieces with
independent ones, because rows that change slowly are few.  See
OpenAI, *Strict convexity and differentiability of the planar exponential first-passage limit shape*
(24 September 2026), and S. Armstrong and A. Bou-Rabee, *Geodesics and the limit shape in planar
first-passage percolation* (28 November 2026), Part V.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open Finset (range)
open scoped Topology

namespace KExclusionFlux.KExclusion.Price

variable {a b w lo hi β ε e : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ}

/-! ### Large dips along slow ways -/

theorem Cone.farIndependent_dip (h : Cone a b w lo hi g) {A : ℕ} (hA : w ≤ min a b * A) {n : ℕ}
    (hn : 1 ≤ n) (R₀ : ℝ) : FarIndependent (2 * A + 3)
      (fun j i ω ↦ dip a b w (j * n) n (i * n) ω / R₀) blockLaw := by
  intro F hF
  refine iIndepFun_of_disjoint
    (A := fun p : F ↦ block (p.1.2 * n) ((A + 1) * n) (p.1.1 * n) n) ?_
    (fun p ↦ (hasMoments_dip h.a_pos.le h.b_pos.le w _ _ _).1.div_const _) fun p ω ω' hω ↦ ?_
  · intro p q hpq
    refine disjoint_block ?_
    rcases hF p.1 p.2 q.1 q.2 fun h₁ ↦ hpq (Subtype.ext h₁) with h₁ | h₁
    · rcases lt_trichotomy p.1.1 q.1.1 with h₂ | h₂ | h₂
      · have h₃ : (p.1.1 + 1) * n ≤ q.1.1 * n := Nat.mul_le_mul_right n h₂
        rw [add_mul, one_mul] at h₃
        exact Or.inl h₃
      · omega
      · have h₃ : (q.1.1 + 1) * n ≤ p.1.1 * n := Nat.mul_le_mul_right n h₂
        rw [add_mul, one_mul] at h₃
        exact Or.inr (Or.inl h₃)
    · refine Or.inr (Or.inr ?_)
      have h₂ : p.1.2 * (n : ℤ) - q.1.2 * n = (p.1.2 - q.1.2) * n := by ring
      rw [h₂, Int.natAbs_mul, Int.natAbs_natCast]
      have h₃ := Nat.mul_le_mul_right n h₁
      have h₄ : (2 * A + 3) * n = 2 * ((A + 1) * n) + n := by ring
      omega
  · exact congrArg (fun x : ℝ ↦ x / R₀) (dip_congr h.a_pos.le h.b_pos.le hA hω)

/-- **Slow ways do not meet many large dips.** -/
theorem Cone.exists_dips_small (h : Cone a b w lo hi g) (hε : 0 ≤ ε) (hβ : 0 < β - ε)
    (hβ' : β + ε < 1) {t : ℝ} (ht : 0 < t) : ∃ S₀ : ℝ, ∀ s, S₀ ≤ s → 0 < s →
      ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R → ∀ n N : ℕ, 1 ≤ n → 1 ≤ N →
        blockLaw.real {ω | ∃ i, IsWay (6 * N) N i ∧
          t * N ≤ ∑ j ∈ range N, max (dip a b w (j * n) n (i j * n) ω / R n - s) 0} ≤ 1 / 8 := by
  have hab : 0 < min a b := lt_min h.a_pos h.b_pos
  obtain ⟨κ, C, hκ, hC, hlow⟩ := h.exists_lower hε hβ hβ'
  obtain ⟨A, hA⟩ := exists_nat_ge (w / min a b)
  rw [div_le_iff₀ hab, mul_comm] at hA
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = wayConst (2 * A + 3) κ C * 7 / t := ⟨_, rfl⟩
  have t₁ : Tendsto (fun s : ℝ ↦ W * s ^ (-(κ / 2 - 1))) atTop (𝓝 (W * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul W
  rw [mul_zero] at t₁
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (t₁.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨S₀, fun s hs hs₀ R hR n N hn hN ↦ ?_⟩
  have n₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hRn : 0 < R n := hR.pos hn
  have h₁ := measure_exists_way_le (μ := blockLaw)
    (Z := fun j i ω ↦ dip a b w (j * n) n (i * n) ω / R n) (R := 2 * A + 3) (κ := κ) (C₀ := C)
    (s := s) (fun j i ↦ (hasMoments_dip h.a_pos.le h.b_pos.le w _ _ _).1.div_const _) (by omega)
    (h.farIndependent_dip hA hn (R n)) hκ (by linarith) hs₀ (fun u hu j i ↦ by
      refine (measureReal_mono fun ω hω ↦ ?_).trans
        ((hlow R hR).2 n hn (j * n) (i * n) u (hs₀.trans_le hu))
      have h₂ : u < dip a b w (j * n) n (i * n) ω / R n := hω
      rw [lt_div_iff₀ hRn] at h₂
      exact h₂.le) (6 * N) N (mul_pos ht n₀)
  have h₂ : wayConst (2 * A + 3) κ C * s ^ (1 - κ / 2) * (N + (6 * N : ℕ)) / (t * N) =
      W * s ^ (-(κ / 2 - 1)) := by
    have h₃ : 1 - κ / 2 = -(κ / 2 - 1) := by ring
    rw [h₃, hW, div_eq_iff (mul_pos ht n₀).ne', Nat.cast_mul, Nat.cast_ofNat]
    have h₄ : wayConst (2 * A + 3) κ C * 7 / t * s ^ (-(κ / 2 - 1)) * (t * N) =
        wayConst (2 * A + 3) κ C * s ^ (-(κ / 2 - 1)) * (N + 6 * N) * (t * t⁻¹) := by ring
    rw [h₄, mul_inv_cancel₀ ht.ne', mul_one]
  rw [h₂] at h₁
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (h₁.trans (ENNReal.ofReal_le_ofReal (hS₀ s hs).le))

/-! ### Bounded variables along all rows -/

/-- **With few changes of the row all sums are about as large as their means.** -/
theorem exists_rows_small {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r, 0 < r → r ≤ r₀ → ∃ N₀ : ℕ, ∀ N D : ℕ, N₀ ≤ N → (D : ℝ) ≤ 6 * r * N →
      ∀ (Y : ℕ → ℤ → Blocks → ℝ) (m : ℝ), (∀ j i, Measurable (Y j i)) →
        (∀ i : ℕ → ℤ, iIndepFun (fun j ↦ Y j (i j)) blockLaw) → (∀ j i ω, |Y j i ω| ≤ s) →
        (∀ j i, m ≤ ∫ ω, Y j i ω ∂blockLaw) →
          blockLaw.real {ω | ∃ i : ℕ → ℤ, i 0 = 0 ∧
            ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D ∧
              ∑ j ∈ range N, Y j (i j) ω ≤ N * (m - δ)} ≤ 1 / 4 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = δ ^ 2 / (2 * s ^ 2) := ⟨_, rfl⟩
  have hθ₀ : 0 < θ := by
    rw [hθ]
    positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = min (1 / 2) (θ / 16) := ⟨_, rfl⟩
  have hx₀ : 0 < x := by
    rw [hx]
    exact lt_min (by norm_num) (by linarith)
  have hx₁ : x ≤ 1 / 2 := by
    rw [hx]
    exact min_le_left _ _
  have hx₂ : x ≤ θ / 16 := by
    rw [hx]
    exact min_le_right _ _
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = -Real.log x := ⟨_, rfl⟩
  have hL₀ : 0 ≤ L := by
    rw [hL]
    exact neg_nonneg.2 (Real.log_nonpos hx₀.le (by linarith))
  have hL₁ : 0 < 24 * (L + 1) := by linarith
  refine ⟨θ / (24 * (L + 1)), div_pos hθ₀ hL₁, fun r hr hr₁ ↦ ?_⟩
  rw [le_div_iff₀ hL₁] at hr₁
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (8 / θ)
  refine ⟨N₀, fun N D hN hD Y m hY hind hb hm ↦ ?_⟩
  have n₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hθN : 8 ≤ θ * N := by
    rw [div_le_iff₀ hθ₀, mul_comm] at hN₀
    exact hN₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN) hθ₀.le)
  have h₁ := real_exists_way_le hY hind hs hb hm hδ.le hx₀ hx₁ D N
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = blockLaw.real {ω | ∃ i : ℕ → ℤ, i 0 = 0 ∧
      ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D ∧
        ∑ j ∈ range N, Y j (i j) ω ≤ N * (m - δ)} := ⟨_, rfl⟩
  rw [← hP] at h₁ ⊢
  have h₂ : x ^ D = Real.exp (-(D * L)) := by
    have h₃ : -(D * L) = D * Real.log x := by
      rw [hL]
      ring
    rw [h₃, Real.exp_nat_mul, Real.exp_log hx₀]
  have h₄ : P ≤ Real.exp (4 * x * N - δ ^ 2 * N / (2 * s ^ 2)) * Real.exp (D * L) := by
    have h₅ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (D * L)).le
    rwa [h₂, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h₅
  have h₅ : δ ^ 2 * N / (2 * s ^ 2) = θ * N := by
    rw [hθ]
    ring
  rw [h₅, ← Real.exp_add] at h₄
  have h₆ : 4 * x * N - θ * N + D * L ≤ -4 := by
    have h₇ := mul_le_mul_of_nonneg_right hx₂ n₀
    have h₈ := mul_le_mul_of_nonneg_right hD hL₀
    have h₉ := mul_le_mul_of_nonneg_right hr₁ n₀
    have h₁₀ := mul_nonneg hr.le n₀
    linarith
  have h₇ : Real.exp (-4) ≤ 1 / 4 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
  exact h₄.trans ((Real.exp_le_exp.2 h₆).trans h₇)

/-! ### One reading of the clocks -/

theorem sum_slices (F : ℕ → ℝ) (N M : ℕ) :
    ∑ j ∈ range N, ∑ i ∈ range M, F (j * M + i) = ∑ k ∈ range (N * M), F k := by
  induction N with
  | zero => rw [Nat.zero_mul, Finset.sum_range_zero, Finset.sum_range_zero]
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]

/-- The excess of a way through equal pieces of time is at most the sum over the pieces. -/
theorem excess_le_sum_pieces (ha : 0 ≤ a) (hb : 0 ≤ b) (w : ℝ) (ω : Blocks) (m f : ℕ)
    (y : ℕ → ℤ) (M : ℕ) : excess a b w ω m (M * f) (y 0) (y M) ≤
      ∑ i ∈ range M, excess a b w ω (m + i * f) f (y i) (y (i + 1)) := by
  have h₁ := price_sum_le ha hb exists_mem_univ ω m f y M
  unfold excess
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  linarith

theorem abs_sub_le_add (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  have h := abs_add_le x (-y)
  rwa [abs_neg, ← sub_eq_add_neg] at h

/-- Up to each of its places a way swerves at most by the sum over its pieces. -/
theorem abs_sub_le_sum (y : ℕ → ℤ) (c : ℝ) {i M : ℕ} (hi : i ≤ M) :
    |(y i : ℝ) - y 0 - c * i| ≤ ∑ l ∈ range M, |(y (l + 1) : ℝ) - y l - c| := by
  have h₁ : (y i : ℝ) - y 0 - c * i = ∑ l ∈ range i, ((y (l + 1) : ℝ) - y l - c) := by
    have h₂ := Finset.sum_range_sub (fun l ↦ (y l : ℝ)) i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, h₂]
    ring
  rw [h₁]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hi) fun _ _ _ ↦ abs_nonneg _)

/-- **What a nearly straight way pays in the slices.** -/
theorem Cone.exists_rows_of_way (h : Cone a b w lo hi g) (he : |e| ≤ 1) {N M f ρ : ℕ} (hM : 1 ≤ M)
    (hf : 1 ≤ f) (hρ : 2 ≤ ρ) (hfρ : 2 * f ≤ ρ) {H δ s R₀ : ℝ} (hH : 0 < H)
    (hH' : H + w * f ≤ min a b * (ρ / 4)) (hδ : δ ≤ 1) (hs : 0 ≤ s) (hR₀ : 0 < R₀) {ω : Blocks}
    {z : ℕ → ℤ} (z₀ : z 0 = 0)
    (h₁ : ∑ k ∈ range (N * M), excess a b w ω (k * f) f (z k) (z (k + 1)) ≤ δ * (N * M))
    (h₂ : ∑ k ∈ range (N * M), |(z (k + 1) : ℝ) - z k - e * f| ≤ δ * (N * (M * f)))
    (h₃ : ∑ k ∈ range (N * M), max (excess a b w ω (k * f) f (z k) (z (k + 1))) 0 ≤
      δ * (N * (M * f))) :
    ∃ i i' : ℕ → ℤ, i 0 = 0 ∧
      ((∑ j ∈ range N, (i (j + 1) - i j).natAbs : ℕ) : ℝ) ≤ 3 * ((δ * (N * (M * f)) + N) / ρ) ∧
      IsWay (6 * N) N i' ∧
      ∑ j ∈ range N, clip s (-depth a b w e ρ (⌊e * (j * (M * f) : ℕ)⌋ + i j * ρ) (j * (M * f))
          (M * f) ω / R₀) ≤
        δ * (N * M) / R₀ +
          ∑ j ∈ range N, max (dip a b w (j * (M * f)) (M * f) (i' j * (M * f : ℕ)) ω / R₀ - s) 0 +
          2 * s * (4 * (δ * (N * (M * f))) / ρ + δ * (N * (M * f)) / H) := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M * f := ⟨_, rfl⟩
  have hn₁ : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hM hf
  have hnR : (n : ℝ) = M * f := by rw [hn, Nat.cast_mul]
  have n₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
  have ρ₀ : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  rw [← hnR] at h₂ h₃ ⊢
  rw [← hn]
  -- the sums over the slices
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun k ↦ excess a b w ω (k * f) f (z k) (z (k + 1)) := ⟨_, rfl⟩
  have x₀ : ∀ k, x k = excess a b w ω (k * f) f (z k) (z (k + 1)) := fun k ↦ by rw [hx]
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun j ↦ ∑ i ∈ range M,
      |(z (j * M + (i + 1)) : ℝ) - z (j * M + i) - e * f| := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun j ↦ ∑ i ∈ range M, max (x (j * M + i)) 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun j ↦ ∑ i ∈ range M, x (j * M + i) := ⟨_, rfl⟩
  have S₀ : ∀ j, 0 ≤ S j := fun j ↦ by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have T₀ : ∀ j, 0 ≤ T j := fun j ↦ by
    rw [hT]
    exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have sS : ∑ j ∈ range N, S j ≤ δ * (N * n) := by
    rw [hS]
    exact (sum_slices (fun k ↦ |(z (k + 1) : ℝ) - z k - e * f|) N M).le.trans h₂
  have sT : ∑ j ∈ range N, T j ≤ δ * (N * n) := by
    rw [hT, hx]
    exact (sum_slices (fun k ↦ max (excess a b w ω (k * f) f (z k) (z (k + 1))) 0) N M).le.trans h₃
  have sX : ∑ j ∈ range N, X j ≤ δ * (N * M) := by
    rw [hX, hx]
    exact (sum_slices (fun k ↦ excess a b w ω (k * f) f (z k) (z (k + 1))) N M).le.trans h₁
  -- the way inside a slice
  have swerve : ∀ j i, i ≤ M →
      |(z (j * M + i) : ℝ) - z (j * M) - e * (i * f : ℕ)| ≤ S j := by
    intro j i hi
    have h₄ := abs_sub_le_sum (fun i ↦ z (j * M + i)) (e * f) hi
    have h₅ : e * f * (i : ℝ) = e * (i * f : ℕ) := by
      rw [Nat.cast_mul]
      ring
    rw [h₅] at h₄
    rw [hS]
    exact h₄
  have step : ∀ j, |(z ((j + 1) * M) : ℝ) - z (j * M) - e * n| ≤ S j := by
    intro j
    have h₄ := swerve j M le_rfl
    have h₅ : (j + 1) * M = j * M + M := by ring
    rw [← hn] at h₄
    rw [h₅]
    exact h₄
  have en : |e * (n : ℝ)| ≤ n := by
    rw [abs_mul, abs_of_pos n₀]
    exact mul_le_of_le_one_left n₀.le he
  -- the rows
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℝ, p = fun j ↦ ((z (j * M) : ℝ) - ⌊e * (j * n : ℕ)⌋) / ρ := ⟨_, rfl⟩
  have p₀ : p 0 = 0 := by
    rw [hp]
    simp [z₀]
  obtain ⟨i, i₀, i₁, i₂⟩ := exists_rows p p₀
  have p₁ : ∀ j, |p (j + 1) - p j| ≤ (S j + 1) / ρ := by
    intro j
    have h₄ : p (j + 1) - p j = ((z ((j + 1) * M) : ℝ) - z (j * M) - e * n -
        ((⌊e * ((j + 1) * n : ℕ)⌋ - e * ((j + 1) * n : ℕ)) -
          (⌊e * (j * n : ℕ)⌋ - e * (j * n : ℕ)))) / ρ := by
      rw [hp]
      change ((z ((j + 1) * M) : ℝ) - ⌊e * ((j + 1) * n : ℕ)⌋) / ρ -
        ((z (j * M) : ℝ) - ⌊e * (j * n : ℕ)⌋) / ρ = _
      rw [← sub_div]
      congr 1
      rw [Nat.cast_mul (j + 1) n, Nat.cast_mul j n, Nat.cast_add, Nat.cast_one]
      ring
    rw [h₄, abs_div, abs_of_pos ρ₀]
    refine div_le_div_of_nonneg_right ?_ ρ₀.le
    have h₅ := Int.floor_le (e * (((j + 1) * n : ℕ) : ℝ))
    have h₆ := Int.lt_floor_add_one (e * (((j + 1) * n : ℕ) : ℝ))
    have h₇ := Int.floor_le (e * ((j * n : ℕ) : ℝ))
    have h₈ := Int.lt_floor_add_one (e * ((j * n : ℕ) : ℝ))
    refine (abs_sub_le_add _ _).trans (add_le_add (step j) ?_)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the wide rows
  obtain ⟨p', hp'⟩ : ∃ p' : ℕ → ℝ, p' = fun j ↦ (z (j * M) : ℝ) / n := ⟨_, rfl⟩
  have p₀' : p' 0 = 0 := by
    rw [hp']
    simp [z₀]
  obtain ⟨i', i₀', i₁', i₂'⟩ := exists_rows p' p₀'
  have p₁' : ∀ j, |p' (j + 1) - p' j| ≤ (S j + n) / n := by
    intro j
    have h₄ : p' (j + 1) - p' j =
        ((z ((j + 1) * M) : ℝ) - z (j * M) - e * n + e * n) / n := by
      rw [hp']
      change (z ((j + 1) * M) : ℝ) / n - (z (j * M) : ℝ) / n = _
      rw [← sub_div]
      congr 1
      ring
    rw [h₄, abs_div, abs_of_pos n₀]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (step j) en)) n₀.le
  refine ⟨i, i', i₀, ?_, ?_, ?_⟩
  · refine (i₂ N).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (Finset.sum_le_sum fun j _ ↦ p₁ j).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    exact div_le_div_of_nonneg_right (add_le_add sS le_rfl) ρ₀.le
  · have h₄ : ((∑ j ∈ range N, (i' (j + 1) - i' j).natAbs : ℕ) : ℝ) ≤ ((6 * N : ℕ) : ℝ) := by
      refine (i₂' N).trans ?_
      have h₅ : ∑ j ∈ range N, |p' (j + 1) - p' j| ≤ 2 * N := by
        refine (Finset.sum_le_sum fun j _ ↦ p₁' j).trans ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, div_le_iff₀ n₀]
        have h₆ : δ * (N * (n : ℝ)) ≤ 1 * (N * n) :=
          mul_le_mul_of_nonneg_right hδ (mul_nonneg (Nat.cast_nonneg N) n₀.le)
        linarith
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith
    unfold IsWay
    rw [i₀', Int.natAbs_zero, Nat.zero_add]
    exact_mod_cast h₄
  · -- each slice
    have slice : ∀ j, clip s (-depth a b w e ρ (⌊e * (j * n : ℕ)⌋ + i j * ρ) (j * n) n ω / R₀) ≤
        X j / R₀ + max (dip a b w (j * n) n (i' j * (n : ℕ)) ω / R₀ - s) 0 +
          2 * s * (4 * S j / ρ + T j / H) := by
      intro j
      have times : ∀ i, (j * M + i) * f = j * n + i * f := fun i ↦ by
        rw [hn]
        ring
      have e₁ : X j = ∑ i ∈ range M, excess a b w ω (j * n + i * f) f (z (j * M + i))
          (z (j * M + (i + 1))) := by
        rw [hX, hx]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change excess a b w ω ((j * M + i) * f) f (z (j * M + i)) (z (j * M + (i + 1))) = _
        rw [times]
      -- the dip
      have low : -dip a b w (j * n) n (i' j * (n : ℕ)) ω ≤ X j := by
        have h₄ : |z (j * M + 0) - i' j * (n : ℕ)| ≤ (n : ℤ) := by
          have h₅ : |(z (j * M) : ℝ) / n - i' j| ≤ 1 := by
            have h₆ := i₁' j
            rw [hp'] at h₆
            exact h₆
          have h₇ : |(z (j * M) : ℝ) - i' j * n| ≤ n := by
            have h₈ : (z (j * M) : ℝ) - i' j * n = ((z (j * M) : ℝ) / n - i' j) * n := by
              rw [sub_mul, div_mul_cancel₀ _ n₀.ne']
            rw [h₈, abs_mul, abs_of_pos n₀]
            exact mul_le_of_le_one_left n₀.le h₅
          rw [Nat.add_zero]
          exact_mod_cast h₇
        have h₅ := h.neg_dip_le_excess ω (j * n) hn₁ h₄ (z (j * M + M))
        have h₆ := excess_le_sum_pieces ha hb w ω (j * n) f (fun i ↦ z (j * M + i)) M
        rw [← hn] at h₆
        rw [e₁]
        exact h₅.trans h₆
      have low' : -(dip a b w (j * n) n (i' j * (n : ℕ)) ω / R₀) ≤ X j / R₀ := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right low hR₀.le
      have q₁ : 0 ≤ 4 * S j / ρ := div_nonneg (mul_nonneg (by norm_num) (S₀ j)) ρ₀.le
      have q₂ : 0 ≤ T j / H := div_nonneg (T₀ j) hH.le
      by_cases calm : S j ≤ ρ / 4 ∧ T j < H
      · obtain ⟨c₁, c₂⟩ := calm
        have h₄ : -depth a b w e ρ (⌊e * (j * n : ℕ)⌋ + i j * ρ) (j * n) n ω ≤ X j := by
          have c₃ : |(z (j * M + 0) : ℝ) - ((⌊e * (j * n : ℕ)⌋ + i j * ρ : ℤ) : ℝ)| ≤ ρ := by
            have h₆ : |((z (j * M) : ℝ) - ⌊e * (j * n : ℕ)⌋) / ρ - i j| ≤ 1 := by
              have h₇ := i₁ j
              rw [hp] at h₇
              exact h₇
            have h₈ : (z (j * M + 0) : ℝ) - ((⌊e * (j * n : ℕ)⌋ + i j * ρ : ℤ) : ℝ) =
                (((z (j * M) : ℝ) - ⌊e * (j * n : ℕ)⌋) / ρ - i j) * ρ := by
              rw [sub_mul, div_mul_cancel₀ _ ρ₀.ne', Nat.add_zero, Int.cast_add, Int.cast_mul,
                Int.cast_natCast]
              ring
            rw [h₈, abs_mul, abs_of_pos ρ₀]
            exact mul_le_of_le_one_left ρ₀.le h₆
          have c₄ : ∀ i, i < M → excess a b w ω (j * n + i * f) f (z (j * M + i))
              (z (j * M + (i + 1))) + w * f < min a b * (ρ / 4) := by
            intro i hi
            have h₆ : max (x (j * M + i)) 0 ≤ T j := by
              rw [hT]
              exact Finset.single_le_sum (f := fun i ↦ max (x (j * M + i)) 0)
                (fun _ _ ↦ le_max_right _ _) (Finset.mem_range.2 hi)
            have h₇ := (le_max_left (x (j * M + i)) 0).trans h₆
            rw [x₀, times] at h₇
            change excess a b w ω (j * n + i * f) f (z (j * M + i)) (z (j * M + i + 1)) + w * f <
              min a b * (ρ / 4)
            linarith
          have h₅ := neg_depth_le_sum (a := a) (b := b) (w := w) (e := e) (ρ := ρ)
            (x₀ := ⌊e * (j * n : ℕ)⌋ + i j * ρ) (m := j * n) (M := M) (f := f) ha hb he hρ hfρ
            (y := fun i ↦ z (j * M + i)) (ω := ω) c₃ (fun i hi ↦ (swerve j i hi).trans c₁) c₄
          rw [← hn] at h₅
          rw [e₁]
          exact h₅
        have h₅ := clip_le_of_calm (s := s) (div_le_div_of_nonneg_right h₄ hR₀.le) low'
        have h₆ : 0 ≤ 2 * s * (4 * S j / ρ + T j / H) :=
          mul_nonneg (mul_nonneg zero_le_two hs) (add_nonneg q₁ q₂)
        linarith
      · have h₄ : 1 ≤ 4 * S j / ρ + T j / H := by
          by_contra h₅
          refine calm ⟨?_, ?_⟩
          · have h₆ : 4 * S j / ρ < 1 := by linarith [not_le.1 h₅]
            rw [div_lt_one ρ₀] at h₆
            linarith
          · have h₆ : T j / H < 1 := by linarith [not_le.1 h₅]
            exact (div_lt_one hH).1 h₆
        have h₅ := clip_le_of_not_calm hs
          (-depth a b w e ρ (⌊e * (j * n : ℕ)⌋ + i j * ρ) (j * n) n ω / R₀) low'
        have h₆ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg zero_le_two hs)
        linarith
    refine (Finset.sum_le_sum fun j _ ↦ slice j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum]
    refine add_le_add (add_le_add (div_le_div_of_nonneg_right sX hR₀.le) le_rfl) ?_
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg zero_le_two hs)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sS (by norm_num)) ρ₀.le
    · exact div_le_div_of_nonneg_right sT hH.le

/-! ### The mean of a tube -/

/-- Variables that belong to different slices are independent. -/
theorem iIndepFun_clip_depth (ha : 0 ≤ a) (hb : 0 ≤ b) (w e s R₀ : ℝ) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (n : ℕ) (x₀ : ℕ → ℤ) :
    iIndepFun (fun (j : ℕ) ω ↦ clip s (-depth a b w e ρ (x₀ j) (j * n) n ω / R₀)) blockLaw := by
  refine iIndepFun_of_disjoint
    (A := fun j ↦ {p : ℤ × ℕ | j * n ≤ p.2 ∧ p.2 < j * n + n}) (fun i j hij ↦ ?_) (fun j ↦
      (measurable_clip s).comp ((hasMoments_depth ha hb w e hρ (x₀ j) (j * n) n).1.neg.div_const _))
      fun j ω ω' hω ↦ ?_
  · refine Set.disjoint_left.2 fun p h₁ h₂ ↦ ?_
    obtain ⟨p₁, p₂⟩ := h₁
    obtain ⟨q₁, q₂⟩ := h₂
    rcases lt_or_gt_of_ne hij with h₃ | h₃
    · have h₄ : (i + 1) * n ≤ j * n := Nat.mul_le_mul_right n h₃
      rw [add_mul, one_mul] at h₄
      omega
    · have h₄ : (j + 1) * n ≤ i * n := Nat.mul_le_mul_right n h₃
      rw [add_mul, one_mul] at h₄
      omega
  · exact congrArg (fun x : ℝ ↦ clip s (-x / R₀)) (depth_congr fun p _ h₁ h₂ ↦ hω p ⟨h₁, h₂⟩)

/-- **Along an end of the cone a tube has hardly any excess.** -/
theorem Cone.exists_slices (h : Cone a b w lo hi g) (hε : 0 ≤ ε) (hβ : 0 < β - ε)
    (hβ' : β + ε < 1) (he : Edge a b w g e) {η : ℝ} (hη : 0 < η) :
    ∃ S₀ : ℝ, ∀ s, S₀ ≤ s → 0 < s → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 1 ≤ M → ∃ f₀ : ℕ, ∀ f : ℕ, f₀ ≤ f → 1 ≤ f →
        ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R → ∀ ρ : ℕ, r * (M * f : ℕ) ≤ ρ →
          ∫ ω, clip s (-depth a b w e ρ 0 0 (M * f) ω / R (M * f)) ∂blockLaw ≤ η := by
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hab : 0 < min a b := lt_min h.a_pos h.b_pos
  have hη₄ : 0 < η / 4 := by linarith
  obtain ⟨S₀, hS₀⟩ := h.exists_dips_small hε hβ hβ' hη₄
  refine ⟨S₀, fun s hs hs₀ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hrows⟩ := exists_rows_small hs₀ hη₄
  refine ⟨r₀, hr₀, fun r hr hr₁ ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hrows r hr hr₁
  -- the number of pieces
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max (8 / r) (8 * |w| / (min a b * r)))
  have hM₁ := (le_max_left _ _).trans hM₀
  have hM₂ := (le_max_right _ _).trans hM₀
  rw [div_le_iff₀ hr] at hM₁
  rw [div_le_iff₀ (mul_pos hab hr)] at hM₂
  refine ⟨M₀, fun M hM hM' ↦ ?_⟩
  have mM : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
  have m₀ : (0 : ℝ) < M := by exact_mod_cast hM'
  have m₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM'
  have hM₃ : 8 ≤ M * r := hM₁.trans (mul_le_mul_of_nonneg_right mM hr.le)
  have hM₄ : 8 * |w| ≤ M * (min a b * r) :=
    hM₂.trans (mul_le_mul_of_nonneg_right mM (mul_pos hab hr).le)
  -- how straight the way has to be
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * s * (4 / r + 8 / (min a b * r)) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by
    rw [hQ]
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (min 1 (r ^ 2)) (min (η / 4 / M) (η / 4 / Q)) := ⟨_, rfl⟩
  have hδ₀ : 0 < δ := by
    rw [hδ]
    exact lt_min (lt_min one_pos (pow_pos hr 2)) (lt_min (div_pos hη₄ m₀) (div_pos hη₄ hQ₀))
  have hδ₁ : δ ≤ 1 := by
    rw [hδ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ r ^ 2 := by
    rw [hδ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₃ : δ * M ≤ η / 4 := by
    rw [← le_div_iff₀ m₀, hδ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₄ : δ * Q ≤ η / 4 := by
    rw [← le_div_iff₀ hQ₀, hδ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨f₁, hf₁⟩ := h.exists_straight he hδ₀ hδ₁
  obtain ⟨f₂, hf₂⟩ := exists_nat_ge (max (2 / r) (1 / r ^ 2))
  refine ⟨max f₁ f₂, fun f hf hf' R hR ρ hρ ↦ ?_⟩
  have ff : (f₂ : ℝ) ≤ f := by exact_mod_cast (le_max_right _ _).trans hf
  have F₁ : (1 : ℝ) ≤ f := by exact_mod_cast hf'
  have F₀ : (0 : ℝ) < f := one_pos.trans_le F₁
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = M * f := ⟨_, rfl⟩
  have hnR : (n : ℝ) = M * f := by rw [hn, Nat.cast_mul]
  have hn₁ : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hM' hf'
  have n₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
  rw [← hn] at hρ ⊢
  have fn : (f : ℝ) ≤ n := by
    rw [hnR]
    exact le_mul_of_one_le_left F₀.le m₁
  -- the width of the tubes
  have ρ₁ : 8 * (f : ℝ) ≤ ρ := by
    have h₁ := mul_le_mul_of_nonneg_right hM₃ F₀.le
    have h₂ : (M : ℝ) * r * f = r * n := by
      rw [hnR]
      ring
    linarith
  have ρ₂ : 2 ≤ (ρ : ℝ) := by linarith
  have ρ₃ : 1 / r ≤ ρ := by
    have h₁ := ((le_max_right _ _).trans hf₂).trans (ff.trans fn)
    rw [div_le_iff₀ (pow_pos hr 2)] at h₁
    rw [div_le_iff₀ hr]
    have h₂ := mul_le_mul_of_nonneg_right hρ hr.le
    linarith
  have ρ₀ : (0 : ℝ) < ρ := by linarith
  have hρ₂ : 2 ≤ ρ := by exact_mod_cast ρ₂
  have hfρ : 2 * f ≤ ρ := by
    have h₁ : 2 * (f : ℝ) ≤ ρ := by linarith
    exact_mod_cast h₁
  have hρ₁ : 1 ≤ ρ := by omega
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = min a b * (ρ / 4) - w * f := ⟨_, rfl⟩
  have hH₁ : min a b * (r * n) / 8 ≤ H := by
    have h₁ := mul_le_mul_of_nonneg_right hM₄ F₀.le
    have h₂ : (M : ℝ) * (min a b * r) * f = min a b * (r * n) := by
      rw [hnR]
      ring
    have h₃ := mul_le_mul_of_nonneg_left hρ hab.le
    have h₄ := mul_le_mul_of_nonneg_right (le_abs_self w) F₀.le
    rw [h₂] at h₁
    rw [hH]
    linarith
  have hrn : 0 < r * n := mul_pos hr n₀
  have hH₀ : 0 < H := lt_of_lt_of_le (by positivity) hH₁
  have hRn : 1 ≤ R n := hR.one_le n hn₁
  have hRn₀ : 0 < R n := one_pos.trans_le hRn
  -- the number of slices
  obtain ⟨N₂, hN₂⟩ := hf₁ f ((le_max_left _ _).trans hf) hf'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max N₁ N₂ + 1 := ⟨_, rfl⟩
  have hN' : 1 ≤ N := by omega
  have nN₁ : N₁ ≤ N := by
    rw [hN]
    exact (le_max_left _ _).trans (Nat.le_succ _)
  have nN₂ : N₂ ≤ N * M := by
    have h₁ : N₂ ≤ N := by
      rw [hN]
      exact (le_max_right _ _).trans (Nat.le_succ _)
    exact h₁.trans (Nat.le_mul_of_pos_right N hM')
  have N₀ : (0 : ℝ) < N := by exact_mod_cast hN'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m =
      ∫ ω, clip s (-depth a b w e ρ 0 0 n ω / R n) ∂blockLaw := ⟨_, rfl⟩
  rw [← hm]
  -- the three exceptions
  obtain ⟨E₁, b₁, hE₁⟩ := hN₂ (N * M) nN₂ (Nat.mul_pos hN' hM')
  obtain ⟨E₂, hE₂⟩ : ∃ E : Set Blocks, E = {ω | ∃ i, IsWay (6 * N) N i ∧
      η / 4 * N ≤ ∑ j ∈ range N, max (dip a b w (j * n) n (i j * n) ω / R n - s) 0} := ⟨_, rfl⟩
  have b₂ : blockLaw.real E₂ ≤ 1 / 8 := by
    rw [hE₂]
    exact hS₀ s hs hs₀ R hR n N hn₁ hN'
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊6 * r * N⌋₊ := ⟨_, rfl⟩
  have hrN : 0 ≤ 6 * r * N := by positivity
  have hD₁ : (D : ℝ) ≤ 6 * r * N := by
    rw [hD]
    exact Nat.floor_le hrN
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℤ → Blocks → ℝ, Y = fun j i ω ↦
      clip s (-depth a b w e ρ (⌊e * (j * n : ℕ)⌋ + i * ρ) (j * n) n ω / R n) := ⟨_, rfl⟩
  obtain ⟨E₃, hE₃⟩ : ∃ E : Set Blocks, E = {ω | ∃ i : ℕ → ℤ, i 0 = 0 ∧
      ∑ j ∈ range N, (i (j + 1) - i j).natAbs ≤ D ∧
        ∑ j ∈ range N, Y j (i j) ω ≤ N * (m - η / 4)} := ⟨_, rfl⟩
  have b₃ : blockLaw.real E₃ ≤ 1 / 4 := by
    rw [hE₃]
    refine hN₁ N D nN₁ hD₁ Y m (fun j i ↦ ?_) (fun i ↦ ?_) (fun j i ω ↦ ?_) fun j i ↦ ?_
    · rw [hY]
      exact (measurable_clip s).comp ((hasMoments_depth ha hb w e hρ₁ _ _ n).1.neg.div_const _)
    · rw [hY]
      exact iIndepFun_clip_depth ha hb w e s (R n) hρ₁ n fun j ↦ ⌊e * (j * n : ℕ)⌋ + i j * ρ
    · rw [hY]
      exact abs_clip_le hs₀.le _
    · rw [hY, hm]
      exact (((identDistrib_depth ha hb w e hρ₁ (⌊e * (j * n : ℕ)⌋ + i * ρ) (j * n) n).comp
        (u := fun x ↦ clip s (-x / R n))
        ((measurable_clip s).comp (measurable_neg.div_const _))).integral_eq).ge
  obtain ⟨ω, hω⟩ := exists_notMem_of_real_lt (E := E₁ ∪ E₂ ∪ E₃) (by
    have h₁ := measureReal_union_le (μ := blockLaw) (E₁ ∪ E₂) E₃
    have h₂ := measureReal_union_le (μ := blockLaw) E₁ E₂
    linarith)
  have w₁ : ω ∉ E₁ := fun h₁ ↦ hω (Or.inl (Or.inl h₁))
  have w₂ : ω ∉ E₂ := fun h₁ ↦ hω (Or.inl (Or.inr h₁))
  have w₃ : ω ∉ E₃ := fun h₁ ↦ hω (Or.inr h₁)
  -- what the way pays
  obtain ⟨z, z₀, z₁, z₂, z₃⟩ := hE₁ ω w₁
  have c₁ : (((N * M : ℕ) : ℝ)) = N * M := Nat.cast_mul N M
  rw [c₁] at z₁ z₂ z₃
  have c₂ : δ * ((N : ℝ) * M * f) = δ * (N * (M * f)) := by ring
  rw [c₂] at z₂ z₃
  obtain ⟨i, i', i₀, i₁, i₂, i₃⟩ := h.exists_rows_of_way he.abs_lt_one.le hM' hf' hρ₂ hfρ hH₀
    (by rw [hH, sub_add_cancel]) hδ₁ hs₀.le hRn₀ z₀ z₁ z₂ z₃
  rw [← hnR, ← hn] at i₃
  rw [← hnR] at i₁
  have d₁ : ∑ j ∈ range N, max (dip a b w (j * n) n (i' j * (n : ℕ)) ω / R n - s) 0 <
      η / 4 * N := by
    refine not_le.1 fun h₁ ↦ w₂ ?_
    rw [hE₂]
    exact ⟨i', i₂, h₁⟩
  have d₂ : N * (m - η / 4) < ∑ j ∈ range N, Y j (i j) ω := by
    refine not_le.1 fun h₁ ↦ w₃ ?_
    rw [hE₃]
    refine ⟨i, i₀, ?_, h₁⟩
    rw [hD]
    refine Nat.le_floor (i₁.trans ?_)
    have h₂ : (δ * (N * n) + N) / ρ ≤ 2 * r * N := by
      rw [div_le_iff₀ ρ₀]
      have h₃ := mul_le_mul_of_nonneg_right hδ₂ (mul_pos N₀ n₀).le
      have h₄ := mul_le_mul_of_nonneg_left hρ (mul_pos hr N₀).le
      rw [div_le_iff₀ hr] at ρ₃
      have h₅ := mul_le_mul_of_nonneg_right ρ₃ N₀.le
      linarith
    linarith
  have d₃ : 2 * s * (4 * (δ * (N * n)) / ρ + δ * (N * n) / H) ≤ η / 4 * N := by
    have h₁ : 4 * (δ * (N * (n : ℝ))) / ρ ≤ 4 / r * (δ * N) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ ρ₀ hr]
      have h₂ := mul_le_mul_of_nonneg_left hρ
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_pos hδ₀ N₀).le)
      linarith
    have h₂ : δ * (N * (n : ℝ)) / H ≤ 8 / (min a b * r) * (δ * N) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hH₀ (mul_pos hab hr)]
      have h₃ := mul_le_mul_of_nonneg_left hH₁
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (mul_pos hδ₀ N₀).le)
      linarith
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_pos two_pos hs₀).le
    have h₄ := mul_le_mul_of_nonneg_right hδ₄ N₀.le
    have h₅ : 2 * s * (4 / r * (δ * N) + 8 / (min a b * r) * (δ * N)) = δ * Q * N := by
      rw [hQ]
      ring
    linarith
  have d₄ : δ * (N * M) / R n ≤ η / 4 * N := by
    have h₁ : δ * (N * (M : ℝ)) = δ * M * N := by ring
    have h₂ : 0 ≤ δ * (N * (M : ℝ)) := (mul_pos hδ₀ (mul_pos N₀ m₀)).le
    refine (div_le_self h₂ hRn).trans ?_
    rw [h₁]
    exact mul_le_mul_of_nonneg_right hδ₃ N₀.le
  have d₅ : ∑ j ∈ range N, Y j (i j) ω = ∑ j ∈ range N, clip s (-depth a b w e ρ
      (⌊e * (j * n : ℕ)⌋ + i j * ρ) (j * n) n ω / R n) := by rw [hY]
  rw [d₅] at d₂
  have d₆ : N * (m - η / 4) < N * (3 * (η / 4)) := by linarith
  have d₇ := lt_of_mul_lt_mul_left d₆ N₀.le
  linarith

end KExclusionFlux.KExclusion.Price
