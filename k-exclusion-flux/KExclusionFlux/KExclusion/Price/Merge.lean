/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Bend
public import KExclusionFlux.KExclusion.Price.Tilt

/-!
# Two families of ways meet early

Best ways to a flat end start at the places `0` and `l`, with `l ≤ L`.  At the time `L ^ 60000` some
place lies on a best way from both, up to a probability of at most a constant divided by `L`, for
all large `L`, wherever the end is after twice this time (`exists_merge_le`, `earlyMeeting`).

*Assumption.*  The increments of the flat end have at most the size of a random walk, in all moments
(`FlatMoments`).  For whole `K` this is proved in `KExclusion/Price/FlatEnd` (`flatMoments`).

*Proof.*  Let `T = L ^ 60000`, `X = L ^ 1000` and `θ = 1 / L ^ 2`.  The conditions of
`meetsAt_of_good` hold with high probability:

* the flat end after the time `T` is the same from all places in a window of the size of a constant
  times `T`, up to `X ^ 50` (`FlatMoments.window_le`);
* the tilted prices are given by the speed up to a constant times `X ^ 50`
  (`HeightsArePrices.tilted_far_le`), and the speed is bent by at least a power of `θ`
  (`exists_bend_ge`), so by much more than `X ^ 50 / T`;
* between the outer tilts the advantage of the start `0` over `l` changes by at most `6 / L` in
  the mean (`HeightsArePrices.tilted_gap_le`).

The powers are far from the truth.  What counts is that they are powers.

The plan of the proof that rows of K-exclusion are rough, of which this is a part, is that of
S. Armstrong, hexagon:2612.02098, for first passage percolation.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Price

/-- One of two events. -/
theorem real_or_le {P Q : Blocks → Prop} {x y : ℝ} (h1 : blockLaw.real {ω | P ω} ≤ x)
    (h2 : blockLaw.real {ω | Q ω} ≤ y) : blockLaw.real {ω | P ω ∨ Q ω} ≤ x + y :=
  (measureReal_union_le {ω | P ω} {ω | Q ω}).trans (add_le_add h1 h2)

/-- The flat end is nearly the same from all places in a window. -/
theorem FlatMoments.window_le {K p : ℝ} (hM : FlatMoments K p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m n W : ℕ) (r : ℝ), 1 ≤ W → 0 < r →
      blockLaw.real {ω | ∃ y : ℤ, |(y : ℝ)| ≤ W ∧
        r < |flat K p ω m n 0 - flat K p ω m n y|} ≤ C * (W : ℝ) ^ 5 / r ^ 8 := by
  obtain ⟨C, hC⟩ := hM 8
  refine ⟨3 * |C|, by positivity, fun m n W r hW hr ↦ ?_⟩
  have h1 : ∀ y ∈ Finset.Icc (-(W : ℤ)) W,
      blockLaw.real {ω | r ≤ |flat K p ω m n 0 - flat K p ω m n y|} ≤
        |C| * (W : ℝ) ^ 4 / r ^ 8 := by
    intro y hy
    have hy1 : |y| ≤ (W : ℤ) := abs_le.2 (Finset.mem_Icc.1 hy)
    have hy2 : |(y : ℝ)| ≤ W := by exact_mod_cast hy1
    have h2 : ∫⁻ ω, ENNReal.ofReal (|flat K p ω m n 0 - flat K p ω m n y| ^ 8) ∂blockLaw ≤
        ENNReal.ofReal (|C| * (W : ℝ) ^ 4) := by
      refine (hC m n 0 y).trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : Real.sqrt |((0 : ℤ) : ℝ) - y| ^ 8 = |(y : ℝ)| ^ 4 := by
        rw [Int.cast_zero, zero_sub, abs_neg]
        calc Real.sqrt |(y : ℝ)| ^ 8 = (Real.sqrt |(y : ℝ)| ^ 2) ^ 4 := by ring
          _ = |(y : ℝ)| ^ 4 := by rw [Real.sq_sqrt (abs_nonneg _)]
      rw [h3]
      exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (abs_nonneg _) hy2 4)
        (pow_nonneg (abs_nonneg _) 4) (abs_nonneg C)
    have h3 := measure_abs_ge_le ((measurable_flat K p m n 0).sub (measurable_flat K p m n y))
      hr h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h2 : {ω | ∃ y : ℤ, |(y : ℝ)| ≤ W ∧ r < |flat K p ω m n 0 - flat K p ω m n y|} ⊆
      ⋃ y ∈ Finset.Icc (-(W : ℤ)) W, {ω | r ≤ |flat K p ω m n 0 - flat K p ω m n y|} := by
    rintro ω ⟨y, hy, h3⟩
    have h4 : |y| ≤ (W : ℤ) := by exact_mod_cast hy
    exact Set.mem_iUnion₂.2 ⟨y, Finset.mem_Icc.2 (abs_le.1 h4), h3.le⟩
  refine le_trans (measureReal_mono h2 (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have h5 : ((((W : ℤ) + 1 - -(W : ℤ)).toNat : ℕ) : ℝ) ≤ 3 * W := by
    have h6 : ((W : ℤ) + 1 - -(W : ℤ)).toNat ≤ 3 * W := by omega
    exact_mod_cast h6
  refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
  ring

/-- The scale `X = L ^ 1000`. -/
theorem exists_scale (L : ℕ) (hL : (1 : ℝ) ≤ L) : ∃ X : ℝ, (L : ℝ) ≤ X ∧
    ((L ^ 60000 : ℕ) : ℝ) = X ^ 60 ∧ (L : ℝ) ≤ X ^ 10 * (1 / (L : ℝ) ^ 2) ^ 4680 := by
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL
  refine ⟨(L : ℝ) ^ 1000, le_self_pow₀ hL (by norm_num), ?_, ?_⟩
  · have e : (60000 : ℕ) = 1000 * 60 := by norm_num
    rw [Nat.cast_pow, e, pow_mul]
  · have e1 : (1000 * 10 : ℕ) = 10000 := by norm_num
    have e2 : (2 * 4680 : ℕ) = 9360 := by norm_num
    have h1 : (L : ℝ) ^ (9360 + 1) ≤ (L : ℝ) ^ 10000 := pow_le_pow_right₀ hL (by norm_num)
    rw [pow_succ' (L : ℝ) 9360] at h1
    rw [← pow_mul, e1, div_pow, one_pow, ← pow_mul, e2, mul_one_div,
      le_div_iff₀ (pow_pos hL0 9360)]
    exact h1

/-- **Two families meet early,** with a bound for the probability that they don't. -/
theorem exists_merge_le (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K) (hM : FlatMoments K p) :
    ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, ∀ l : ℕ, l ≤ L → ∀ N : ℕ, 2 * L ^ 60000 ≤ N →
      blockLaw.real {ω | ¬ MeetsAt K p ω l N (L ^ 60000)} ≤ C / L := by
  have ha : 0 < (K : ℝ) - p := sub_pos.2 hpK
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = min ((K : ℝ) - p) p := ⟨_, rfl⟩
  have hμa : μ ≤ K - p := hμ.trans_le (min_le_left _ _)
  have hμp : μ ≤ p := hμ.trans_le (min_le_right _ _)
  have hμ0 : 0 < μ := by
    rw [hμ]
    exact lt_min ha hp
  have H : HeightsArePrices K p := heightsArePrices hp.le hpK.le
  have H' : HeightsArePrices K (K - p) := heightsArePrices ha.le (sub_le_self _ hp.le)
  obtain ⟨κ, hκ, hbend⟩ := exists_bend_ge K (half_pos hμ0)
  obtain ⟨C₁, hC₁, h1⟩ := H'.tilted_far_le hp.le hpK.le (half_pos hμ0)
  obtain ⟨C₂, hC₂, h2⟩ := H.wait_le hp hpK 1
  obtain ⟨B, hB, h3'⟩ := H.shortWays hp hpK hM
  obtain ⟨C₃, h3⟩ := h3' 1
  obtain ⟨C₄, hC₄, h4⟩ := hM.window_le
  obtain ⟨M, hMB⟩ := exists_nat_gt (B + 4 / μ + 1)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨2 * C₂ + 2 * |C₃| + C₄ * (M : ℝ) ^ 5 + 54, ?_⟩
  filter_upwards [hcast.eventually_ge_atTop 1, hcast.eventually_ge_atTop (K : ℝ),
    hcast.eventually_ge_atTop (6 / μ), hcast.eventually_ge_atTop ((4 + 4 * C₁) / κ)]
    with L hL1 hLK hLμ hLκ l hl N hN
  have hL0 : (0 : ℝ) < L := one_pos.trans_le hL1
  -- the scales
  obtain ⟨X, hLX, hTX, hXθ⟩ := exists_scale L hL1
  generalize L ^ 60000 = T at hN hTX ⊢
  have hX1 : 1 ≤ X := hL1.trans hLX
  have hX0 : 0 < X := one_pos.trans_le hX1
  have h50 : 0 < X ^ 50 := pow_pos hX0 50
  have hXT : X ≤ T := by
    rw [hTX]
    exact le_self_pow₀ hX1 (by norm_num)
  have hT1r : (1 : ℝ) ≤ T := hX1.trans hXT
  have hT1 : 1 ≤ T := by exact_mod_cast hT1r
  have hT0 : (0 : ℝ) < T := one_pos.trans_le hT1r
  have hTN : T ≤ N := by omega
  have hlL : (((l : ℤ)) : ℝ) ≤ L := by
    rw [Int.cast_natCast]
    exact Nat.cast_le.2 hl
  have hl0 : (0 : ℝ) ≤ ((l : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    exact Nat.cast_nonneg l
  have hlT : (((l : ℤ)) : ℝ) ≤ T := hlL.trans (hLX.trans hXT)
  have hKl : (K : ℝ) * ((l : ℤ) : ℝ) ≤ X ^ 50 := by
    have h5 := mul_le_mul (hLK.trans hLX) (hlL.trans hLX) hl0 hX0.le
    refine h5.trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hX1 (by norm_num)
  -- the tilt
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hθ] at hXθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact one_div_pos.2 (pow_pos hL0 2)
  have hθL : θ ≤ 1 / L := by
    rw [hθ]
    exact one_div_le_one_div_of_le hL0 (le_self_pow₀ hL1 two_ne_zero)
  have hθ1 : θ ≤ 1 := hθL.trans ((div_le_one hL0).2 hL1)
  have hθμ : 3 * θ ≤ μ / 2 := by
    have h5 : 1 / (L : ℝ) ≤ μ / 6 := by
      rw [div_le_iff₀ hμ0] at hLμ
      rw [div_le_div_iff₀ hL0 (by norm_num)]
      linarith
    linarith
  have hθl : θ * ((l : ℤ) : ℝ) ≤ 1 / L := by
    refine (mul_le_mul_of_nonneg_left hlL hθ0.le).trans (le_of_eq ?_)
    rw [hθ, sq, div_mul_eq_mul_div, one_mul, div_mul_cancel_left₀ hL0.ne', one_div]
  -- the bend is much larger than the fluctuations
  obtain ⟨Q, hQ, hXQ⟩ : ∃ Q : ℝ, (∀ c : ℝ, μ / 2 ≤ c - θ → c + θ ≤ K - μ / 2 →
      κ * Q ≤ 2 * speed K c - speed K (c - θ) - speed K (c + θ)) ∧ (L : ℝ) ≤ X ^ 10 * Q :=
    ⟨θ ^ 4680, fun c ↦ hbend c θ hθ0 hθ1, hXθ⟩
  clear hXθ
  have hbig : (4 + 4 * C₁) * X ^ 50 ≤ T * (κ * Q) := by
    have e3 : 4 + 4 * C₁ ≤ κ * L := by
      rw [div_le_iff₀ hκ] at hLκ
      linarith
    rw [hTX]
    calc (4 + 4 * C₁) * X ^ 50 ≤ κ * L * X ^ 50 := mul_le_mul_of_nonneg_right e3 h50.le
      _ ≤ κ * (X ^ 10 * Q) * X ^ 50 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXQ hκ.le) h50.le
      _ = X ^ 60 * (κ * Q) := by ring
  -- the bad events
  have hA : ∀ s : ℝ, |s| ≤ 3 * θ → ∀ x : ℤ,
      blockLaw.real {ω | C₁ * X ^ 50 ≤ |tilted (K - p) p s ω T x -
        (s * (x : ℝ) + T * speed K (K - p + s))|} ≤ 8 / X := fun s hs x ↦
    h1 s (by linarith [(abs_le.1 hs).1]) (by linarith [(abs_le.1 hs).2]) T X hX1 hTX x
  have hs1 : |θ| ≤ 3 * θ := by
    rw [abs_of_pos hθ0]
    linarith
  have hs2 : |2 * θ| ≤ 3 * θ := by
    rw [abs_of_pos (mul_pos two_pos hθ0)]
    linarith
  have hs3 : |3 * θ| ≤ 3 * θ := (abs_of_pos (mul_pos three_pos hθ0)).le
  have hMT : 1 ≤ M * T := by
    have h5 : (0 : ℝ) < M := by
      refine lt_trans ?_ hMB
      have h6 := div_pos four_pos hμ0
      linarith
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.cast_pos.1 h5) (Nat.lt_of_succ_le hT1))
  have hbad := real_or_le (h2 T 0 hT1) (real_or_le (h2 T l hT1)
    (real_or_le (h3 T N hT1 hTN 0) (real_or_le (h3 T N hT1 hTN l)
      (real_or_le (h4 T (N - T) (M * T) (X ^ 50) hMT h50)
        (real_or_le (hA (-θ) (by rwa [abs_neg]) 0) (real_or_le (hA (-(2 * θ)) (by rwa [abs_neg]) 0)
          (real_or_le (hA (-(3 * θ)) (by rwa [abs_neg]) 0) (real_or_le (hA θ hs1 l)
            (real_or_le (hA (2 * θ) hs2 l) (real_or_le (hA (3 * θ) hs3 l)
              (H'.tilted_gap_le (s := 3 * θ) hp hpK (by linarith) (by linarith) (by linarith)
                (Int.natCast_nonneg l) T)))))))))))
  refine le_trans ?_ (hbad.trans ?_)
  · -- outside of the bad events the two families meet
    have hK : (K : ℝ) - p + p = ((K : ℤ) : ℝ) := by rw [Int.cast_natCast, sub_add_cancel]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    refine ((ae_exchange ha hp).and (ae_whole hK ha hp)).mono fun ω hω hn ↦ ?_
    have hn' : ¬ MeetsAt K p ω l N T := hn
    obtain ⟨hE, hw⟩ := hω
    by_contra hb
    obtain ⟨c1, hb⟩ := not_or.1 hb
    obtain ⟨c2, hb⟩ := not_or.1 hb
    obtain ⟨c3, hb⟩ := not_or.1 hb
    obtain ⟨c4, hb⟩ := not_or.1 hb
    obtain ⟨c5, hb⟩ := not_or.1 hb
    obtain ⟨c6, hb⟩ := not_or.1 hb
    obtain ⟨c7, hb⟩ := not_or.1 hb
    obtain ⟨c8, hb⟩ := not_or.1 hb
    obtain ⟨c9, hb⟩ := not_or.1 hb
    obtain ⟨c10, hb⟩ := not_or.1 hb
    obtain ⟨c11, c12⟩ := not_or.1 hb
    have g1 := not_le.1 c1
    have g2 := not_le.1 c2
    have g6 := abs_lt.1 (not_le.1 c6)
    have g7 := abs_lt.1 (not_le.1 c7)
    have g8 := abs_lt.1 (not_le.1 c8)
    have g9 := abs_lt.1 (not_le.1 c9)
    have g10 := abs_lt.1 (not_le.1 c10)
    have g11 := abs_lt.1 (not_le.1 c11)
    -- the size of the window
    have hW1 : B * T + 4 / μ * T + T ≤ ((M * T : ℕ) : ℝ) := by
      have h5 := mul_le_mul_of_nonneg_right hMB.le hT0.le
      rw [Nat.cast_mul]
      linarith
    have hBT : 0 < B * (T : ℝ) := mul_pos hB hT0
    have hW2 : 2 * (T : ℝ) + μ / 2 * T ≤ μ / 2 * ((M * T : ℕ) : ℝ) := by
      have h5 : μ / 2 * (4 / μ) = 2 := by
        rw [div_mul_div_comm, mul_comm μ 4, mul_div_mul_right _ _ hμ0.ne']
        norm_num
      have h6 : 4 / μ * T + T ≤ ((M * T : ℕ) : ℝ) := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (half_pos hμ0).le
      rw [mul_add, ← mul_assoc, h5] at h7
      exact h7
    have hlμ : μ / 2 * ((l : ℤ) : ℝ) ≤ μ / 2 * T :=
      mul_le_mul_of_nonneg_left hlT (half_pos hμ0).le
    have hμT : 0 < μ / 2 * (T : ℝ) := mul_pos (half_pos hμ0) hT0
    -- the bend for the two starts
    have hb1 := hQ (K - p + -(2 * θ)) (by linarith) (by linarith)
    have hb2 := hQ (K - p + 2 * θ) (by linarith) (by linarith)
    have e1 : (K : ℝ) - p + -(2 * θ) - θ = K - p + -(3 * θ) := by ring
    have e2 : (K : ℝ) - p + -(2 * θ) + θ = K - p + -θ := by ring
    have e3 : (K : ℝ) - p + 2 * θ - θ = K - p + θ := by ring
    have e4 : (K : ℝ) - p + 2 * θ + θ = K - p + 3 * θ := by ring
    rw [e1, e2] at hb1
    rw [e3, e4] at hb2
    have hb3 := mul_le_mul_of_nonneg_left hb1 hT0.le
    have hb4 := mul_le_mul_of_nonneg_left hb2 hT0.le
    refine hn' (meetsAt_of_good (θ := θ) (lam := X ^ 50) (W := ((M * T : ℕ) : ℝ)) hp hpK
      (Int.natCast_nonneg l) hθ0 ?_ hTN hE (fun x y ↦ hw 0 T x y) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (not_le.1 c12))
    · rw [← hμ]
      exact hθμ
    · rw [← hμ]
      linarith
    · rw [← hμ]
      linarith
    · intro y hy
      by_contra h5
      refine c3 ⟨y, ?_, hy⟩
      rw [Int.cast_zero, sub_zero]
      have h6 := not_le.1 h5
      have h7 := mul_pos (div_pos four_pos hμ0) hT0
      linarith
    · intro y hy
      by_contra h5
      refine c4 ⟨y, ?_, hy⟩
      have h6 := not_le.1 h5
      have h7 := mul_pos (div_pos four_pos hμ0) hT0
      have h8 := abs_sub_abs_le_abs_sub (y : ℝ) ((l : ℤ) : ℝ)
      rw [abs_of_nonneg hl0] at h8
      linarith
    · exact fun y hy ↦ not_lt.1 fun h5 ↦ c5 ⟨y, hy, h5⟩
    · linarith [g6.1, g6.2, g7.1, g7.2, g8.1, g8.2]
    · linarith [g9.1, g9.2, g10.1, g10.2, g11.1, g11.2]
  · -- the bad events together
    have hLT : (L : ℝ) ≤ (T : ℝ) ^ 1 := by
      rw [pow_one]
      exact hLX.trans hXT
    have r1 : C₂ / (T : ℝ) ^ 1 ≤ C₂ / L := div_le_div_of_nonneg_left hC₂ hL0 hLT
    have r2 : C₃ / (T : ℝ) ^ 1 ≤ |C₃| / L :=
      (div_le_div_of_nonneg_right (le_abs_self C₃) (hL0.trans_le hLT).le).trans
        (div_le_div_of_nonneg_left (abs_nonneg C₃) hL0 hLT)
    have r3 : C₄ * ((M * T : ℕ) : ℝ) ^ 5 / (X ^ 50) ^ 8 ≤ C₄ * (M : ℝ) ^ 5 / L := by
      have h5 : C₄ * ((M * T : ℕ) : ℝ) ^ 5 / (X ^ 50) ^ 8 = C₄ * (M : ℝ) ^ 5 / X ^ 100 := by
        rw [Nat.cast_mul, hTX, div_eq_div_iff (pow_pos h50 8).ne' (pow_pos hX0 100).ne']
        ring
      rw [h5]
      exact div_le_div_of_nonneg_left (mul_nonneg hC₄ (pow_nonneg (Nat.cast_nonneg M) 5)) hL0
        (hLX.trans (le_self_pow₀ hX1 (by norm_num)))
    have r4 : 8 / X ≤ 8 / (L : ℝ) := div_le_div_of_nonneg_left (by norm_num) hL0 hLX
    have r5 : 2 * (3 * θ) * ((l : ℤ) : ℝ) ≤ 6 * (1 / L) := by linarith
    have r6 : (2 * C₂ + 2 * |C₃| + C₄ * (M : ℝ) ^ 5 + 54) / (L : ℝ) =
        2 * (C₂ / L) + 2 * (|C₃| / L) + C₄ * (M : ℝ) ^ 5 / L + 6 * (8 / L) + 6 * (1 / L) := by
      ring
    rw [r6]
    linarith

/-- **Early meeting.**  Best ways from two places at the distance at most `L` have a common best
place at the time `L ^ 60000`, with probability close to one, if the increments of the flat end
have at most the size of a random walk. -/
theorem earlyMeeting (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K) (hM : FlatMoments K p) :
    EarlyMeeting K p := by
  obtain ⟨C, hC⟩ := exists_merge_le K hp hpK hM
  refine ⟨60000, by norm_num, fun δ hδ ↦ ?_⟩
  filter_upwards [hC, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ),
    eventually_ge_atTop 1] with L h1 h2 h3 l hl N hN
  refine (h1 l hl N hN).trans ?_
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 h3
  rw [div_le_iff₀ hδ] at h2
  rw [div_le_iff₀ hL]
  linarith

end KExclusionFlux.KExclusion.Price
