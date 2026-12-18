/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Upper
public import KExclusionFlux.KExclusion.Price.Regions
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# A single excess is hardly ever far below zero

Inside the cone, the probability that an excess is below `-(s * R m)` is at most a constant times
`s ^ (-κ)`, for one `κ > 2` and all `s > 0` (`Cone.exists_low`).

Let `π` be this probability.  Put `N ^ 2` copies of the way side by side, `N` on each of `N` levels
of time, where `N ^ 2` is about `2 / π`.  They use different clocks, so they are independent, and
probably one of them is as low as that.  Go to it from one point before all of them, and from it to
one point after them (`Cone.low_step`).  The two joints cost at most about `N ^ (2 / q)` units for
the time `N * m`, for every `q`, and the whole way is probably not lower than a few such units.  So
`s` is at most about `N ^ (2 / q + β + ε)`, where `2 / q + β + ε < 1`.

Low excesses depend on near clocks only (`max_sub_excess_congr`); so the independence is exact.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open Finset (range)

namespace KExclusionFlux.KExclusion.Price

/-! ### Probabilities -/

theorem HasMoments.real_le {f : Blocks → ℝ} (hf : HasMoments f) (h₀ : ∀ ω, 0 ≤ f ω) {t I : ℝ}
    (ht : 0 < t) (q : ℕ) (hI : ∫ ω, f ω ^ q ∂blockLaw ≤ I) :
    blockLaw.real {ω | t ≤ f ω} ≤ I / t ^ q := by
  have h₁ : {ω | t ≤ f ω} ⊆ {ω | t ^ q ≤ f ω ^ q} := fun ω h ↦ pow_le_pow_left₀ ht.le h q
  have h₂ := mul_meas_ge_le_integral_of_nonneg (μ := blockLaw)
    (ae_of_all _ fun ω ↦ pow_nonneg (h₀ ω) q) (hf.integrable_pow q) (t ^ q)
  rw [le_div_iff₀ (pow_pos ht q), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono h₁) (pow_pos ht q).le).trans (h₂.trans hI)

/-- Of sufficiently many independent copies probably one is large. -/
theorem real_forall_lt_le {ι : Type*} {f : ι → Blocks → ℝ} (hf : iIndepFun f blockLaw)
    (hm : ∀ i, Measurable (f i)) {t π : ℝ} (hπ : ∀ i, blockLaw.real {ω | t ≤ f i ω} = π)
    (S : Finset ι) (hS : 2 ≤ (S.card : ℝ) * π) :
    blockLaw.real {ω | ∀ i ∈ S, f i ω < t} ≤ 1 / 4 := by
  have h₁ : {ω | ∀ i ∈ S, f i ω < t} = ⋂ i ∈ S, f i ⁻¹' Set.Iio t := by
    ext ω
    exact (Set.mem_iInter₂ (s := fun i (_ : i ∈ S) ↦ f i ⁻¹' Set.Iio t)).symm
  have h₂ := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hf S (sets := fun _ ↦ Set.Iio t)
    fun _ _ ↦ measurableSet_Iio
  have h₃ : ∀ i, (blockLaw (f i ⁻¹' Set.Iio t)).toReal = 1 - π := by
    intro i
    have h₄ : f i ⁻¹' Set.Iio t = {ω | t ≤ f i ω}ᶜ := by
      ext ω
      exact (not_le (a := t) (b := f i ω)).symm
    have h₅ : blockLaw.real {ω | t ≤ f i ω}ᶜ = 1 - blockLaw.real {ω | t ≤ f i ω} :=
      probReal_compl_eq_one_sub (measurableSet_le measurable_const (hm i))
    rw [hπ i] at h₅
    rw [h₄]
    exact h₅
  have h₆ : 0 ≤ 1 - π ∨ S = ∅ := by
    rcases S.eq_empty_or_nonempty with h | ⟨i, -⟩
    · exact Or.inr h
    · refine Or.inl ?_
      rw [← h₃ i]
      exact ENNReal.toReal_nonneg
  rcases h₆ with h₆ | h₆
  swap
  · rw [h₆, Finset.card_empty, Nat.cast_zero, zero_mul] at hS
    exact absurd hS (by norm_num)
  have h₇ : Real.exp (-2) ≤ 1 / 4 := by
    have h₈ := Real.add_one_le_exp (1 : ℝ)
    have h₉ : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h₁₀ : 4 ≤ Real.exp 2 := by
      rw [h₉]
      nlinarith
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₁₀
  calc blockLaw.real {ω | ∀ i ∈ S, f i ω < t}
      = (1 - π) ^ S.card := by
        rw [h₁, measureReal_def, h₂, ENNReal.toReal_prod, Finset.prod_congr rfl fun i _ ↦ h₃ i,
          Finset.prod_const]
    _ ≤ Real.exp (-π) ^ S.card := pow_le_pow_left₀ h₆ (Real.one_sub_le_exp_neg π) _
    _ = Real.exp (-(S.card * π)) := by
        rw [← Real.exp_nat_mul, mul_neg]
    _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (neg_le_neg hS)
    _ ≤ 1 / 4 := h₇

theorem exists_notMem_of_real_lt {E : Set Blocks} (h : blockLaw.real E < 1) : ∃ ω, ω ∉ E := by
  by_contra h₁
  have h₂ : E = Set.univ := Set.eq_univ_of_forall fun ω ↦ not_not.1 fun h₃ ↦ h₁ ⟨ω, h₃⟩
  rw [h₂, probReal_univ] at h
  exact lt_irrefl _ h

/-! ### Copies side by side -/

theorem disjoint_blocks {c : ℕ → ℤ} {t : ℕ → ℕ} {L m : ℕ} (ht : ∀ j j', j < j' → t j + m ≤ t j')
    (q q' : ℕ × ℕ) (hq : q ≠ q') :
    Disjoint (block (c q.1 + q.2 * (2 * L + 1 : ℕ)) L (t q.1) m)
      (block (c q'.1 + q'.2 * (2 * L + 1 : ℕ)) L (t q'.1) m) := by
  refine Set.disjoint_left.2 fun e h h' ↦ hq ?_
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  have e₁ : q.1 = q'.1 := by
    rcases lt_trichotomy q.1 q'.1 with h₄ | h₄ | h₄
    · have h₅ := ht _ _ h₄
      omega
    · exact h₄
    · have h₅ := ht _ _ h₄
      omega
  refine Prod.ext e₁ ?_
  rw [e₁] at h₁
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = ((2 * L + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have hW₁ : W = 2 * L + 1 := by
    rw [hW]
    push_cast
    ring
  rw [← hW] at h₁ h₁'
  have hW₂ : 0 < W := by omega
  have h₅ := abs_le.1 h₁
  have h₆ := abs_le.1 h₁'
  have h₇ : |((q.2 : ℤ) - q'.2) * W| ≤ 2 * L :=
    abs_le.2 ⟨by linarith [h₅.1, h₅.2, h₆.1, h₆.2], by linarith [h₅.1, h₅.2, h₆.1, h₆.2]⟩
  by_contra h₈
  have h₉ : (q.2 : ℤ) - q'.2 ≠ 0 := fun h ↦ h₈ (by omega)
  have h₁₀ := mul_le_mul_of_nonneg_right (Int.one_le_abs h₉) hW₂.le
  rw [abs_mul, abs_of_pos hW₂] at h₇
  linarith

theorem pieces_add {j N : ℕ} (m : ℕ) (h : j < N) : j * m + m + (N - 1 - j) * m = N * m := by
  obtain ⟨k, hk⟩ : ∃ k, k = N - 1 - j := ⟨_, rfl⟩
  have e : N = j + 1 + k := by omega
  rw [← hk, e]
  ring

variable {a b w lo hi β ε : ℝ} {g : ℝ → ℝ} {R : ℕ → ℝ} {r : ℕ} {C : ℝ}

/-- An excess is hardly ever above many units. -/
theorem Cone.real_up_le (h : Cone a b w lo hi g) (hβ : 0 ≤ β - ε) (hR : Gauged a b w lo hi β ε R)
    (hC : 0 ≤ C) (hup : ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) →
      ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤ C * R m ^ (2 * r + 2))
    {l : ℝ} (hl : 0 < l) {t T : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (m : ℕ) {x y : ℤ}
    (hy : Inner lo hi ((y - x : ℤ) / t)) :
    blockLaw.real {ω | l * R T ≤ max (excess a b w ω m t x y) 0} ≤ C / l ^ (2 * r + 2) := by
  have hT : 0 < R T := hR.pos (ht.trans htT)
  have h₁ := real_excess_mem a b w m t x y (s := {v : ℝ | l * R T ≤ max v 0})
    (measurableSet_le measurable_const (measurable_id.max measurable_const))
  refine h₁.le.trans ?_
  have h₂ := ((hasMoments_excess h.a_pos.le h.b_pos.le w 0 t 0 (y - x)).max_zero).real_le
    (fun ω ↦ le_max_right _ _) (mul_pos hl hT) (2 * r + 2)
    ((hup t (y - x) ht hy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR.pos ht).le (hR.mono hβ ht htT) _) hC))
  refine h₂.trans (le_of_eq ?_)
  rw [mul_pow, mul_div_mul_right _ _ (pow_pos hT _).ne']

/-- An excess inside the cone is probably not below minus two units. -/
theorem Cone.real_down_le (h : Cone a b w lo hi g) (hR : Gauged a b w lo hi β ε R) {T : ℕ}
    (hT : 1 ≤ T) {y : ℤ} (hy : Inner lo hi (y / T)) :
    blockLaw.real {ω | 2 * R T ≤ max (-excess a b w ω 0 T 0 y) 0} ≤ 1 / 4 := by
  have hT' : 0 < R T := hR.pos hT
  have h₁ := hasMoments_excess h.a_pos.le h.b_pos.le w 0 T 0 y
  have h₂ := h₁.neg.max_zero.real_le (fun ω ↦ le_max_right _ _) (mul_pos two_pos hT') 2
    (I := R T ^ 2) ((integral_mono (h₁.neg.max_zero.integrable_pow 2) (h₁.integrable_pow 2)
      fun ω ↦ ?_).trans (hR.size T y hT hy))
  · refine h₂.trans (le_of_eq ?_)
    rw [mul_pow, div_mul_cancel_right₀ (pow_pos hT' 2).ne']
    norm_num
  · change max (-excess a b w ω 0 T 0 y) 0 ^ 2 ≤ excess a b w ω 0 T 0 y ^ 2
    rw [← sq_abs (excess a b w ω 0 T 0 y)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (neg_le_abs _) (abs_nonneg _)) 2

/-- **A low excess makes a longer way low.** -/
theorem Cone.low_step (h : Cone a b w lo hi g) (hβ : 0 ≤ β - ε) (hR : Gauged a b w lo hi β ε R)
    (hC : 0 ≤ C) (hup : ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) →
      ∫ ω, max (excess a b w ω 0 m 0 y) 0 ^ (2 * r + 2) ∂blockLaw ≤ C * R m ^ (2 * r + 2))
    {A B : ℕ} (hA : w ≤ min a b * A) (hB : 4 * (2 * A + 3) ≤ (hi - lo) * B) {l : ℝ} (hl : 1 ≤ l)
    {m : ℕ} {y : ℤ} (hm : 1 ≤ m) (hy : Inner lo hi (y / m)) {N : ℕ} (hN : 1 ≤ N)
    (hlN : (N : ℝ) ^ 2 * (C / l ^ (2 * r + 2)) ≤ 1 / 16) {s : ℝ} (hs : 0 < s)
    (hπ : 2 ≤ (N : ℝ) ^ 2 * blockLaw.real {ω | s ≤ max (-excess a b w ω 0 m 0 y) 0}) :
    s ≤ 4 * l * R ((2 * B + 1) * (N * m)) := by
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  have hd₂ : hi - lo < 2 := by linarith [h.neg_one_lt, h.lt_one]
  have ha := h.a_pos.le
  have hb := h.b_pos.le
  have hl₀ : 0 < l := one_pos.trans_le hl
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = N * m := ⟨_, rfl⟩
  have hn₁ : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hN hm
  have hmn : m ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left m hN
  have m₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have m₂ : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have A₀ : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have B₀ : 1 ≤ B := by
    by_contra h₁
    have h₂ : B = 0 := by omega
    rw [h₂, Nat.cast_zero, mul_zero] at hB
    linarith
  rw [← hn]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * B + 1) * n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun j ↦ B * n + j * m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun j ↦ B * n + (N - 1 - j) * m := ⟨_, rfl⟩
  have hBn : n ≤ B * n := Nat.le_mul_of_pos_left n B₀
  have ht₁ : ∀ j, B * n ≤ t j := fun j ↦ by
    rw [ht]
    exact Nat.le_add_right _ _
  have hu₁ : ∀ j, B * n ≤ u j := fun j ↦ by
    rw [hu]
    exact Nat.le_add_right _ _
  have hsum : ∀ j, j < N → t j + m + u j = T := by
    intro j hj
    have h₁ := pieces_add m hj
    rw [← hn] at h₁
    rw [ht, hu, hT]
    calc B * n + j * m + m + (B * n + (N - 1 - j) * m)
        = 2 * B * n + (j * m + m + (N - 1 - j) * m) := by ring
      _ = (2 * B + 1) * n := by
          rw [h₁]
          ring
  have hTn : n ≤ T := by
    rw [hT]
    exact Nat.le_mul_of_pos_left n (by omega)
  have hT₁ : 1 ≤ T := hn₁.trans hTn
  have hRT : 0 < R T := hR.pos hT₁
  rw [← hT]
  -- the places
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (lo + hi) / 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * (A * m) + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ × ℕ → ℤ, p = fun q ↦ ⌊v * t q.1⌋ + q.2 * (W : ℕ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = ⌊v * T⌋ := ⟨_, rfl⟩
  have hp₁ : ∀ q, (p q : ℝ) = ⌊v * t q.1⌋ + q.2 * W := fun q ↦ by
    rw [hp]
    push_cast
    ring
  have hW₁ : (W : ℝ) ≤ (2 * A + 1) * m := by
    rw [hW]
    push_cast
    linarith
  have hiW : ∀ i : ℕ, i < N → 0 ≤ (i : ℝ) * W ∧ (i : ℝ) * W ≤ (2 * A + 1) * n := by
    intro i hi
    have h₁ : (i : ℝ) ≤ N := by exact_mod_cast hi.le
    have h₂ : (n : ℝ) = N * m := by
      rw [hn, Nat.cast_mul]
    refine ⟨by positivity, (mul_le_mul h₁ hW₁ (Nat.cast_nonneg W) (Nat.cast_nonneg N)).trans
      (le_of_eq ?_)⟩
    rw [h₂]
    ring
  have hBn₂ : (2 * A + 3) * (n : ℝ) ≤ (hi - lo) / 4 * (B * n : ℕ) := by
    have h₁ := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)
    rw [Nat.cast_mul]
    linarith
  have big : ∀ k : ℕ, B * n ≤ k → (2 * A + 3) * (n : ℝ) ≤ (hi - lo) / 4 * k := fun k hk ↦
    hBn₂.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by linarith))
  have big₁ : ∀ k : ℕ, B * n ≤ k → 1 ≤ k ∧ (0 : ℝ) < k := fun k hk ↦
    ⟨by omega, by exact_mod_cast (by omega : 0 < k)⟩
  have hAn : 0 ≤ (A : ℝ) * n := mul_nonneg A₀ (Nat.cast_nonneg n)
  -- the three directions
  have i₁ : ∀ q : ℕ × ℕ, q.2 < N → Inner lo hi ((p q - 0 : ℤ) / t q.1) := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := hiW q.2 hq
    refine inner_div (big₁ _ (ht₁ q.1)).2 ?_
    rw [← hv, sub_zero, hp₁]
    have h₃ := Int.floor_le (v * t q.1)
    have h₄ := Int.lt_floor_add_one (v * t q.1)
    refine le_trans ?_ (big _ (ht₁ q.1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have i₂ : ∀ q : ℕ × ℕ, q.1 < N → q.2 < N → Inner lo hi ((E - (p q + y) : ℤ) / u q.1) := by
    intro q hq₁ hq
    obtain ⟨h₁, h₂⟩ := hiW q.2 hq
    have h₃ := Int.floor_le (v * t q.1)
    have h₄ := Int.lt_floor_add_one (v * t q.1)
    have h₅ := Int.floor_le (v * T)
    have h₆ := Int.lt_floor_add_one (v * T)
    have h₇ : (T : ℝ) = t q.1 + m + u q.1 := by exact_mod_cast (hsum q.1 hq₁).symm
    have h₈ := abs_le.1 (hy.abs_sub_mul_le (Nat.cast_nonneg m))
    rw [div_mul_cancel₀ _ (one_pos.trans_le m₁).ne', ← hv] at h₈
    have h₉ : (hi - lo) / 4 * (m : ℝ) ≤ n := by
      have h₁₀ := mul_le_mul_of_nonneg_right (by linarith : (hi - lo) / 4 ≤ 1)
        (Nat.cast_nonneg (α := ℝ) m)
      linarith
    refine inner_div (big₁ _ (hu₁ q.1)).2 ?_
    rw [← hv]
    have h₁₁ : ((E - (p q + y) : ℤ) : ℝ) - v * u q.1 =
        (⌊v * T⌋ - v * T) - (⌊v * t q.1⌋ - v * t q.1) - q.2 * W - (y - v * m) := by
      rw [Int.cast_sub, Int.cast_add, hp₁, hE, h₇]
      ring
    rw [h₁₁]
    refine le_trans ?_ (big _ (hu₁ q.1))
    exact abs_le.2 ⟨by linarith [h₈.1, h₈.2], by linarith [h₈.1, h₈.2]⟩
  have i₃ : Inner lo hi (E / T) := by
    have h₁ : B * n ≤ T := by
      rw [hT]
      exact Nat.mul_le_mul_right n (by omega)
    refine inner_div (big₁ _ h₁).2 ?_
    rw [← hv, hE]
    have h₅ := Int.floor_le (v * T)
    have h₆ := Int.lt_floor_add_one (v * T)
    refine le_trans ?_ (big _ h₁)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the copies
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ → Blocks → ℝ, f = fun q ω ↦
      max (-excess a b w ω (t q.1) m (p q) (p q + y)) 0 := ⟨_, rfl⟩
  have hfm : ∀ q, Measurable (f q) := fun q ↦ by
    rw [hf]
    exact (measurable_excess a b w _ m _ _).neg.max measurable_const
  have hfi : iIndepFun f blockLaw := by
    refine iIndepFun_of_disjoint (A := fun q ↦ block (p q) (A * m) (t q.1) m) ?_ hfm ?_
    · intro q q' hq
      rw [hp, hW]
      refine disjoint_blocks (c := fun j ↦ ⌊v * t j⌋) (fun j j' hj ↦ ?_) q q' hq
      have h₁ : (j + 1) * m ≤ j' * m := Nat.mul_le_mul_right m hj
      rw [add_mul, one_mul] at h₁
      rw [ht]
      change B * n + j * m + m ≤ B * n + j' * m
      omega
    · intro q ω ω' hω
      have h₁ := max_sub_excess_congr (a := a) (b := b) (w := w) ha hb (c := p q) (x := p q)
        (L := A * m) (m := t q.1) (n := m) (d := 0) (H := 0)
        (by simp) (by
          rw [zero_add, sub_zero, Nat.cast_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg m)) hω (p q + y)
      rw [zero_sub, zero_sub] at h₁
      rw [hf]
      exact h₁
  have hfπ : ∀ q, blockLaw.real {ω | s ≤ f q ω} =
      blockLaw.real {ω | s ≤ max (-excess a b w ω 0 m 0 y) 0} := by
    intro q
    have h₁ := real_excess_mem a b w (t q.1) m (p q) (p q + y) (s := {z : ℝ | s ≤ max (-z) 0})
      (measurableSet_le measurable_const (measurable_neg.max measurable_const))
    rw [add_sub_cancel_left] at h₁
    rw [hf]
    exact h₁
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ), S = range N ×ˢ range N := ⟨_, rfl⟩
  have hS₁ : ∀ q ∈ S, q.1 < N ∧ q.2 < N := by
    intro q hq
    rw [hS] at hq
    exact ⟨Finset.mem_range.1 (Finset.mem_product.1 hq).1,
      Finset.mem_range.1 (Finset.mem_product.1 hq).2⟩
  have hS₂ : (S.card : ℝ) = (N : ℝ) ^ 2 := by
    rw [hS, Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
  -- the four exceptions
  obtain ⟨F₁, hF₁⟩ : ∃ F : Set Blocks, F = {ω | ∀ q ∈ S, f q ω < s} := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F : Set Blocks, F = ⋃ q ∈ S,
      {ω | l * R T ≤ max (excess a b w ω 0 (t q.1) 0 (p q)) 0} := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F : Set Blocks, F = ⋃ q ∈ S,
      {ω | l * R T ≤ max (excess a b w ω (t q.1 + m) (u q.1) (p q + y) E) 0} := ⟨_, rfl⟩
  obtain ⟨F₄, hF₄⟩ : ∃ F : Set Blocks, F =
      {ω | 2 * R T ≤ max (-excess a b w ω 0 T 0 E) 0} := ⟨_, rfl⟩
  have b₁ : blockLaw.real F₁ ≤ 1 / 4 := by
    rw [hF₁]
    exact real_forall_lt_le hfi hfm hfπ S (by rwa [hS₂])
  have many : ∀ G : ℕ × ℕ → Set Blocks, (∀ q ∈ S, blockLaw.real (G q) ≤ C / l ^ (2 * r + 2)) →
      blockLaw.real (⋃ q ∈ S, G q) ≤ 1 / 16 := by
    intro G hG
    refine (measureReal_biUnion_finset_le S G).trans ((Finset.sum_le_sum hG).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hS₂]
    exact hlN
  have b₂ : blockLaw.real F₂ ≤ 1 / 16 := by
    rw [hF₂]
    refine many _ fun q hq ↦ ?_
    obtain ⟨h₁, h₂⟩ := hS₁ q hq
    have h₃ := hsum q.1 h₁
    exact h.real_up_le hβ hR hC hup hl₀ (big₁ _ (ht₁ q.1)).1 (by omega) 0 (i₁ q h₂)
  have b₃ : blockLaw.real F₃ ≤ 1 / 16 := by
    rw [hF₃]
    refine many _ fun q hq ↦ ?_
    obtain ⟨h₁, h₂⟩ := hS₁ q hq
    have h₃ := hsum q.1 h₁
    exact h.real_up_le hβ hR hC hup hl₀ (big₁ _ (hu₁ q.1)).1 (by omega) _ (i₂ q h₁ h₂)
  have b₄ : blockLaw.real F₄ ≤ 1 / 4 := by
    rw [hF₄]
    exact h.real_down_le hR hT₁ i₃
  -- one reading of the clocks without exceptions
  obtain ⟨ω, hω⟩ := exists_notMem_of_real_lt (E := F₁ ∪ F₂ ∪ F₃ ∪ F₄) (by
    have h₁ := measureReal_union_le (μ := blockLaw) (F₁ ∪ F₂ ∪ F₃) F₄
    have h₂ := measureReal_union_le (μ := blockLaw) (F₁ ∪ F₂) F₃
    have h₃ := measureReal_union_le (μ := blockLaw) F₁ F₂
    linarith)
  have w₁ : ω ∉ F₁ := fun h₁ ↦ hω (Or.inl (Or.inl (Or.inl h₁)))
  have w₂ : ω ∉ F₂ := fun h₁ ↦ hω (Or.inl (Or.inl (Or.inr h₁)))
  have w₃ : ω ∉ F₃ := fun h₁ ↦ hω (Or.inl (Or.inr h₁))
  have w₄ : ω ∉ F₄ := fun h₁ ↦ hω (Or.inr h₁)
  rw [hF₁] at w₁
  rw [hF₂] at w₂
  rw [hF₃] at w₃
  rw [hF₄] at w₄
  obtain ⟨q, hq⟩ := not_forall.1 w₁
  obtain ⟨hqS, hq₁⟩ := Classical.not_imp.1 hq
  have h₁ : s ≤ max (-excess a b w ω (t q.1) m (p q) (p q + y)) 0 := by
    rw [hf] at hq₁
    exact not_lt.1 hq₁
  have h₂ : s ≤ -excess a b w ω (t q.1) m (p q) (p q + y) := by
    rcases le_max_iff.1 h₁ with h₃ | h₃
    · exact h₃
    · exact absurd h₃ (not_le.2 hs)
  have h₃ : excess a b w ω 0 (t q.1) 0 (p q) < l * R T :=
    (le_max_left _ _).trans_lt (not_le.1 fun h₄ ↦ w₂ (Set.mem_iUnion₂.2 ⟨q, hqS, h₄⟩))
  have h₄ : excess a b w ω (t q.1 + m) (u q.1) (p q + y) E < l * R T :=
    (le_max_left _ _).trans_lt (not_le.1 fun h₄ ↦ w₃ (Set.mem_iUnion₂.2 ⟨q, hqS, h₄⟩))
  have h₅ : -excess a b w ω 0 T 0 E < 2 * R T := (le_max_left _ _).trans_lt (not_le.1 w₄)
  have h₆ := excess_add_le ha hb w ω 0 (t q.1 + m) (u q.1) 0 (p q + y) E
  have h₇ := excess_add_le ha hb w ω 0 (t q.1) m 0 (p q) (p q + y)
  rw [hsum q.1 (hS₁ q hqS).1, Nat.zero_add] at h₆
  rw [Nat.zero_add] at h₇
  have h₈ := mul_le_mul_of_nonneg_right hl hRT.le
  linarith

/-! ### The tail -/

/-- **A single excess is hardly ever far below zero.** -/
theorem Cone.exists_low (h : Cone a b w lo hi g) (hε : 0 ≤ ε) (hβ : 0 < β - ε) (hβ' : β + ε < 1) :
    ∃ κ C : ℝ, 2 < κ ∧ 1 ≤ C ∧ ∀ R : ℕ → ℝ, Gauged a b w lo hi β ε R →
      ∀ (m : ℕ) (y : ℤ), 1 ≤ m → Inner lo hi (y / m) → ∀ s : ℝ, 0 < s →
        blockLaw.real {ω | s * R m ≤ max (-excess a b w ω 0 m 0 y) 0} ≤ C * s ^ (-κ) := by
  have hd : 0 < hi - lo := sub_pos.2 h.lo_lt_hi
  have hab : 0 < min a b := lt_min h.a_pos h.b_pos
  have hβ₁ : 0 < 1 - (β + ε) := by linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (max (1 / (β - ε)) (2 / (1 - (β + ε))))
  have hr₁ := (le_max_left _ _).trans_lt hr
  have hr₂ := (le_max_right _ _).trans_lt hr
  rw [div_lt_iff₀ hβ] at hr₁
  rw [div_lt_iff₀ hβ₁] at hr₂
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * r + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have r₀ : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hq₁ : (r : ℝ) < q := by
    rw [hq]
    push_cast
    linarith
  have hq₀ : 0 < q := r₀.trans_lt hq₁
  have hq₂ : 1 < q * (β - ε) := hr₁.trans (mul_lt_mul_of_pos_right hq₁ hβ)
  have hq₃ : 2 < q * (1 - (β + ε)) := hr₂.trans (mul_lt_mul_of_pos_right hq₁ hβ₁)
  rw [hq] at hq₂
  obtain ⟨C, hC, hup⟩ := h.exists_upper hβ hq₂
  obtain ⟨A, hA⟩ := exists_nat_ge (w / min a b)
  rw [div_le_iff₀ hab, mul_comm] at hA
  obtain ⟨B, hB⟩ := exists_nat_ge (4 * (2 * (A : ℝ) + 3) / (hi - lo))
  rw [div_le_iff₀ hd, mul_comm (B : ℝ)] at hB
  -- the exponents and the constants
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = 2 / q + (β + ε) := ⟨_, rfl⟩
  have hϑ₀ : 0 < ϑ := by
    rw [hϑ]
    exact add_pos (div_pos two_pos hq₀) (by linarith)
  have hϑ₁ : ϑ < 1 := by
    have h₁ : 2 / q < 1 - (β + ε) := (div_lt_iff₀ hq₀).2 (by rwa [mul_comm])
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 / ϑ := ⟨_, rfl⟩
  have hκ₂ : 2 < κ := by
    rw [hκ, lt_div_iff₀ hϑ₀]
    linarith
  have hκϑ : ϑ * κ = 2 := by
    rw [hκ]
    exact mul_div_cancel₀ _ hϑ₀.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * B + 1 := ⟨_, rfl⟩
  have hx₁ : 1 ≤ x := by
    have h₁ : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    linarith
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : ℝ, l₀ = 16 * C + 1 := ⟨_, rfl⟩
  have hl₁ : 1 ≤ l₀ := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * l₀ * x ^ (β + ε) := ⟨_, rfl⟩
  have hD₀ : 0 < D := by
    rw [hD]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have hDκ : 0 < D ^ κ := Real.rpow_pos_of_pos hD₀ _
  refine ⟨κ, 8 * D ^ κ + 1, hκ₂, by linarith, fun R hR m y hm hy s hs ↦ ?_⟩
  have hRm : 0 < R m := hR.pos hm
  obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = blockLaw.real {ω | s * R m ≤ max (-excess a b w ω 0 m 0 y) 0} :=
    ⟨_, rfl⟩
  have hπ₀ : 0 ≤ π := by
    rw [hπ]
    exact measureReal_nonneg
  have hπ₁ : π ≤ 1 := by
    rw [hπ]
    exact measureReal_le_one
  rw [← hπ]
  have hsκ : 0 < s ^ κ := Real.rpow_pos_of_pos hs _
  rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ hsκ]
  rcases hπ₀.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul]
    linarith
  -- the number of copies
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = √(2 / π) := ⟨_, rfl⟩
  have hz₂ : z ^ 2 = 2 / π := by
    rw [hz]
    exact Real.sq_sqrt (div_pos two_pos h₀).le
  have hz₁ : 1 ≤ z := by
    rw [hz]
    refine Real.one_le_sqrt.2 ((one_le_div h₀).2 (by linarith))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈z⌉₊ := ⟨_, rfl⟩
  have hN₁ : z ≤ N := by
    rw [hN]
    exact Nat.le_ceil z
  have hN₂ : (N : ℝ) ≤ 2 * z := by
    have h₁ := Nat.ceil_lt_add_one (zero_le_one.trans hz₁)
    rw [← hN] at h₁
    linarith
  have hN₃ : (1 : ℝ) ≤ N := hz₁.trans hN₁
  have hN₀ : (0 : ℝ) < N := one_pos.trans_le hN₃
  have hN₄ : 1 ≤ N := by exact_mod_cast hN₃
  have hN₅ : 2 ≤ (N : ℝ) ^ 2 * π := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hz₁) hN₁ 2) hπ₀
    rwa [hz₂, div_mul_cancel₀ _ h₀.ne'] at h₁
  have hN₆ : (N : ℝ) ^ 2 * π ≤ 8 := by
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN₀.le hN₂ 2) hπ₀
    rw [mul_pow, hz₂, mul_assoc, div_mul_cancel₀ _ h₀.ne'] at h₁
    linarith
  -- the step
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = l₀ * (N : ℝ) ^ (2 / q) := ⟨_, rfl⟩
  have hNq : 1 ≤ (N : ℝ) ^ (2 / q) := Real.one_le_rpow hN₃ (div_pos two_pos hq₀).le
  have hl₂ : 1 ≤ l := by
    rw [hl]
    exact hl₁.trans (le_mul_of_one_le_right (by linarith) hNq)
  have hl₃ : l ^ (2 * r + 2) = l₀ ^ (2 * r + 2) * (N : ℝ) ^ 2 := by
    rw [hl, mul_pow, ← Real.rpow_mul_natCast hN₀.le, ← hq, div_mul_cancel₀ _ hq₀.ne',
      Real.rpow_two]
  have hl₄ : (N : ℝ) ^ 2 * (C / l ^ (2 * r + 2)) ≤ 1 / 16 := by
    have h₁ : l₀ ≤ l₀ ^ (2 * r + 2) := le_self_pow₀ hl₁ (by omega)
    have h₂ : (N : ℝ) ^ 2 * (C / (l₀ ^ (2 * r + 2) * (N : ℝ) ^ 2)) = C / l₀ ^ (2 * r + 2) := by
      rw [← mul_div_assoc, mul_comm ((N : ℝ) ^ 2) C, mul_div_mul_right _ _ (pow_pos hN₀ 2).ne']
    have h₃ : 0 < l₀ ^ (2 * r + 2) := by linarith
    rw [hl₃, h₂, div_le_iff₀ h₃]
    linarith
  have h₁ := h.low_step hβ.le hR hC (hup R hR) hA hB hl₂ hm hy hN₄ hl₄ (mul_pos hs hRm)
    (by rwa [← hπ])
  have h₂ : R ((2 * B + 1) * (N * m)) ≤ (x * N) ^ (β + ε) * R m := by
    refine hR.le_mul_rpow' hβ.le hε hm (Nat.mul_pos (by omega) (Nat.mul_pos hN₄ hm))
      (hx₁.trans (le_mul_of_one_le_right (by linarith) hN₃)) (le_of_eq ?_)
    rw [hx]
    push_cast
    ring
  have h₃ : s ≤ D * (N : ℝ) ^ ϑ := by
    have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 4 * l))
    have h₅ : 4 * l * ((x * N) ^ (β + ε) * R m) = D * (N : ℝ) ^ ϑ * R m := by
      rw [hl, hD, hϑ, Real.rpow_add hN₀, Real.mul_rpow (zero_le_one.trans hx₁) hN₀.le]
      ring
    rw [h₅] at h₄
    exact le_of_mul_le_mul_right h₄ hRm
  have h₆ : s ^ κ ≤ D ^ κ * (N : ℝ) ^ 2 := by
    refine (Real.rpow_le_rpow hs.le h₃ (by linarith)).trans (le_of_eq ?_)
    rw [Real.mul_rpow hD₀.le (Real.rpow_nonneg hN₀.le _), ← Real.rpow_mul hN₀.le, hκϑ,
      Real.rpow_two]
  calc π * s ^ κ ≤ π * (D ^ κ * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h₆ hπ₀
    _ = D ^ κ * ((N : ℝ) ^ 2 * π) := by ring
    _ ≤ D ^ κ * 8 := mul_le_mul_of_nonneg_left hN₆ hDκ.le
    _ ≤ 8 * D ^ κ + 1 := by linarith

end KExclusionFlux.KExclusion.Price
