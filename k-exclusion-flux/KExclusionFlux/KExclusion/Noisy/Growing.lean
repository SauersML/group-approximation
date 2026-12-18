/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Increase
public import KExclusionFlux.KExclusion.Price.Grows

/-!
# If the meeting place is typical, the variance grows with the distance

`varianceGrows`: for whole `K` and `0 < p < K`, the statement `TypicalMeeting K p` implies
`VarianceGrows K p`.  The number `m` of fresh places depends only on `K` and `p`.

*Proof.*  Let `Q` be the whole part of `κ * log L`, with a small `κ`.  By `TypicalMeeting` the two
families meet well, with probability at least one half: around the place where they first meet, all
prices between places and times at a distance of at most `Q` are nearly the usual ones
(`goodPlace_of_typicalNear`).  By `exists_increase` the mean square of the difference of the two
prices grows by at least `exp (-m * (Q + 1))`.  This is at least `L ^ (-e)` if `m * κ` is `e / 2`
and `L` is large.

*Credits.*  The plan is that of S. Armstrong, hexagon:2612.02098.  See also
`KExclusion/Noisy/Increase`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory

namespace KExclusionFlux.KExclusion.Noisy

open Price

variable {K p δ R : ℝ} {ω : Blocks}

/-- **A typical place is good.** -/
theorem goodPlace_of_typicalNear {Q k : ℕ} {z : ℤ} (hQ : 1 ≤ Q) (hk : Q ≤ k) (h1 : (Q : ℝ) ≤ R)
    (h2 : R ≤ 2 * Q) (hδ : 0 ≤ δ) (h : TypicalNear K p ω R (δ / 2) 3 z (k + 1)) :
    GoodPlace K p δ ω Q k z := by
  have hQ' : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 hQ
  have e1 : ((k - Q : ℕ) : ℝ) = (k : ℝ) - Q := Nat.cast_sub hk
  have e2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
  have e3 : ((2 * Q + 1 : ℕ) : ℝ) = 2 * (Q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hb : δ / 2 * R ≤ δ * Q := by
    have h3 := mul_le_mul_of_nonneg_left h2 hδ
    linarith
  have key : ∀ (m n : ℕ) (u v : ℤ), 1 ≤ n → (k : ℝ) - Q ≤ m → (m : ℝ) + n ≤ (k : ℝ) + 1 + Q →
      |u - z| ≤ (Q : ℤ) → |v - z| ≤ (Q : ℤ) →
        |price (K - p) p Set.univ ω m n u v - usual K p n ((v : ℝ) - u)| ≤ δ * Q := by
    intro m n u v hn hm hmn hu hv
    have c : ∀ w : ℤ, |w - z| ≤ (Q : ℤ) → |(w : ℝ) - z| ≤ 3 * R := fun w hw ↦ by
      have c1 : ((|w - z| : ℤ) : ℝ) ≤ ((Q : ℤ) : ℝ) := Int.cast_le.2 hw
      rw [Int.cast_abs, Int.cast_sub, Int.cast_natCast] at c1
      linarith
    have c1 : ((k + 1 : ℕ) : ℝ) - 3 * R ≤ m := by
      rw [e2]
      linarith
    have c2 : (m : ℝ) + n ≤ ((k + 1 : ℕ) : ℝ) + 3 * R := by
      rw [e2]
      linarith
    exact (h.1 m n u v hn c1 c2 (c u hu) (c v hv)).trans hb
  intro x y hx hy
  refine ⟨key (k - Q) Q x y hQ e1.ge ?_ hx hy,
    key (k - Q) (2 * Q + 1) x y (by omega) e1.ge ?_ hx hy,
    key (k + 1) Q x y hQ ?_ (congrArg (· + (Q : ℝ)) e2).le hx hy⟩
  · rw [e1]
    linarith
  · rw [e1, e3]
    linarith
  · rw [e2]
    linarith

/-- **If the first meeting is typical, the families meet well.** -/
theorem meetsWell_of_firstMeetsAt {l : ℤ} {N s t Q : ℕ} (hQ : 1 ≤ Q) (h1 : (Q : ℝ) ≤ R)
    (h2 : R ≤ 2 * Q) (hδ : 0 ≤ δ) (hs : FirstMeetsAt K p ω l N s) (hst : s ≤ t)
    (hR : 3 * R ≤ s) (h : ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z →
      TypicalNear K p ω R (δ / 2) 3 z s) : MeetsWell K p δ ω l N t Q := by
  have hQ' : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 hQ
  have h3 : Q + 1 ≤ s := by
    have h4 : ((Q + 1 : ℕ) : ℝ) ≤ s := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    exact Nat.cast_le.1 h4
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hk : Q ≤ k := by omega
  exact ⟨k, by omega, hs, hk, fun z _ hz hz' ↦
    goodPlace_of_typicalNear hQ hk h1 h2 hδ (h z hz hz')⟩

/-- **If the meeting place is typical, the variance grows with the distance.** -/
theorem varianceGrows (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K) (hT : TypicalMeeting K p) :
    VarianceGrows K p := by
  obtain ⟨m, hm, δ, hδ, Q₀, hinc⟩ := exists_increase K hp hpK
  obtain ⟨A, _, hT⟩ := hT
  intro e he
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = e / 2 / m := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]
    exact div_pos (half_pos he) hm'
  have hκm : (m : ℝ) * κ = e / 2 := by
    rw [hκ]
    exact mul_div_cancel₀ _ hm'.ne'
  have hlog : Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT e κ (δ / 2) 3 (1 / 2) he hκ0 (half_pos hδ) three_pos one_half_pos,
    hlog.eventually_ge_atTop (((Q₀ + 1 : ℕ) : ℝ) / κ), hlog.eventually_ge_atTop (2 * m / e),
    hpow.eventually_ge_atTop (m : ℝ), eventually_ge_atTop 1] with L g1 g2 g3 g4 g5
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 g5
  rw [div_le_iff₀ hκ0, mul_comm] at g2
  rw [div_le_iff₀ he] at g3
  -- the length of the silent stretch
  obtain ⟨R, hR⟩ : ∃ R, R = κ * Real.log L := ⟨_, rfl⟩
  rw [← hR] at g1 g2
  have hR0 : 0 ≤ R := (Nat.cast_nonneg _).trans g2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ⌊R⌋₊ := ⟨_, rfl⟩
  have q1 : (Q : ℝ) ≤ R := by
    rw [hQ]
    exact Nat.floor_le hR0
  have q2 : R < Q + 1 := by
    rw [hQ]
    exact Nat.lt_floor_add_one R
  have q3 : Q₀ + 1 ≤ Q := by
    rw [hQ]
    exact Nat.le_floor g2
  have q4 : 1 ≤ Q := by omega
  have q5 : R ≤ 2 * Q := by
    have h1 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 q4
    linarith
  -- the gain is large enough
  have h1 : (L : ℝ) ^ (-e) ≤ Real.exp (-((m : ℝ) * (Q + 1))) := by
    rw [Real.rpow_def_of_pos hL]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left q1 hm'.le
    have h3 : (m : ℝ) * R = e / 2 * Real.log L := by rw [hR, ← mul_assoc, hκm]
    linarith
  refine ⟨m, hm, g4, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * L ^ A + Q)] with N hN l hl hlm
  have t1 : 2 * L ^ A ≤ N := (Nat.le_add_right _ _).trans hN
  have t2 : L ^ A + Q ≤ N := by
    refine (Nat.add_le_add_right ?_ Q).trans hN
    rw [two_mul]
    exact Nat.le_add_right _ _
  have hl0 : (0 : ℤ) < l := by
    have h2 : (m : ℝ) ≤ l := g4.trans hl
    have h3 : m ≤ l := Nat.cast_le.1 h2
    omega
  -- the families meet well with probability at least one half
  have hmeas : MeasurableSet {ω | MeetsWell K p δ ω l N (L ^ A) Q} :=
    measurableSet_setOf.2 (measurable_meetsWell K p δ l N (L ^ A) Q)
  have hsub : {ω | MeetsWell K p δ ω l N (L ^ A) Q}ᶜ ⊆ {ω | ¬ ∃ s ≤ L ^ A,
      FirstMeetsAt K p ω l N s ∧ 3 * R ≤ s ∧ ∀ z, PassesBy K p ω 0 N s z →
        PassesBy K p ω l N s z → TypicalNear K p ω R (δ / 2) 3 z s} := by
    intro ω hω hex
    obtain ⟨s, hs, hf, hs', hz⟩ := hex
    exact hω (meetsWell_of_firstMeetsAt q4 q1 q5 hδ.le hf hs hs' hz)
  have h2 := (measureReal_mono (μ := blockLaw) hsub (measure_ne_top _ _)).trans
    (g1 l hl (by omega) N t1)
  have h2' := probReal_add_probReal_compl (μ := blockLaw) hmeas
  have h3 : 1 / 2 ≤ blockLaw.real {ω | MeetsWell K p δ ω l N (L ^ A) Q} := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-((m : ℝ) * (Q + 1)))).le
  have h5 := hinc Q (by omega) l N (L ^ A) hl0 t2
  have h6 : ∀ x : ℤ, ∫ ω, (flat K p ω 0 N x - flat K p ω 0 N 0) ^ 2 ∂blockLaw =
      ∫ ω, (flat K p ω 0 N 0 - flat K p ω 0 N x) ^ 2 ∂blockLaw := fun x ↦
    integral_congr_ae (ae_of_all _ fun ω ↦ sub_sq_comm _ _)
  rw [h6 l, h6 ((l + m : ℕ) : ℤ), Nat.cast_add]
  linarith

end KExclusionFlux.KExclusion.Noisy
