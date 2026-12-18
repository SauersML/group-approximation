/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Crossing
public import KExclusionFlux.KExclusion.Apart.Location
public import KExclusionFlux.KExclusion.Apart.Untypical
public import KExclusionFlux.KExclusion.Price.Monge

set_option autoImplicit false

/-!
# When the place where two families meet is typical

Here is no probability.  Let the readings `ω` of the clocks be given, and let the following hold.

* The two families have met at the time `T`.
* For all times up to `T` and all places at a distance of at most `X` from `0`: best ways stay near
  for the next `R` units of time (`Stays`), and the clocks near these places don't ring too often.
* Best ways from the two starts are at a distance of at most `X` until the time `T`.
* At no time `k < T` there is a place `z` with an untypical box a little later, such that the two
  families cross near `z` for all handicaps in an interval of the length one.

Then the box around the place where the two families meet first is typical
(`exists_typical_meeting`).

*Proof.*  Let `s` be the first whole time at which they meet, and `k = s - t`.  At the time `k` they
have not met, and best ways of both go over the meeting place `z` at the time `s`.  So they cross
near `z` for many handicaps (`exists_crosses_of_ways`), and the box around `z` can't be untypical.
-/

@[expose] public section

namespace KExclusionFlux.KExclusion.Price

variable {K p : ℝ} {ω : Blocks}

/-- `Stays`, with the times written as they are and not as differences. -/
theorem Stays.abs_le {k R N s : ℕ} {Y ρ : ℝ} {q z : ℤ} (h : Stays K p ω k R (N - k - R) Y q)
    (hN : k + R ≤ N) (hks : k ≤ s) (hs : s ≤ k + R)
    (hρ : ρ ≤ 0 ∨ k < s ∧ ρ ≤ ((ω (z, s - 1)).1 : ℝ))
    (hcost : price (K - p) p Set.univ ω k (s - k) q z + flat K p ω s (N - s) z ≤
      flat K p ω k (N - k) q + ρ) : |(z : ℝ) - q| ≤ Y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hks
  refine h t z ρ (by omega) ?_ ?_
  · rcases hρ with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨by omega, h2⟩
  · have e1 : N - (k + t) = R - t + (N - k - R) := by omega
    have e2 : N - k = R + (N - k - R) := by omega
    rw [Nat.add_sub_cancel_left, e1] at hcost
    refine hcost.trans (le_of_eq ?_)
    rw [← e2]

/-- **When the place where two families meet is typical.** -/
theorem exists_typical_meeting (hp : 0 < p) (hpK : p < K) {l N T t w R X X' S : ℕ}
    {Q δ C₀ M Y Y' : ℝ} (hX : Exchange (K - p) p ω)
    (hW : ∀ (m n : ℕ) (x y : ℤ), ∃ j : ℤ,
      price (K - p) p Set.univ ω m n x y = j + (K - p) * ((y : ℝ) - x))
    (ht1 : 1 ≤ t) (htR : t ≤ R) (hRN : T + R ≤ N) (htN : T + (2 * t + 1) ≤ N)
    (hQt : C₀ * Q ≤ t) (hw : M + 2 * K * t + 1 ≤ min (K - p) p * (w - t))
    (hY'X : Y' + l ≤ X) (hXX' : X + Y + w ≤ X') (hYS : Y ≤ S) (hYl : 2 * Y < l)
    (h1 : MeetsAt K p ω l N T)
    (h2 : ∀ k ≤ T, ∀ q : ℤ, |q| ≤ X → Stays K p ω k R (N - k - R) Y q)
    (h3 : ∀ k ≤ T, ∀ u : ℤ, |u| ≤ X' → heard ω u k (2 * t + 1) ≤ M)
    (h4 : Stays K p ω 0 T (N - 0 - T) Y' 0) (h5 : Stays K p ω 0 T (N - 0 - T) Y' l)
    (h6 : ∀ k < T, ¬ ∃ z, ω ∈ Untypical K p Q δ C₀ k t w M z ∧ ∃ c₀ : ℝ, ∀ c, c₀ < c →
      c ≤ c₀ + 1 → ∃ β, z - β ∈ Finset.Icc (-(S : ℤ)) S ∧
        Crosses K p ω l c k (2 * t + 1) (N - (k + (2 * t + 1))) (M + 1) β z) :
    ∃ s ≤ T, FirstMeetsAt K p ω l N s ∧ C₀ * Q ≤ s ∧
      ∀ z, PassesBy K p ω 0 N s z → PassesBy K p ω l N s z → TypicalNear K p ω Q δ C₀ z s := by
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hT0 : 0 + T ≤ N := by omega
  -- best ways from the two starts don't go far until the time `T`
  have hfar : ∀ (x : ℤ), Stays K p ω 0 T (N - 0 - T) Y' x → |(x : ℝ)| ≤ l → ∀ k ≤ T, ∀ q : ℤ,
      price (K - p) p Set.univ ω 0 k x q + flat K p ω k (N - k) q = flat K p ω 0 N x →
        |(q : ℝ)| ≤ X := by
    intro x hx hxl k hk q hq
    have e1 : |(q : ℝ) - x| ≤ Y' := hx.abs_le (ρ := 0) hT0 (Nat.zero_le k) (by omega)
      (Or.inl le_rfl) (by rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact hq.le)
    have e2 := abs_add_le ((q : ℝ) - x) x
    rw [sub_add_cancel] at e2
    linarith
  have hY'0 : 0 ≤ Y' := (abs_nonneg _).trans (h4.abs_le (z := 0) (s := 0) (ρ := 0) hT0 le_rfl
    (Nat.zero_le _) (Or.inl le_rfl) (by
      have e2 : price (K - p) p Set.univ ω 0 0 0 0 = 0 := by
        change (ENNReal.ofReal (toll (K - p) p 0 0)).toReal = 0
        rw [toll_self, ENNReal.ofReal_zero, ENNReal.toReal_zero]
      rw [Nat.sub_zero, e2]
      linarith))
  have hlX : |(l : ℤ)| ≤ (X : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg l)]
    have e1 : (l : ℝ) ≤ X := by linarith
    exact_mod_cast e1
  -- the first whole time at which the two families meet
  obtain ⟨s, hs, hmin⟩ : ∃ s, MeetsAt K p ω l N s ∧ ∀ t < s, ¬ MeetsAt K p ω l N t := by
    classical
    exact ⟨Nat.find ⟨T, h1⟩, Nat.find_spec ⟨T, h1⟩, fun t ht ↦ Nat.find_min ⟨T, h1⟩ ht⟩
  have hsT : s ≤ T := by
    by_contra h
    exact hmin T (not_le.1 h) h1
  have hts : t ≤ s := by
    by_contra h
    obtain ⟨y, g1, g2⟩ := hs
    have e1 : |(y : ℝ) - (0 : ℤ)| ≤ Y :=
      (h2 0 (Nat.zero_le T) 0 (by rw [abs_zero]; exact Int.natCast_nonneg X)).abs_le (ρ := 0)
        (by omega) (Nat.zero_le s) (by omega) (Or.inl le_rfl)
        (by rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact g1.le)
    have e2 : |(y : ℝ) - (l : ℤ)| ≤ Y :=
      (h2 0 (Nat.zero_le T) l hlX).abs_le (ρ := 0) (by omega) (Nat.zero_le s) (by omega)
        (Or.inl le_rfl) (by rw [Nat.sub_zero, Nat.sub_zero, add_zero]; exact g2.le)
    rw [Int.cast_zero, sub_zero] at e1
    rw [Int.cast_natCast] at e2
    have e3 := (abs_le.1 e1).2
    have e4 := (abs_le.1 e2).1
    linarith
  refine ⟨s, hsT, ⟨hs, hmin⟩, hQt.trans (Nat.cast_le.2 hts), fun z hz1 hz2 ↦ ?_⟩
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hts
  have hk : k < k + t := by omega
  have hkT : k < T := by omega
  have hkN : k + R ≤ N := by omega
  -- the two best ways at the time `k`
  obtain ⟨q₁, a1, a2⟩ := hz1 k hk
  obtain ⟨q₂, b1, b2⟩ := hz2 k hk
  have a3 : |(q₁ : ℝ)| ≤ X :=
    hfar 0 h4 (by rw [Int.cast_zero, abs_zero]; exact hl0) k hkT.le q₁ a1
  have b3 : |(q₂ : ℝ)| ≤ X :=
    hfar l h5 (by rw [Int.cast_natCast, abs_of_nonneg hl0]) k hkT.le q₂ b1
  have a4 : |(z : ℝ) - q₁| ≤ Y := (h2 k hkT.le q₁ (by exact_mod_cast a3)).abs_le hkN hk.le
    (by omega) (Or.inr ⟨hk, le_rfl⟩) a2
  have b4 : |(z : ℝ) - q₂| ≤ Y := (h2 k hkT.le q₂ (by exact_mod_cast b3)).abs_le hkN hk.le
    (by omega) (Or.inr ⟨hk, le_rfl⟩) b2
  -- the clocks near `z`
  have hM : ∀ e ∈ around k (2 * t + 1) w z, heard ω e.1 k (2 * t + 1) ≤ M := by
    intro e he
    refine h3 k hkT.le e.1 ?_
    have g1 : |(e.1 : ℝ) - z| ≤ w := by exact_mod_cast he.1
    have g2 := abs_add_le ((e.1 : ℝ) - z) ((z : ℝ) - q₁)
    have g3 := abs_add_le ((e.1 : ℝ) - z + ((z : ℝ) - q₁)) q₁
    have g4 : (e.1 : ℝ) - z + ((z : ℝ) - q₁) + q₁ = e.1 := by ring
    rw [g4] at g3
    have g5 : |(e.1 : ℝ)| ≤ X' := by linarith
    exact_mod_cast g5
  have hring : ((ω (z, k + t - 1)).1 : ℝ) ≤ M := by
    rw [← heard_one]
    refine (heard_mono ω z (by omega) (by omega)).trans (hM (z, k) (mem_around ?_ le_rfl ?_))
    · rw [sub_self, abs_zero]
      exact hw0
    · omega
  have hU : ω ∈ Untypical K p Q δ C₀ k t w M z := mem_untypical hp hpK hQt hw hM hnot
  -- the two families cross near `z`
  have h7 := h6 k hkT
  have e0 : 2 * t + 1 = t + (t + 1) := by omega
  rw [e0] at h7
  obtain ⟨r, rfl⟩ : ∃ r, N = k + (t + (t + 1) + r) := ⟨N - (k + (2 * t + 1)), by omega⟩
  have e1 : k + (t + (t + 1) + r) - (k + t) = t + 1 + r := by omega
  have e2 : k + (t + (t + 1) + r) - (k + (t + (t + 1))) = r := by omega
  rw [Nat.add_sub_cancel_left] at a1 b1
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, e1] at a2 b2
  rw [e2] at h7
  obtain ⟨c₀, hc₀⟩ := exists_crosses_of_ways hp hpK (hX.mono (Int.natCast_nonneg l) k) (hW 0 k)
    (hmin k hk) a1 b1 (a2.trans (add_le_add le_rfl hring)) (b2.trans (add_le_add le_rfl hring))
  refine h7 ⟨z, hU, c₀, fun c g1 g2 ↦ ?_⟩
  obtain ⟨β, g3, g4, g5⟩ := hc₀ c g1 g2
  refine ⟨β, Finset.mem_Icc.2 ?_, g5⟩
  have g6 : (q₁ : ℝ) ≤ β := Int.cast_le.2 g3
  have g7 : (β : ℝ) ≤ q₂ := Int.cast_le.2 g4.le
  have g8 := (abs_le.1 a4).2
  have g9 := (abs_le.1 b4).1
  have g10 : (-(S : ℝ)) ≤ (z : ℝ) - β := by linarith
  have g11 : (z : ℝ) - β ≤ S := by linarith
  constructor
  · exact_mod_cast g10
  · exact_mod_cast g11

end KExclusionFlux.KExclusion.Price
