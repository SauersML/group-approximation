/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.TwoWays
public import KExclusionFlux.KExclusion.Price.Tube
public import Mathlib.Data.Int.Interval

set_option autoImplicit false

/-!
# Two cheap ways through a tube

`tubeClocks z m L Y d` is the set of the clocks of the tube of the width `d` around the chord from
the place `z` at the time `m` to the place `z + Y` at the time `m + L`.

`Serves.exists_two_le`: let `M`, `x`, `β`, `θ` and `V` be as in `Serves`, and take `h` large and a
chord of length `L`, about `M * h / x`, with a direction in `V`. Look at the pieces of routes that
begin and end in the tube of the width `θ * L`. Then the probability that two of them that are never
at the same place at the same moment save `(M - 4) * h` each, or that one saves `2.2 * M * h`, is at
most `exp (-1.7 * β * h)`. For comparison, a single way from end to end inside the tube saves
`M * h` with probability at least `exp (-1.05 * β * h)`; this is `Serves.one`.

A piece may begin and end inside a unit of time. What it saves is counted against the typical price
of the whole units of time between its ends, see `Piece.Saves`.

This is the statement (two) of the page `k-exclusion-is-rough-at-every-density-proof` of this
repository, Section 3.
-/

@[expose] public section

open MeasureTheory Set

namespace KExclusionFlux.KExclusion.Price

/-- The clocks of the tube around a chord. -/
def tubeClocks (z : ℤ) (m L : ℕ) (Y : ℤ) (d : ℝ) : Set (ℤ × ℕ) :=
  {e | e ∈ chordTube z m L Y d ∧ e.2 < m + L}

/-- A tube has at most `(L + 1) * (2 * d + 1)` points. -/
theorem exists_finset_tube (z : ℤ) (m L : ℕ) (Y : ℤ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ F : Finset (ℤ × ℕ), (∀ e, e ∈ F ↔ e ∈ chordTube z m L Y d) ∧
      (F.card : ℝ) ≤ (L + 1) * (2 * d + 1) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ t : ℕ, g t = z + Y / L * t := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Finset (ℤ × ℕ), ∀ t : ℕ, R t =
      (Finset.Icc ⌈g t - d⌉ ⌊g t + d⌋).image fun i : ℤ ↦ (i, m + t) := ⟨_, fun _ ↦ rfl⟩
  have hcard : ∀ t : ℕ, ((R t).card : ℝ) ≤ 2 * d + 1 := by
    intro t
    have h0 : (R t).card ≤ (Finset.Icc ⌈g t - d⌉ ⌊g t + d⌋).card := by
      rw [hR]
      exact Finset.card_image_le
    refine (Nat.cast_le.2 h0).trans ?_
    rw [Int.card_Icc]
    have h1 : (⌊g t + d⌋ : ℝ) ≤ g t + d := Int.floor_le _
    have h2 : g t - d ≤ (⌈g t - d⌉ : ℝ) := Int.le_ceil _
    rcases le_total 0 (⌊g t + d⌋ + 1 - ⌈g t - d⌉) with h | h
    · have h3 : (((⌊g t + d⌋ + 1 - ⌈g t - d⌉).toNat : ℤ) : ℝ) =
          ((⌊g t + d⌋ + 1 - ⌈g t - d⌉ : ℤ) : ℝ) :=
        congrArg (fun k : ℤ ↦ (k : ℝ)) (Int.toNat_of_nonneg h)
      rw [Int.cast_natCast] at h3
      rw [h3, Int.cast_sub, Int.cast_add, Int.cast_one]
      linarith
    · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
      linarith
  refine ⟨(Finset.range (L + 1)).biUnion R, fun e ↦ ?_, ?_⟩
  · rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨t, ht, he⟩
      rw [hR] at he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
      have h3 := Int.ceil_le.1 h1
      have h4 := Int.le_floor.1 h2
      rw [hg] at h3 h4
      have h5 : ((m + t : ℕ) : ℝ) - m = t := by
        rw [Nat.cast_add]
        ring
      have h6 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      refine ⟨Nat.le_add_right m t, Nat.add_le_add_left h6 m, ?_⟩
      change |(i : ℝ) - z - Y / L * (((m + t : ℕ) : ℝ) - m)| ≤ d
      rw [h5]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : ((e.2 - m : ℕ) : ℝ) = (e.2 : ℝ) - m := Nat.cast_sub h1
      obtain ⟨h5, h6⟩ := abs_le.1 h3
      refine ⟨e.2 - m, Finset.mem_range.2 (by omega), ?_⟩
      rw [hR]
      refine Finset.mem_image.2 ⟨e.1, Finset.mem_Icc.2 ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩,
        Prod.ext rfl (Nat.add_sub_cancel' h1)⟩
      · rw [hg, h4]
        linarith
      · rw [hg, h4]
        linarith
  · have h1 : (((Finset.range (L + 1)).biUnion R).card : ℝ) ≤
        ∑ t ∈ Finset.range (L + 1), ((R t).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hcard t).trans_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The points of a tube, and the points one unit of time later, lie in a slightly wider tube. -/
theorem mem_tube_of_mem_tubeClocks {z : ℤ} {m L : ℕ} {Y : ℤ} {d d' : ℝ} (h : d + |(Y : ℝ) / L| ≤ d')
    {e : ℤ × ℕ} (he : e ∈ tubeClocks z m L Y d) :
    e ∈ chordTube z m L Y d' ∧ (e.1, e.2 + 1) ∈ chordTube z m L Y d' := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
  have h5 := abs_nonneg ((Y : ℝ) / L)
  refine ⟨⟨h1, h2, h3.trans (by linarith)⟩, h1.trans (Nat.le_succ _), h4, ?_⟩
  have h6 : (e.1 : ℝ) - z - Y / L * (((e.2 + 1 : ℕ) : ℝ) - m) =
      ((e.1 : ℝ) - z - Y / L * ((e.2 : ℝ) - m)) - Y / L := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  change |(e.1 : ℝ) - z - Y / L * (((e.2 + 1 : ℕ) : ℝ) - m)| ≤ d'
  rw [h6]
  obtain ⟨i1, i2⟩ := abs_le.1 h3
  have i3 := neg_abs_le ((Y : ℝ) / L)
  have i4 := le_abs_self ((Y : ℝ) / L)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **(two)** Two pieces in the tube that are never at the same place at the same moment and save
`(M - 4) * h` each, or one that saves `2.2 * M * h`: the probability is at most
`exp (-1.7 * β * h)`. -/
theorem Serves.exists_two_le {a b M x β θ h₁ v₀ : ℝ} {V : Set ℝ} (hS : Serves a b M x β θ h₁ V)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 < M) (hx : 0 < x) (hβ : 0 < β) (hθ : 0 < θ)
    (hV : ∀ v ∈ V, |v| ≤ v₀) :
    ∃ h₂ : ℝ, h₁ ≤ h₂ ∧ ∀ h, h₂ ≤ h → ∀ (L : ℕ) (Y : ℤ), L = ⌈M * h / x⌉₊ → (Y : ℝ) / L ∈ V →
      ∀ (z : ℤ) (m : ℕ), blockLaw.real {ω |
        (∃ q q' : Piece, q.Apart q' ∧
          q.Saves a b (typical a b) (tubeClocks z m L Y (θ * L)) ((M - 4) * h) ω ∧
            q'.Saves a b (typical a b) (tubeClocks z m L Y (θ * L)) ((M - 4) * h) ω) ∨
          ∃ q : Piece, q.Saves a b (typical a b) (tubeClocks z m L Y (θ * L))
            (11 / 5 * (M * h)) ω} ≤ Real.exp (-(17 / 10 * (β * h))) := by
  obtain ⟨c, hc⟩ : ∃ c, c = M / x + 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  obtain ⟨h₀, -, h0⟩ := exists_two_exponents (C := c * (4 * θ * c + 1)) hβ
  refine ⟨max h₁ (max h₀ (max 1 (v₀ * x / (θ * M)))), le_max_left _ _,
    fun h hh L Y hL hY z m ↦ ?_⟩
  obtain ⟨hh1, hh'⟩ := max_le_iff.1 hh
  obtain ⟨hh0, hh''⟩ := max_le_iff.1 hh'
  obtain ⟨hh2, hh3⟩ := max_le_iff.1 hh''
  have hpos : 0 < h := zero_lt_one.trans_le hh2
  have hL1 : M * h / x ≤ L := by
    rw [hL]
    exact Nat.le_ceil _
  have hL2 : (L : ℝ) < M * h / x + 1 := by
    rw [hL]
    exact Nat.ceil_lt_add_one (by positivity)
  -- the direction is small compared with the width of the tube
  have hwide : v₀ ≤ θ * L := by
    have h1 : v₀ * x ≤ h * (θ * M) := (div_le_iff₀ (mul_pos hθ hM)).1 hh3
    have h2 : v₀ ≤ h * (θ * M) / x := (le_div_iff₀ hx).2 h1
    have h3 : h * (θ * M) / x = θ * (M * h / x) := by ring
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hL1 hθ.le)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨F, hF, hcard⟩ := exists_finset_tube z m L Y (d := 2 * θ * L) (by positivity)
  have hF' : ∀ e ∈ tubeClocks z m L Y (θ * L), e ∈ F ∧ (e.1, e.2 + 1) ∈ F := by
    intro e he
    have h1 : θ * L + |(Y : ℝ) / L| ≤ 2 * θ * L := by
      have h2 := hV _ hY
      linarith
    obtain ⟨h2, h3⟩ := mem_tube_of_mem_tubeClocks h1 he
    exact ⟨(hF _).2 h2, (hF _).2 h3⟩
  have hs : RareSaving a b (typical a b) F ((M - 4) * h) (Real.exp (-(9 / 10 * (β * h)))) :=
    fun e he e' he' hle ↦ hS.single h hh1 L Y hL hY z m e ((hF e).1 he) e' ((hF e').1 he') hle
  have hl : RareSaving a b (typical a b) F (11 / 5 * (M * h)) (Real.exp (-(19 / 10 * (β * h)))) :=
    fun e he e' he' hle ↦ hS.large h hh1 L Y hL hY z m e ((hF e).1 he) e' ((hF e').1 he') hle
  refine (blockLaw_two_or_large_le ha hb hF' (Real.exp_pos _).le hs (Real.exp_pos _).le hl).trans
    (h0 h hh0 _ (Nat.cast_nonneg _) (hcard.trans ?_))
  -- the number of points
  have h1 : (L : ℝ) + 1 ≤ c * h := by
    have h2 : c * h = M * h / x + 2 * h := by
      rw [hc]
      ring
    linarith
  have h2 : 2 * (2 * θ * L) + 1 ≤ (4 * θ * c + 1) * h := by
    have h3 : 4 * θ * L ≤ 4 * θ * (c * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  calc ((L : ℝ) + 1) * (2 * (2 * θ * L) + 1) ≤ c * h * ((4 * θ * c + 1) * h) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = c * (4 * θ * c + 1) * h ^ 2 := by ring

end KExclusionFlux.KExclusion.Price
