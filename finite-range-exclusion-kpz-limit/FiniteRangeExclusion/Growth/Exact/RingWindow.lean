/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Exact.RingBoxStatement
public import FiniteRangeExclusion.Growth.Exact.RingStart
public import FiniteRangeExclusion.Growth.Exact.WindowStart

/-!
# From a long ring to a window

`ring_limit`: the ring starts in equilibrium, with the height `0` at the site `0`.  If the window of
size `M` decides the mean of `f (h_t z - h_0 x)` up to `ε` (`SettlesGap`), then for all long rings
of even length this mean is, up to `ε + δ`, the one in the window with a start of `2 * M`
independent fair steps.
-/

@[expose] public section

set_option autoImplicit false

open Finset Function

namespace FiniteRangeExclusion.Growth.Exact

open Rings Variance

variable {L M : ℕ} {c : ℝ}

/-- The heights of a ring, seen from the integers. -/
def unroll (h : ZMod L → ℤ) (y : ℤ) : ℤ :=
  h (y : ZMod L)

/-- The clocks near the site `0`. -/
def ringClock (M L : ℕ) : Inner M ⊕ Inner M → ZMod L ⊕ ZMod L :=
  Sum.map (fun j ↦ ((j : ℤ) : ZMod L)) fun j ↦ ((j : ℤ) : ZMod L)

/-- A window of a ring that is long enough has no site twice. -/
theorem intCast_inj_of_near (hL : 2 * M < L) {y z : ℤ} (hy : -(M : ℤ) < y ∧ y < M)
    (hz : -(M : ℤ) < z ∧ z < M) (e : (y : ZMod L) = z) : y = z := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub y z L).1 e
  have h0 : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have h1 : 2 * (M : ℤ) < L := by exact_mod_cast hL
  rcases lt_trichotomy k 0 with h2 | h2 | h2
  · have h3 := mul_le_mul_of_nonneg_left (by omega : k ≤ -1) h0
    exact absurd hk (by intro hk; linarith [hy.1, hy.2, hz.1, hz.2])
  · rw [h2, mul_zero] at hk
    omega
  · have h3 := mul_le_mul_of_nonneg_left (by omega : 1 ≤ k) h0
    exact absurd hk (by intro hk; linarith [hy.1, hy.2, hz.1, hz.2])

theorem unroll_lift (hL : 2 * M < L) {j y : ℤ} (hj : -(M : ℤ) < j ∧ j < M)
    (hy : -(M : ℤ) < y ∧ y < M) (h : ZMod L → ℤ) :
    unroll (lift (j : ZMod L) h) y = lift j (unroll h) y := by
  by_cases e : y = j
  · have a1 : (j : ZMod L) - 1 = ((j - 1 : ℤ) : ZMod L) := by rw [Int.cast_sub, Int.cast_one]
    have a2 : (j : ZMod L) + 1 = ((j + 1 : ℤ) : ZMod L) := by rw [Int.cast_add, Int.cast_one]
    rw [e]
    change lift (j : ZMod L) h (j : ZMod L) = lift j (unroll h) j
    exact lift_congr rfl (congrArg h a1) (congrArg h a2)
  · rw [lift_ne e]
    exact lift_ne (fun e1 ↦ e (intCast_inj_of_near hL hy hj e1)) h

theorem unroll_drop (hL : 2 * M < L) {j y : ℤ} (hj : -(M : ℤ) < j ∧ j < M)
    (hy : -(M : ℤ) < y ∧ y < M) (h : ZMod L → ℤ) :
    unroll (drop (j : ZMod L) h) y = drop j (unroll h) y := by
  by_cases e : y = j
  · have a1 : (j : ZMod L) - 1 = ((j - 1 : ℤ) : ZMod L) := by rw [Int.cast_sub, Int.cast_one]
    have a2 : (j : ZMod L) + 1 = ((j + 1 : ℤ) : ZMod L) := by rw [Int.cast_add, Int.cast_one]
    rw [e]
    change drop (j : ZMod L) h (j : ZMod L) = drop j (unroll h) j
    exact drop_congr rfl (congrArg h a1) (congrArg h a2)
  · rw [drop_ne e]
    exact drop_ne (fun e1 ↦ e (intCast_inj_of_near hL hy hj e1)) h

theorem loop_lift {h : ZMod L → ℤ} (hh : IsLoop h) (y : ZMod L) : IsLoop (lift y h) := by
  intro z
  have h1 := hh z
  have h2 := lift_self_cases y h
  by_cases e1 : z = y
  · rw [e1] at h1 ⊢
    rw [lift_ne (hh.ne_right y)]
    omega
  · by_cases e2 : z + 1 = y
    · have e3 : y - 1 = z := by rw [← e2, add_sub_cancel_right]
      rw [e3] at h2
      rw [e2] at h1
      rw [lift_ne e1, e2]
      omega
    · rw [lift_ne e1, lift_ne e2]
      exact h1

theorem loop_drop {h : ZMod L → ℤ} (hh : IsLoop h) (y : ZMod L) : IsLoop (drop y h) := by
  intro z
  have h1 := hh z
  have h2 := drop_self_cases y h
  by_cases e1 : z = y
  · rw [e1] at h1 ⊢
    rw [drop_ne (hh.ne_right y)]
    omega
  · by_cases e2 : z + 1 = y
    · have e3 : y - 1 = z := by rw [← e2, add_sub_cancel_right]
      rw [e3] at h2
      rw [e2] at h1
      rw [drop_ne e1, e2]
      omega
    · rw [drop_ne e1, drop_ne e2]
      exact h1

/-- **A ring that is long enough shows the window.** -/
theorem shows_ring [NeZero L] (hc : 0 ≤ c) (hL : 2 * M < L) :
    Shows (ringRule L c) unroll IsLoop c M (ringClock M L) where
  nonneg := ringRule_nonneg hc
  inj := by
    have key : ∀ i j : Inner M, ((i : ℤ) : ZMod L) = ((j : ℤ) : ZMod L) → i = j := fun i j e ↦
      Subtype.ext (intCast_inj_of_near hL (mem_Ioo.1 i.2) (mem_Ioo.1 j.2) e)
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (key i j (Sum.inl_injective e))
    · exact absurd e Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · exact congrArg Sum.inr (key i j (Sum.inr_injective e))
  rate := by
    rintro (j | j)
    · rfl
    · rfl
  near := by
    rintro (j | j) h y h1 h2
    · exact unroll_lift hL (mem_Ioo.1 j.2) ⟨h1, h2⟩ h
    · exact unroll_drop hL (mem_Ioo.1 j.2) ⟨h1, h2⟩ h
  far := by
    rintro (z | z) hi
    · refine Or.inr fun h y h1 h2 ↦ ?_
      have e : (y : ZMod L) ≠ z := fun e ↦
        hi ⟨Sum.inl ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩, congrArg Sum.inl e⟩
      change lift z h (y : ZMod L) = h (y : ZMod L)
      exact lift_ne e h
    · refine Or.inr fun h y h1 h2 ↦ ?_
      have e : (y : ZMod L) ≠ z := fun e ↦
        hi ⟨Sum.inr ⟨y, mem_Ioo.2 ⟨h1, h2⟩⟩, congrArg Sum.inr e⟩
      change drop z h (y : ZMod L) = h (y : ZMod L)
      exact drop_ne e h
  keeps := by
    rintro (z | z) h hh
    · exact loop_lift hh z
    · exact loop_drop hh z
  steps := by
    intro h hh y _ _
    have h1 := hh (y : ZMod L)
    change h ((y + 1 : ℤ) : ZMod L) = h (y : ZMod L) + 1 ∨
      h ((y + 1 : ℤ) : ZMod L) = h (y : ZMod L) - 1
    rw [Int.cast_add, Int.cast_one]
    exact h1
  tame := fun x _ _ _ hf ↦ tame_loops c (x : ZMod L) hf

/-! ### The start -/

theorem unroll_zero (s : Shape L) : unroll s.1 0 = 0 :=
  (congrArg s.1 Int.cast_zero).trans s.2.2

/-- Near the site `0` a closed path is given by its set of steps up. -/
theorem unroll_eq_startOf (s : Shape L) {y : ℤ} (h1 : -(M : ℤ) ≤ y) (h2 : y ≤ M) :
    unroll s.1 y = startOf M (ups (-(M : ZMod L)) (2 * M) s) y := by
  refine eq_startOf (unroll_zero s) (fun n hn ↦ ?_) h1 h2
  have a1 : ((-(M : ℤ) + n : ℤ) : ZMod L) = -(M : ZMod L) + (n : ZMod L) := by
    rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
  have a2 : ((-(M : ℤ) + n + 1 : ℤ) : ZMod L) = -(M : ZMod L) + (n : ZMod L) + 1 := by
    rw [Int.cast_add, a1, Int.cast_one]
  have m : n ∈ ups (-(M : ZMod L)) (2 * M) s ↔ stepAt (-(M : ZMod L) + (n : ZMod L)) s.1 = 1 := by
    rw [ups, mem_filter, mem_range]
    exact and_iff_right hn
  change s.1 ((-(M : ℤ) + n + 1 : ℤ) : ZMod L) = s.1 ((-(M : ℤ) + n : ℤ) : ZMod L) + _
  rw [a2, a1]
  by_cases e : stepAt (-(M : ZMod L) + (n : ZMod L)) s.1 = 1
  · rw [if_pos (m.2 e)]
    unfold stepAt at e
    omega
  · rw [if_neg fun i ↦ e (m.1 i)]
    have k := (stepAt_cases s _).resolve_left e
    unfold stepAt at k
    omega

theorem ring_near [NeZero L] (hc : 0 ≤ c) (hL : 2 * M < L) {f : ℤ → ℝ} {t ε : ℝ} {x z : ℤ}
    (h : SettlesGap M f c t x z ε) (s : Shape L) :
    |(ringRule L c).semi t (fun h ↦ f (h (z : ZMod L) - s.1 (x : ZMod L))) s.1 -
      fromStart M f c t x z (ups (-(M : ZMod L)) (2 * M) s)| ≤ ε := by
  have hs := shows_ring (M := M) hc hL
  have h1 := (hs.steps s.1 s.2.1).abs_le (unroll_zero s) h.1.1 h.1.2
  have h2 := h.2 _ h1
  have h3 := (hs.steps s.1 s.2.1).abs_le (unroll_zero s) h2.1.1.le h2.1.2.le
  have h4 : |((unroll s.1 z : ℤ) : ℝ)| ≤ |(z : ℝ)| := by exact_mod_cast h3
  have h5 := h2.2 hs s.2.1 (steps_startOf M (ups (-(M : ZMod L)) (2 * M) s))
    (fun y a1 a2 ↦ unroll_eq_startOf s a1.le a2.le) h4
  rw [fromStart, ← unroll_eq_startOf s h.1.1 h.1.2]
  exact h5

/-- **From long rings to the window.** -/
theorem ring_limit (hc : 0 ≤ c) {f : ℤ → ℝ} {t ε : ℝ} {x z : ℤ}
    (h : SettlesGap M f c t x z ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 2 ∣ L →
      |ringGap L c t x z f - coin (fun _ ↦ 1 / 2) (2 * M) (fromStart M f c t x z)| ≤ ε + δ := by
  obtain ⟨G, hG⟩ : ∃ G, G = fromStart M f c t x z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ → ℝ, ∀ A, F A = G (A ∩ range (2 * M)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ A ∈ (range (2 * M)).powerset, |G A| := ⟨_, rfl⟩
  have hFB : ∀ A, |F A| ≤ B := fun A ↦ by
    rw [hF, hB]
    exact single_le_sum (f := fun A ↦ |G A|) (fun _ _ ↦ abs_nonneg _)
      (mem_powerset.2 inter_subset_right)
  have hFG : ∀ A ⊆ range (2 * M), G A = F A := fun A hA ↦ by rw [hF, inter_eq_left.2 hA]
  obtain ⟨n, hn⟩ := exists_nat_ge (((2 * M : ℕ) : ℝ) * (B * ((2 * M : ℕ) : ℝ)) / δ)
  refine ⟨2 * M + 1 + n, ?_⟩
  intro L _ hL h2
  have hL' : 2 * M < L := by omega
  have hne := nonempty_shape h2
  have hK : (0 : ℝ) < Fintype.card (Shape L) := Nat.cast_pos.2 Fintype.card_pos
  have k := sum_ups_close (-(M : ZMod L)) hL' le_rfl hFB
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ s : Shape L, (ringRule L c).semi t
      (fun h ↦ f (h (z : ZMod L) - s.1 (x : ZMod L))) s.1 := ⟨_, rfl⟩
  -- every single start
  have k1 : |V - ∑ s : Shape L, F (ups (-(M : ZMod L)) (2 * M) s)| ≤
      Fintype.card (Shape L) * ε := by
    rw [hV, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ ↦ ε) fun s _ ↦ ?_).trans
      (le_of_eq ?_))
    · have h3 : ups (-(M : ZMod L)) (2 * M) s ⊆ range (2 * M) := filter_subset _ _
      rw [← hFG _ h3, hG]
      exact ring_near hc hL' h s
    · rw [sum_const, card_univ, nsmul_eq_mul]
  -- the ring is long
  have hD : (0 : ℝ) < L - (2 * M : ℕ) := sub_pos.2 (Nat.cast_lt.2 hL')
  have k2 : ((2 * M : ℕ) : ℝ) * (Fintype.card (Shape L) * B * ((2 * M : ℕ) / (L - (2 * M : ℕ)))) ≤
      Fintype.card (Shape L) * δ := by
    have e : ((2 * M : ℕ) : ℝ) * (Fintype.card (Shape L) * B * ((2 * M : ℕ) / (L - (2 * M : ℕ)))) =
        Fintype.card (Shape L) *
          (((2 * M : ℕ) : ℝ) * (B * ((2 * M : ℕ) : ℝ)) / (L - (2 * M : ℕ))) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).2 ?_) hK.le
    have h3 := (div_le_iff₀ hδ).1 hn
    have h4 : (n : ℝ) ≤ L - (2 * M : ℕ) := by
      have h5 : 2 * M + n ≤ L := by omega
      have h6 : ((2 * M : ℕ) : ℝ) + n ≤ L := by exact_mod_cast h5
      linarith
    have h7 := mul_le_mul_of_nonneg_left h4 hδ.le
    linarith
  rw [← hG, coin_congr hFG, ringGap, ← hV]
  have e : V / Fintype.card (Shape L) - coin (fun _ ↦ 1 / 2) (2 * M) F =
      (V - Fintype.card (Shape L) * coin (fun _ ↦ 1 / 2) (2 * M) F) / Fintype.card (Shape L) := by
    rw [sub_div, mul_div_cancel_left₀ _ hK.ne']
  rw [e, abs_div, abs_of_pos hK, div_le_iff₀ hK]
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 (k.trans k2)
  exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩

end FiniteRangeExclusion.Growth.Exact
