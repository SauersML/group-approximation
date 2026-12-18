/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Noisy.Fresh

/-!
# Fresh places make a way cheaper

The pictures of `KExclusion/Noisy/Fresh`, with a start and with a gain.

*The start* (`start a b l c m`).  The first family starts at the place `0`, the second one at `l`
with the handicap `c`, and in the new picture the second one starts at `l + m`.  If `-b * l < c` and
`c ≤ a * l`, both types of places are there, and nobody has lost anything yet (`good_start`,
`noLoss_start`).

*The gain.*  Look at a stretch of time in which no fresh clock rings, and let `z` be the last place
of the first type at its end.

* `Silent.gain_first`: if the border climbs by `m` in this stretch, then at all later times the new
  picture is cheaper by `a * m - 3 * (a + b)` at the end of every best path of the first family that
  went over `z`.
* `Silent.gain_second`: the same for the second family and the place after `z`, if the border falls
  by `m`; the gain is `b * m - 3 * (a + b)`.
* `Silent.gain_first_of_calm`, `Silent.gain_second_of_calm`: if the border never climbs (never
  falls) by `m`, there is still a gain, unless the prices next to the border have hardly risen in
  this stretch.

*Credits.*  See `KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

namespace KExclusionFlux.KExclusion.Noisy

open Growth Growth.Rings

variable {a b G : ℝ} {lo hi : ℤ} {m n : ℕ} {x : Picture} {y : ℕ → Picture}

/-! ### Prices from one place -/

/-- The prices at the start, if the only start is the place `z₀`, with the price `p`. -/
noncomputable def startAt (a b : ℝ) (z₀ : ℤ) (p : ℝ) (z : ℤ) : ℝ :=
  p + max (a * ((z : ℝ) - z₀)) (b * ((z₀ : ℝ) - z))

theorem startAt_right (hab : 0 ≤ a + b) {z₀ z : ℤ} (h : z₀ ≤ z) (p : ℝ) :
    startAt a b z₀ p z = p + a * ((z : ℝ) - z₀) := by
  have h1 : (z₀ : ℝ) ≤ z := Int.cast_le.2 h
  have h2 := mul_nonneg hab (sub_nonneg.2 h1)
  have h3 : b * ((z₀ : ℝ) - z) ≤ a * ((z : ℝ) - z₀) := by linarith
  unfold startAt
  rw [max_eq_left h3]

theorem startAt_left (hab : 0 ≤ a + b) {z₀ z : ℤ} (h : z ≤ z₀) (p : ℝ) :
    startAt a b z₀ p z = p + b * ((z₀ : ℝ) - z) := by
  have h1 : (z : ℝ) ≤ z₀ := Int.cast_le.2 h
  have h2 := mul_nonneg hab (sub_nonneg.2 h1)
  have h3 : a * ((z : ℝ) - z₀) ≤ b * ((z₀ : ℝ) - z) := by linarith
  unfold startAt
  rw [max_eq_right h3]

theorem startAt_self (a b : ℝ) (z₀ : ℤ) (p : ℝ) : startAt a b z₀ p z₀ = p := by
  unfold startAt
  rw [sub_self, mul_zero, mul_zero, max_self, add_zero]

theorem fair_startAt (hab : 0 ≤ a + b) (z₀ : ℤ) (p : ℝ) : Fair a b (startAt a b z₀ p) := by
  constructor
  · intro z
    rcases le_or_gt z₀ (z - 1) with h | h
    · rw [startAt_right hab h, startAt_right hab (by omega : z₀ ≤ z)]
      push_cast
      linarith
    · rw [startAt_left hab (by omega : z - 1 ≤ z₀)]
      rcases le_or_gt z z₀ with h' | h'
      · rw [startAt_left hab h']
        push_cast
        linarith
      · omega
  · intro z
    rcases le_or_gt (z + 1) z₀ with h | h
    · rw [startAt_left hab h, startAt_left hab (by omega : z ≤ z₀)]
      push_cast
      linarith
    · rw [startAt_right hab (by omega : z₀ ≤ z + 1)]
      rcases le_or_gt z₀ z with h' | h'
      · rw [startAt_right hab h']
        push_cast
        linarith
      · omega

/-- Fair prices are at most those of the ways that go over `z₀`. -/
theorem le_startAt (hab : 0 ≤ a + b) {A : ℤ → ℝ} (hA : Fair a b A) (z₀ : ℤ) :
    A ≤ startAt a b z₀ (A z₀) := by
  intro z
  rcases le_total z₀ z with h | h
  · rw [startAt_right hab h]
    exact hA.le_right h
  · rw [startAt_left hab h]
    exact hA.le_left h

/-! ### The start of the two pictures -/

/-- The first family starts at `0`, the second at `l` with the handicap `c`, and in the new picture
at `l + m`. -/
noncomputable def start (a b : ℝ) (l : ℤ) (c : ℝ) (m : ℕ) : Picture where
  first := startAt a b 0 0
  second := startAt a b l c
  new := startAt a b 0 0 ⊓ startAt a b (l + m) c

theorem startAt_shift (a b : ℝ) (l : ℤ) (c : ℝ) (m : ℕ) (z : ℤ) :
    startAt a b (l + m) c (z + m) = startAt a b l c z := by
  unfold startAt
  have h1 : ((z + m : ℤ) : ℝ) - ((l + m : ℤ) : ℝ) = (z : ℝ) - l := by
    push_cast
    ring
  have h2 : ((l + m : ℤ) : ℝ) - ((z + m : ℤ) : ℝ) = (l : ℝ) - z := by
    push_cast
    ring
  rw [h1, h2]

theorem noLoss_start (a b : ℝ) (l : ℤ) (c : ℝ) (m : ℕ) : NoLoss m (start a b l c m) := by
  refine ⟨⟨le_rfl, fun z _ _ ↦ ?_⟩, le_rfl, fun z _ _ ↦ ?_⟩
  · have h1 : (startAt a b 0 0 ⊓ startAt a b (l + m) c) z ≤ startAt a b 0 0 z :=
      (inf_le_left : startAt a b 0 0 ⊓ startAt a b (l + m) c ≤ startAt a b 0 0) z
    rw [sub_zero]
    exact h1
  · have h1 : (startAt a b 0 0 ⊓ startAt a b (l + m) c) (z + m) ≤ startAt a b (l + m) c (z + m) :=
      (inf_le_right : startAt a b 0 0 ⊓ startAt a b (l + m) c ≤ startAt a b (l + m) c) (z + m)
    rw [startAt_shift] at h1
    rw [sub_zero]
    exact h1

/-- If the handicap is between `-b * l` and `a * l`, the places far to the left have the first type
and those far to the right have the second one. -/
theorem good_start (hab : 0 ≤ a + b) {l : ℤ} (hl : 0 ≤ l) (hlo : lo ≤ 0) (hhi : l ≤ hi) {c : ℝ}
    (hc : -(b * (l : ℝ)) < c) (hc' : c ≤ a * (l : ℝ)) (m : ℕ) :
    Good a b lo hi (start a b l c m) := by
  have h1 := fair_startAt hab 0 0
  have h2 := fair_startAt hab l c
  refine ⟨h1, h2, h1.min (fair_startAt hab (l + m) c), monotone_int_of_le_succ fun z ↦ ?_, ?_, ?_⟩
  · have h3 : startAt a b 0 0 z - startAt a b l c z ≤
        startAt a b 0 0 (z + 1) - startAt a b l c (z + 1) := by
      rcases le_or_gt l z with h | h
      · rw [startAt_right hab (by omega : (0 : ℤ) ≤ z), startAt_right hab h,
          startAt_right hab (by omega : (0 : ℤ) ≤ z + 1), startAt_right hab (by omega : l ≤ z + 1)]
        push_cast
        linarith
      · rw [startAt_left hab h.le, startAt_left hab (by omega : z + 1 ≤ l)]
        rcases le_or_gt 0 z with h' | h'
        · rw [startAt_right hab h', startAt_right hab (by omega : (0 : ℤ) ≤ z + 1)]
          push_cast
          linarith
        · rw [startAt_left hab h'.le, startAt_left hab (by omega : z + 1 ≤ 0)]
          push_cast
          linarith
    exact h3
  · intro z hz
    have h3 : startAt a b 0 0 z < startAt a b l c z := by
      rw [startAt_left hab (by omega : z ≤ 0), startAt_left hab (by omega : z ≤ l)]
      push_cast
      linarith
    exact h3
  · intro z hz
    have h3 : startAt a b l c z ≤ startAt a b 0 0 z := by
      rw [startAt_right hab (by omega : (0 : ℤ) ≤ z), startAt_right hab (by omega : l ≤ z)]
      push_cast
      linarith
    exact h3

/-! ### A gain at the border is a gain for the paths over the border -/

/-- A gain at the last place of the first type. -/
theorem Good.saves_startAt_first (hx : Good a b lo hi x) (hab : 0 ≤ a + b)
    (h : x.new (x.border lo hi) ≤ x.first (x.border lo hi) - G) :
    SavesFirst G (startAt a b (x.border lo hi) (x.first (x.border lo hi))) x := by
  refine ⟨le_startAt hab hx.fair₁ _, fun z h1 h2 ↦ ?_⟩
  have h3 := (hx.type z).1 h1
  rw [startAt_left hab h3] at h2
  have h4 := hx.fair.le_left h3
  linarith

/-- A gain at the first place of the second type. -/
theorem Good.saves_startAt_second (hx : Good a b lo hi x) (hab : 0 ≤ a + b)
    (h : x.new (x.border lo hi + 1 + m) ≤ x.second (x.border lo hi + 1) - G) :
    SavesSecond m G (startAt a b (x.border lo hi + 1) (x.second (x.border lo hi + 1))) x := by
  refine ⟨le_startAt hab hx.fair₂ _, fun z h1 h2 ↦ ?_⟩
  have h3 : x.border lo hi + 1 ≤ z := by
    by_contra h4
    exact absurd ((hx.type z).2 (by omega)) (not_lt.2 h1)
  rw [startAt_right hab h3] at h2
  have h4 := hx.fair.le_right (by omega : x.border lo hi + 1 + m ≤ z + m)
  have h5 : ((z + m : ℤ) : ℝ) - ((x.border lo hi + 1 + m : ℤ) : ℝ) =
      (z : ℝ) - ((x.border lo hi + 1 : ℤ) : ℝ) := by
    push_cast
    ring
  rw [h5] at h4
  linarith

/-! ### The gain -/

/-- **If the border climbs by `m` while the fresh clocks are silent**, the new picture is cheaper at
the end of every best path of the first family that goes over the border at the end of this time. -/
theorem Silent.gain_first (hs : Silent a b lo hi m n y) (hab : 0 ≤ a + b)
    (h0 : Good a b lo hi (y 0)) (h1 : NoLoss m (y 0)) (hm : 1 ≤ m)
    (hc : ∃ j k, j ≤ k ∧ k ≤ n ∧ (y j).border lo hi + m ≤ (y k).border lo hi)
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesFirst (a * m - 3 * (a + b))
      (oldRun a b l (startAt a b ((y n).border lo hi) ((y n).first ((y n).border lo hi))))
      ((fresh a b lo hi m).run (y n) l) :=
  (hs.good h0 n le_rfl).run_saves_first l
    ((hs.good h0 n le_rfl).saves_startAt_first hab ((hs.strip hab h0 h1).climb hm hc))

/-- **If the border falls by `m` while the fresh clocks are silent**: the same for the second
family. -/
theorem Silent.gain_second (hs : Silent a b lo hi m n y) (hab : 0 ≤ a + b)
    (h0 : Good a b lo hi (y 0)) (h1 : NoLoss m (y 0)) (hm : 1 ≤ m)
    (hc : ∃ j k, j ≤ k ∧ k ≤ n ∧ (y k).border lo hi + m ≤ (y j).border lo hi)
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesSecond m (b * m - 3 * (a + b))
      (oldRun a b l (startAt a b ((y n).border lo hi + 1) ((y n).second ((y n).border lo hi + 1))))
      ((fresh a b lo hi m).run (y n) l) :=
  (hs.good h0 n le_rfl).run_saves_second l
    ((hs.good h0 n le_rfl).saves_startAt_second hab ((hs.strip hab h0 h1).drop hm hc))

/-- **If the border never climbs by `m`**, the gain is the rise of the price at the border minus the
price of steps to the left along it, up to a constant. -/
theorem Silent.gain_first_of_calm (hs : Silent a b lo hi m n y) (hab : 0 ≤ a + b)
    (h0 : Good a b lo hi (y 0)) (h1 : NoLoss m (y 0))
    (hc : ∀ j k, j ≤ k → k ≤ n → (y k).border lo hi < (y j).border lo hi + m)
    (hG : (y 0).first ((y 0).border lo hi) + (a + b) * m +
      b * (((y 0).border lo hi : ℝ) - (y n).border lo hi) + G ≤ (y n).first ((y n).border lo hi))
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesFirst G
      (oldRun a b l (startAt a b ((y n).border lo hi) ((y n).first ((y n).border lo hi))))
      ((fresh a b lo hi m).run (y n) l) := by
  refine (hs.good h0 n le_rfl).run_saves_first l
    ((hs.good h0 n le_rfl).saves_startAt_first hab ?_)
  have h2 : (y n).new ((y n).border lo hi) ≤ (y 0).first ((y 0).border lo hi) + (a + b) * m +
      b * (((y 0).border lo hi : ℝ) - (y n).border lo hi) := (hs.strip hab h0 h1).calm hc
  linarith

/-- **If the border never falls by `m`**: the same for the second family. -/
theorem Silent.gain_second_of_calm (hs : Silent a b lo hi m n y) (hab : 0 ≤ a + b)
    (h0 : Good a b lo hi (y 0)) (h1 : NoLoss m (y 0))
    (hc : ∀ j k, j ≤ k → k ≤ n → (y j).border lo hi < (y k).border lo hi + m)
    (hG : (y 0).second ((y 0).border lo hi + 1) + (a + b) * m +
      a * (((y n).border lo hi : ℝ) - (y 0).border lo hi) + G ≤
        (y n).second ((y n).border lo hi + 1))
    (l : List (↥(Finset.Icc lo hi) ⊕ Fin m)) :
    SavesSecond m G
      (oldRun a b l (startAt a b ((y n).border lo hi + 1) ((y n).second ((y n).border lo hi + 1))))
      ((fresh a b lo hi m).run (y n) l) := by
  refine (hs.good h0 n le_rfl).run_saves_second l
    ((hs.good h0 n le_rfl).saves_startAt_second hab ?_)
  have h2 : (y n).new ((y n).border lo hi + 1 + m) ≤
      (y 0).second ((y 0).border lo hi + 1) + (a + b) * m +
        a * (((y n).border lo hi : ℝ) - (y 0).border lo hi) := (hs.strip hab h0 h1).calm' hc
  linarith

end KExclusionFlux.KExclusion.Noisy
