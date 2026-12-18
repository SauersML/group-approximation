/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Line.Exists
public import KExclusionFlux.KExclusion.Noisy.Handicaps
public import KExclusionFlux.KExclusion.Noisy.Pathwise
public import KExclusionFlux.KExclusion.Noisy.Renewed
public import KExclusionFlux.KExclusion.Price.Silence

/-!
# The mean square of the difference of two prices grows with the distance

Two families of ways start at the places `0` and `l` and go to a flat end at the time `N`.  Let
`D l` be the difference of their prices.

`exists_increase`: there are a number `m` of places, a `δ > 0` and a `Q₀`, which depend only on `K`
and `p`, such that for all `Q ≥ Q₀`, all `l ≥ 1` and all times `t` with `t + Q ≤ N`

  `E (D l) ^ 2 + 2 * exp (-m * (Q + 1)) * P (MeetsWell K p δ ω l N t Q) ≤ E (D (l + m)) ^ 2`.

*Proof.*  Take the clocks of a large box, and `m` fresh ones.  The families meet first in some unit
of time.  With probability at least `exp (-m * (Q + 1))` the fresh clocks are silent in this unit
and in the `Q` units before it, whatever the other clocks do (`le_silentMeeting`).  Then a flat end
is cheaper by one in the new picture, for one of the handicaps `c + j` of the second family, where
`j` is whole (`exists_gain`).  For the others it is not dearer (`exists_new_le`).  The new picture
has the law of the clocks of a box with `m` places more, in which the second family starts at
`l + m` (`integral_lowest_new`).  So the sum over `j` of the means of the smaller one of the two
prices falls by `exp (-m * (Q + 1)) * P (MeetsWell ..)` at least (`Gains.box_le`).  Let the box grow
(`Gains.mul_le_sum`), and take the integral over all handicaps (`integral_sq_add_le`).

*Credits.*  The plan, to compare the system with one that has a few more places, along the best ways
around their meeting, is that of S. Armstrong, hexagon:2612.02098.  See also
`KExclusion/Noisy/Strip` and `KExclusion/Noisy/Fresh`.
-/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Topology

namespace KExclusionFlux.KExclusion.Noisy

open Finset (Icc)
open Growth Growth.Rings
open Growth.Line (IsRecord)
open Price

variable {K p δ M : ℝ} {lo hi l : ℤ} {m N t Q k : ℕ}

/-! ### Nobody loses at a flat end -/

/-- Some end in the new picture is not dearer than the cheapest end in the old one. -/
theorem exists_new_le (hp : 0 < p) (hpK : p < K) {η : Blocks} {c : ℝ}
    {W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)} (hW : Segmented (K - p) p η N W) (hl : 0 ≤ l)
    (hlo : lo ≤ 0) (hhi : l ≤ hi) (hc : -(p * (l : ℝ)) < c) (hc' : c ≤ (K - p) * (l : ℝ)) :
    ∃ y, ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new y ≤
      min (flat K p η 0 N 0) (flat K p η 0 N l + c) := by
  have hab : 0 ≤ K - p + p := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N) :=
    ⟨_, rfl⟩
  have h0 : NoLoss m x := by
    rw [hx]
    exact (good_start hab hl hlo hhi hc hc' m).run_new_le (noLoss_start (K - p) p l c m) (W N)
  have h1 : ∀ z, x.first z = price (K - p) p Set.univ η 0 N 0 z := fun z ↦ by
    rw [hx, first_run]
    exact hW.whole le_rfl 0 z
  have h2 : ∀ z, x.second z = price (K - p) p Set.univ η 0 N l z + c := fun z ↦ by
    rw [hx, second_run]
    exact (oldRun_startAt (K - p) p (W N) l c z).trans (congrArg (· + c) (hW.whole le_rfl l z))
  have key : ∀ z, ∃ y, x.new y ≤ min (x.first z) (x.second z) := fun z ↦ by
    rcases lt_or_ge (x.first z) (x.second z) with h | h
    · exact ⟨z, (h0.first h).trans (le_min le_rfl h.le)⟩
    · exact ⟨z + m, (h0.second h).trans (le_min h le_rfl)⟩
  rw [← hx]
  rcases le_total (flat K p η 0 N 0) (flat K p η 0 N l + c) with h | h
  · obtain ⟨z, hz⟩ := exists_flat hp hpK η 0 N 0
    obtain ⟨y, hy⟩ := key z
    have h3 : x.first z = min (flat K p η 0 N 0) (flat K p η 0 N l + c) :=
      (h1 z).trans (hz.trans (min_eq_left h).symm)
    exact ⟨y, hy.trans ((min_le_left _ _).trans h3.le)⟩
  · obtain ⟨z, hz⟩ := exists_flat hp hpK η 0 N l
    obtain ⟨y, hy⟩ := key z
    have h3 : x.second z = min (flat K p η 0 N 0) (flat K p η 0 N l + c) :=
      (h2 z).trans ((congrArg (· + c) hz).trans (min_eq_right h).symm)
    exact ⟨y, hy.trans ((min_le_right _ _).trans h3.le)⟩

/-- **The lowest new price is at most the smaller one of the two old prices.** -/
theorem lowest_new_le (hp : 0 < p) (hpK : p < K) {η : Blocks} {c : ℝ}
    {W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)} (hW : Segmented (K - p) p η N W) (hl : 0 ≤ l)
    (hlo : lo ≤ 0) (hhi : l ≤ hi) (hc : -(p * (l : ℝ)) < c) (hc' : c ≤ (K - p) * (l : ℝ))
    (hM : p * (l : ℝ) ≤ M) :
    lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new ≤
      min (flat K p η 0 N 0) (flat K p η 0 N l + c) := by
  obtain ⟨y, hy⟩ := exists_new_le hp hpK hW hl hlo hhi hc hc'
  have h1 : 0 ≤ p * (l : ℝ) := mul_nonneg hp.le (Int.cast_nonneg hl)
  have h2 := flat_nonneg K p η 0 N 0
  have h3 := flat_nonneg K p η 0 N l
  have h4 : -M ≤ min (flat K p η 0 N 0) (flat K p η 0 N l + c) :=
    le_min (by linarith) (by linarith)
  exact (lowest_le M _ y).trans (max_le hy h4)

theorem lowest_add_one_le {A : ℤ → ℝ} {v : ℝ} {y : ℤ} (h : A y ≤ v - 1) (hv : -M ≤ v - 1) :
    lowest M A + 1 ≤ v := by
  have h1 := (lowest_le M A y).trans (max_le h hv)
  linarith

/-- There is only one first meeting. -/
theorem meetsWellIn_unique {ω : Blocks} {j : ℕ} (h : MeetsWellIn K p δ ω l N Q j)
    (h' : MeetsWellIn K p δ ω l N Q k) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact (h'.1.2 (j + 1) (Nat.succ_lt_succ h1) h.1.1).elim
  · exact h1
  · exact (h.1.2 (k + 1) (Nat.succ_lt_succ h1) h'.1.1).elim

/-! ### The fresh clocks are silent before the first meeting -/

/-- The fresh clocks, from `Q` units of time before the unit number `k` until its end. -/
noncomputable def freshClocks (hi : ℤ) (m Q k : ℕ) : Finset (ℤ × ℕ) :=
  Finset.Ioc hi (hi + m) ×ˢ Finset.Ico (k - Q) (k + 1)

theorem card_freshClocks_le (hi : ℤ) (m Q k : ℕ) :
    ((freshClocks hi m Q k).card : ℝ) ≤ (m : ℝ) * (Q + 1) := by
  have h1 : (freshClocks hi m Q k).card = m * (k + 1 - (k - Q)) := by
    unfold freshClocks
    rw [Finset.card_product, Int.card_Ioc, Nat.card_Ico, add_sub_cancel_left, Int.toNat_natCast]
  have h2 : m * (k + 1 - (k - Q)) ≤ m * (Q + 1) := Nat.mul_le_mul_left m (by omega)
  have h3 : ((m * (Q + 1) : ℕ) : ℝ) = (m : ℝ) * (Q + 1) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [h1, ← h3]
  exact Nat.cast_le.2 h2

/-- With the clocks from `lo` to `hi` the families meet well, and the `m` clocks to the right of
them are silent from `Q` units of time before the first meeting on, until the end of its unit. -/
def silentMeeting (K p δ : ℝ) (l : ℤ) (N t Q : ℕ) (lo hi : ℤ) (m : ℕ) : Set Blocks :=
  ⋃ k ∈ Finset.range t, {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k} ∩
    {ω | ∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0}

theorem measurableSet_silentMeeting (K p δ : ℝ) (l : ℤ) (N t Q : ℕ) (lo hi : ℤ) (m : ℕ) :
    MeasurableSet (silentMeeting K p δ l N t Q lo hi m) :=
  Finset.measurableSet_biUnion _ fun k _ ↦
    (measurable_hush (columns (Icc lo hi))
      (measurableSet_setOf.2 (measurable_meetsWellIn K p δ l N Q k))).inter
        (measurableSet_silent_all (freshClocks hi m Q k))

theorem mem_silentMeeting {ω : Blocks} : ω ∈ silentMeeting K p δ l N t Q lo hi m ↔
    ∃ k < t, MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k ∧
      ∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0 := by
  unfold silentMeeting
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, Finset.mem_range.1 hk, h1, h2⟩
  · rintro ⟨k, hk, h1, h2⟩
    exact ⟨k, Finset.mem_range.2 hk, h1, h2⟩

/-- **The fresh clocks are silent before the first meeting,** with probability at least
`exp (-m * (Q + 1))`, whatever the other clocks do. -/
theorem le_silentMeeting (K p δ : ℝ) (l : ℤ) (N t Q : ℕ) (lo hi : ℤ) (m : ℕ) :
    Real.exp (-((m : ℝ) * (Q + 1))) *
        blockLaw.real {ω | MeetsWell K p δ (hush (columns (Icc lo hi)) ω) l N t Q} ≤
      blockLaw.real (silentMeeting K p δ l N t Q lo hi m) := by
  have hd : Disjoint (columns (Icc lo hi)) (columns (Finset.Ioc hi (hi + m))) := by
    refine Set.disjoint_left.2 fun e h1 h2 ↦ ?_
    have h3 : e.1 ∈ Icc lo hi := h1
    have h4 : e.1 ∈ Finset.Ioc hi (hi + m) := h2
    have h5 := (Finset.mem_Icc.1 h3).2
    have h6 := (Finset.mem_Ioc.1 h4).1
    omega
  have hE' : ∀ (k : ℕ) (ω ω' : Blocks), (∀ e ∈ columns (Icc lo hi), ω e = ω' e) →
      (ω ∈ {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k} ↔
        ω' ∈ {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k}) := by
    intro k ω ω' h
    have e : hush (columns (Icc lo hi)) ω = hush (columns (Icc lo hi)) ω' := funext fun e ↦ by
      by_cases he : e ∈ columns (Icc lo hi)
      · rw [hush_of_mem he, hush_of_mem he]
        exact h e he
      · rw [hush_of_notMem he, hush_of_notMem he]
    exact Iff.of_eq (congrArg (fun η ↦ MeetsWellIn K p δ η l N Q k) e)
  have hS' : ∀ (k : ℕ) (ω ω' : Blocks), (∀ e ∈ columns (Finset.Ioc hi (hi + m)), ω e = ω' e) →
      (ω ∈ {ω : Blocks | ∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0} ↔
        ω' ∈ {ω : Blocks | ∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0}) := by
    intro k ω ω' h
    have h1 : ∀ e ∈ freshClocks hi m Q k, ω e = ω' e := fun e he ↦
      h e (Finset.mem_product.1 he).1
    have h2 : (∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0) ↔
        ∀ e ∈ freshClocks hi m Q k, ((ω' e).1 : ℝ) = 0 := by
      constructor
      · intro g e he
        rw [← h1 e he]
        exact g e he
      · intro g e he
        rw [h1 e he]
        exact g e he
    exact h2
  have hdis : ∀ j k, j ≠ k →
      Disjoint {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q j}
        {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k} := by
    refine fun j k hjk ↦ Set.disjoint_left.2 fun ω g1 g2 ↦ ?_
    have g3 : MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q j := g1
    have g4 : MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k := g2
    exact hjk (meetsWellIn_unique g3 g4)
  have h1 := mul_le_union_inter hd (n := t)
    (E := fun k ↦ {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k})
    (S := fun k ↦ {ω | ∀ e ∈ freshClocks hi m Q k, ((ω e).1 : ℝ) = 0})
    (fun k ↦ measurable_hush (columns (Icc lo hi))
      (measurableSet_setOf.2 (measurable_meetsWellIn K p δ l N Q k))) hE'
    (fun k ↦ measurableSet_silent_all (freshClocks hi m Q k)) hS' hdis
    (Real.exp_pos (-((m : ℝ) * (Q + 1)))).le
    (fun k ↦ (Real.exp_le_exp.2 (neg_le_neg (card_freshClocks_le hi m Q k))).trans
      (le_blockLaw_silent (freshClocks hi m Q k)))
  have h2 : {ω | MeetsWell K p δ (hush (columns (Icc lo hi)) ω) l N t Q} ⊆
      ⋃ k ∈ Finset.range t,
        {ω | MeetsWellIn K p δ (hush (columns (Icc lo hi)) ω) l N Q k} := by
    intro ω hω
    have g1 : MeetsWell K p δ (hush (columns (Icc lo hi)) ω) l N t Q := hω
    obtain ⟨k, hk, g2⟩ := g1
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, g2⟩
  have h3 := measureReal_mono (μ := blockLaw) h2 (measure_ne_top _ _)
  exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-((m : ℝ) * (Q + 1)))).le).trans h1

/-! ### Sums of savings -/

section Sums

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- If none of the numbers `X j` is larger than `V j`, and in the event `G` one of them is smaller
by one, then the sum of the mean savings is at least the probability of `G`. -/
theorem measureReal_le_sum {G : Set Ω} (hG : MeasurableSet G) {J : Finset ℕ} {V X : ℕ → Ω → ℝ}
    (hV : ∀ j ∈ J, Integrable (V j) μ) (hX : ∀ j ∈ J, Integrable (X j) μ)
    (h0 : ∀ᵐ ω ∂μ, ∀ j ∈ J, X j ω ≤ V j ω)
    (h1 : ∀ᵐ ω ∂μ, ω ∈ G → ∃ j ∈ J, X j ω + 1 ≤ V j ω) :
    μ.real G ≤ ∑ j ∈ J, (∫ ω, V j ω ∂μ - ∫ ω, X j ω ∂μ) := by
  have hi : ∀ j ∈ J, Integrable (fun ω ↦ V j ω - X j ω) μ := fun j hj ↦ (hV j hj).sub (hX j hj)
  have h2 : ∑ j ∈ J, (∫ ω, V j ω ∂μ - ∫ ω, X j ω ∂μ) =
      ∫ ω, ∑ j ∈ J, (V j ω - X j ω) ∂μ :=
    (Finset.sum_congr rfl fun j hj ↦ (integral_sub (hV j hj) (hX j hj)).symm).trans
      (integral_finsetSum J hi).symm
  have h3 : ∀ᵐ ω ∂μ, G.indicator (1 : Ω → ℝ) ω ≤ ∑ j ∈ J, (V j ω - X j ω) := by
    filter_upwards [h0, h1] with ω g0 g1
    have g2 : ∀ j ∈ J, 0 ≤ V j ω - X j ω := fun j hj ↦ sub_nonneg.2 (g0 j hj)
    by_cases hω : ω ∈ G
    · obtain ⟨j, hj, g3⟩ := g1 hω
      have g4 : V j ω - X j ω ≤ ∑ j ∈ J, (V j ω - X j ω) :=
        Finset.single_le_sum (f := fun j ↦ V j ω - X j ω) g2 hj
      rw [Set.indicator_of_mem hω, Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg g2
  rw [h2, ← integral_indicator_one hG]
  exact integral_mono_ae ((integrable_const (1 : ℝ)).indicator hG)
    (integrable_finsetSum J hi) h3

end Sums

/-! ### The savings with the clocks of a box -/

/-- The conclusion of `exists_gain`, for given `δ` and `Q`. -/
def Gains (K p δ : ℝ) (m Q : ℕ) : Prop :=
  ∀ (lo hi l : ℤ) (N k : ℕ) (η : Blocks) (W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)),
    Segmented (K - p) p η N W → lo ≤ 0 → 0 < l → l ≤ hi →
      k + 1 + Q ≤ N → MeetsWellIn K p δ η l N Q k → Quiet W (k - Q) (k + 1) →
        (∃ q : ℤ, flat K p η 0 N 0 - flat K p η 0 N l = -(p * (l : ℝ)) + (q : ℝ)) ∧
        -(p * (l : ℝ)) + 1 ≤ flat K p η 0 N 0 - flat K p η 0 N l ∧
        flat K p η 0 N 0 - flat K p η 0 N l + 1 ≤ (K - p) * (l : ℝ) ∧
        ((∀ c, flat K p η 0 N 0 - flat K p η 0 N l - 1 < c →
          c < flat K p η 0 N 0 - flat K p η 0 N l →
            ∃ y, ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new y ≤
              flat K p η 0 N l + c - 1) ∨
        ∀ c, flat K p η 0 N 0 - flat K p η 0 N l < c →
          c < flat K p η 0 N 0 - flat K p η 0 N l + 1 →
            ∃ y, ((fresh (K - p) p lo hi m).run (start (K - p) p l c m) (W N)).new y ≤
              flat K p η 0 N 0 - 1)

/-- The handicaps `c j` lie between `-(p * l)` and `(K - p) * l`.  For every possible difference `D`
of the two prices, one of them is in the interval of length one before `D`, and one is in the
interval of length one after `D`. -/
structure Handicapped (K p : ℝ) (l : ℤ) (J : Finset ℕ) (c : ℕ → ℝ) : Prop where
  lower : ∀ j ∈ J, -(p * (l : ℝ)) < c j
  upper : ∀ j ∈ J, c j ≤ (K - p) * (l : ℝ)
  below : ∀ D : ℝ, (∃ q : ℤ, D = -(p * (l : ℝ)) + (q : ℝ)) → -(p * (l : ℝ)) + 1 ≤ D →
    D + 1 ≤ (K - p) * (l : ℝ) → ∃ j ∈ J, D - 1 < c j ∧ c j < D
  above : ∀ D : ℝ, (∃ q : ℤ, D = -(p * (l : ℝ)) + (q : ℝ)) → -(p * (l : ℝ)) + 1 ≤ D →
    D + 1 ≤ (K - p) * (l : ℝ) → ∃ j ∈ J, D < c j ∧ c j < D + 1

variable {J : Finset ℕ} {c : ℕ → ℝ}

/-- **For one of the handicaps the lowest price falls by one.** -/
theorem Gains.exists_lowest (hG : Gains K p δ m Q) (hp : 0 < p) (hJ : Handicapped K p l J c)
    {η : Blocks} {W : ℕ → List (↥(Icc lo hi) ⊕ Fin m)} (hW : Segmented (K - p) p η N W)
    (hlo : lo ≤ 0) (hl : 0 < l) (hhi : l ≤ hi) (hkN : k + 1 + Q ≤ N)
    (hf : MeetsWellIn K p δ η l N Q k) (hq : Quiet W (k - Q) (k + 1))
    (hM : p * (l : ℝ) + 1 ≤ M) :
    ∃ j ∈ J, lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l (c j) m) (W N)).new + 1 ≤
      min (flat K p η 0 N 0) (flat K p η 0 N l + c j) := by
  obtain ⟨hD, h1, h2, h3⟩ := hG lo hi l N k η W hW hlo hl hhi hkN hf hq
  have hpl : 0 < p * (l : ℝ) := mul_pos hp (Int.cast_pos.2 hl)
  have f1 := flat_nonneg K p η 0 N 0
  have f2 := flat_nonneg K p η 0 N l
  rcases h3 with h3 | h3
  · obtain ⟨j, hj, hj1, hj2⟩ := hJ.below _ hD h1 h2
    obtain ⟨y, hy⟩ := h3 (c j) hj1 hj2
    have h4 := hJ.lower j hj
    have h5 : flat K p η 0 N l + c j ≤ flat K p η 0 N 0 := by linarith
    refine ⟨j, hj, ?_⟩
    rw [min_eq_right h5]
    exact lowest_add_one_le hy (by linarith)
  · obtain ⟨j, hj, hj1, hj2⟩ := hJ.above _ hD h1 h2
    obtain ⟨y, hy⟩ := h3 (c j) hj1 hj2
    have h5 : flat K p η 0 N 0 ≤ flat K p η 0 N l + c j := by linarith
    refine ⟨j, hj, ?_⟩
    rw [min_eq_left h5]
    exact lowest_add_one_le hy (by linarith)

theorem integrable_min_blocks (hp : 0 < p) (hpK : p < K) (B : Set (ℤ × ℕ)) (N : ℕ) (l : ℤ)
    (d : ℝ) : Integrable (fun ω ↦ min (flat K p (hush B (blocks ω)) 0 N 0)
      (flat K p (hush B (blocks ω)) 0 N l + d)) law := by
  have g1 := integrable_min_flat_hush hp hpK B N l d
  rw [← map_blocks] at g1
  exact g1.comp_measurable measurable_blocks

theorem abs_le_abs_add {x v : ℝ} (h1 : x ≤ v) (h2 : -M ≤ x) (hM : 0 ≤ M) : |x| ≤ |v| + M :=
  abs_le.2 ⟨by linarith [abs_nonneg v], by linarith [le_abs_self v]⟩

/-- The lowest new price has a mean. -/
theorem integrable_lowest_new (hp : 0 < p) (hpK : p < K) (h : lo ≤ hi + 1)
    {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} (hL : IsRecord (Icc lo (hi + m)) N L)
    (hl : 0 ≤ l) (hlo : lo ≤ 0) (hhi : l ≤ hi) {d : ℝ} (hd : -(p * (l : ℝ)) < d)
    (hd' : d ≤ (K - p) * (l : ℝ)) (hM : p * (l : ℝ) ≤ M) :
    Integrable (fun ω ↦ lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l d m)
      (listed L h ω N)).new) law := by
  have g0 : 0 ≤ M := (mul_nonneg hp.le (Int.cast_nonneg hl)).trans hM
  have g1 := integrable_min_blocks hp hpK (columns (Icc lo hi)) N l d
  have g2 := measurable_lowest_listed M (K - p) p h hL (start (K - p) p l d m)
  refine (g1.abs.add (integrable_const M)).mono' g2.aestronglyMeasurable ?_
  filter_upwards [ae_recorded hL] with ω hω
  have g3 := lowest_new_le hp hpK (segmented_listed (sub_pos.2 hpK).le hp.le h hω) hl hlo hhi hd
    hd' hM
  have g4 := abs_le_abs_add g3 (neg_le_lowest M _) g0
  rw [Real.norm_eq_abs]
  exact g4

/-- While the fresh clocks are silent before the first meeting, the lowest price falls by one, for
one of the handicaps. -/
theorem Gains.exists_lowest_of_mem (hG : Gains K p δ m Q) (hp : 0 < p) (hpK : p < K)
    (hJ : Handicapped K p l J c) (hl : 0 < l) (htN : t + Q ≤ N) (hlo : lo ≤ 0) (hhi : l ≤ hi)
    (h : lo ≤ hi + 1) {L : ℝ × Bool → Clocks → List ↥(Icc lo (hi + m))} {ω : Clocks}
    (hω : Recorded N L ω) (hM : p * (l : ℝ) + 1 ≤ M)
    (hmem : blocks ω ∈ silentMeeting K p δ l N t Q lo hi m) :
    ∃ j ∈ J, lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l (c j) m)
      (listed L h ω N)).new + 1 ≤ min (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N 0)
        (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N l + c j) := by
  obtain ⟨k, hk, hf, hs⟩ := mem_silentMeeting.1 hmem
  have hq : Quiet (listed L h ω) (k - Q) (k + 1) := by
    refine quiet_listed h hω (by omega) fun i hi1 hi2 u hu1 hu2 ↦ ?_
    have g1 : ((blocks ω (i, u)).1 : ℝ) = 0 := hs (i, u) (Finset.mk_mem_product
      (Finset.mem_Ioc.2 ⟨hi1, hi2⟩) (Finset.mem_Ico.2 ⟨hu1, hu2⟩))
    have g2 : (blocks ω (i, u)).1 = 0 := Nat.cast_eq_zero.1 g1
    exact g2
  exact hG.exists_lowest hp hJ (segmented_listed (sub_pos.2 hpK).le hp.le h hω) hlo hl hhi
    (by omega) hf hq hM

/-- **The savings with the clocks of a box.** -/
theorem Gains.box_le (hG : Gains K p δ m Q) (hp : 0 < p) (hpK : p < K)
    (hJ : Handicapped K p l J c) (hl : 0 < l) (htN : t + Q ≤ N) (hlo : lo ≤ 0) (hhi : l ≤ hi) :
    Real.exp (-((m : ℝ) * (Q + 1))) *
        blockLaw.real {ω | MeetsWell K p δ (hush (columns (Icc lo hi)) ω) l N t Q} ≤
      ∑ j ∈ J, (∫ ω, min (flat K p (hush (columns (Icc lo hi)) ω) 0 N 0)
          (flat K p (hush (columns (Icc lo hi)) ω) 0 N l + c j) ∂blockLaw -
        ∫ ω, min (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N 0)
          (flat K p (hush (columns (Icc lo (hi + m))) ω) 0 N (l + m) + c j) ∂blockLaw) := by
  have ha : 0 ≤ K - p := (sub_pos.2 hpK).le
  have h : lo ≤ hi + 1 := by omega
  have hpl : 0 < p * (l : ℝ) := mul_pos hp (Int.cast_pos.2 hl)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = p * (l : ℝ) + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by linarith
  have hM1 : p * (l : ℝ) ≤ M := by linarith
  have hr : ∀ _ : ℤ, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  obtain ⟨L, hL⟩ := Growth.Line.exists_record hr (Icc lo (hi + m)) N
  have hS := measurableSet_silentMeeting K p δ l N t Q lo hi m
  -- the means of the old price and of the new one
  have v1 : ∀ j, ∫ ω, min (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N 0)
      (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N l + c j) ∂law =
        ∫ ω, min (flat K p (hush (columns (Icc lo hi)) ω) 0 N 0)
          (flat K p (hush (columns (Icc lo hi)) ω) 0 N l + c j) ∂blockLaw := by
    intro j
    have g1 : Measurable fun ω ↦ min (flat K p (hush (columns (Icc lo hi)) ω) 0 N 0)
        (flat K p (hush (columns (Icc lo hi)) ω) 0 N l + c j) :=
      (measurable_min_flat K p N l (c j)).comp (measurable_hush (columns (Icc lo hi)))
    exact integral_blocks g1
  have v2 : ∀ j ∈ J, -M ≤ c j := fun j hj ↦ by linarith [hJ.lower j hj]
  have h2 : ∀ᵐ ω ∂law, ∀ j ∈ J, lowest M ((fresh (K - p) p lo hi m).run
      (start (K - p) p l (c j) m) (listed L h ω N)).new ≤
        min (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N 0)
          (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N l + c j) := by
    filter_upwards [ae_recorded hL] with ω hω j hj
    exact lowest_new_le hp hpK (segmented_listed ha hp.le h hω) hl.le hlo hhi (hJ.lower j hj)
      (hJ.upper j hj) hM1
  have h3 : ∀ᵐ ω ∂law, ω ∈ blocks ⁻¹' silentMeeting K p δ l N t Q lo hi m →
      ∃ j ∈ J, lowest M ((fresh (K - p) p lo hi m).run (start (K - p) p l (c j) m)
        (listed L h ω N)).new + 1 ≤ min (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N 0)
          (flat K p (hush (columns (Icc lo hi)) (blocks ω)) 0 N l + c j) := by
    filter_upwards [ae_recorded hL] with ω hω hmem
    exact hG.exists_lowest_of_mem hp hpK hJ hl htN hlo hhi h hω hM.ge hmem
  have h4 := measureReal_le_sum (measurable_blocks hS)
    (fun j _ ↦ integrable_min_blocks hp hpK (columns (Icc lo hi)) N l (c j))
    (fun j hj ↦ integrable_lowest_new hp hpK h hL hl.le hlo hhi (hJ.lower j hj) (hJ.upper j hj) hM1)
    h2 h3
  have h5 : blockLaw.real (silentMeeting K p δ l N t Q lo hi m) =
      law.real (blocks ⁻¹' silentMeeting K p δ l N t Q lo hi m) := by
    rw [← map_blocks]
    exact map_measureReal_apply measurable_blocks hS
  refine (le_silentMeeting K p δ l N t Q lo hi m).trans (h5.le.trans (h4.trans_eq ?_))
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [v1 j, integral_lowest_new hp hpK h hM0 hL l (v2 j hj)]

/-! ### The savings with all clocks -/

/-- **The savings with all clocks.** -/
theorem Gains.mul_le_sum (hG : Gains K p δ m Q) (hp : 0 < p) (hpK : p < K)
    (hJ : Handicapped K p l J c) (hl : 0 < l) (htN : t + Q ≤ N) :
    Real.exp (-((m : ℝ) * (Q + 1))) * blockLaw.real {ω | MeetsWell K p δ ω l N t Q} ≤
      ∑ j ∈ J, (∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + c j) ∂blockLaw -
        ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N (l + m) + c j) ∂blockLaw) := by
  have n1 : ∀ R : ℕ, near R ⊆ columns (Icc (-(R : ℤ)) R) := fun R e he ↦ by
    have h1 : |e.1| ≤ (R : ℤ) := he
    have h2 : e.1 ∈ Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 h1)
    exact h2
  have n2 : ∀ R : ℕ, near R ⊆ columns (Icc (-(R : ℤ)) (R + m)) := fun R e he ↦ by
    have h1 : |e.1| ≤ (R : ℤ) := he
    have h2 := abs_le.1 h1
    have h3 : e.1 ∈ Icc (-(R : ℤ)) (R + m) := Finset.mem_Icc.2 ⟨h2.1, by omega⟩
    exact h3
  have c1 := (tendsto_meetsWell hp hpK δ l N t Q n1).const_mul (Real.exp (-((m : ℝ) * (Q + 1))))
  have c2 : Tendsto (fun R : ℕ ↦ ∑ j ∈ J,
      (∫ ω, min (flat K p (hush (columns (Icc (-(R : ℤ)) R)) ω) 0 N 0)
          (flat K p (hush (columns (Icc (-(R : ℤ)) R)) ω) 0 N l + c j) ∂blockLaw -
        ∫ ω, min (flat K p (hush (columns (Icc (-(R : ℤ)) (R + m))) ω) 0 N 0)
          (flat K p (hush (columns (Icc (-(R : ℤ)) (R + m))) ω) 0 N (l + m) + c j) ∂blockLaw))
      atTop (𝓝 (∑ j ∈ J, (∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + c j) ∂blockLaw -
        ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N (l + m) + c j) ∂blockLaw))) :=
    tendsto_finsetSum J fun j _ ↦ (tendsto_integral_min hp hpK N l (c j) n1).sub
      (tendsto_integral_min hp hpK N (l + m) (c j) n2)
  refine le_of_tendsto_of_tendsto c1 c2 ?_
  filter_upwards [eventually_ge_atTop l.toNat] with R hR
  have g1 : blockLaw.real {ω | MeetsWell K p δ ω l N t Q ∧
      MeetsWell K p δ (hush (columns (Icc (-(R : ℤ)) R)) ω) l N t Q} ≤
        blockLaw.real {ω | MeetsWell K p δ (hush (columns (Icc (-(R : ℤ)) R)) ω) l N t Q} :=
    measureReal_mono (fun ω hω ↦ hω.2) (measure_ne_top _ _)
  have g2 : -(R : ℤ) ≤ 0 := by omega
  have g3 : l ≤ (R : ℤ) := Int.toNat_le.1 hR
  exact (mul_le_mul_of_nonneg_left g1 (Real.exp_pos _).le).trans
    (hG.box_le hp hpK hJ hl htN g2 g3)

/-! ### Large handicaps -/

theorem flat_le_right (hp : 0 < p) (hpK : p < K) (ω : Blocks) (N : ℕ) (hl : 0 ≤ l) :
    flat K p ω 0 N 0 ≤ (K - p) * (l : ℝ) + flat K p ω 0 N l := by
  have h1 := flat_le_toll_add hp hpK ω 0 N 0 l
  rwa [toll_of_le (sub_pos.2 hpK).le hp.le hl, Int.cast_zero, sub_zero] at h1

theorem flat_le_left (hp : 0 < p) (hpK : p < K) (ω : Blocks) (N : ℕ) (hl : 0 ≤ l) :
    flat K p ω 0 N l ≤ p * (l : ℝ) + flat K p ω 0 N 0 := by
  have h1 := flat_le_toll_add hp hpK ω 0 N l 0
  rwa [toll_of_ge (sub_pos.2 hpK).le hp.le hl, Int.cast_zero, sub_zero] at h1

theorem abs_sub_flat_le (hp : 0 < p) (hpK : p < K) (ω : Blocks) (N : ℕ) (hl : 0 ≤ l) {n : ℝ}
    (h1 : (K - p) * (l : ℝ) ≤ n) (h2 : p * (l : ℝ) ≤ n) :
    |flat K p ω 0 N 0 - flat K p ω 0 N l| ≤ n := by
  have h3 := flat_le_right hp hpK ω N hl
  have h4 := flat_le_left hp hpK ω N hl
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- For a large handicap, one family is always the cheaper one.  Then another start of the second
family doesn't have a larger mean. -/
theorem integral_min_le (hp : 0 < p) (hpK : p < K) (N : ℕ) (hl : 0 ≤ l) (l' : ℤ) {d : ℝ}
    (hd : d ≤ -(p * (l : ℝ)) ∨ (K - p) * (l : ℝ) < d) :
    ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l' + d) ∂blockLaw ≤
      ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + d) ∂blockLaw := by
  have i0 := integrable_flat hp hpK 0 N 0
  have i1 := integrable_flat hp hpK 0 N l
  have i2 := integrable_flat hp hpK 0 N l'
  have ic : Integrable (fun _ : Blocks ↦ d) blockLaw := integrable_const d
  have i3 := integrable_min_add i0 i2 d
  rcases hd with hd | hd
  · have e1 : ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + d) ∂blockLaw =
        ∫ ω, (flat K p ω 0 N l + d) ∂blockLaw :=
      integral_congr_ae (ae_of_all _ fun ω ↦
        min_eq_right (by linarith [flat_le_left hp hpK ω N hl]))
    have e2 : ∫ ω, (flat K p ω 0 N l + d) ∂blockLaw =
        ∫ ω, (flat K p ω 0 N l' + d) ∂blockLaw := by
      rw [integral_add i1 ic, integral_add i2 ic, integral_flat_eq K p N l,
        integral_flat_eq K p N l']
    rw [e1, e2]
    exact integral_mono i3 (i2.add ic) fun ω ↦ min_le_right _ _
  · have e1 : ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + d) ∂blockLaw =
        ∫ ω, flat K p ω 0 N 0 ∂blockLaw :=
      integral_congr_ae (ae_of_all _ fun ω ↦
        min_eq_left (by linarith [flat_le_right hp hpK ω N hl]))
    rw [e1]
    exact integral_mono i3 i0 fun ω ↦ min_le_left _ _

/-! ### All handicaps -/

/-- Of the numbers `s + r`, where `r` is whole, one is just below `D`, and the next one is just
above `D`. -/
theorem exists_index {n : ℕ} {s D A B : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hD : ∀ q : ℤ, s ≠ D + (q : ℝ)) (hA : -(n : ℝ) ≤ A) (hB : B ≤ n) (h1 : A + 1 ≤ D)
    (h2 : D + 1 ≤ B) :
    ∃ j : ℕ, j + 1 < 2 * n ∧ D - 1 < s + ((j : ℝ) - n) ∧ s + ((j : ℝ) - n) < D := by
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ⌊D - s⌋ := ⟨_, rfl⟩
  have h3 : (r : ℝ) ≤ D - s := by
    rw [hr]
    exact Int.floor_le _
  have h4 : D - s < r + 1 := by
    rw [hr]
    exact Int.lt_floor_add_one _
  have h5 : (r : ℝ) ≠ D - s := fun h ↦ hD (-r) (by
    rw [Int.cast_neg]
    linarith)
  have h6 : (r : ℝ) < D - s := lt_of_le_of_ne h3 h5
  have h7 : -(n : ℤ) < r + 1 := by
    have h8 : ((-(n : ℤ) : ℤ) : ℝ) < ((r + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.1 h8
  have h8 : r + 1 < (n : ℤ) := by
    have h9 : ((r + 1 : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.1 h9
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r + (n : ℤ))
  have h9 : (j : ℝ) - n = r := by
    have h10 : ((r + (n : ℤ) : ℤ) : ℝ) = ((j : ℤ) : ℝ) := by rw [hj]
    push_cast at h10
    linarith
  refine ⟨j, by omega, ?_, ?_⟩
  · rw [h9]
    linarith
  · rw [h9]
    linarith

/-- **The savings for all handicaps `s + j - n`.** -/
theorem Gains.mul_le_sum_range (hG : Gains K p δ m Q) (hp : 0 < p) (hpK : p < K) (hl : 0 < l)
    (htN : t + Q ≤ N) {n : ℕ} (hn : p * (l : ℝ) ≤ n)
    (hn' : (K - p) * (l : ℝ) ≤ n) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hs' : s ∉ Set.range fun q : ℤ ↦ -(p * (l : ℝ)) + (q : ℝ)) :
    Real.exp (-((m : ℝ) * (Q + 1))) * blockLaw.real {ω | MeetsWell K p δ ω l N t Q} ≤
      ∑ j ∈ Finset.range (2 * n),
        (∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N l + (s + ((j : ℝ) - n))) ∂blockLaw -
          ∫ ω, min (flat K p ω 0 N 0) (flat K p ω 0 N (l + m) + (s + ((j : ℝ) - n)))
            ∂blockLaw) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun j : ℕ ↦ s + ((j : ℝ) - n) := ⟨_, rfl⟩
  have hc' : ∀ j, c j = s + ((j : ℝ) - n) := fun j ↦ by rw [hc]
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range (2 * n)).filter
      fun j ↦ -(p * (l : ℝ)) < c j ∧ c j ≤ (K - p) * (l : ℝ) := ⟨_, rfl⟩
  have mJ : ∀ j, j ∈ J ↔ j < 2 * n ∧ -(p * (l : ℝ)) < c j ∧ c j ≤ (K - p) * (l : ℝ) := fun j ↦ by
    rw [hJ, Finset.mem_filter, Finset.mem_range]
  have index : ∀ D : ℝ, (∃ q : ℤ, D = -(p * (l : ℝ)) + (q : ℝ)) → -(p * (l : ℝ)) + 1 ≤ D →
      D + 1 ≤ (K - p) * (l : ℝ) → ∃ j : ℕ, j + 1 < 2 * n ∧ D - 1 < c j ∧ c j < D := by
    rintro D ⟨q, hq⟩ h1 h2
    have h3 : ∀ r : ℤ, s ≠ D + (r : ℝ) := fun r hr ↦ by
      have h4 : -(p * (l : ℝ)) + ((q + r : ℤ) : ℝ) = s := by
        rw [Int.cast_add, hr, hq]
        ring
      exact hs' ⟨q + r, h4⟩
    have h4 : -(n : ℝ) ≤ -(p * (l : ℝ)) := neg_le_neg hn
    obtain ⟨j, g1, g2, g3⟩ := exists_index hs.1 hs.2 h3 h4 hn' h1 h2
    refine ⟨j, g1, ?_, ?_⟩
    · rw [hc']
      exact g2
    · rw [hc']
      exact g3
  have hH : Handicapped K p l J c := by
    refine ⟨fun j hj ↦ ((mJ j).1 hj).2.1, fun j hj ↦ ((mJ j).1 hj).2.2, ?_, ?_⟩
    · intro D hD h1 h2
      obtain ⟨j, g1, g2, g3⟩ := index D hD h1 h2
      exact ⟨j, (mJ j).2 ⟨by omega, by linarith, by linarith⟩, g2, g3⟩
    · intro D hD h1 h2
      obtain ⟨j, g1, g2, g3⟩ := index D hD h1 h2
      have g4 : c (j + 1) = c j + 1 := by
        rw [hc', hc', Nat.cast_add, Nat.cast_one]
        ring
      exact ⟨j + 1, (mJ (j + 1)).2 ⟨g1, by linarith, by linarith⟩, by linarith, by linarith⟩
  have h1 := hG.mul_le_sum hp hpK hH hl htN
  have h2 : J ⊆ Finset.range (2 * n) := by
    rw [hJ]
    exact Finset.filter_subset _ _
  simp only [← hc']
  refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h2 fun j hj hj' ↦ sub_nonneg.2 ?_)
  refine integral_min_le hp hpK N hl.le (l + m) ?_
  rcases le_or_gt (c j) (-(p * (l : ℝ))) with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (not_le.1 fun h4 ↦ hj' ((mJ j).2 ⟨Finset.mem_range.1 hj, h3, h4⟩))

/-! ### The increase -/

/-- **With `m` places more, the mean square of the difference is larger.** -/
theorem Gains.integral_sq_le (hG : Gains K p δ m Q) (hp : 0 < p) (hpK : p < K) (hl : 0 < l)
    (htN : t + Q ≤ N) :
    ∫ ω, (flat K p ω 0 N 0 - flat K p ω 0 N l) ^ 2 ∂blockLaw +
        2 * (Real.exp (-((m : ℝ) * (Q + 1))) *
          blockLaw.real {ω | MeetsWell K p δ ω l N t Q}) ≤
      ∫ ω, (flat K p ω 0 N 0 - flat K p ω 0 N (l + m)) ^ 2 ∂blockLaw := by
  have ha : 0 < K - p := sub_pos.2 hpK
  have hl' : (0 : ℝ) < l := Int.cast_pos.2 hl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have p1 := mul_pos hp hl'
  have p2 := mul_pos ha hl'
  have p3 := mul_nonneg hp.le hm
  have p4 := mul_nonneg ha.le hm
  obtain ⟨n, hn⟩ := exists_nat_ge (K * ((l : ℝ) + m))
  have e1 : (((l + m : ℤ) : ℤ) : ℝ) = (l : ℝ) + m := by
    rw [Int.cast_add, Int.cast_natCast]
  have b1 : p * (l : ℝ) ≤ n := by linarith
  have b2 : (K - p) * (l : ℝ) ≤ n := by linarith
  have b3 : p * ((l + m : ℤ) : ℝ) ≤ n := by
    rw [e1]
    linarith
  have b4 : (K - p) * ((l + m : ℤ) : ℝ) ≤ n := by
    rw [e1]
    linarith
  exact integral_sq_add_le (measurable_flat K p 0 N 0) (measurable_flat K p 0 N l)
    (measurable_flat K p 0 N (l + m)) (integrable_flat hp hpK 0 N 0) (integrable_flat hp hpK 0 N l)
    (integrable_flat hp hpK 0 N (l + m)) (fun ω ↦ abs_sub_flat_le hp hpK ω N hl.le b2 b1)
    (fun ω ↦ abs_sub_flat_le hp hpK ω N (by omega) b4 b3)
    ((integral_flat_eq K p N l).trans (integral_flat_eq K p N (l + m)).symm)
    (Set.countable_range fun q : ℤ ↦ -(p * (l : ℝ)) + (q : ℝ))
    fun s hs hs' ↦ hG.mul_le_sum_range hp hpK hl htN b1 b2 hs hs'

/-- **The mean square of the difference of two prices grows with the distance of the starts**, by
at least `2 * exp (-m * (Q + 1))` times the probability that the two families meet well. The
numbers `m`, `δ` and `Q₀` depend on `K` and `p` only. -/
theorem exists_increase (K : ℕ) {p : ℝ} (hp : 0 < p) (hpK : p < K) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ (l : ℤ) (N t : ℕ),
      0 < l → t + Q ≤ N →
        ∫ ω, (flat K p ω 0 N 0 - flat K p ω 0 N l) ^ 2 ∂blockLaw +
            2 * (Real.exp (-((m : ℝ) * (Q + 1))) *
              blockLaw.real {ω | MeetsWell K p δ ω l N t Q}) ≤
          ∫ ω, (flat K p ω 0 N 0 - flat K p ω 0 N (l + m)) ^ 2 ∂blockLaw := by
  have hd : 0 < min ((K : ℝ) - p) p := lt_min (sub_pos.2 hpK) hp
  have hK : (0 : ℝ) < K := hp.trans hpK
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 * (K : ℝ) + 1) / min ((K : ℝ) - p) p)
  rw [div_lt_iff₀ hd] at hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) * min ((K : ℝ) - p) p ≤ m * ((K : ℝ) - p) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) hm0
  have h2 : (m : ℝ) * min ((K : ℝ) - p) p ≤ m * p :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hm0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h3 | h3
    · rw [h3, Nat.cast_zero, zero_mul] at hm
      linarith
    · exact h3
  obtain ⟨δ, hδ, Q₀, h3⟩ := exists_gain K hp hpK hm1 (by linarith) (by linarith)
  refine ⟨m, hm1, δ, hδ, Q₀, fun Q hQ l N t hl htN ↦ ?_⟩
  have hG : Gains K p δ m Q := h3 Q hQ
  exact hG.integral_sq_le hp hpK hl htN

end KExclusionFlux.KExclusion.Noisy
