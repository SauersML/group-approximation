/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Channels
public import KExclusionFlux.KExclusion.Price.Slow
public import KExclusionFlux.KExclusion.Price.Stretch
public import Mathlib.Data.Int.Interval

/-!
# More time for the ways in a channel

Take a channel with `m` blocks of length `k`, as in the file on channels.  Give `q` more units of
time to each narrow block.  `blockLaw_channel_sq_le` says how much this costs: if `n'` is the new
time, then

`P (price in the channel < S) ^ 2 ≤ exp ((q / (k + q)) ^ 2 * (14 * e * n')) * P (price < S)`,

where the price on the left is for the time `k * m` and the price on the right for the time `n'`.

*Proof.*  Let the clocks in the narrow blocks go slower, with the rate `k / (k + q)`.  By
`measure_cost_lt_le` the ways then have the time `n'` in place of `k * m`.  Only few of the slow
clocks matter, those that are in the stretched channel, at most `14 * e * n'` of them.  So the slow
clocks can be replaced by clocks with the rate one (`field_slow_sq_le`).
-/

@[expose] public section

set_option autoImplicit false

open Finset (range)
open MeasureTheory
open scoped ENNReal NNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading field poissonClock)

/-! ### Only the clocks in a region matter -/

/-- If two laws of the clocks agree in a region, then they agree for all events that depend only on
the clocks in this region. -/
theorem field_congr {E : Type*} {ν ν' : E → Measure ℝ} [∀ e, IsFiniteMeasure (ν e)]
    [∀ e, IsFiniteMeasure (ν' e)] {Q : Set E} (hν : ∀ e ∈ Q, ν e = ν' e)
    {X : Set (E → Reading)} (hX : MeasurableSet X)
    (h : ∀ ω ω' : E → Reading, (∀ e ∈ Q, ω e = ω' e) → (ω ∈ X ↔ ω' ∈ X)) :
    field ν X = field ν' X := by
  classical
  obtain ⟨r₀⟩ : Nonempty Reading := ⟨⟨0, fun j ↦ j.elim0⟩⟩
  obtain ⟨G, hG⟩ : ∃ G : (Q → Reading) → E → Reading,
      G = fun w e ↦ if he : e ∈ Q then w ⟨e, he⟩ else r₀ := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    refine measurable_pi_iff.2 fun e ↦ ?_
    by_cases he : e ∈ Q
    · simp only [dif_pos he]
      exact measurable_pi_apply _
    · simp only [dif_neg he]
      exact measurable_const
  have hr : Measurable fun (ω : E → Reading) (e : Q) ↦ ω e :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e : E)
  have h1 : ∀ ρ : E → Measure ℝ, (∀ e, IsFiniteMeasure (ρ e)) →
      field ρ X = Measure.infinitePi (fun e : Q ↦ poissonClock (ρ e)) (G ⁻¹' X) := by
    intro ρ hρ
    have h2 : (field ρ).map (fun (ω : E → Reading) (e : Q) ↦ ω e) =
        Measure.infinitePi fun e : Q ↦ poissonClock (ρ e) := by
      unfold field
      exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
    rw [← h2, Measure.map_apply hr (hGm hX)]
    refine congrArg (field ρ) (Set.ext fun ω ↦ h ω (G fun e ↦ ω e) fun e he ↦ ?_)
    simp only [hG, dif_pos he]
  have h3 : (fun e : Q ↦ poissonClock (ν e)) = fun e : Q ↦ poissonClock (ν' e) :=
    funext fun e ↦ by rw [hν e e.2]
  rw [h1 ν inferInstance, h1 ν' inferInstance, h3]

/-! ### The new blocks of time -/

/-- The length of the block number `j` after stretching. -/
def longer (k q : ℕ) (L : Finset ℕ) (j : ℕ) : ℕ :=
  if j ∈ L then k else k + q

/-- The rate of the clocks in the unit of time number `u` after stretching, times `k + q`. -/
def speeds (k q : ℕ) (L : Finset ℕ) (u : ℕ) : ℕ :=
  if (locate (longer k q L) u).1 ∈ L then k + q else k

section Lengths

variable {k q m : ℕ} {L : Finset ℕ}

theorem longer_pos (hk : 0 < k) (j : ℕ) : 0 < longer k q L j := by
  unfold longer
  split_ifs <;> omega

theorem speeds_pos (hk : 0 < k) (u : ℕ) : 0 < speeds k q L u := by
  unfold speeds
  split_ifs <;> omega

theorem speeds_le (k q : ℕ) (L : Finset ℕ) (u : ℕ) : speeds k q L u ≤ k + q := by
  unfold speeds
  split_ifs <;> omega

theorem speeds_start_add (hk : 0 < k) (j : ℕ) {t : ℕ} (ht : t < longer k q L j) :
    speeds k q L (start (longer k q L) j + t) = if j ∈ L then k + q else k := by
  unfold speeds
  rw [locate_start_add (longer_pos hk) j ht]

theorem start_speeds_add (hk : 0 < k) (j : ℕ) : ∀ t ≤ longer k q L j,
    start (speeds k q L) (start (longer k q L) j + t) =
      start (speeds k q L) (start (longer k q L) j) + (if j ∈ L then k + q else k) * t := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero]
  | succ t ih =>
    intro ht
    rw [← Nat.add_assoc, start_succ, ih (Nat.le_of_succ_le ht), speeds_start_add hk j ht,
      Nat.mul_succ, Nat.add_assoc]

/-- The old time at the beginning of the block number `j`, in steps of `1 / (k + q)`. -/
theorem start_speeds (hk : 0 < k) (j : ℕ) :
    start (speeds k q L) (start (longer k q L) j) = (k + q) * (k * j) := by
  induction j with
  | zero => rw [start_zero, start_zero, Nat.mul_zero, Nat.mul_zero]
  | succ j ih =>
    rw [start_succ (longer k q L), start_speeds_add hk j _ le_rfl, ih]
    unfold longer
    split_ifs <;> ring

/-- The new time. -/
theorem start_longer (k q : ℕ) (hL : L ⊆ range m) :
    start (longer k q L) m + q * L.card = (k + q) * m := by
  have h1 : ∑ j ∈ range m, (if j ∈ L then q else 0) = q * L.card := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hL, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∀ j ∈ range m, longer k q L j + (if j ∈ L then q else 0) = k + q := by
    intro j _
    unfold longer
    split_ifs
    · rfl
    · rfl
  rw [← h1]
  unfold start
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_comm]

end Lengths

/-! ### The places of a narrow block -/

/-- The middle of a channel at the time `w`. -/
noncomputable def middle (e k : ℕ) (h : ℕ → ℤ) (w : ℕ) : ℝ :=
  e * (h (w / k) + ((w % k : ℕ) : ℝ) / k * (h (w / k + 1) - h (w / k)))

/-- The places near the middle of a channel at the time `w`. -/
noncomputable def nearMiddle (e k : ℕ) (h : ℕ → ℤ) (w : ℕ) : Finset ℤ :=
  Finset.Icc ⌈middle e k h w - 3 * e⌉ ⌊middle e k h w + 3 * e⌋

theorem mem_nearMiddle {e k : ℕ} {L : Finset ℕ} {h : ℕ → ℤ} {w : ℕ} {i : ℤ}
    (hi : (i, w) ∈ channel e k L h) (hw : w / k ∉ L) : i ∈ nearMiddle e k h w := by
  have h1 : |(i : ℝ) - middle e k h w| ≤ 3 * e := hi.resolve_left hw
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

theorem card_nearMiddle_le (e k : ℕ) (h : ℕ → ℤ) (w : ℕ) :
    (nearMiddle e k h w).card ≤ 6 * e + 1 := by
  have h1 := Int.floor_le (middle e k h w + 3 * e)
  have h2 := Int.le_ceil (middle e k h w - 3 * e)
  have h3 : ⌊middle e k h w + 3 * e⌋ - ⌈middle e k h w - 3 * e⌉ ≤ 6 * e := by
    have h4 : ((⌊middle e k h w + 3 * e⌋ - ⌈middle e k h w - 3 * e⌉ : ℤ) : ℝ) ≤
        ((6 * e : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_le.1 h4
  unfold nearMiddle
  rw [Int.card_Icc]
  omega

/-! ### The comparison -/

variable {a b : ℝ}

/-- **More time for the ways in a channel.** -/
theorem blockLaw_channel_sq_le (ha : 0 ≤ a) (hb : 0 ≤ b) {e k q m n' : ℕ} (he : 0 < e) (hk : 0 < k)
    {L : Finset ℕ} (hL : L ⊆ range m) (hn' : n' + q * L.card = (k + q) * m) (h : ℕ → ℤ) (y : ℤ)
    (S : ℝ) :
    blockLaw.real {ω | cost a b (channel e k L h) ω 0 (k * m) 0 y < ENNReal.ofReal S} ^ 2 ≤
      Real.exp (((q : ℝ) / (k + q)) ^ 2 * (14 * e * n')) *
        blockLaw.real {ω | cost a b Set.univ ω 0 n' 0 y < ENNReal.ofReal S} := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = longer k q L := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = speeds k q L := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k + q := ⟨_, rfl⟩
  have hD0 : 0 < D := by omega
  have hN0 : ∀ j, 0 < N j := fun j ↦ by
    rw [hN]
    exact longer_pos hk j
  have hNn : start N m = n' := by
    have h1 := start_longer k q hL
    rw [← hN] at h1
    omega
  have hgn : start g n' = k * m * D := by
    rw [← hNn, hg, hN, start_speeds hk, hD, mul_comm]
  have hg0 : ∀ u, 0 < g u := fun u ↦ by
    rw [hg]
    exact speeds_pos hk u
  have hgD : ∀ u, g u ≤ D := fun u ↦ by
    rw [hg, hD]
    exact speeds_le k q L u
  -- the stretched channel
  obtain ⟨A, hA⟩ : ∃ A : Set (ℤ × ℕ), A = {p | p.2 < n' ∧ ∃ c, start g p.2 ≤ c ∧
      c < start g (p.2 + 1) ∧ (p.1, c / D) ∈ channel e k L h} := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Set Blocks, X = {ω | cost a b A ω 0 n' 0 y < ENNReal.ofReal S} :=
    ⟨_, rfl⟩
  have hXm : MeasurableSet X := by
    rw [hX]
    exact measurableSet_lt (measurable_cost a b A 0 n' 0 y) measurable_const
  have h1 : blockLaw {ω | cost a b (channel e k L h) ω 0 (k * m) 0 y < ENNReal.ofReal S} ≤
      field (gear g D) X := by
    rw [hX]
    refine measure_cost_lt_le ha hb hD0 hg0 hgD hgn (fun u hu c hc hc' i hi ↦ ?_) 0 y S
    rw [hA]
    exact ⟨hu, c, hc, hc', hi⟩
  -- the slow clocks that matter
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℤ × ℕ), T =
      ((range n').filter fun u ↦ (locate N u).1 ∉ L).biUnion fun u ↦
        (nearMiddle e k h (start g u / D) ∪ nearMiddle e k h (start g u / D + 1)).image
          fun i ↦ (i, u) :=
    ⟨_, rfl⟩
  have hT1 : ∀ p ∈ T, (locate N p.2).1 ∉ L := by
    intro p hp
    rw [hT] at hp
    obtain ⟨u, hu, hp'⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp'
    exact (Finset.mem_filter.1 hu).2
  have hT2 : ∀ p ∈ A, (locate N p.2).1 ∉ L → p ∈ T := by
    rintro ⟨i, u⟩ hp hu
    rw [hA] at hp
    obtain ⟨hun, c, hc, hc', hi⟩ := hp
    change u < n' at hun
    change start g u ≤ c at hc
    change c < start g (u + 1) at hc'
    change (i, c / D) ∈ channel e k L h at hi
    change (locate N u).1 ∉ L at hu
    have hu' := hu
    obtain ⟨j, t, ht, hut⟩ := exists_eq_start_add hN0 u
    rw [hut, locate_start_add hN0 j ht] at hu'
    have hj : j ∉ L := hu'
    have ht' : t < k + q := by
      rw [hN] at ht
      unfold longer at ht
      rwa [if_neg hj] at ht
    have e1 : g u = k := by
      rw [hut, hg, hN]
      rw [hN] at ht
      rw [speeds_start_add hk j ht, if_neg hj]
    have e2 : start g u = D * (k * j) + k * t := by
      rw [hut, hg, hN]
      rw [hN] at ht
      rw [start_speeds_add hk j t ht.le, start_speeds hk, if_neg hj, hD]
    rw [start_succ, e1] at hc'
    have e3 : c / D / k = j := by
      rw [Nat.div_div_eq_div_mul]
      refine Nat.div_eq_of_lt_le ?_ ?_
      · refine le_trans (le_of_eq ?_) (le_trans (Nat.le_add_right _ (k * t)) (e2 ▸ hc))
        ring
      · have h2 : k * t + k ≤ k * D := by
          rw [← Nat.mul_succ, hD]
          exact Nat.mul_le_mul_left k ht'
        refine (hc'.trans_le ?_)
        rw [e2, Nat.add_assoc]
        refine (Nat.add_le_add_left h2 _).trans (le_of_eq ?_)
        ring
    have h2 : i ∈ nearMiddle e k h (c / D) := mem_nearMiddle hi (by rwa [e3])
    have h3 : start g u / D ≤ c / D := Nat.div_le_div_right hc
    have h4 : c / D ≤ start g u / D + 1 := by
      rw [← Nat.add_div_right _ hD0]
      exact Nat.div_le_div_right (hc'.le.trans (Nat.add_le_add_left (by omega) _))
    rw [hT]
    refine Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_range.2 hun, hu⟩,
      Finset.mem_image.2 ⟨i, Finset.mem_union.2 ?_, rfl⟩⟩
    rcases h3.eq_or_lt with h5 | h5
    · left
      rwa [h5]
    · right
      have h6 : start g u / D + 1 = c / D := le_antisymm h5 h4
      rwa [h6]
  have hT3 : T.card ≤ n' * (14 * e) := by
    rw [hT]
    refine (Finset.card_biUnion_le_card_mul _ _ (14 * e) fun u _ ↦ ?_).trans
      (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Finset.card_range n').le))
    refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
    have h2 := card_nearMiddle_le e k h (start g u / D)
    have h3 := card_nearMiddle_le e k h (start g u / D + 1)
    omega
  -- slow clocks only where they matter
  obtain ⟨ν, hν⟩ : ∃ ν : ℤ × ℕ → Measure ℝ, ν = fun _ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    ⟨_, rfl⟩
  have hνf : ∀ e, IsFiniteMeasure (ν e) := fun e ↦ by
    rw [hν]
    infer_instance
  have h2 : field (gear g D) X = field (slow T ((k : ℝ≥0) / D) ν) X := by
    refine field_congr (Q := A) (fun p hp ↦ ?_) hXm fun ω ω' hω ↦ ?_
    · by_cases hp1 : (locate N p.2).1 ∈ L
      · have h3 : p ∉ T := fun h4 ↦ hT1 p h4 hp1
        have h4 : g p.2 = D := by
          rw [hN] at hp1
          rw [hg, hD]
          exact if_pos hp1
        unfold gear slow
        rw [if_neg h3, h4, div_self (Nat.cast_ne_zero.2 hD0.ne'), one_smul, hν]
      · have h4 : g p.2 = k := by
          rw [hN] at hp1
          rw [hg]
          exact if_neg hp1
        unfold gear slow
        rw [if_pos (hT2 p hp hp1), h4, hν]
    · rw [hX, Set.mem_setOf_eq, Set.mem_setOf_eq, cost_congr hω 0 n' 0 y]
  have h3 := field_slow_sq_le ((k : ℝ≥0) / D) ν T hXm
  have h4 : ∑ p ∈ T, (ν p).real Set.univ = T.card := by
    have h5 : ∀ p ∈ T, (ν p).real Set.univ = 1 := fun p _ ↦ by
      rw [hν, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h5 : (1 : ℝ) - ((k : ℝ≥0) / D : ℝ≥0) = q / (k + q) := by
    have h6 : ((k : ℝ) + q) ≠ 0 := by positivity
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, hD, Nat.cast_add,
      eq_div_iff h6, sub_mul, div_mul_cancel₀ _ h6]
    ring
  rw [h4, h5] at h3
  have h6 : blockLaw.real {ω | cost a b (channel e k L h) ω 0 (k * m) 0 y < ENNReal.ofReal S} ≤
      (field (slow T ((k : ℝ≥0) / D) ν)).real X := by
    rw [h2] at h1
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  have h7 : field ν = blockLaw := by
    rw [hν]
    rfl
  rw [h7] at h3
  refine (pow_le_pow_left₀ measureReal_nonneg h6 2).trans (h3.trans ?_)
  refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    (measureReal_mono ?_) measureReal_nonneg (Real.exp_pos _).le
  · have h8 : (T.card : ℝ) ≤ ((n' * (14 * e) : ℕ) : ℝ) := Nat.cast_le.2 hT3
    refine h8.trans (le_of_eq ?_)
    push_cast
    ring
  · intro ω hω
    rw [hX] at hω
    exact (cost_le_cost (Set.subset_univ A) ω 0 n' 0 y).trans_lt hω

end KExclusionFlux.KExclusion.Price
