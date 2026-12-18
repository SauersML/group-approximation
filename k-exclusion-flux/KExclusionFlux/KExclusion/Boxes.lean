/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Rings.Same
public import KExclusionFlux.KExclusion.Means

/-!
# K-exclusion: from boxes to the line, by means alone

For an admissible start more clocks give larger heights (`meanHeight_box_mono`), and in the time `t`
no mean height grows by more than `t`.  So the mean heights in the boxes `wide n`, from `-n` to `n`,
converge to their supremum `lineHeight K t z h` (`tendsto_lineHeight`), which is also the supremum
over all finite sets of clocks (`meanHeight_le_lineHeight`).  The process on the whole line is not
built here; `lineHeight` is defined as this supremum.

The supremum does not see where the boxes lie, so all places of the line are alike
(`lineHeight_shift`).  For the start `line u`, which is `u * x` at `x`, the rise of the mean height
is therefore the same number `lineMean K t u` at every place (`tendsto_line`).  In a large box the
means are right up to one for all times up to `T` and all places up to `Z` at once
(`eventually_good`).

*Idea.*  The clocks in `s` are compared with those in a larger set `s'` by letting all clocks in
`s'` ring, where the rings outside `s` have no effect (`partBox`).  This does not change the means,
because the generator is the same.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace KExclusionFlux.KExclusion

open Growth Growth.Rings

variable {K t u : ℝ} {s s' : Finset ℤ} {h g : ℤ → ℝ}

/-- The straight start with the slope `u`. -/
def line (u : ℝ) : ℤ → ℝ := fun x ↦ u * (x : ℝ)

/-- The box from `-n` to `n`. -/
noncomputable def wide (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) n

theorem mem_wide {n : ℕ} {i : ℤ} : i ∈ wide n ↔ -(n : ℤ) ≤ i ∧ i ≤ n :=
  Finset.mem_Icc

theorem wide_subset {n m : ℕ} (hnm : n ≤ m) : wide n ⊆ wide m := by
  intro i hi
  have h1 := mem_wide.1 hi
  exact mem_wide.2 ⟨by omega, by omega⟩

theorem exists_subset_wide (s : Finset ℤ) : ∃ n, s ⊆ wide n := by
  refine ⟨s.sup Int.natAbs, fun i hi ↦ ?_⟩
  have h1 : i.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
  exact mem_wide.2 ⟨by omega, by omega⟩

/-! ### Admissible heights -/

theorem Admissible.shift (hh : Admissible K h) (a : ℤ) : Admissible K fun x ↦ h (x + a) := by
  constructor
  · exact fun x y hxy ↦ hh.up (by omega : x + a ≤ y + a)
  · intro x y hxy
    have h1 : K * ((x + a : ℤ) : ℝ) - h (x + a) ≤ K * ((y + a : ℤ) : ℝ) - h (y + a) :=
      hh.room (by omega : x + a ≤ y + a)
    have h2 : K * (x : ℝ) - h (x + a) ≤ K * (y : ℝ) - h (y + a) := by
      push_cast at h1
      linarith
    exact h2

theorem Admissible.add_const (hh : Admissible K h) (c : ℝ) : Admissible K fun x ↦ h x + c := by
  constructor
  · intro x y hxy
    have h1 : h x + c ≤ h y + c := by linarith [hh.up hxy]
    exact h1
  · intro x y hxy
    have h1 : K * (x : ℝ) - h x ≤ K * (y : ℝ) - h y := hh.room hxy
    have h2 : K * (x : ℝ) - (h x + c) ≤ K * (y : ℝ) - (h y + c) := by linarith
    exact h2

theorem Admissible.combine (hh : Admissible K h) (hg : Admissible K g) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : Admissible K fun x ↦ a * h x + b * g x := by
  constructor
  · intro x y hxy
    exact add_le_add (mul_le_mul_of_nonneg_left (hh.up hxy) ha)
      (mul_le_mul_of_nonneg_left (hg.up hxy) hb)
  · intro x y hxy
    have h1 : K * (x : ℝ) - h x ≤ K * (y : ℝ) - h y := hh.room hxy
    have h2 : K * (x : ℝ) - g x ≤ K * (y : ℝ) - g y := hg.room hxy
    have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have h4 : ∀ (r : ℝ) (p q : ℝ), K * r - (a * p + b * q) = a * (K * r - p) + b * (K * r - q) := by
      intro r p q
      have h5 : K * r = (a + b) * (K * r) := by rw [hab, one_mul]
      calc K * r - (a * p + b * q) = (a + b) * (K * r) - (a * p + b * q) := by rw [← h5]
        _ = a * (K * r - p) + b * (K * r - q) := by ring
    have h5 : K * (x : ℝ) - (a * h x + b * g x) ≤ K * (y : ℝ) - (a * h y + b * g y) := by
      rw [h4, h4]
      exact h3
    exact h5

theorem admissible_line (hu : 0 ≤ u) (huK : u ≤ K) : Admissible K (line u) := by
  constructor
  · intro x y hxy
    exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hxy) hu
  · intro x y hxy
    have h1 : (x : ℝ) ≤ y := Int.cast_le.2 hxy
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 huK)
    have h3 : K * (x : ℝ) - u * (x : ℝ) ≤ K * (y : ℝ) - u * (y : ℝ) := by linarith
    exact h3

/-! ### More clocks give larger heights -/

theorem gen_box (K : ℝ) (s : Finset ℤ) (f : (ℤ → ℝ) → ℝ) (h : ℤ → ℝ) :
    (box K s).gen f h = ∑ i ∈ s, (f (ringAt K i h) - f h) := by
  rw [gen_apply, ← Finset.sum_coe_sort s fun i ↦ f (ringAt K i h) - f h]
  exact Finset.sum_congr rfl fun i _ ↦ one_mul _

/-- All clocks in `s'` ring, but the rings outside `s` have no effect. -/
noncomputable def partBox (K : ℝ) (s s' : Finset ℤ) : Rings (ℤ → ℝ) s' where
  rate _ := 1
  move i h := if (i : ℤ) ∈ s then ringAt K i h else h

/-- The rings that have an effect are a list of at most the same length. -/
theorem exists_run_partBox (K : ℝ) (s s' : Finset ℤ) (l : List s') : ∀ h, ∃ l' : List s,
    l'.length ≤ l.length ∧ (partBox K s s').run h l = (box K s).run h l' := by
  induction l with
  | nil => exact fun _ ↦ ⟨[], le_rfl, rfl⟩
  | cons i l ih =>
    intro h
    by_cases hi : (i : ℤ) ∈ s
    · have e : (partBox K s s').move i h = ringAt K i h := if_pos hi
      obtain ⟨l', h1, h2⟩ := ih (ringAt K i h)
      exact ⟨⟨i, hi⟩ :: l', Nat.succ_le_succ h1,
        (congrArg (fun g ↦ (partBox K s s').run g l) e).trans h2⟩
    · have e : (partBox K s s').move i h = h := if_neg hi
      obtain ⟨l', h1, h2⟩ := ih h
      exact ⟨l', h1.trans (Nat.le_succ _),
        (congrArg (fun g ↦ (partBox K s s').run g l) e).trans h2⟩

theorem tame_partBox (K : ℝ) (s s' : Finset ℤ) (z : ℤ) : (partBox K s s').Tame fun h ↦ h z := by
  intro h
  obtain ⟨C, B, hC, hB, h1⟩ := tame_height K s z h
  refine ⟨C, max B 1, hC, hB.trans (le_max_left _ _), fun l ↦ ?_⟩
  obtain ⟨l', h2, h3⟩ := exists_run_partBox K s s' l h
  have h4 : |(partBox K s s').run h l z| = |(box K s).run h l' z| :=
    congrArg (fun g : ℤ → ℝ ↦ |g z|) h3
  have h5 : B ^ l'.length ≤ max B 1 ^ l.length :=
    (pow_le_pow_left₀ hB (le_max_left _ _) _).trans (pow_le_pow_right₀ (le_max_right _ _) h2)
  exact h4.le.trans ((h1 l').trans (mul_le_mul_of_nonneg_left h5 hC))

theorem gen_partBox (hs : s ⊆ s') (f : (ℤ → ℝ) → ℝ) (h : ℤ → ℝ) :
    (partBox K s s').gen f h = (box K s).gen f h := by
  have h1 : (partBox K s s').gen f h =
      ∑ i ∈ s', if i ∈ s then f (ringAt K i h) - f h else 0 := by
    rw [gen_apply,
      ← Finset.sum_coe_sort s' fun i ↦ if i ∈ s then f (ringAt K i h) - f h else 0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (1 : ℝ) * (f (if (i : ℤ) ∈ s then ringAt K i h else h) - f h) =
        if (i : ℤ) ∈ s then f (ringAt K i h) - f h else 0 := by
      split_ifs
      · rw [one_mul]
      · rw [sub_self, mul_zero]
    exact h2
  have h3 : ∑ i ∈ s, (if i ∈ s then f (ringAt K i h) - f h else 0) =
      ∑ i ∈ s', if i ∈ s then f (ringAt K i h) - f h else 0 :=
    Finset.sum_subset hs fun i _ hi ↦ if_neg hi
  rw [h1, gen_box, ← h3]
  exact Finset.sum_congr rfl fun i hi ↦ if_pos hi

/-- Rings without effect do not change the means. -/
theorem semi_partBox (hs : s ⊆ s') (t : ℝ) (z : ℤ) (h : ℤ → ℝ) :
    (partBox K s s').semi t (fun g ↦ g z) h = meanHeight K s t z h :=
  semi_of_gen (R := box K s) (R' := partBox K s s') (σ := fun g ↦ g)
    (fun f g ↦ gen_partBox hs f g) (f := fun g ↦ g z) (tame_partBox K s s' z)
    (tame_height K s z) t h

theorem run_partBox_le (hK : 0 ≤ K) (l : List s') : ∀ {g h : ℤ → ℝ}, g ≤ h → Admissible K h →
    (partBox K s s').run g l ≤ (box K s').run h l := by
  induction l with
  | nil => exact fun hg _ ↦ hg
  | cons i l ih =>
    intro g h hg hh
    have h1 : (if (i : ℤ) ∈ s then ringAt K i g else g) ≤ ringAt K i h := by
      split_ifs
      · exact ringAt_mono hg
      · exact hg.trans (hh.le_ringAt i)
    exact ih h1 (hh.ringAt hK i)

/-- **More clocks give larger mean heights**, for admissible starts. -/
theorem meanHeight_box_mono (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (hs : s ⊆ s') (z : ℤ) :
    meanHeight K s t z h ≤ meanHeight K s' t z h := by
  rw [← semi_partBox hs]
  refine hasSum_le (fun l ↦ ?_) ((tame_partBox K s s' z).summable t h).hasSum
    ((tame_height K s' z).summable t h).hasSum
  have h1 : (partBox K s s').run h l z ≤ (box K s').run h l z := run_partBox_le hK l le_rfl hh z
  have h2 : (partBox K s s').weight t l = (box K s').weight t l := rfl
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (weight_nonneg (box_nonneg K s') ht l)

/-! ### The mean height on the line -/

/-- In the time `t` the mean height grows by at most `t`. -/
theorem meanHeight_mem (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (s : Finset ℤ) (z : ℤ) :
    h z ≤ meanHeight K s t z h ∧ meanHeight K s t z h ≤ h z + t := by
  have h1 := meanHeight_time hh hK s z le_rfl ht
  have h2 : meanHeight K s 0 z h = h z := congrFun (semi_zero (tame_height K s z)) h
  rw [h2, sub_zero] at h1
  exact h1

/-- The mean height at `z` at the time `t` on the whole line, for the start `h`: the supremum over
the boxes. -/
noncomputable def lineHeight (K t : ℝ) (z : ℤ) (h : ℤ → ℝ) : ℝ :=
  ⨆ n : ℕ, meanHeight K (wide n) t z h

theorem bddAbove_meanHeight (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (z : ℤ) :
    BddAbove (Set.range fun n : ℕ ↦ meanHeight K (wide n) t z h) := by
  refine ⟨h z + t, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (meanHeight_mem hh hK ht _ z).2

/-- **The mean heights in the boxes converge.** -/
theorem tendsto_lineHeight (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (z : ℤ) :
    Tendsto (fun n : ℕ ↦ meanHeight K (wide n) t z h) atTop (𝓝 (lineHeight K t z h)) :=
  tendsto_atTop_ciSup (fun _ _ hnm ↦ meanHeight_box_mono hh hK ht (wide_subset hnm) z)
    (bddAbove_meanHeight hh hK ht z)

theorem meanHeight_le_lineHeight (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (s : Finset ℤ)
    (z : ℤ) : meanHeight K s t z h ≤ lineHeight K t z h := by
  obtain ⟨n, hn⟩ := exists_subset_wide s
  exact (meanHeight_box_mono hh hK ht hn z).trans (le_ciSup (bddAbove_meanHeight hh hK ht z) n)

theorem lineHeight_mem (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (z : ℤ) :
    h z ≤ lineHeight K t z h ∧ lineHeight K t z h ≤ h z + t :=
  ⟨(meanHeight_mem hh hK ht ∅ z).1.trans (meanHeight_le_lineHeight hh hK ht ∅ z),
    ciSup_le fun _ ↦ (meanHeight_mem hh hK ht _ z).2⟩

/-- The mean height on the line grows with the time, at most at speed one. -/
theorem lineHeight_time (hh : Admissible K h) (hK : 0 ≤ K) (z : ℤ) {t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') : lineHeight K t z h ≤ lineHeight K t' z h ∧
      lineHeight K t' z h ≤ lineHeight K t z h + (t' - t) := by
  have h1 := fun n ↦ meanHeight_time hh hK (wide n) z ht htt
  have h2 := tendsto_lineHeight hh hK ht z
  have h3 := tendsto_lineHeight hh hK (ht.trans htt) z
  exact ⟨le_of_tendsto_of_tendsto' h2 h3 fun n ↦ (h1 n).1,
    le_of_tendsto_of_tendsto' h3 (h2.add_const (t' - t)) fun n ↦ (h1 n).2⟩

theorem lineHeight_mono (hh : Admissible K h) (hg : Admissible K g) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (z : ℤ) (hhg : h ≤ g) : lineHeight K t z h ≤ lineHeight K t z g :=
  le_of_tendsto_of_tendsto' (tendsto_lineHeight hh hK ht z) (tendsto_lineHeight hg hK ht z)
    fun _ ↦ meanHeight_mono ht z hhg

theorem lineHeight_add_const (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (z : ℤ) (c : ℝ) :
    lineHeight K t z (fun x ↦ h x + c) = lineHeight K t z h + c := by
  refine tendsto_nhds_unique (tendsto_lineHeight (hh.add_const c) hK ht z) ?_
  exact ((tendsto_lineHeight hh hK ht z).add_const c).congr fun n ↦
    (meanHeight_add_const K _ t z h c).symm

/-- **On the line, too, the mean height is a concave function of the start.** -/
theorem lineHeight_concave (hh : Admissible K h) (hg : Admissible K g) (hK : 0 ≤ K) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (ht : 0 ≤ t) (z : ℤ) :
    a * lineHeight K t z h + b * lineHeight K t z g ≤
      lineHeight K t z fun x ↦ a * h x + b * g x := by
  have h1 := (tendsto_lineHeight hh hK ht z).const_mul a
  have h2 := (tendsto_lineHeight hg hK ht z).const_mul b
  exact le_of_tendsto_of_tendsto' (h1.add h2)
    (tendsto_lineHeight (hh.combine hg ha hb hab) hK ht z)
    fun _ ↦ meanHeight_concave ha hb hab ht z h g

/-! ### All places are alike -/

theorem ringAt_shift (K : ℝ) (i a : ℤ) (h : ℤ → ℝ) :
    ringAt K i (fun x ↦ h (x + a)) = fun x ↦ ringAt K (i + a) h (x + a) := by
  funext x
  rcases eq_or_ne x i with rfl | hx
  · rw [ringAt_same, ringAt_same]
    have h1 : x + 1 + a = x + a + 1 := by omega
    have h2 : x - 1 + a = x + a - 1 := by omega
    unfold raised
    change min (h (x + a) + 1) (min (h (x + 1 + a)) (h (x - 1 + a) + K)) = _
    rw [h1, h2]
  · rw [ringAt_of_ne K hx, ringAt_of_ne K (by omega : x + a ≠ i + a)]

/-- Shifting the clocks, the place and the start together changes nothing. -/
theorem meanHeight_shift (K : ℝ) (s : Finset ℤ) (t : ℝ) (z a : ℤ) (h : ℤ → ℝ) :
    meanHeight K (s.map (addRightEmbedding a)) t (z + a) h =
      meanHeight K s t z fun x ↦ h (x + a) := by
  have h1 : ∀ (f : (ℤ → ℝ) → ℝ) (g : ℤ → ℝ), (box K s).gen f (fun x ↦ g (x + a)) =
      (box K (s.map (addRightEmbedding a))).gen (fun g ↦ f fun x ↦ g (x + a)) g := by
    intro f g
    rw [gen_box, gen_box, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (fun k ↦ f k - f fun x ↦ g (x + a)) (ringAt_shift K i a g)
  exact (semi_of_gen (R := box K (s.map (addRightEmbedding a))) (R' := box K s)
    (σ := fun g x ↦ g (x + a)) h1 (f := fun g ↦ g z) (tame_height K s z)
    (tame_height K _ (z + a)) t h).symm

/-- **All places of the line are alike.** -/
theorem lineHeight_shift (hh : Admissible K h) (hK : 0 ≤ K) (ht : 0 ≤ t) (z a : ℤ) :
    lineHeight K t (z + a) h = lineHeight K t z fun x ↦ h (x + a) := by
  refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_)
  · have h1 : wide n ⊆ (wide (n + a.natAbs)).map (addRightEmbedding a) := by
      intro i hi
      have h2 := mem_wide.1 hi
      have h3 : i - a ∈ wide (n + a.natAbs) := mem_wide.2 ⟨by omega, by omega⟩
      exact Finset.mem_map.2 ⟨i - a, h3, sub_add_cancel i a⟩
    refine (meanHeight_box_mono hh hK ht h1 (z + a)).trans ?_
    rw [meanHeight_shift K _ t z a h]
    exact meanHeight_le_lineHeight (hh.shift a) hK ht _ z
  · rw [← meanHeight_shift K _ t z a h]
    exact meanHeight_le_lineHeight hh hK ht _ (z + a)

/-! ### Straight starts -/

/-- The rise of the mean height up to the time `t` on the whole line, for the start `line u`. -/
noncomputable def lineMean (K t u : ℝ) : ℝ :=
  lineHeight K t 0 (line u)

/-- For a straight start the height is raised alike at all places. -/
theorem lineHeight_line (hu : 0 ≤ u) (huK : u ≤ K) (ht : 0 ≤ t) (z : ℤ) :
    lineHeight K t z (line u) = u * (z : ℝ) + lineMean K t u := by
  have hA := admissible_line hu huK
  have hK : 0 ≤ K := hu.trans huK
  have h1 := lineHeight_shift hA hK ht 0 z
  have h2 : (fun x : ℤ ↦ line u (x + z)) = fun x : ℤ ↦ line u x + u * (z : ℝ) := by
    funext x
    unfold line
    push_cast
    ring
  rw [zero_add, h2, lineHeight_add_const hA hK ht] at h1
  unfold lineMean
  rw [h1, add_comm]

theorem lineMean_mem (hu : 0 ≤ u) (huK : u ≤ K) (ht : 0 ≤ t) :
    0 ≤ lineMean K t u ∧ lineMean K t u ≤ t := by
  have h1 := lineHeight_mem (admissible_line hu huK) (hu.trans huK) ht 0
  have h2 : line u 0 = 0 := by
    unfold line
    rw [Int.cast_zero, mul_zero]
  rw [h2, zero_add] at h1
  exact h1

/-- The rise of the mean height on the line grows with the time, at most at speed one. -/
theorem lineMean_time (hu : 0 ≤ u) (huK : u ≤ K) {t' : ℝ} (ht : 0 ≤ t) (htt : t ≤ t') :
    lineMean K t u ≤ lineMean K t' u ∧ lineMean K t' u ≤ lineMean K t u + (t' - t) :=
  lineHeight_time (admissible_line hu huK) (hu.trans huK) 0 ht htt

theorem meanHeight_line_le (hu : 0 ≤ u) (huK : u ≤ K) (ht : 0 ≤ t) (s : Finset ℤ) (z : ℤ) :
    meanHeight K s t z (line u) ≤ u * (z : ℝ) + lineMean K t u := by
  rw [← lineHeight_line hu huK ht z]
  exact meanHeight_le_lineHeight (admissible_line hu huK) (hu.trans huK) ht s z

/-- **For a straight start the rise of the mean height in the boxes converges, and the limit is the
same at every place.** -/
theorem tendsto_line (hu : 0 ≤ u) (huK : u ≤ K) (ht : 0 ≤ t) (z : ℤ) :
    Tendsto (fun n : ℕ ↦ meanHeight K (wide n) t z (line u)) atTop
      (𝓝 (u * (z : ℝ) + lineMean K t u)) := by
  rw [← lineHeight_line hu huK ht z]
  exact tendsto_lineHeight (admissible_line hu huK) (hu.trans huK) ht z

/-- In the box `s` the mean heights are at most one too low, for all times up to `T` and all places
up to `Z`.  They are never too high (`meanHeight_line_le`). -/
def Good (K : ℝ) (s : Finset ℤ) (T : ℝ) (Z : ℕ) (u : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : ℤ, |z| ≤ Z →
    u * (z : ℝ) + lineMean K t u - 1 ≤ meanHeight K s t z (line u)

/-- **Large boxes are good.**  Between two times that are multiples of one half no mean grows by
more than one half, so finitely many times are enough. -/
theorem eventually_good (hu : 0 ≤ u) (huK : u ≤ K) (T : ℝ) (Z : ℕ) :
    ∀ᶠ n : ℕ in atTop, Good K (wide n) T Z u := by
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Set.Iic ⌊2 * T⌋₊, ∀ z ∈ Set.Icc (-(Z : ℤ)) Z,
      u * (z : ℝ) + lineMean K ((k : ℝ) / 2) u - 1 / 2 <
        meanHeight K (wide n) ((k : ℝ) / 2) z (line u) := by
    refine (eventually_all_finite (Set.finite_Iic _)).2 fun k _ ↦
      (eventually_all_finite (Set.finite_Icc _ _)).2 fun z _ ↦ ?_
    have h2 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
    exact (tendsto_order.1 (tendsto_line hu huK h2 z)).1 _ (by linarith)
  filter_upwards [h1] with n hn
  intro t ht z hz
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊2 * t⌋₊ := ⟨_, rfl⟩
  have h2 : (k : ℝ) ≤ 2 * t := by
    rw [hk]
    exact Nat.floor_le (by linarith [ht.1])
  have h3 : 2 * t < (k : ℝ) + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one _
  have h4 : k ≤ ⌊2 * T⌋₊ := by
    rw [hk]
    exact Nat.floor_mono (by linarith [ht.2])
  have h5 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have h6 : (k : ℝ) / 2 ≤ t := by linarith
  have h7 := hn k (Set.mem_Iic.2 h4) z (Set.mem_Icc.2 (abs_le.1 hz))
  have h8 := (meanHeight_time (admissible_line hu huK) (hu.trans huK) (wide n) z h5 h6).1
  have h9 := (lineMean_time hu huK h5 h6).2
  linarith

end KExclusionFlux.KExclusion
