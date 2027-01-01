/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Compare.BoxFlow
public import FiniteRangeExclusion.Growth.Compare.Flips
public import FiniteRangeExclusion.Growth.Words.Front

/-!
# The measure of the box on a block of inner sites

A block of inner sites is an interval `l + 1, ..., l + n` that contains no end of the box
(`Inside`).  The weight of a front depends on its surroundings of the block only, and at most
`2 ^ n` fronts have given surroundings: the measure is uniform on the block.  The clocks outside the
block let it grow at most at the rate `2`.  This is `blockMeasure_box`.  In a window of `m` sites
there are at most `m * 2 ^ m` flips with given surroundings, and a site lies in at most `m` windows
(`fewFlips_box`).
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped ENNReal

namespace FiniteRangeExclusion.Growth.Compare

variable {N m : ℕ}

/-- The blocks of inner sites: intervals that contain no end of the box. -/
def Inside (N : ℕ) (B : Finset (Site N)) : Prop :=
  ∃ (l : ℤ) (n : ℕ), 0 < n ∧ -(N : ℤ) ≤ l ∧ l + n < N ∧ B = sites N l (l + n)

/-- The windows of the box. -/
noncomputable abbrev wins (N m : ℕ) (x : Place N m) : Finset (Site N) :=
  sites N x.1 (x.1 + m)

theorem card_sites {l : ℤ} {n : ℕ} (hl : -(N : ℤ) ≤ l) (hr : l + n ≤ N) :
    (sites N l (l + n)).card = n := by
  have e : (sites N l (l + n)).image Subtype.val = Finset.Ioc l (l + n) := by
    ext z
    rw [Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact mem_sites.1 hv
    · intro hz
      exact ⟨⟨z, Finset.mem_Icc.2 (by omega)⟩, mem_sites.2 hz, rfl⟩
  have h1 := Finset.card_image_of_injective (sites N l (l + n)) Subtype.val_injective
  rw [e, Int.card_Ioc] at h1
  omega

/-! ### Fronts with the same surroundings -/

/-- Fronts that agree at the sites of the box outside the block agree everywhere outside. -/
theorem AgreeOff.out {l : ℤ} {n : ℕ} {h g : TidyFront N}
    (e : AgreeOff height (sites N l (l + n)) h g) (hl : -(N : ℤ) ≤ l) (hr : l + n < N) (z : ℤ)
    (hz : ¬ (l < z ∧ z ≤ l + n)) : h.1 z = g.1 z := by
  have key : ∀ y : ℤ, -(N : ℤ) ≤ y → y ≤ N → ¬ (l < y ∧ y ≤ l + n) → h.1 y = g.1 y :=
    fun y h1 h2 h3 ↦ e ⟨y, Finset.mem_Icc.2 ⟨h1, h2⟩⟩ fun h4 ↦ h3 (mem_sites.1 h4)
  obtain ⟨h1, h2⟩ := Front.tidy_iff.1 h.2
  obtain ⟨g1, g2⟩ := Front.tidy_iff.1 g.2
  by_cases h3 : z ≤ -(N : ℤ)
  · rw [h1 z h3, g1 z h3, key (-(N : ℤ)) le_rfl (by omega) (by omega)]
  · by_cases h4 : (N : ℤ) ≤ z
    · rw [h2 z h4, g2 z h4, key N (by omega) le_rfl (by omega)]
    · exact key z (by omega) (by omega) hz

theorem mass_eq {l : ℤ} {n : ℕ} (hl : -(N : ℤ) ≤ l) (hr : l + n < N) (a b : ℝ)
    {h g : TidyFront N} (e : AgreeOff height (sites N l (l + n)) h g) :
    mass a b h = mass a b g := by
  unfold mass
  congr 1
  exact Front.boxWeight_congr (fun x hx ↦ e.out hl hr x (by omega))
    fun x hx ↦ e.out hl hr x (by omega)

open Classical in
/-- At most `2 ^ n` fronts have given surroundings. -/
theorem tsum_agree_le {l : ℤ} {n : ℕ} (hl : -(N : ℤ) ≤ l) (hr : l + n < N) (g : TidyFront N) :
    ∑' h : TidyFront N, (if AgreeOff height (sites N l (l + n)) h g then (1 : ℝ≥0∞) else 0) ≤
      2 ^ n := by
  obtain ⟨S, hS⟩ : ∃ S : Finset (TidyFront N),
      S = (Front.sameOff (Words.window l n) g.1).subtype (Tidy N) := ⟨_, rfl⟩
  have h1 : ∀ h : TidyFront N, h ∉ S →
      (if AgreeOff height (sites N l (l + n)) h g then (1 : ℝ≥0∞) else 0) = 0 := by
    intro h hh
    refine if_neg fun e ↦ hh ?_
    rw [hS, Finset.mem_subtype, Front.mem_sameOff]
    exact fun y hy ↦ e.out hl hr y fun h2 ↦ hy (Words.mem_window_int.2 h2)
  have h2 : S.card ≤ 2 ^ n := by
    rw [hS, Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans (Front.card_sameOff_window_le l n g.1)
  calc ∑' h : TidyFront N, (if AgreeOff height (sites N l (l + n)) h g then (1 : ℝ≥0∞) else 0)
      = ∑ h ∈ S, (if AgreeOff height (sites N l (l + n)) h g then (1 : ℝ≥0∞) else 0) :=
        tsum_eq_sum fun h hh ↦ h1 h hh
    _ ≤ ∑ _h ∈ S, (1 : ℝ≥0∞) := Finset.sum_le_sum fun h _ ↦ by
        split_ifs
        · exact le_rfl
        · exact zero_le_one
    _ = (S.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 ^ n := by exact_mod_cast h2

open Classical in
theorem tsum_agree_le' {l : ℤ} {n : ℕ} (hl : -(N : ℤ) ≤ l) (hr : l + n < N) (g : TidyFront N) :
    ∑' h : TidyFront N, (if AgreeOff height (sites N l (l + n)) g h then (1 : ℝ≥0∞) else 0) ≤
      2 ^ n :=
  (tsum_congr fun _ ↦ if_congr ⟨AgreeOff.symm, AgreeOff.symm⟩ rfl rfl).trans_le
    (tsum_agree_le hl hr g)

/-! ### The clocks outside a block -/

/-- The clocks that act neither in the block nor next to it. -/
theorem outer_iff (hN : 0 < N) (hm : 0 < m) {l : ℤ} {n : ℕ} (hn : 0 < n) (hl : -(N : ℤ) ≤ l)
    (hr : l + n < N) (i : BoxClock N m) :
    Outer (Near (N := N)) (support N m) (sites N l (l + n)) i ↔
      (reachOf N m i).2 < l ∨ l + n + 1 ≤ (reachOf N m i).1 := by
  obtain ⟨b1, b2, b3, -⟩ := reachOf_bounds hN hm i
  constructor
  · intro h
    by_contra hc
    -- a site of the clock that lies in the block or next to it
    obtain ⟨z, h1, h2, h3, h4⟩ : ∃ z : ℤ, l ≤ z ∧ z ≤ l + n + 1 ∧
        (reachOf N m i).1 < z ∧ z ≤ (reachOf N m i).2 := by
      by_cases h1 : l ≤ (reachOf N m i).1
      · exact ⟨(reachOf N m i).1 + 1, by omega, by omega, by omega, by omega⟩
      · exact ⟨l, le_rfl, by omega, by omega, by omega⟩
    obtain ⟨h5, h6⟩ := h ⟨z, Finset.mem_Icc.2 (by omega)⟩ (mem_support.2 ⟨h3, h4⟩)
    have h7 : ¬ (l < z ∧ z ≤ l + n) := fun h8 ↦ h5 (mem_sites.2 h8)
    by_cases h8 : z = l
    · exact h6 ⟨l + 1, Finset.mem_Icc.2 (by omega)⟩
        (mem_sites.2 (show l < l + 1 ∧ l + 1 ≤ l + n by omega))
        (Or.inr (show z = l + 1 - 1 by omega))
    · exact h6 ⟨l + n, Finset.mem_Icc.2 (by omega)⟩
        (mem_sites.2 (show l < l + n ∧ l + n ≤ l + n by omega))
        (Or.inl (show z = l + n + 1 by omega))
  · intro h y hy
    have h1 := mem_support.1 hy
    refine ⟨fun h2 ↦ ?_, fun x hx h2 ↦ ?_⟩
    · have h3 := mem_sites.1 h2
      omega
    · have h3 := mem_sites.1 hx
      unfold Near at h2
      omega

open Classical in
/-- **The measure of the box on a block of inner sites.** -/
theorem blockMeasure_box (hN : 0 < N) (hm : 0 < m) (a b : ℝ) {p q k : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hk : 0 ≤ k) (hpq : |p - q| ≤ 1) :
    BlockMeasure (Near (N := N)) height (tidyRule N m hN a b p q k) (support N m) (Inside N)
      (mass a b) (fun n ↦ 2 ^ n) 2 where
  uniform := by
    rintro B ⟨l, n, _, hl, hr, rfl⟩ φ
    rw [card_sites hl hr.le]
    calc ∑' h, mass a b h * ∑' g, (if AgreeOff height (sites N l (l + n)) h g then φ g else 0)
        = ∑' h, ∑' g, mass a b g * φ g *
            (if AgreeOff height (sites N l (l + n)) h g then 1 else 0) := by
          refine tsum_congr fun h ↦ ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun g ↦ ?_
          by_cases e : AgreeOff height (sites N l (l + n)) h g
          · rw [if_pos e, if_pos e, mul_one, mass_eq hl hr a b e]
          · rw [if_neg e, if_neg e, mul_zero, mul_zero]
      _ = ∑' g, mass a b g * φ g *
            ∑' h, (if AgreeOff height (sites N l (l + n)) h g then 1 else 0) := by
          rw [ENNReal.tsum_comm]
          exact tsum_congr fun _ ↦ ENNReal.tsum_mul_left
      _ ≤ ∑' g, mass a b g * φ g * 2 ^ n :=
          ENNReal.tsum_le_tsum fun g ↦ mul_le_mul' le_rfl (tsum_agree_le hl hr g)
      _ = 2 ^ n * ∑' g, mass a b g * φ g := by rw [ENNReal.tsum_mul_right, mul_comm]
  growth := by
    rintro B ⟨l, n, hn, hl, hr, rfl⟩ φ
    have hiff := outer_iff (m := m) hN hm hn hl hr
    have h1 := inflow hN a b k hp hq (Outer (Near (N := N)) (support N m) (sites N l (l + n)))
      (fun _ _ _ h ↦ (hiff _).2 ((hiff _).1 h)) φ
    have h2 := sum_into_le (m := m) (a := a) (b := b) (k := k) hpq hl
      (show l + n + 1 ≤ (N : ℤ) by omega)
      (Outer (Near (N := N)) (support N m) (sites N l (l + n)))
      (fun y ↦ (hiff (Sum.inl (Sum.inl y))).trans (by
        change y.1 < l ∨ l + n + 1 ≤ y.1 - 1 ↔ _
        omega))
      (fun y ↦ (hiff (Sum.inl (Sum.inr y))).trans (by
        change y.1 < l ∨ l + n + 1 ≤ y.1 - 1 ↔ _
        omega))
      (fun s ↦ (hiff (Sum.inr (Sum.inl (Sum.inl s)))).trans (by
        change -(N : ℤ) < l ∨ l + n + 1 ≤ -(N : ℤ) - 1 ↔ _
        omega))
      (fun s ↦ (hiff (Sum.inr (Sum.inl (Sum.inr s)))).trans (by
        change (N : ℤ) < l ∨ l + n + 1 ≤ (N : ℤ) - 1 ↔ _
        omega)) (by omega)
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i, (if Outer (Near (N := N)) (support N m)
        (sites N l (l + n)) i then (tidyRule N m hN a b p q k).rate i else 0) := ⟨_, rfl⟩
    have h3 : ∀ g : TidyFront N, ∑ i, (if Outer (Near (N := N)) (support N m)
        (sites N l (l + n)) i then ENNReal.ofReal (into a b p q k i g) else 0) ≤
        ENNReal.ofReal (S + 2) := by
      intro g
      have e : ∑ i, (if Outer (Near (N := N)) (support N m) (sites N l (l + n)) i then
          ENNReal.ofReal (into a b p q k i g) else 0) =
          ENNReal.ofReal (∑ i, if Outer (Near (N := N)) (support N m) (sites N l (l + n)) i then
            into a b p q k i g else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · rfl
          · exact ENNReal.ofReal_zero.symm
        · intro i _
          split_ifs
          · exact into_nonneg hp hq hk i g
          · exact le_rfl
      rw [e, hS]
      exact ENNReal.ofReal_le_ofReal (h2 g)
    rw [← hS]
    calc _ = _ := h1
      _ ≤ ∑' g, mass a b g * (ENNReal.ofReal (S + 2) * φ g) :=
          ENNReal.tsum_le_tsum fun g ↦ mul_le_mul' le_rfl (mul_le_mul' (h3 g) le_rfl)
      _ = ENNReal.ofReal (S + 2) * ∑' g, mass a b g * φ g := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun _ ↦ mul_left_comm _ _ _

/-! ### Flips in a window -/

section Count

variable {V Ω : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} {ht : Ω → V → ℤ}

omit [Fintype V] in
/-- A flip is given by its site and its lower height function. -/
theorem flip_injective (hh : IsHeights adj ht) :
    Function.Injective fun e : Flip ht ↦ (e.site, e.lo) := by
  intro e e' h
  have h1 : e.site = e'.site := congrArg Prod.fst h
  have h2 : e.lo = e'.lo := congrArg Prod.snd h
  exact Flip.ext h1 h2 (hh.inj (by rw [e.raise, e'.raise, h1, h2]))

open Classical in
theorem winSum_one_le (hh : IsHeights adj ht) (W : Finset V) (h : Ω) :
    winSum ht W h (fun _ ↦ 1) ≤ ∑ _y ∈ W, ∑' g, if AgreeOff ht W h g then (1 : ℝ≥0∞) else 0 := by
  calc winSum ht W h (fun _ ↦ 1)
      ≤ ∑' p : V × Ω, (if p.1 ∈ W ∧ AgreeOff ht W h p.2 then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective (flip_injective hh)
          fun p : V × Ω ↦ if p.1 ∈ W ∧ AgreeOff ht W h p.2 then (1 : ℝ≥0∞) else 0
    _ = ∑' (y : V) (g : Ω), (if y ∈ W ∧ AgreeOff ht W h g then (1 : ℝ≥0∞) else 0) :=
        ENNReal.tsum_prod (f := fun y g ↦ if y ∈ W ∧ AgreeOff ht W h g then (1 : ℝ≥0∞) else 0)
    _ = ∑ y ∈ W, ∑' g, (if y ∈ W ∧ AgreeOff ht W h g then (1 : ℝ≥0∞) else 0) := by
        rw [tsum_fintype]
        refine (Finset.sum_subset (Finset.subset_univ W) fun y _ hy ↦ ?_).symm
        exact ENNReal.tsum_eq_zero.2 fun _ ↦ if_neg fun h1 ↦ hy h1.1
    _ = ∑ _y ∈ W, ∑' g, (if AgreeOff ht W h g then (1 : ℝ≥0∞) else 0) :=
        Finset.sum_congr rfl fun _ hy ↦ tsum_congr fun _ ↦ if_congr (and_iff_right hy) rfl rfl

end Count

open Classical in
/-- **There are few flips in a window**, and each site lies in few windows. -/
theorem fewFlips_box (hN : 0 < N) (a b : ℝ) :
    FewFlips height (wins N m) (mass a b) (m * 2 ^ m) (m * 2 ^ m) where
  count x h := by
    have hx := place_bounds hN x
    refine (winSum_one_le (isHeights_box hN) _ h).trans ?_
    calc ∑ _y ∈ wins N m x, ∑' g, (if AgreeOff height (wins N m x) h g then (1 : ℝ≥0∞) else 0)
        ≤ ∑ _y ∈ wins N m x, 2 ^ m :=
          Finset.sum_le_sum fun _ _ ↦ tsum_agree_le' (by omega) (by omega) h
      _ = ((m * 2 ^ m : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, card_sites (l := x.1) (n := m) (by omega) (by omega), nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  classes e := by
    have h1 : ∀ x : Place N m,
        ∑' h, (if AgreeOff height (wins N m x) h e.lo then mass a b h else 0) ≤
          2 ^ m * mass a b e.lo := by
      intro x
      have hx := place_bounds hN x
      calc ∑' h, (if AgreeOff height (wins N m x) h e.lo then mass a b h else 0)
          = ∑' h, mass a b e.lo * (if AgreeOff height (wins N m x) h e.lo then 1 else 0) := by
            refine tsum_congr fun h ↦ ?_
            by_cases h2 : AgreeOff height (wins N m x) h e.lo
            · rw [if_pos h2, if_pos h2, mul_one]
              exact mass_eq (by omega) (by omega) a b h2
            · rw [if_neg h2, if_neg h2, mul_zero]
        _ = mass a b e.lo * ∑' h, (if AgreeOff height (wins N m x) h e.lo then 1 else 0) :=
            ENNReal.tsum_mul_left
        _ ≤ mass a b e.lo * 2 ^ m :=
            mul_le_mul' le_rfl (tsum_agree_le (by omega) (by omega) e.lo)
        _ = 2 ^ m * mass a b e.lo := mul_comm _ _
    have h2 : (Finset.univ.filter fun x : Place N m ↦ e.site ∈ wins N m x).card ≤ m := by
      refine (Finset.card_le_card_of_injOn (t := Finset.Ico (e.site.1 - m) e.site.1) Subtype.val
        (fun x hx ↦ ?_) Subtype.val_injective.injOn).trans ?_
      · have h3 := mem_sites.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
        exact Finset.mem_coe.2 (Finset.mem_Ico.2 (by omega))
      · rw [Int.card_Ico]
        omega
    calc (∑ x, if e.site ∈ wins N m x then
          ∑' h, (if AgreeOff height (wins N m x) h e.lo then mass a b h else 0) else 0)
        ≤ ∑ x : Place N m, (if e.site ∈ wins N m x then 2 ^ m * mass a b e.lo else 0) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs
          · exact h1 x
          · exact le_rfl
      _ = (Finset.univ.filter fun x : Place N m ↦ e.site ∈ wins N m x).card *
            (2 ^ m * mass a b e.lo) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (2 ^ m * mass a b e.lo) := mul_le_mul' (by exact_mod_cast h2) le_rfl
      _ = ((m * 2 ^ m : ℕ) : ℝ≥0∞) * mass a b e.lo := by
          push_cast
          ring

end FiniteRangeExclusion.Growth.Compare
