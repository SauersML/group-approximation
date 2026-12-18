/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Defs
public import KExclusionFlux.KExclusion.Price.Thin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp

/-!
# Few channels hold all cheap ways

Cut the time into blocks of length `k = M * e`.  A *channel* is a narrow region of clocks: in most
of the blocks it contains only the places at a distance of at most `3 * e` from a line, and in the
other blocks it contains all places.  The lines begin and end at multiples of `e`.

`exists_good_channel`: let `M` be given.  There are numbers `s` and `J` such that for every time
`n = M * e * s ^ J * (2 * N)` one can choose one of the `J` lengths `M * e * s ^ i` for `1 ≤ i ≤ J`
and one channel with blocks of this length, where half of the blocks are narrow, such that

`P (price < S) ≤ J * codes M C ^ (number of blocks) * P (price inside the channel < S)`.

*Proof.*  Follow a cheap way.  It makes few steps, so by `exists_thin_scales` there is a length for
which at least half of the blocks are not stray ones, and there the way keeps close to its chords
(`exists_track`, `mem_channel`).  Round the ends of the chords to multiples of `e`.  The number of
channels that one gets like this is at most exponential in the number of blocks (`card_codes_le`).
So one of them has at least the right share of the probability.
-/

@[expose] public section

set_option autoImplicit false

open Finset (range)
open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading)

variable {a b c : ℝ}

/-! ### Where a cheap way is -/

theorem mul_abs_le_toll (hca : c ≤ a) (hcb : c ≤ b) (x y : ℤ) :
    c * |(y : ℝ) - x| ≤ toll a b x y := by
  rcases le_total (x : ℝ) y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (mul_le_mul_of_nonneg_right hca (sub_nonneg.2 h)).trans (le_max_left _ _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact (mul_le_mul_of_nonneg_right hcb (sub_nonneg.2 h)).trans (le_max_right _ _)

theorem toll_le_sum_of_place (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∀ (p : Fin (k + 1) → ℤ) (j : Fin (k + 1)),
      toll a b (p 0) (p j) ≤ ∑ i : Fin k, toll a b (p i.castSucc) (p i.succ) := by
  induction k with
  | zero =>
    intro p j
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
    rw [hj, toll_self]
    exact Finset.sum_nonneg fun _ _ ↦ toll_nonneg ha hb _ _
  | succ k ih =>
    intro p j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · rw [Fin.sum_univ_castSucc]
      exact (ih (fun i ↦ p i.castSucc) i).trans (le_add_of_nonneg_right (toll_nonneg ha hb _ _))
    · exact toll_le_sum a b (k + 1) p

/-- A way pays at least for the steps to each of its places. -/
theorem toll_place_le_wayPrice (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℤ → Reading) (x y : ℤ) (w : Way)
    (j : Fin (w.1 + 1)) : toll a b x (w.2 j) ≤ wayPrice a b r x y w := by
  have h1 := toll_le_sum_of_place ha hb w.1 w.2 j
  have h2 := toll_triangle a b x (w.2 0) (w.2 j)
  have h3 := toll_nonneg ha hb (w.2 (Fin.last w.1)) y
  have h4 : (0 : ℝ) ≤ ∑ j : Fin (w.1 + 1),
      (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold wayPrice
  linarith

theorem exists_way_of_unitCost_lt {A : Set ℤ} {r : ℤ → Reading} {x y : ℤ} {s : ℝ}
    (h : unitCost a b A r x y < ENNReal.ofReal s) :
    ∃ w : Way, (∀ j, w.2 j ∈ A) ∧ wayPrice a b r x y w < s := by
  obtain ⟨w, hw⟩ := iInf_lt_iff.1 h
  exact ⟨w.1, w.2, (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1⟩

theorem unitCost_lt_of_way (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Set ℤ} {r : ℤ → Reading} {x y : ℤ}
    {s : ℝ} {w : Way} (hw : ∀ j, w.2 j ∈ A) (h : wayPrice a b r x y w < s) :
    unitCost a b A r x y < ENNReal.ofReal s := by
  have h0 : 0 < s := ((toll_nonneg ha hb x y).trans (toll_le_wayPrice a b r x y w)).trans_lt h
  have h1 : unitCost a b A r x y ≤ ENNReal.ofReal (wayPrice a b r x y w) :=
    iInf_le_of_le ⟨w, hw⟩ le_rfl
  exact h1.trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h, h0⟩)

theorem exists_split_lt {p q : ℝ≥0∞} {s : ℝ} (h : p + q < ENNReal.ofReal s) :
    ∃ s₁ s₂ : ℝ, s₁ + s₂ = s ∧ 0 < s₁ ∧ 0 < s₂ ∧ p < ENNReal.ofReal s₁ ∧ q < ENNReal.ofReal s₂ := by
  have hpq : p + q ≠ ∞ := ne_top_of_lt h
  have hp1 : p ≠ ∞ := fun e ↦ hpq (by rw [e, top_add])
  have hq1 : q ≠ ∞ := fun e ↦ hpq (by rw [e, add_top])
  have hs : p.toReal + q.toReal < s := by
    rw [← ENNReal.toReal_add hp1 hq1]
    exact ENNReal.toReal_lt_of_lt_ofReal h
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (s - (p.toReal + q.toReal)) / 2 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  exact ⟨p.toReal + ε, q.toReal + ε, by linarith, by linarith, by linarith,
    (ENNReal.lt_ofReal_iff_toReal_lt hp1).2 (by linarith),
    (ENNReal.lt_ofReal_iff_toReal_lt hq1).2 (by linarith)⟩

/-- `f t` is the place at the time `t` of a way that costs less than `S`, and in the unit of time
number `t` the way never gets farther than `τ (t + 1) - τ t` from there. -/
def IsTrack (a b : ℝ) (ω : Blocks) (n : ℕ) (x y : ℤ) (S : ℝ) (f : ℕ → ℤ) (τ : ℕ → ℝ) : Prop :=
  (∀ t, |(f (t + 1) : ℝ) - f t| ≤ τ (t + 1) - τ t) ∧
    ∀ A : Set (ℤ × ℕ), (∀ t < n, ∀ i : ℤ, |(i : ℝ) - f t| ≤ τ (t + 1) - τ t → (i, t) ∈ A) →
      cost a b A ω 0 n x y < ENNReal.ofReal S

theorem exists_track (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks)
    (x : ℤ) (n : ℕ) : ∀ (y : ℤ) (s : ℝ), cost a b A ω 0 (n + 1) x y < ENNReal.ofReal s →
      ∃ (f : ℕ → ℤ) (τ : ℕ → ℝ), f 0 = x ∧ f (n + 1) = y ∧ τ 0 = 0 ∧ c * τ (n + 1) ≤ s ∧
        IsTrack a b ω (n + 1) x y s f τ := by
  have ha : 0 ≤ a := hc.le.trans hca
  have hb : 0 ≤ b := hc.le.trans hcb
  have hdiv : ∀ s : ℝ, c * (s / c) = s := fun s ↦ mul_div_cancel₀ s hc.ne'
  -- one unit of time
  have key : ∀ (r : ℤ → Reading) (x y : ℤ) (w : Way) (s : ℝ), wayPrice a b r x y w < s →
      |(y : ℝ) - x| ≤ s / c ∧ ∀ j, |(w.2 j : ℝ) - x| ≤ s / c := by
    intro r x y w s h
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [le_div_iff₀ hc, mul_comm]
      exact (mul_abs_le_toll hca hcb x y).trans ((toll_le_wayPrice a b r x y w).trans h.le)
    · rw [le_div_iff₀ hc, mul_comm]
      exact (mul_abs_le_toll hca hcb x (w.2 j)).trans
        ((toll_place_le_wayPrice ha hb r x y w j).trans h.le)
  induction n with
  | zero =>
    intro y s h
    rw [cost_succ, Nat.zero_add] at h
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 h
    obtain ⟨s₁, s₂, hs, -, -, h1, h2⟩ := exists_split_lt hz
    obtain ⟨w, -, hw1⟩ := exists_way_of_unitCost_lt h2
    rw [cost_zero] at h1
    have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    have h4 : wayPrice a b (fun i ↦ ω (i, 0)) x y w < s := by
      have h5 := toll_triangle a b x z (w.2 0)
      unfold wayPrice at hw1 ⊢
      linarith
    obtain ⟨h5, h6⟩ := key _ x y w s h4
    obtain ⟨f, hf0, hf1⟩ : ∃ f : ℕ → ℤ, f 0 = x ∧ ∀ t, f (t + 1) = y :=
      ⟨fun t ↦ if t = 0 then x else y, if_pos rfl, fun t ↦ if_neg (Nat.succ_ne_zero t)⟩
    obtain ⟨τ, hτ0, hτ1⟩ : ∃ τ : ℕ → ℝ, τ 0 = 0 ∧ ∀ t, τ (t + 1) = s / c :=
      ⟨fun t ↦ if t = 0 then 0 else s / c, if_pos rfl, fun t ↦ if_neg (Nat.succ_ne_zero t)⟩
    refine ⟨f, τ, hf0, hf1 0, hτ0, ?_, fun t ↦ ?_, fun A' hA' ↦ ?_⟩
    · rw [hτ1, hdiv]
    · cases t with
      | zero =>
        rw [hf1, hf0, hτ1, hτ0, sub_zero]
        exact h5
      | succ t => rw [hf1, hf1, hτ1, hτ1, sub_self, sub_self, abs_zero]
    · rw [cost_succ, Nat.zero_add]
      refine iInf_lt_iff.2 ⟨x, ?_⟩
      rw [cost_zero, toll_self, ENNReal.ofReal_zero, zero_add]
      refine unitCost_lt_of_way ha hb (fun j ↦ hA' 0 Nat.one_pos _ ?_) h4
      rw [hf0, hτ1, hτ0, sub_zero]
      exact h6 j
  | succ n ih =>
    intro y s h
    rw [cost_succ, Nat.zero_add] at h
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 h
    obtain ⟨s₁, s₂, hs, hs1, hs2, h1, h2⟩ := exists_split_lt hz
    obtain ⟨f, τ, hf0, hf1, hτ0, hτ1, hfτ, hA⟩ := ih z s₁ h1
    obtain ⟨w, -, hw1⟩ := exists_way_of_unitCost_lt h2
    obtain ⟨h3, h4⟩ := key _ z y w s₂ hw1
    obtain ⟨f', hf', hf''⟩ : ∃ f' : ℕ → ℤ, (∀ t ≤ n + 1, f' t = f t) ∧ ∀ t, n + 1 < t → f' t = y :=
      ⟨fun t ↦ if t ≤ n + 1 then f t else y, fun t ht ↦ if_pos ht,
        fun t ht ↦ if_neg (not_le.2 ht)⟩
    obtain ⟨τ', hτ', hτ''⟩ : ∃ τ' : ℕ → ℝ, (∀ t ≤ n + 1, τ' t = τ t) ∧
        ∀ t, n + 1 < t → τ' t = τ (n + 1) + s₂ / c :=
      ⟨fun t ↦ if t ≤ n + 1 then τ t else τ (n + 1) + s₂ / c, fun t ht ↦ if_pos ht,
        fun t ht ↦ if_neg (not_le.2 ht)⟩
    have e1 : f' (n + 1) = z := (hf' _ le_rfl).trans hf1
    have e2 : f' (n + 1 + 1) = y := hf'' _ (Nat.lt_succ_self _)
    have e3 : τ' (n + 1 + 1) - τ' (n + 1) = s₂ / c := by
      rw [hτ'' _ (Nat.lt_succ_self _), hτ' _ le_rfl, add_sub_cancel_left]
    refine ⟨f', τ', (hf' 0 (Nat.zero_le _)).trans hf0, e2, (hτ' 0 (Nat.zero_le _)).trans hτ0, ?_,
      fun t ↦ ?_, fun A' hA' ↦ ?_⟩
    · rw [hτ'' _ (Nat.lt_succ_self _), mul_add, hdiv, ← hs]
      exact add_le_add hτ1 le_rfl
    · rcases lt_trichotomy t (n + 1) with ht | ht | ht
      · rw [hf' t ht.le, hf' (t + 1) ht, hτ' t ht.le, hτ' (t + 1) ht]
        exact hfτ t
      · rw [ht, e1, e2, e3]
        exact h3
      · rw [hf'' t ht, hf'' (t + 1) (Nat.lt_succ_of_lt ht), hτ'' t ht,
          hτ'' (t + 1) (Nat.lt_succ_of_lt ht), sub_self, sub_self, abs_zero]
    · rw [cost_succ, Nat.zero_add]
      refine iInf_lt_iff.2 ⟨z, ?_⟩
      have h5 := hA A' fun t ht i hi ↦ hA' t (Nat.lt_succ_of_lt ht) i (by
        rw [hf' t ht.le, hτ' t ht.le, hτ' (t + 1) ht]
        exact hi)
      have h6 : unitCost a b {i | (i, n + 1) ∈ A'} (fun i ↦ ω (i, n + 1)) z y <
          ENNReal.ofReal s₂ :=
        unitCost_lt_of_way ha hb (fun j ↦ hA' (n + 1) (Nat.lt_succ_self _) _ (by
          rw [e1, e3]
          exact h4 j)) hw1
      rw [← hs, ENNReal.ofReal_add hs1.le hs2.le]
      exact ENNReal.add_lt_add h5 h6

/-! ### Channels -/

/-- A channel.  The time is cut into blocks of length `k`.  In the blocks in `L` it has all places.
In any other block number `j` it has the places at a distance of at most `3 * e` from the line from
`e * h j` to `e * h (j + 1)`. -/
def channel (e k : ℕ) (L : Finset ℕ) (h : ℕ → ℤ) : Set (ℤ × ℕ) :=
  {p | p.2 / k ∈ L ∨ |(p.1 : ℝ) - e * (h (p.2 / k) + ((p.2 % k : ℕ) : ℝ) / k *
    (h (p.2 / k + 1) - h (p.2 / k)))| ≤ 3 * e}

theorem mem_channel_iff {e k : ℕ} {L : Finset ℕ} {h : ℕ → ℤ} {j r : ℕ} (hr : r < k) (i : ℤ) :
    (i, k * j + r) ∈ channel e k L h ↔
      j ∈ L ∨ |(i : ℝ) - e * (h j + (r : ℝ) / k * (h (j + 1) - h j))| ≤ 3 * e := by
  have h1 : (k * j + r) / k = j := by
    rw [Nat.mul_add_div (Nat.zero_lt_of_lt hr), Nat.div_eq_of_lt hr, Nat.add_zero]
  have h2 : (k * j + r) % k = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  unfold channel
  rw [Set.mem_setOf_eq]
  simp only [h1, h2]

theorem channel_congr {e k m : ℕ} {L : Finset ℕ} {h h' : ℕ → ℤ} (hh : ∀ j ≤ m, h j = h' j) {t : ℕ}
    (ht : t < k * m) {i : ℤ} (hi : (i, t) ∈ channel e k L h) : (i, t) ∈ channel e k L h' := by
  have h1 : t / k < m := Nat.div_lt_of_lt_mul ht
  unfold channel at hi ⊢
  rw [Set.mem_setOf_eq] at hi ⊢
  rwa [← hh _ h1.le, ← hh _ h1]

/-- In the blocks that are not stray ones the way is close to its chords. -/
theorem mem_channel {f : ℕ → ℤ} {τ : ℕ → ℝ} {M e k : ℕ} (hM : 0 < M) (he : 0 < e) (hk : k = M * e)
    {L : Finset ℕ} {j r : ℕ} (hr : r < k) {i : ℤ}
    (hL : j ∉ L → ¬ Stray (fun t ↦ (f t : ℝ)) τ (1 / M) k j)
    (hi : |(i : ℝ) - f (k * j + r)| ≤ τ (k * j + r + 1) - τ (k * j + r)) :
    (i, k * j + r) ∈ channel e k L fun j ↦ ⌊(f (k * j) : ℝ) / e⌋ := by
  rw [mem_channel_iff hr]
  by_cases h1 : j ∈ L
  · exact Or.inl h1
  refine Or.inr ?_
  have h2 := hL h1
  have he' : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.zero_lt_of_lt hr)
  have e1 : 1 / (M : ℝ) * k = e := by
    rw [hk, Nat.cast_mul, one_div, inv_mul_cancel_left₀ hM']
  have h3 : |(f (k * j + r) : ℝ) - f (k * j) - r / k * (f (k * (j + 1)) - f (k * j))| ≤ e := by
    by_contra h
    refine h2 (Or.inl ⟨r, hr.le, ?_⟩)
    rw [e1]
    exact not_le.1 h
  have h4 : τ (k * j + r + 1) - τ (k * j + r) ≤ e := by
    by_contra h
    refine h2 (Or.inr ⟨r, hr, ?_⟩)
    rw [e1]
    exact not_le.1 h
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (f (k * j) : ℝ) / e := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (f (k * (j + 1)) : ℝ) / e := ⟨_, rfl⟩
  have hu' : (f (k * j) : ℝ) = e * u := by
    rw [hu, mul_div_cancel₀ _ he'.ne']
  have hv' : (f (k * (j + 1)) : ℝ) = e * v := by
    rw [hv, mul_div_cancel₀ _ he'.ne']
  rw [← hu, ← hv]
  rw [hu', hv'] at h3
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = r / k := ⟨_, rfl⟩
  rw [← hlam] at h3 ⊢
  have l0 : 0 ≤ lam := by
    rw [hlam]
    positivity
  have l1 : lam ≤ 1 := by
    rw [hlam, div_le_one hk']
    exact Nat.cast_le.2 hr.le
  have u0 := sub_nonneg.2 (Int.floor_le u)
  have u1 : u - ⌊u⌋ ≤ 1 := by linarith [Int.lt_floor_add_one u]
  have v0 := sub_nonneg.2 (Int.floor_le v)
  have v1 : v - ⌊v⌋ ≤ 1 := by linarith [Int.lt_floor_add_one v]
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - lam) * (u - ⌊u⌋) + lam * (v - ⌊v⌋) := ⟨_, rfl⟩
  have d0 : 0 ≤ e * d := by
    rw [hd]
    exact mul_nonneg he'.le (add_nonneg (mul_nonneg (sub_nonneg.2 l1) u0) (mul_nonneg l0 v0))
  have d1 : e * d ≤ e := by
    have h5 : d ≤ 1 := by
      have h6 := mul_le_mul_of_nonneg_left u1 (sub_nonneg.2 l1)
      have h7 := mul_le_mul_of_nonneg_left v1 l0
      rw [hd]
      linarith
    exact mul_le_of_le_one_right he'.le h5
  have key : (i : ℝ) - e * (⌊u⌋ + lam * (⌊v⌋ - ⌊u⌋)) = (i - f (k * j + r)) +
      (f (k * j + r) - e * u - lam * (e * v - e * u)) + e * d := by
    rw [hd]
    ring
  obtain ⟨i0, i1⟩ := abs_le.1 (hi.trans h4)
  obtain ⟨c0, c1⟩ := abs_le.1 h3
  rw [key, abs_le]
  constructor <;> linarith

/-! ### How many channels there are -/

theorem sum_ratio_pow_le (M D : ℕ) :
    ∑ z ∈ Finset.Icc (-(D : ℤ)) D, ((M : ℝ) / (M + 1)) ^ z.natAbs ≤ 2 * (M + 1) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = M / (M + 1) := ⟨_, rfl⟩
  have hM : (0 : ℝ) < M + 1 := by positivity
  have hq0 : 0 ≤ q := by
    rw [hq]
    positivity
  have hq1 : 1 - q = 1 / (M + 1) := by
    rw [hq, eq_div_iff hM.ne', sub_mul, div_mul_cancel₀ _ hM.ne']
    ring
  rw [← hq, Finset.sum_comp (fun i : ℕ ↦ q ^ i) Int.natAbs]
  have h1 : (Finset.Icc (-(D : ℤ)) D).image Int.natAbs ⊆ range (D + 1) := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 hz
    rw [Finset.mem_range]
    omega
  have h2 : ∀ i, ((Finset.Icc (-(D : ℤ)) D).filter fun z ↦ z.natAbs = i).card ≤ 2 := by
    intro i
    refine (Finset.card_le_card (t := {(i : ℤ), -(i : ℤ)}) fun z hz ↦ ?_).trans Finset.card_le_two
    have h3 := (Finset.mem_filter.1 hz).2
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc ∑ i ∈ (Finset.Icc (-(D : ℤ)) D).image Int.natAbs,
        ((Finset.Icc (-(D : ℤ)) D).filter fun z ↦ z.natAbs = i).card • q ^ i
      ≤ ∑ i ∈ (Finset.Icc (-(D : ℤ)) D).image Int.natAbs, 2 * q ^ i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2 i) (pow_nonneg hq0 i)
    _ ≤ ∑ i ∈ range (D + 1), 2 * q ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg h1 fun i _ _ ↦
          mul_nonneg zero_le_two (pow_nonneg hq0 i)
    _ = 2 * ∑ i ∈ range (D + 1), q ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (M + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have h3 := mul_neg_geom_sum q (D + 1)
        rw [hq1, div_mul_eq_mul_div, one_mul, div_eq_iff hM.ne'] at h3
        rw [h3]
        exact mul_le_of_le_one_left hM.le (sub_le_self _ (pow_nonneg hq0 _))

/-- The increments of the lines of a channel with `m` blocks. -/
noncomputable def codesOf (m B : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(B : ℤ)) B).filter fun d ↦
    ∑ j, (d j).natAbs ≤ B

theorem card_codes_le {M : ℕ} (hM : 0 < M) (m B : ℕ) :
    ((codesOf m B).card : ℝ) ≤ (2 * (M + 1)) ^ m * (1 + 1 / M) ^ B := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = M / (M + 1) := ⟨_, rfl⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hq0 : 0 < q := by
    rw [hq]
    positivity
  have hq1 : 1 + 1 / (M : ℝ) = q⁻¹ := by
    rw [hq, inv_div, add_div, div_self hM'.ne']
  have hq2 : 1 ≤ q⁻¹ := by
    rw [← hq1]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : ∀ d ∈ codesOf m B, (1 : ℝ) ≤ q⁻¹ ^ B * ∏ j, q ^ (d j).natAbs := by
    intro d hd
    have h2 := (Finset.mem_filter.1 hd).2
    have h3 : q⁻¹ ^ (∑ j, (d j).natAbs) * q ^ (∑ j, (d j).natAbs) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
    rw [Finset.prod_pow_eq_pow_sum, ← h3]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq2 h2) (pow_nonneg hq0.le _)
  calc ((codesOf m B).card : ℝ) = ∑ d ∈ codesOf m B, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ codesOf m B, q⁻¹ ^ B * ∏ j, q ^ (d j).natAbs := Finset.sum_le_sum h1
    _ ≤ ∑ d ∈ Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(B : ℤ)) B,
          q⁻¹ ^ B * ∏ j, q ^ (d j).natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ ↦
          mul_nonneg (pow_nonneg (zero_le_one.trans hq2) _)
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg hq0.le _)
    _ = q⁻¹ ^ B * ∏ _j : Fin m, ∑ z ∈ Finset.Icc (-(B : ℤ)) B, q ^ z.natAbs := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ q⁻¹ ^ B * (2 * (M + 1)) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hq2) _)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun z _ ↦ pow_nonneg hq0.le _) ?_ m
        rw [hq]
        exact sum_ratio_pow_le M B
    _ = (2 * (M + 1)) ^ m * (1 + 1 / M) ^ B := by
        rw [hq1, mul_comm]

/-- The places with the increments `d`. -/
def climb {m : ℕ} (d : Fin m → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ range j, if hi : i < m then d ⟨i, hi⟩ else 0

theorem climb_eq {m : ℕ} {h : ℕ → ℤ} (h0 : h 0 = 0) {j : ℕ} (hj : j ≤ m) :
    climb (fun i : Fin m ↦ h (i + 1) - h i) j = h j := by
  have h1 : ∀ i ∈ range j, (if hi : i < m then (fun i : Fin m ↦ h (i + 1) - h i) ⟨i, hi⟩ else 0) =
      h (i + 1) - h i := fun i hi ↦ dif_pos ((Finset.mem_range.1 hi).trans_le hj)
  unfold climb
  rw [Finset.sum_congr rfl h1, Finset.sum_range_sub, h0, sub_zero]

/-- **One channel holds a good share.**  Suppose that for all clocks in `E` there is a way from `0`
to `y` that costs less than `S`, makes at most `C * n` steps in the time `n = k * m` and has at most
`l` stray blocks.  Then one channel with `l` wide blocks has at least the right share. -/
theorem exists_channel {C M e k m l : ℕ} (hM : 0 < M) (he : 0 < e) (hk : k = M * e) (hl : l ≤ m)
    {y : ℤ} {S : ℝ} {E : Set Blocks} (hE : ∀ ω ∈ E, ∃ (f : ℕ → ℤ) (τ : ℕ → ℝ), f 0 = 0 ∧ τ 0 = 0 ∧
      τ (k * m) ≤ C * (k * m : ℕ) ∧ strayCount (fun t ↦ (f t : ℝ)) τ (1 / M) k m ≤ l ∧
        IsTrack a b ω (k * m) 0 y S f τ) :
    ∃ L ⊆ range m, L.card = l ∧ ∃ h : ℕ → ℤ, blockLaw.real E ≤
      2 ^ m * ((2 * (M + 1)) ^ m * (1 + 1 / M) ^ ((C * M + 1) * m)) *
        blockLaw.real {ω | cost a b (channel e k L h) ω 0 (k * m) 0 y < ENNReal.ofReal S} := by
  classical
  obtain ⟨B, hB⟩ : ∃ B, B = (C * M + 1) * m := ⟨_, rfl⟩
  have he' : (0 : ℝ) < e := Nat.cast_pos.2 he
  obtain ⟨I, hI⟩ : ∃ I : Finset (Finset ℕ × (Fin m → ℤ)),
      I = Finset.powersetCard l (range m) ×ˢ codesOf m B := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ × (Fin m → ℤ) → Set Blocks, F = fun p ↦
      {ω | cost a b (channel e k p.1 (climb p.2)) ω 0 (k * m) 0 y < ENNReal.ofReal S} := ⟨_, rfl⟩
  have hne : I.Nonempty := by
    rw [hI]
    refine Finset.Nonempty.product (Finset.powersetCard_nonempty.2 ?_) ⟨0, ?_⟩
    · rwa [Finset.card_range]
    · refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ ?_, ?_⟩
      · rw [Pi.zero_apply, Finset.mem_Icc]
        omega
      · simp only [Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero, Nat.zero_le]
  -- every cheap way lies in one of the channels
  have hcov : E ⊆ ⋃ p ∈ I, F p := by
    intro ω hω
    obtain ⟨f, τ, hf0, hτ0, hτ1, hst, hfτ, hA⟩ := hE ω hω
    obtain ⟨h, hh⟩ : ∃ h : ℕ → ℤ, h = fun j ↦ ⌊(f (k * j) : ℝ) / e⌋ := ⟨_, rfl⟩
    have h0 : h 0 = 0 := by
      rw [hh]
      change ⌊(f (k * 0) : ℝ) / e⌋ = 0
      rw [Nat.mul_zero, hf0, Int.cast_zero, zero_div, Int.floor_zero]
    obtain ⟨L, hL1, hL2, hL3⟩ := Finset.exists_subsuperset_card_eq
      (Finset.filter_subset (fun j ↦ Stray (fun t ↦ (f t : ℝ)) τ (1 / M) k j) (range m)) hst
      (by rwa [Finset.card_range])
    obtain ⟨d, hd⟩ : ∃ d : Fin m → ℤ, d = fun i : Fin m ↦ h ((i : ℕ) + 1) - h i := ⟨_, rfl⟩
    -- the lines of the channel don't climb much
    have hsum : ∑ j, (d j).natAbs ≤ B := by
      have h1 : ∀ j : ℕ, |((h (j + 1) - h j : ℤ) : ℝ)| ≤
          (τ (k * (j + 1)) - τ (k * j)) / e + 1 := by
        intro j
        have h2 : |(f (k * j + k) : ℝ) - f (k * j)| ≤ τ (k * j + k) - τ (k * j) :=
          abs_sub_le_steps (f := fun t ↦ (f t : ℝ)) hfτ (k * j) k
        obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (f (k * j) : ℝ) / e := ⟨_, rfl⟩
        obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (f (k * (j + 1)) : ℝ) / e := ⟨_, rfl⟩
        have h3 : |v - u| ≤ (τ (k * (j + 1)) - τ (k * j)) / e := by
          rw [hu, hv, ← sub_div, abs_div, abs_of_pos he', Nat.mul_add_one]
          exact div_le_div_of_nonneg_right h2 he'.le
        have h4 : ((h (j + 1) - h j : ℤ) : ℝ) = ⌊v⌋ - ⌊u⌋ := by
          rw [Int.cast_sub, hh, hu, hv]
        obtain ⟨h5, h6⟩ := abs_le.1 h3
        rw [h4, abs_le]
        constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u, Int.floor_le v,
          Int.lt_floor_add_one v]
      have h2 : ((∑ j, (d j).natAbs : ℕ) : ℝ) ≤ B := by
        have h3 : ((∑ j, (d j).natAbs : ℕ) : ℝ) =
            ∑ j ∈ range m, |((h (j + 1) - h j : ℤ) : ℝ)| := by
          rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range
            (fun j : ℕ ↦ |((h (j + 1) - h j : ℤ) : ℝ)|) m]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.cast_natAbs, Int.cast_abs, hd]
        have h4 : ∑ j ∈ range m, ((τ (k * (j + 1)) - τ (k * j)) / e + 1) = τ (k * m) / e + m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub (fun j ↦ τ (k * j)) m,
            Nat.mul_zero, hτ0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have h5 : τ (k * m) / e ≤ C * M * m := by
          rw [div_le_iff₀ he']
          refine hτ1.trans (le_of_eq ?_)
          rw [hk]
          push_cast
          ring
        rw [h3]
        refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
        rw [h4, hB]
        push_cast
        linarith
      exact Nat.cast_le.1 h2
    have hdm : d ∈ codesOf m B := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j ↦ ?_, hsum⟩
      have h1 : (d j).natAbs ≤ B :=
        (Finset.single_le_sum (f := fun j ↦ (d j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans hsum
      rw [Finset.mem_Icc]
      omega
    refine Set.mem_iUnion₂.2 ⟨(L, d), ?_, ?_⟩
    · rw [hI]
      exact Finset.mk_mem_product (Finset.mem_powersetCard.2 ⟨hL2, hL3⟩) hdm
    · rw [hF]
      refine hA _ fun t ht i hi ↦ ?_
      have h1 : t / k < m := Nat.div_lt_of_lt_mul ht
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h2 ↦ by
        rw [h2, Nat.zero_mul] at ht
        exact absurd ht (Nat.not_lt_zero t)
      refine channel_congr (h := h) (m := m) (fun j hj ↦ ?_) ht ?_
      · rw [hd]
        exact (climb_eq h0 hj).symm
      · have h2 : k * (t / k) + t % k = t := Nat.div_add_mod t k
        have h3 := mem_channel (f := f) (τ := τ) (L := L) (j := t / k) hM he hk (Nat.mod_lt t hk0)
          (i := i) (fun h4 h5 ↦ h4 (hL1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h5⟩)))
          (by
            rw [h2]
            exact hi)
        rw [h2, ← hh] at h3
        exact h3
  -- the largest share
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image I (fun p ↦ blockLaw.real (F p)) hne
  rw [hI] at hp
  obtain ⟨h1, -⟩ := Finset.mem_product.1 hp
  obtain ⟨h2, h3⟩ := Finset.mem_powersetCard.1 h1
  refine ⟨p.1, h2, h3, climb p.2, ?_⟩
  have h4 : blockLaw.real E ≤ I.card * blockLaw.real (F p) := by
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le I F).trans ?_)
    refine (Finset.sum_le_card_nsmul I _ _ hmax).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
  have h5 : (I.card : ℝ) ≤ 2 ^ m * ((2 * (M + 1)) ^ m * (1 + 1 / M) ^ B) := by
    rw [hI, Finset.card_product, Nat.cast_mul, Finset.card_powersetCard, Finset.card_range]
    refine mul_le_mul ?_ (card_codes_le hM m B) (Nat.cast_nonneg _) (by positivity)
    exact_mod_cast Nat.choose_le_two_pow m l
  rw [hB] at h5
  have h6 : F p = {ω | cost a b (channel e k p.1 (climb p.2)) ω 0 (k * m) 0 y <
      ENNReal.ofReal S} := by
    rw [hF]
  rw [← h6]
  exact h4.trans (mul_le_mul_of_nonneg_right h5 measureReal_nonneg)

/-! ### The right length of the blocks -/

/-- The number of channels is at most this number to the power of the number of blocks. -/
noncomputable def codes (M C : ℕ) : ℝ :=
  2 * (2 * (M + 1) * (1 + 1 / M) ^ (C * M + 1))

theorem codes_pow (M C m : ℕ) : codes M C ^ m =
    2 ^ m * ((2 * (M + 1)) ^ m * (1 + 1 / M) ^ ((C * M + 1) * m)) := by
  unfold codes
  rw [mul_pow, mul_pow, pow_mul]

theorem codes_pos (M C : ℕ) : 0 < codes M C := by
  unfold codes
  positivity

/-- **For one of `J` lengths, one channel with that length of blocks holds a good share of the
probability of cheap ways.**  Half of its blocks are narrow. -/
theorem exists_good_channel (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) {C M : ℕ} (hC : 0 < C)
    (hM : 0 < M) : ∃ s J : ℕ, 2 ≤ s ∧ 1 ≤ J ∧ ∀ e N : ℕ, 0 < e → 0 < N → ∀ (y : ℤ) (S : ℝ),
      S ≤ c * (C * (M * e * (s ^ J * (2 * N)) : ℕ)) →
      ∃ i < J, ∃ L ⊆ range (s ^ (J - 1 - i) * (2 * N)), L.card = s ^ (J - 1 - i) * N ∧
        ∃ h : ℕ → ℤ,
          blockLaw.real {ω | cost a b Set.univ ω 0 (M * e * (s ^ J * (2 * N))) 0 y <
            ENNReal.ofReal S} ≤ J * (codes M C ^ (s ^ (J - 1 - i) * (2 * N)) *
              blockLaw.real {ω | cost a b (channel (e * s ^ (i + 1)) (M * (e * s ^ (i + 1))) L h) ω
                0 (M * e * (s ^ J * (2 * N))) 0 y < ENNReal.ofReal S}) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨s, J, hs, hJ, hthin⟩ := exists_thin_scales (C := C) (ε := 1 / M) (ζ := 1 / 2)
    (Nat.cast_pos.2 hC) (by positivity) (by norm_num)
  have hs0 : 0 < s := by omega
  refine ⟨s, J, hs, hJ, fun e N he hN y S hS ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = M * e * (s ^ J * (2 * N)) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    positivity
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn0).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun i ↦ s ^ (J - 1 - i) * (2 * N) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ → ℕ, k = fun i ↦ M * (e * s ^ (i + 1)) := ⟨_, rfl⟩
  have hk1 : ∀ i, M * e * s ^ i * s = k i := fun i ↦ by
    rw [hk]
    change _ = M * (e * s ^ (i + 1))
    rw [pow_succ]
    ring
  have hkm : ∀ i < J, k i * m i = n := by
    intro i hi
    have e2 : s ^ J = s ^ i * s * s ^ (J - 1 - i) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [← hk1, hm, hn, e2]
    ring
  rw [← hn] at hS
  -- the ways with few stray blocks of one length
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set Blocks, E = fun i ↦ {ω | ∃ (f : ℕ → ℤ) (τ : ℕ → ℝ), f 0 = 0 ∧
      τ 0 = 0 ∧ τ (k i * m i) ≤ C * (k i * m i : ℕ) ∧
        strayCount (fun t ↦ (f t : ℝ)) τ (1 / M) (k i) (m i) ≤ s ^ (J - 1 - i) * N ∧
          IsTrack a b ω (k i * m i) 0 y S f τ} := ⟨_, rfl⟩
  have hcov : {ω | cost a b Set.univ ω 0 n 0 y < ENNReal.ofReal S} ⊆ ⋃ i ∈ range J, E i := by
    intro ω hω
    have hω' : cost a b Set.univ ω 0 n 0 y < ENNReal.ofReal S := hω
    rw [hn'] at hω'
    obtain ⟨f, τ, hf0, -, hτ0, hτ1, hfτ⟩ := exists_track hc hca hcb Set.univ ω 0 n' y S hω'
    rw [← hn'] at hτ1 hfτ
    have h1 : τ n ≤ C * n := le_of_mul_le_mul_left (hτ1.trans hS) hc
    have h2 := hthin (fun t ↦ (f t : ℝ)) τ (M * e) (2 * N) (Nat.mul_pos hM he) hfτ.1 (by
      rw [← hn, hτ0, sub_zero]
      exact h1)
    rw [← hn] at h2
    have h3 : ∑ _i ∈ range J, (1 / 2 * (n : ℝ)) = 1 / 2 * J * n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [← h3] at h2
    obtain ⟨i, hi, h4⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 hJ⟩ h2
    have hi' := Finset.mem_range.1 hi
    rw [hk1] at h4
    have h5 : (k i : ℝ) * strayCount (fun t ↦ (f t : ℝ)) τ (1 / M) (k i) (m i) ≤
        k i * (s ^ (J - 1 - i) * N : ℕ) := by
      have h6 : (1 / 2 * (n : ℝ)) = k i * (s ^ (J - 1 - i) * N : ℕ) := by
        rw [← hkm i hi', hm]
        push_cast
        ring
      rw [← h6, hm]
      exact h4
    have hki : (0 : ℝ) < k i := by
      rw [hk]
      exact Nat.cast_pos.2 (by positivity)
    refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rw [hE]
    refine ⟨f, τ, hf0, hτ0, ?_, Nat.cast_le.1 (le_of_mul_le_mul_left h5 hki), ?_⟩
    · rw [hkm i hi']
      exact h1
    · rw [hkm i hi']
      exact hfτ
  -- one length
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (range J) (fun i ↦ blockLaw.real (E i))
    ⟨0, Finset.mem_range.2 hJ⟩
  have h1 : blockLaw.real {ω | cost a b Set.univ ω 0 n 0 y < ENNReal.ofReal S} ≤
      J * blockLaw.real (E i) := by
    refine (measureReal_mono hcov (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ E).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ hmax).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  have hi' := Finset.mem_range.1 hi
  have h2 : s ^ (J - 1 - i) * N ≤ m i := by
    rw [hm]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N Nat.two_pos)
  obtain ⟨L, hL1, hL2, h, h3⟩ := exists_channel (a := a) (b := b) (C := C) (M := M)
    (e := e * s ^ (i + 1)) (k := k i) (m := m i) (l := s ^ (J - 1 - i) * N) (y := y) (S := S)
    (E := E i) hM (Nat.mul_pos he (pow_pos hs0 _)) (by rw [hk]) h2 (fun ω hω ↦ by
      rw [hE] at hω
      exact hω)
  rw [← codes_pow, hkm i hi'] at h3
  have e1 : m i = s ^ (J - 1 - i) * (2 * N) := by rw [hm]
  have e2 : k i = M * (e * s ^ (i + 1)) := by rw [hk]
  rw [e1] at h3 hL1
  rw [e2] at h3
  rw [← hn]
  exact ⟨i, hi', L, hL1, hL2, h, h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg J))⟩

end KExclusionFlux.KExclusion.Price
