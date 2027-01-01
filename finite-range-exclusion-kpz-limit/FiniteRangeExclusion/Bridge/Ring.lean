/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Bridge.Compare
public import FiniteRangeExclusion.Bridge.Chain
public import FiniteRangeExclusion.Growth.Window.Rules

/-!
# The process on a ring, seen on the line

A closed path `h` of length `2 m` is the periodic configuration `proj h`, with the flux `h 0 / 2`.
A jump on the ring is the periodic jump `perMove`, and near the middle the ring process agrees with
the box process on the line, up to an event of probability `C e^{-N/2}` (`measure_ring_ne`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal

namespace FiniteRangeExclusion.Bridge

variable {p : ℤ →₀ ℝ≥0} {m : ℕ}

/-- The representative in `[-m, m)` modulo `2 m`. -/
def rep (m : ℕ) (y : ℤ) : ℤ := (y + m) % (2 * m : ℕ) - m

theorem rep_of_mem {y : ℤ} (h1 : -(m : ℤ) ≤ y) (h2 : y < m) : rep m y = y := by
  unfold rep
  rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
  omega

theorem rep_cast (y : ℤ) : ((rep m y : ℤ) : ZMod (2 * m)) = (y : ZMod (2 * m)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  unfold rep
  have h := Int.mul_ediv_add_emod (y + m) ((2 * m : ℕ) : ℤ)
  exact ⟨(y + m) / ((2 * m : ℕ) : ℤ), by omega⟩

theorem rep_congr {y z : ℤ} (h : (y : ZMod (2 * m)) = (z : ZMod (2 * m))) : rep m y = rep m z := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  unfold rep
  rw [Int.add_emod, h, ← Int.add_emod]

/-- The configuration and the flux of a closed path. -/
def proj (h : RingHeight (2 * m)) : Config × ℤ :=
  (fun y => decide (Loops.Down h.1 (y : ZMod (2 * m))), h.1 0 / 2)

/-- The periodic jump from `x` to `x + v`. -/
noncomputable def perMove (m : ℕ) (x v : ℤ) (S : Config × ℤ) : Config × ℤ :=
  if S.1 x = true ∧ S.1 (x + v) = false then
    (fun y => if (y : ZMod (2 * m)) = (x : ZMod (2 * m)) ∨
        (y : ZMod (2 * m)) = ((x + v : ℤ) : ZMod (2 * m)) then !S.1 y else S.1 y,
      S.2 + gain S.1 {x, x + v})
  else S

theorem hop_other {N : ℕ} (i : ZMod N) (v : ℤ) (h : ZMod N → ℤ) {j : ZMod N} (h1 : j ≠ i)
    (h2 : j ≠ i + (v : ZMod N)) :
    Loops.hop i v h (j + 1) - Loops.hop i v h j = h (j + 1) - h j := by
  have a : (∃ k ∈ Finset.range v.toNat, j + 1 = i + 1 + (k : ZMod N)) ↔
      (∃ k ∈ Finset.range v.toNat, j = i + 1 + (k : ZMod N)) := by
    constructor
    · rintro ⟨k, hk, e⟩
      rw [Finset.mem_range] at hk
      have e' : j = i + (k : ZMod N) := by linear_combination e
      cases k with
      | zero => exact absurd (by simpa using e') h1
      | succ k =>
        refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
        rw [e']; push_cast; ring
    · rintro ⟨k, hk, e⟩
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_range.2 ?_, by rw [e]; push_cast; ring⟩
      by_contra hc
      have hv : ((k + 1 : ℕ) : ℤ) = v := by omega
      apply h2
      rw [e, ← hv]; push_cast; ring
  have b : (∃ k ∈ Finset.range (-v).toNat, j + 1 = i - (k : ZMod N)) ↔
      (∃ k ∈ Finset.range (-v).toNat, j = i - (k : ZMod N)) := by
    constructor
    · rintro ⟨k, hk, e⟩
      rw [Finset.mem_range] at hk
      refine ⟨k + 1, Finset.mem_range.2 ?_, by push_cast; linear_combination e⟩
      by_contra hc
      have hv : ((k + 1 : ℕ) : ℤ) = -v := by omega
      apply h2
      have hv' : (v : ZMod N) = -((k : ZMod N) + 1) := by
        have : v = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]; push_cast; ring
      rw [hv']; linear_combination e
    · rintro ⟨k, hk, e⟩
      rw [Finset.mem_range] at hk
      cases k with
      | zero => exact absurd (by simpa using e) h1
      | succ k =>
        refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
        rw [e]; push_cast; ring
  rw [Loops.hop_apply, Loops.hop_apply]
  simp only [a, b]
  ring

/-- **A jump on the ring is the periodic jump.** -/
theorem proj_jumpPath [NeZero (2 * m)] {r : ℕ} (hr : r < m) (hm : r + 1 < 2 * m) {x v : ℤ}
    (hx1 : -(m : ℤ) ≤ x) (hx2 : x < m) (hv : v.natAbs ≤ r) (h : RingHeight (2 * m)) :
    proj (jumpPath (x : ZMod (2 * m)) v h) = perMove m x v (proj h) := by
  have hcast : ((x + v : ℤ) : ZMod (2 * m)) = (x : ZMod (2 * m)) + (v : ZMod (2 * m)) :=
    Int.cast_add x v
  have hcond : ((proj h).1 x = true ∧ (proj h).1 (x + v) = false) ↔ Allowed (x : ZMod (2 * m)) v h := by
    simp only [proj, decide_eq_true_eq, decide_eq_false_iff_not, hcast, Allowed]
    rw [← h.2.not_up (↑x + ↑v), not_not]
  by_cases hA : Allowed (x : ZMod (2 * m)) v h
  swap
  · unfold perMove jumpPath
    rw [if_neg (fun c => hA (hcond.1 c)), dif_neg (fun c => hA c.1)]
  obtain ⟨hI, hD', hU', _⟩ := hop_back hm h.2 hv hA.1 hA.2
  unfold perMove
  rw [if_pos (hcond.2 hA), jumpPath_pos ⟨hA, hI⟩]
  have hS := hcond.2 hA
  refine Prod.ext (funext fun y => ?_) ?_
  · change decide (Loops.Down (Loops.hop (x : ZMod (2 * m)) v h.1) (y : ZMod (2 * m))) =
      if (y : ZMod (2 * m)) = (x : ZMod (2 * m)) ∨
          (y : ZMod (2 * m)) = ((x + v : ℤ) : ZMod (2 * m))
        then !(proj h).1 y else (proj h).1 y
    rw [hcast]
    by_cases h1 : (y : ZMod (2 * m)) = (x : ZMod (2 * m))
    · rw [if_pos (Or.inl h1), h1]
      have e : (proj h).1 y = true := by
        simp only [proj, decide_eq_true_eq, h1]
        exact hA.1
      rw [e]
      simpa only [Bool.not_true, decide_eq_false_iff_not] using (hI.not_up _).not_right.1
        (not_not.2 hU')
    by_cases h2 : (y : ZMod (2 * m)) = (x : ZMod (2 * m)) + (v : ZMod (2 * m))
    · rw [if_pos (Or.inr h2), h2]
      have e : (proj h).1 y = false := by
        simp only [proj, decide_eq_false_iff_not, h2]
        exact (h.2.not_up _).not_right.1 (not_not.2 hA.2)
      rw [e]
      simpa only [Bool.not_false, decide_eq_true_eq] using hD'
    · rw [if_neg (not_or.2 ⟨h1, h2⟩)]
      have e := hop_other (x : ZMod (2 * m)) v h.1 h1 h2
      change decide _ = decide _
      refine decide_eq_decide.2 ?_
      unfold Loops.Down
      omega
  · change Loops.hop (x : ZMod (2 * m)) v h.1 0 / 2 = h.1 0 / 2 + gain (proj h).1 {x, x + v}
    have hz : ∀ z : ℤ, -(2 * m : ℤ) < z → z < 2 * m → ((z : ZMod (2 * m)) = 0 ↔ z = 0) := by
      intro z z1 z2
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro hd
        exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
      · rintro rfl; exact dvd_zero _
    have a : (∃ k ∈ Finset.range v.toNat, (0 : ZMod (2 * m)) = (x : ZMod (2 * m)) + 1 + (k : ZMod (2 * m)))
        ↔ x < 0 ∧ 0 ≤ x + v := by
      have key : ∀ k : ℕ, k < v.toNat →
          ((0 : ZMod (2 * m)) = (x : ZMod (2 * m)) + 1 + (k : ZMod (2 * m)) ↔ x + 1 + k = 0) := by
        intro k hk
        rw [eq_comm, ← hz (x + 1 + k) (by omega) (by omega)]
        push_cast
        rfl
      constructor
      · rintro ⟨k, hk, e⟩
        rw [Finset.mem_range] at hk
        have := (key k hk).1 e
        omega
      · rintro ⟨c1, c2⟩
        have hk : (-x - 1).toNat < v.toNat := by omega
        exact ⟨_, Finset.mem_range.2 hk, (key _ hk).2 (by omega)⟩
    have b : (∃ k ∈ Finset.range (-v).toNat, (0 : ZMod (2 * m)) = (x : ZMod (2 * m)) - (k : ZMod (2 * m)))
        ↔ 0 ≤ x ∧ x + v < 0 := by
      have key : ∀ k : ℕ, k < (-v).toNat →
          ((0 : ZMod (2 * m)) = (x : ZMod (2 * m)) - (k : ZMod (2 * m)) ↔ x - k = 0) := by
        intro k hk
        rw [eq_comm, ← hz (x - k) (by omega) (by omega)]
        push_cast
        rfl
      constructor
      · rintro ⟨k, hk, e⟩
        rw [Finset.mem_range] at hk
        have := (key k hk).1 e
        omega
      · rintro ⟨c1, c2⟩
        have hk : x.toNat < (-v).toNat := by omega
        exact ⟨_, Finset.mem_range.2 hk, (key _ hk).2 (by omega)⟩
    have hne : x ≠ x + v := by
      intro e
      rw [← e] at hS
      rw [hS.1] at hS
      exact Bool.noConfusion hS.2
    have hg : gain (proj h).1 {x, x + v} =
        (if x < 0 ∧ 0 ≤ x + v then 1 else 0) - (if 0 ≤ x ∧ x + v < 0 then 1 else 0) := by
      unfold gain
      rw [Finset.sum_filter, Finset.sum_pair hne, hS.1, hS.2]
      by_cases c1 : 0 ≤ x <;> by_cases c2 : 0 ≤ x + v <;> simp [c1, c2, not_lt.2, not_le.1]
    rw [Loops.hop_apply, hg]
    simp only [a, b]
    split_ifs <;> omega

/-! ## The clocks of the ring -/

/-- The clocks of the ring of length `2 m`. -/
def loopSet (p : ℤ →₀ ℝ≥0) (m : ℕ) : Finset (ℤ × ℤ) := Finset.Ico (-(m : ℤ)) m ×ˢ p.support

theorem loopSet_card (hp : p.support.Nonempty) (hm : 0 < m) :
    (loopSet p m).card = (loopSet p m).card - 1 + 1 := by
  have : 0 < (loopSet p m).card :=
    Finset.card_pos.2 ((Finset.nonempty_Ico.2 (by omega)).product hp)
  omega

/-- A numbering of the clocks of the ring. -/
noncomputable def loopClock (hp : p.support.Nonempty) (hm : 0 < m) :
    Fin ((loopSet p m).card - 1 + 1) → ℤ × ℤ :=
  fun k => ((loopSet p m).equivFin.symm (Fin.cast (loopSet_card hp hm).symm k)).1

variable {n : ℕ} (c : Fin (n + 1) → ℤ × ℤ)

/-- `c` numbers the clocks of the ring of length `2 m`. -/
structure IsLoop (p : ℤ →₀ ℝ≥0) (m : ℕ) : Prop where
  injective : Function.Injective c
  mem : ∀ z : ℤ × ℤ, (∃ k, c k = z) ↔ (-(m : ℤ) ≤ z.1 ∧ z.1 < m) ∧ z.2 ∈ p.support

theorem isLoop (hp : p.support.Nonempty) (hm : 0 < m) : IsLoop (loopClock hp hm) p m := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · have := (loopSet p m).equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · have mem : z ∈ loopSet p m ↔ (-(m : ℤ) ≤ z.1 ∧ z.1 < m) ∧ z.2 ∈ p.support := by
      simp only [loopSet, Finset.mem_product, Finset.mem_Ico]
    rw [← mem]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((loopSet p m).equivFin.symm _).2
    · intro h
      refine ⟨Fin.cast (loopSet_card hp hm) ((loopSet p m).equivFin ⟨z, h⟩), ?_⟩
      simp [loopClock]

/-- The jumps on the ring. -/
noncomputable def ringMove (m : ℕ) (k : Fin (n + 1)) (h : RingHeight (2 * m)) :
    RingHeight (2 * m) :=
  jumpPath ((c k).1 : ZMod (2 * m)) (c k).2 h

theorem proj_runW [NeZero (2 * m)] (hc : IsLoop c p m) (hr : range p < m)
    (hm : range p + 1 < 2 * m) (a : Fin (n + 1) → ℝ) (l : List (Fin (n + 1)))
    (v : List unitInterval) (h : RingHeight (2 * m)) :
    proj (runW a (ringMove c m) l v h) =
      runW a (fun k => perMove m (c k).1 (c k).2) l v (proj h) := by
  induction l generalizing v h with
  | nil => rfl
  | cons k l ih =>
    cases v with
    | nil => rfl
    | cons u v =>
      simp only [runW]
      rw [ih]
      congr 1
      unfold step
      split
      · have hk := (hc.mem (c k)).1 ⟨k, rfl⟩
        exact proj_jumpPath hr hm hk.1.1 hk.1.2 (natAbs_le_range hk.2) h
      · rfl

/-! ## Comparison with the box process -/

/-- The sites, in the window, of a clock of the ring. -/
def loopSites (m : ℕ) (k : Fin (n + 1)) : Finset ℤ := {rep m (c k).1, rep m ((c k).1 + (c k).2)}

theorem summable_exp_half : Summable fun x : ℤ => Real.exp (-|(x : ℝ)| / 2) := by
  have h : Summable fun N : ℕ => Real.exp (-(N : ℝ) / 2) := by
    have e : ∀ N : ℕ, Real.exp (-(N : ℝ) / 2) = Real.exp (-1 / 2) ^ N := by
      intro N
      rw [← Real.exp_nat_mul]
      ring_nf
    simp only [e]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))
  refine Summable.of_nat_of_neg (h.congr fun N => ?_) (h.congr fun N => ?_)
  · simp
  · simp

/-- **The ring agrees with the box near the middle.** -/
theorem measure_ring_ne (hp : p.support.Nonempty) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m N n : ℕ) (c : Fin (n + 1) → ℤ × ℤ), IsLoop c p m →
      N + range p + 1 < m → L < m → range p < N → ∀ [NeZero (2 * m)] (h : RingHeight (2 * m)),
      h.1 0 = 0 →
      clockLaw ℤ {ω | ¬ AgreeOn L (runFinite (exclusion p) ω N t (proj h).1)
        (proj (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h (pick c ω)))}
        ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
  set r : ℝ := (range p : ℝ) with hr
  set L' : ℝ := max L r with hL'
  set K := damageRate p with hK
  set T : ℝ := ∑' x : ℤ, Real.exp (-|(x : ℝ)| / 2) with hT
  have T0 : 0 ≤ T := tsum_nonneg fun _ => (Real.exp_pos _).le
  set A : ℝ := 2 * Real.exp r * p.support.card * T with hA
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 < K := damageRate_pos p
  have hd : 0 ≤ (exclusion p).bound * t := mul_nonneg (bound_pos hp).le ht
  have hE : 0 ≤ Real.exp (K * ((exclusion p).bound * t)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK0.le hd))
  refine ⟨Real.exp L' * (A / K * (Real.exp (K * ((exclusion p).bound * t)) - 1)),
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg hA0 hK0.le) hE),
    fun m N n c hc hNm hLm hrN _ h h0 => ?_⟩
  have hclock : ∀ k, (-(m : ℤ) ≤ (c k).1 ∧ (c k).1 < m) ∧ (c k).2 ∈ p.support := fun k =>
    (hc.mem (c k)).1 ⟨k, rfl⟩
  have hv : ∀ k, -(range p : ℤ) ≤ (c k).2 ∧ (c k).2 ≤ range p := by
    intro k
    have := natAbs_le_range (hclock k).2
    omega
  have hx : ∀ k, rep m (c k).1 = (c k).1 := fun k => rep_of_mem (hclock k).1.1 (hclock k).1.2
  set src : Fin (n + 1) → Prop := fun k => N < (c k).1.natAbs with hsrc
  set s : Fin (n + 1) → Finset ℤ := loopSites c m with hs
  have hins : ∀ k, ¬ src k → s k = {(c k).1, (c k).1 + (c k).2} := by
    intro k hk
    have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
    have h2 := hv k
    rw [hs]
    unfold loopSites
    rw [hx k, rep_of_mem (y := (c k).1 + (c k).2) (by omega) (by omega)]
  -- the sites of a clock are far if the clock is
  have hfar : ∀ k, ∀ y ∈ s k, |(c k).1| - (range p : ℤ) ≤ |y| := by
    intro k y hy
    have h1 := (hclock k).1
    have h2 := hv k
    simp only [hs, loopSites, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [hx k]; omega
    · by_cases a1 : (c k).1 + (c k).2 < -(m : ℤ)
      · have : rep m ((c k).1 + (c k).2) = (c k).1 + (c k).2 + 2 * m := by
          have e : rep m ((c k).1 + (c k).2) = rep m ((c k).1 + (c k).2 + 2 * m) := by
            refine rep_congr ?_
            have z : ((2 * m : ℤ) : ZMod (2 * m)) = 0 := by
              exact_mod_cast ZMod.natCast_self (2 * m)
            rw [Int.cast_add ((c k).1 + (c k).2), z, add_zero]
          rw [e, rep_of_mem (by omega) (by omega)]
        rw [this]
        simp only [abs_eq_max_neg]
        omega
      by_cases a2 : (m : ℤ) ≤ (c k).1 + (c k).2
      · have : rep m ((c k).1 + (c k).2) = (c k).1 + (c k).2 - 2 * m := by
          have e : rep m ((c k).1 + (c k).2) = rep m ((c k).1 + (c k).2 - 2 * m) := by
            refine rep_congr ?_
            have z : ((2 * m : ℤ) : ZMod (2 * m)) = 0 := by
              exact_mod_cast ZMod.natCast_self (2 * m)
            rw [Int.cast_sub ((c k).1 + (c k).2), z, sub_zero]
          rw [e, rep_of_mem (by omega) (by omega)]
        rw [this]
        simp only [abs_eq_max_neg]
        omega
      · rw [rep_of_mem (by omega) (by omega)]
        simp only [abs_eq_max_neg]
        omega
  set σ : ℝ := A * Real.exp (-(N : ℝ) / 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hcard : ∀ k, (s k).card ≤ 2 := fun k => Finset.card_le_two
  have hQ : ∀ y : ℤ, (Finset.univ.filter fun k => y ∈ s k).card ≤ 2 * p.support.card := by
    intro y
    classical
    set E : Finset (ℤ × ℤ) := p.support.image (fun v => (y, v)) ∪
      p.support.image (fun v => (rep m (y - v), v)) with hE'
    have h : (Finset.univ.filter fun k => y ∈ s k).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn c (fun k hk => ?_) hc.injective.injOn
      have hk' : y = rep m (c k).1 ∨ y = rep m ((c k).1 + (c k).2) := by
        simpa [hs, loopSites] using (Finset.mem_filter.1 hk).2
      rcases hk' with e | e
      · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(c k).2, (hclock k).2, ?_⟩)
        exact Prod.ext (e.trans (hx k)) rfl
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(c k).2, (hclock k).2, ?_⟩)
        refine Prod.ext ?_ rfl
        change rep m (y - (c k).2) = (c k).1
        rw [← hx k]
        refine rep_congr ?_
        rw [e, Int.cast_sub, rep_cast, Int.cast_add, add_sub_cancel_right]
    refine h.trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := Finset.card_image_le (s := p.support) (f := fun v => (y, v))
    have h2 := Finset.card_image_le (s := p.support) (f := fun v => (rep m (y - v), v))
    omega
  have hdiam : ∀ k, ¬ src k → ∀ y ∈ s k, ∀ z ∈ s k, |(y : ℝ) - z| ≤ r := by
    intro k hk y hy z hz
    rw [hins k hk] at hy hz
    have hv' : |((c k).2 : ℝ)| ≤ r := by
      have : |(c k).2| ≤ (range p : ℤ) := abs_le.2 (hv k)
      rw [hr]
      exact_mod_cast this
    have r0 : 0 ≤ r := (abs_nonneg _).trans hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> push_cast
    · simpa using r0
    · rw [sub_add_cancel_left, abs_neg]; exact hv'
    · rw [add_sub_cancel_left]; exact hv'
    · simpa using r0
  have hsources : ∑ k ∈ Finset.univ.filter (fun k => src k), siteWeight (s k) ≤ σ := by
    set w : ℤ → ℝ := fun x => 2 * Real.exp r * Real.exp (-(N : ℝ) / 2) * Real.exp (-|(x : ℝ)| / 2)
      with hw
    have w0 : ∀ x, 0 ≤ w x := fun x => by positivity
    have h1 : ∀ k ∈ Finset.univ.filter (fun k => src k), siteWeight (s k) ≤ w (c k).1 := by
      intro k hk
      have hk' : N < (c k).1.natAbs := (Finset.mem_filter.1 hk).2
      have hN : (N : ℝ) ≤ |((c k).1 : ℝ)| := by
        have : (N : ℤ) ≤ |(c k).1| := by rw [Int.abs_eq_natAbs]; omega
        exact_mod_cast this
      have hb : ∀ y ∈ s k, Real.exp (-|(y : ℝ)|) ≤ Real.exp r * Real.exp (-|((c k).1 : ℝ)|) := by
        intro y hy
        have h2 : |((c k).1 : ℝ)| - r ≤ |(y : ℝ)| := by
          rw [hr]
          exact_mod_cast hfar k y hy
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
      rw [nsmul_eq_mul, hw]
      have h3 : Real.exp (-|((c k).1 : ℝ)|) ≤
          Real.exp (-(N : ℝ) / 2) * Real.exp (-|((c k).1 : ℝ)| / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h4 : ((s k).card : ℝ) ≤ 2 := by exact_mod_cast hcard k
      calc ((s k).card : ℝ) * (Real.exp r * Real.exp (-|((c k).1 : ℝ)|))
          ≤ 2 * (Real.exp r * (Real.exp (-(N : ℝ) / 2) * Real.exp (-|((c k).1 : ℝ)| / 2))) :=
            mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (by positivity)
              (by norm_num)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => w0 _).trans ?_
    have h2 : ∑ k, w (c k).1 = ∑ z ∈ loopSet p m, w z.1 := by
      have e : Finset.univ.image c = loopSet p m := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, hc.mem z, loopSet,
          Finset.mem_product, Finset.mem_Ico]
      rw [← e, Finset.sum_image hc.injective.injOn]
    rw [h2, loopSet, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, hσ, hA]
    have h3 : ∑ x ∈ Finset.Ico (-(m : ℤ)) m, w x ≤
        2 * Real.exp r * Real.exp (-(N : ℝ) / 2) * T := by
      rw [hw, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact summable_exp_half.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    ring
  have hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤
      K * siteWeight D + σ := by
    intro D
    refine (step_bound s src r 2 (2 * p.support.card) hcard hdiam hQ D).trans
      (add_le_add ?_ hsources)
    refine mul_le_mul_of_nonneg_right ?_ (siteWeight_nonneg _)
    rw [hK, damageRate, hr]
    push_cast
    linarith
  set bad : Set (Waits n) :=
    {w | ∃ l, Hist ((exclusion p).bound * t) l w ∧ ∃ y ∈ damage s src l, |(y : ℝ)| ≤ L'} with hbad
  have hm := measure_damage_le s src hK0 hσ0 hstep hd L'
  have hmp := measurePreserving_pick c hc.injective
  have good : ∀ᵐ ω ∂(clockLaw ℤ), ω ∈ {ω | ¬ AgreeOn L
      (runFinite (exclusion p) ω N t (proj h).1)
      (proj (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h (pick c ω)))} →
      ω ∈ pick c ⁻¹' bad := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ae_positive,
      hmp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω hpos ⟨l, hl⟩ hne
    refine ⟨l, hl, ?_⟩
    by_contra hcon
    push_neg at hcon
    apply hne
    have e1 := runFinite_inner c hp (N := N) (fun k => (hclock k).2)
      (fun z hz hs' => (hc.mem z).2 ⟨by omega, hs'⟩) ω hpos hl (proj h).1
    have e2 : proj (stateAt (accept c p) (ringMove c m) ((exclusion p).bound * t) h (pick c ω)) =
        runW (accept c p) (fun k => perMove m (c k).1 (c k).2) l (marks l (pick c ω)) (proj h) := by
      rw [stateAt_eq (accept c p) (ringMove c m) hl]
      exact proj_runW c hc (by omega) (by omega) _ _ _ _
    have start : ((proj h).1, (0 : ℤ)) = proj h := by
      refine Prod.ext rfl ?_
      change 0 = h.1 0 / 2
      rw [h0]
      rfl
    rw [e1, e2, start]
    have gain0 : ∀ k (S : Config), (∀ y ∈ s k, (range p : ℤ) < |y|) → S (c k).1 = true →
        S ((c k).1 + (c k).2) = false → gain S {(c k).1, (c k).1 + (c k).2} = 0 := by
      intro k S hk s1 s2
      have h1 : (range p : ℤ) < |(c k).1| := by
        have := hk (rep m (c k).1) (by simp [hs, loopSites])
        rwa [hx k] at this
      have h2 := hv k
      rw [abs_eq_max_neg] at h1
      have hne : (c k).1 ≠ (c k).1 + (c k).2 := by
        intro e
        rw [← e, s1] at s2
        exact Bool.noConfusion s2
      have same : (0 ≤ (c k).1 ↔ 0 ≤ (c k).1 + (c k).2) := by omega
      unfold gain
      rw [Finset.sum_filter, Finset.sum_pair hne, s1, s2]
      by_cases a : 0 ≤ (c k).1
      · rw [if_pos a, if_pos (same.1 a)]; simp
      · rw [if_neg a, if_neg (fun h => a (same.2 h)), add_zero]
    have key := agree_general s src (fun k => perMove m (c k).1 (c k).2) (innerMove c N)
      (Set.Ico (-(m : ℤ)) m) (range p : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ (accept c p) l
      (marks l (pick c ω)) (proj h) (length_marks l (pick c ω))
    · refine ⟨fun y hy => (key.1 y ?_ fun hD => ?_).symm, (key.2 fun y hD => ?_).symm⟩
      · have : |(y : ℝ)| < m := hy.trans_lt hLm
        have : |y| < (m : ℤ) := by exact_mod_cast this
        rw [abs_lt] at this
        exact ⟨this.1.le, this.2⟩
      · exact absurd (hy.trans (le_max_left _ _)) (not_le.2 (hcon y hD))
      · have := (le_max_right L r).trans_lt (hcon y hD)
        rw [hr] at this
        exact_mod_cast this
    · intro k hk y hy
      have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
      have h2 := hv k
      rw [hins k hk, Finset.mem_insert, Finset.mem_singleton] at hy
      constructor <;> omega
    · intro k S y hy hk
      unfold perMove
      split
      case isFalse => rfl
      case isTrue =>
        refine if_neg fun e => hk ?_
        have hy' := rep_of_mem (m := m) hy.1 hy.2
        rcases e with e | e <;> have e' := rep_congr e <;> rw [hy'] at e' <;>
          simp [hs, loopSites, ← e']
    · intro k S y hy hk
      unfold innerMove
      split
      case isFalse => rfl
      case isTrue h1 =>
        refine jumpMove_config c k S fun hy' => hk ?_
        rw [hins k (not_lt.2 h1)]
        exact hy'
    · intro k hk S T hST
      have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
      rw [hins k hk] at hST ⊢
      have ex := hST (c k).1 (by simp)
      have ev := hST ((c k).1 + (c k).2) (by simp)
      have eg : gain S.1 {(c k).1, (c k).1 + (c k).2} =
          gain T.1 {(c k).1, (c k).1 + (c k).2} := by
        unfold gain
        exact Finset.sum_congr rfl fun y hy => by rw [hST y (Finset.mem_filter.1 hy).1]
      unfold innerMove
      rw [if_pos h1]
      unfold perMove jumpMove
      rw [ex, ev, eg]
      split
      case isFalse => exact ⟨hST, by omega⟩
      case isTrue =>
        refine ⟨fun y hy => ?_, by simp⟩
        have hc' : (y : ZMod (2 * m)) = ((c k).1 : ZMod (2 * m)) ∨
            (y : ZMod (2 * m)) = (((c k).1 + (c k).2 : ℤ) : ZMod (2 * m)) := by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Or.inl rfl
          · rw [Finset.mem_singleton] at hy
            exact Or.inr (by rw [hy])
        change (if _ then _ else _) = flipSites T.1 _ y
        unfold flipSites
        rw [if_pos hc', if_pos hy, hST y hy]
    · intro k S hk
      unfold perMove
      split
      case isFalse => rfl
      case isTrue hm =>
        change S.2 + gain S.1 {(c k).1, (c k).1 + (c k).2} = S.2
        rw [gain0 k S.1 hk hm.1 hm.2, add_zero]
    · intro k S hk
      unfold innerMove
      split
      case isFalse => rfl
      case isTrue =>
        unfold jumpMove
        split
        case isFalse => rfl
        case isTrue hm =>
          change S.2 + gain S.1 {(c k).1, (c k).1 + (c k).2} = S.2
          rw [gain0 k S.1 hk hm.1 hm.2, add_zero]
  refine (measure_mono_ae good).trans ?_
  refine (hmp.measure_preimage_le bad).trans (hm.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [hσ]
  ring

end FiniteRangeExclusion.Bridge
