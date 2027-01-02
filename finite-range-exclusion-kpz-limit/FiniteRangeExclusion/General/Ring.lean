/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Harris
public import FiniteRangeExclusion.Bridge.Line

/-!
# The rule `L + V` on a large ring, with the clocks of the line
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Finset
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open scoped ENNReal NNReal Topology

namespace FiniteRangeExclusion.Bridge.Dep

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ} {M n : ℕ}
  (c : Fin (n + 1) → ℤ × Lex (Pattern m))

theorem rep_cases {z : ℤ} (h1 : -(3 * M : ℤ) ≤ z) (h2 : z < 3 * M) :
    rep M z = z ∨ rep M z = z + 2 * M ∨ rep M z = z - 2 * M := by
  have z0 : ((2 * M : ℤ) : ZMod (2 * M)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * M)
  by_cases a : z < -(M : ℤ)
  · refine Or.inr (Or.inl ?_)
    have e : rep M z = rep M (z + 2 * M) :=
      rep_congr (by rw [Int.cast_add z, z0, add_zero])
    rw [e, rep_of_mem (by omega) (by omega)]
  by_cases b : (M : ℤ) ≤ z
  · refine Or.inr (Or.inr ?_)
    have e : rep M z = rep M (z - 2 * M) :=
      rep_congr (by rw [Int.cast_sub z, z0, sub_zero])
    rw [e, rep_of_mem (by omega) (by omega)]
  · exact Or.inl (rep_of_mem (by omega) (by omega))

theorem gain_far {x : ℤ} {w : Lex (Pattern m)} {η : Config} (d : Keeps x w η) (far : (m : ℤ) < |x|) :
    gain η (flipSet x w) = 0 := by
  unfold gain
  rcases lt_abs.1 far with a | a
  · rw [filter_true_of_mem fun y hy => by
      have := mem_flipSet_bounds hy
      omega]
    exact d
  · rw [filter_false_of_mem fun y hy => by
      have := mem_flipSet_bounds hy
      omega, sum_empty]

/-- The clocks of the ring of length `2 M`. -/
def loopSet (m M : ℕ) : Finset (ℤ × Lex (Pattern m)) := Finset.Ico (-(M : ℤ)) M ×ˢ moveTypes m

theorem loopSet_card (hM : 0 < M) : (loopSet m M).card = (loopSet m M).card - 1 + 1 := by
  have : 0 < (loopSet m M).card :=
    Finset.card_pos.2 ((Finset.nonempty_Ico.2 (by omega)).product ⟨_, wJump_mem m⟩)
  omega

/-- A numbering of the clocks of the ring. -/
noncomputable def loopClock (m : ℕ) (hM : 0 < M) :
    Fin ((loopSet m M).card - 1 + 1) → ℤ × Lex (Pattern m) :=
  fun k => ((loopSet m M).equivFin.symm (Fin.cast (loopSet_card hM).symm k)).1

/-- `c` numbers the clocks of the ring of length `2 M`. -/
structure IsLoop (M : ℕ) : Prop where
  injective : Function.Injective c
  mem : ∀ z : ℤ × Lex (Pattern m),
    (∃ k, c k = z) ↔ (-(M : ℤ) ≤ z.1 ∧ z.1 < M) ∧ z.2 ∈ moveTypes m

theorem isLoop (m : ℕ) (hM : 0 < M) : IsLoop (loopClock m hM) M := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · have := (loopSet m M).equivFin.symm.injective (Subtype.ext h)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · have mem : z ∈ loopSet m M ↔ (-(M : ℤ) ≤ z.1 ∧ z.1 < M) ∧ z.2 ∈ moveTypes m := by
      simp only [loopSet, Finset.mem_product, Finset.mem_Ico]
    rw [← mem]
    constructor
    · rintro ⟨k, rfl⟩
      exact ((loopSet m M).equivFin.symm _).2
    · intro h
      refine ⟨Fin.cast (loopSet_card hM) ((loopSet m M).equivFin ⟨z, h⟩), ?_⟩
      simp [loopClock]

/-- The moves on the ring. -/
noncomputable def ringMove (M : ℕ) (k : Fin (n + 1)) (h : RingHeight (2 * M)) :
    RingHeight (2 * M) :=
  moveH ((c k).1 : ZMod (2 * M)) (c k).2 h

/-- The window around the place of clock `k` on the ring. -/
def ringSeen (M : ℕ) (k : Fin (n + 1)) (h : RingHeight (2 * M)) : Seen m := seenAt c k (proj h)

open Classical in
/-- The periodic move of clock `k`. -/
noncomputable def perMove (M : ℕ) (k : Fin (n + 1)) (S : Config × ℤ) : Config × ℤ :=
  if Keeps (c k).1 (c k).2 S.1 then
    (fun y => if (y : ZMod (2 * M)) ∈ (flipSet (c k).1 (c k).2).image
        (fun z : ℤ => (z : ZMod (2 * M))) then !S.1 y else S.1 y,
      S.2 + gain S.1 (flipSet (c k).1 (c k).2))
  else S

theorem seen_eq_proj (h : RingHeight (2 * M)) (x y : ℤ) :
    seen h (x : ZMod (2 * M)) y = (proj h).1 (x + y) := by
  unfold seen occ proj
  rw [Int.cast_add]

/-- **A move on the ring is the periodic move.** -/
theorem proj_moveH [NeZero (2 * M)] (hmM : 4 * m + 4 < 2 * M) {x : ℤ} (hx1 : -(M : ℤ) ≤ x)
    (hx2 : x < M) {w : Lex (Pattern m)} (h : RingHeight (2 * M))
    (b : moveBal w (seen h (x : ZMod (2 * M))) = 0) :
    proj (moveH (x : ZMod (2 * M)) w h) =
      (fun y => if (y : ZMod (2 * M)) ∈ (flipSet x w).image (fun z : ℤ => (z : ZMod (2 * M)))
          then !(proj h).1 y else (proj h).1 y,
        (proj h).2 + gain (proj h).1 (flipSet x w)) := by
  classical
  obtain ⟨ho, hb⟩ := occ_moveH hmM b
  have conf : (proj (moveH (x : ZMod (2 * M)) w h)).1 = fun y =>
      if (y : ZMod (2 * M)) ∈ (flipSet x w).image (fun z : ℤ => (z : ZMod (2 * M)))
        then !(proj h).1 y else (proj h).1 y := by
    funext y
    change occ (moveH (x : ZMod (2 * M)) w h) (y : ZMod (2 * M)) = _
    rw [ho]
    change xor ((proj h).1 y) _ = _
    have e : (∃ i : Fin (m + 1), ofLex w i = true ∧
          (y : ZMod (2 * M)) = (x : ZMod (2 * M)) + ((i : ℕ) : ZMod (2 * M))) ↔
        (y : ZMod (2 * M)) ∈ (flipSet x w).image (fun z : ℤ => (z : ZMod (2 * M))) := by
      constructor
      · rintro ⟨i, hi, ei⟩
        refine mem_image.2 ⟨x + (i : ℕ), mem_image.2 ⟨(i : ℕ), ?_, rfl⟩, ?_⟩
        · exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
        · rw [ei, Int.cast_add, Int.cast_natCast]
      · intro e
        obtain ⟨z, hz, ez⟩ := mem_image.1 e
        obtain ⟨d, hd, rfl⟩ := mem_image.1 hz
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
        refine ⟨i, (mem_filter.1 hi).2, ?_⟩
        rw [← ez, Int.cast_add, Int.cast_natCast]
    by_cases d : (y : ZMod (2 * M)) ∈ (flipSet x w).image (fun z : ℤ => (z : ZMod (2 * M)))
    · rw [if_pos d, decide_eq_true (e.2 d), Bool.xor_true]
    · rw [if_neg d, decide_eq_false fun a => d (e.1 a), Bool.xor_false]
  refine Prod.ext conf ?_
  set h' := moveH (x : ZMod (2 * M)) w h with hh'
  set e : ℤ := x + (m + 1 : ℕ) with he
  have ue : unroll h' e = unroll h e := by
    rw [unroll_apply, unroll_apply, he, Int.cast_add, Int.cast_natCast]
    exact hb
  rw [proj_height, proj_height] at ue
  have flips : ∀ y : ℤ, y ∈ flipSet x w → x ≤ y ∧ y < e := fun y hy => by
    have := mem_flipSet_bounds hy
    omega
  have same : ∀ y : ℤ, min 0 e ≤ y → y < max 0 e →
      (proj h').1 y = if y ∈ flipSet x w then !(proj h).1 y else (proj h).1 y := by
    intro y y1 y2
    rw [conf]
    refine if_congr ⟨fun a => ?_, fun a => mem_image_of_mem _ a⟩ rfl rfl
    obtain ⟨z, hz, ez⟩ := mem_image.1 a
    have h3 := flips z hz
    have dvd : ((2 * M : ℕ) : ℤ) ∣ y - z := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ez
    have : y - z = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ?_)
      constructor <;> omega
    rwa [show y = z by omega]
  have key : (proj h').2 = (proj h).2 + gain (proj h).1 (flipSet x w) := by
    have diff : ∀ y : ℤ, stepOf (if y ∈ flipSet x w then !(proj h).1 y else (proj h).1 y) =
        stepOf ((proj h).1 y) +
          if y ∈ flipSet x w then 2 * (if (proj h).1 y then 1 else -1) else 0 := by
      intro y
      unfold stepOf
      split_ifs <;> simp_all
    unfold heightOf at ue
    unfold gain
    by_cases e0 : 0 ≤ e
    · rw [if_pos e0, if_pos e0] at ue
      have s1 : ∑ y ∈ Finset.Ico 0 e, stepOf ((proj h').1 y) =
          ∑ y ∈ Finset.Ico 0 e, stepOf ((proj h).1 y) +
            ∑ y ∈ (flipSet x w).filter (fun y => 0 ≤ y),
              2 * (if (proj h).1 y then 1 else -1) := by
        have f : (Finset.Ico 0 e).filter (fun y => y ∈ flipSet x w) =
            (flipSet x w).filter (fun y => 0 ≤ y) := by
          ext y
          rw [mem_filter, mem_filter, mem_Ico]
          exact ⟨fun a => ⟨a.2, a.1.1⟩, fun a => ⟨⟨a.2, (flips y a.1).2⟩, a.1⟩⟩
        rw [← f, sum_filter, ← sum_add_distrib]
        refine sum_congr rfl fun y hy => ?_
        rw [mem_Ico] at hy
        rw [same y (by omega) (by omega)]
        exact diff y
      have s2 : ∑ y ∈ (flipSet x w).filter (fun y => 0 ≤ y),
            2 * (if (proj h).1 y then (1 : ℤ) else -1) =
          -2 * ∑ y ∈ (flipSet x w).filter (fun y => 0 ≤ y),
            (if (proj h).1 y then (-1 : ℤ) else 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [s1, s2] at ue
      omega
    · rw [if_neg e0, if_neg e0] at ue
      have s1 : ∑ y ∈ Finset.Ico e 0, stepOf ((proj h').1 y) =
          ∑ y ∈ Finset.Ico e 0, stepOf ((proj h).1 y) := by
        refine sum_congr rfl fun y hy => ?_
        rw [mem_Ico] at hy
        rw [same y (by omega) (by omega), if_neg fun a => by
          have := (flips y a).2
          omega]
      have z : (flipSet x w).filter (fun y => 0 ≤ y) = ∅ :=
        filter_false_of_mem fun y hy => by
          have := (flips y hy).2
          omega
      rw [s1] at ue
      rw [z, sum_empty]
      omega
  exact key

theorem proj_runW [NeZero (2 * M)] (hV : Admissible m V) (hc : IsLoop c M)
    (hmM : 4 * m + 4 < 2 * M) (l : List (Fin (n + 1))) (v : List unitInterval)
    (h : RingHeight (2 * M)) :
    proj (runW (accept V c) (ringMove c M) (ringSeen c M) l v h) =
      runW (accept V c) (perMove c M) (seenAt c) l v (proj h) := by
  induction l generalizing v h with
  | nil => rfl
  | cons k l ih =>
    cases v with
    | nil => rfl
    | cons u v =>
      simp only [runW]
      rw [ih]
      congr 1
      have hk := (hc.mem (c k)).1 ⟨k, rfl⟩
      unfold step
      change proj (if (u : ℝ) < accept V c k (seenAt c k (proj h)) then ringMove c M k h else h) = _
      split_ifs with hu
      swap
      · rfl
      have pos : generalRate m V (c k).2 (fun y => (proj h).1 ((c k).1 + y)) ≠ 0 := by
        intro z
        unfold accept at hu
        rw [rate_seen c hV, z, zero_div] at hu
        exact absurd hu (not_lt.2 u.2.1)
      have keep := keeps_of_rate hV hk.2 _ _ pos
      have e : seen h ((c k).1 : ZMod (2 * M)) = fun y => (proj h).1 ((c k).1 + y) :=
        funext fun y => seen_eq_proj h _ y
      have b : moveBal (c k).2 (seen h ((c k).1 : ZMod (2 * M))) = 0 := by
        rw [e]
        exact moveBal_eq_zero hV hk.2 pos
      unfold ringMove perMove
      rw [if_pos keep]
      exact proj_moveH hmM hk.1.1 hk.1.2 h b

/-- The sites, in the window, of a clock of the ring. -/
def loopSites (M : ℕ) (k : Fin (n + 1)) : Finset ℤ := (sites c k).image (rep M)

/-- **The ring agrees with the box near the middle.** -/
theorem measure_ring_ne (hV : Admissible m V) {t : ℝ} (ht : 0 ≤ t) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N n : ℕ) (c : Fin (n + 1) → ℤ × Lex (Pattern m)), IsLoop c M →
      N + m + 1 < M → L < M → 4 * m + 4 < 2 * M → ∀ [NeZero (2 * M)] (h : RingHeight (2 * M)),
      h.1 0 = 0 →
      clockLaw (Lex (Pattern m)) {ω | ¬ AgreeOn L (runFinite (generalRule m V) ω N t (proj h).1)
        (proj (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * t) h
          (pick c ω)))}
        ≤ ENNReal.ofReal (C * Real.exp (-(N : ℝ) / 2)) := by
  set r : ℝ := 2 * (m : ℝ) with hr
  set L' : ℝ := max L r with hL'
  set K := damageRate m with hK
  set T : ℝ := ∑' x : ℤ, Real.exp (-|(x : ℝ)| / 2) with hT
  have T0 : 0 ≤ T := tsum_nonneg fun _ => (Real.exp_pos _).le
  set A : ℝ := (2 * m + 1 : ℕ) * Real.exp r * (moveTypes m).card * (2 * T) with hA
  have hA0 : 0 ≤ A := by positivity
  have hK0 : 0 < K := damageRate_pos m
  have hd : 0 ≤ (generalRule m V).bound * t := mul_nonneg (bound_pos (V := V)).le ht
  have hE : 0 ≤ Real.exp (K * ((generalRule m V).bound * t)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hK0.le hd))
  refine ⟨Real.exp L' * (A / K * (Real.exp (K * ((generalRule m V).bound * t)) - 1)),
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (div_nonneg hA0 hK0.le) hE),
    fun m N n c hc hNm hLm hrN _ h h0 => ?_⟩
  have hclock : ∀ k, (-(m : ℤ) ≤ (c k).1 ∧ (c k).1 < m) ∧ (c k).2 ∈ p.support := fun k =>
    (hc.mem (c k)).1 ⟨k, rfl⟩
  have hv : ∀ k, -(range p : ℤ) ≤ (c k).2 ∧ (c k).2 ≤ range p := by
    intro M N n c hc hNm hLm hmM _ h h0
  have hclock : ∀ k, (-(M : ℤ) ≤ (c k).1 ∧ (c k).1 < M) ∧ (c k).2 ∈ moveTypes m := fun k =>
    (hc.mem (c k)).1 ⟨k, rfl⟩
  have hx : ∀ k, rep M (c k).1 = (c k).1 := fun k => rep_of_mem (hclock k).1.1 (hclock k).1.2
  set s := loopSites c M with hs
  set src : Fin (n + 1) → Prop := fun k => N < (c k).1.natAbs with hsrc
  have hins : ∀ k, ¬ src k → s k = sites c k := by
    intro k hk
    have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
    refine (image_congr fun z hz => ?_).trans image_id
    have h2 := mem_Icc.1 hz
    exact rep_of_mem (by omega) (by omega)
  -- the sites of a clock are far if the clock is
  have hfar : ∀ k, ∀ y ∈ s k, |(c k).1| - (m : ℤ) ≤ |y| := by
    intro k y hy
    have h1 := (hclock k).1
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    have h2 := mem_Icc.1 hz
    rcases rep_cases (M := M) (z := z) (by omega) (by omega) with e | e | e <;>
      rw [e] <;> simp only [abs_eq_max_neg] <;> omega
  set σ : ℝ := A * Real.exp (-(N : ℝ) / 2) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hcard : ∀ k, (s k).card ≤ 2 * m + 1 := fun k => card_image_le.trans (card_sites_le c k)
  have hQ : ∀ y : ℤ, (Finset.univ.filter fun k => y ∈ s k).card ≤
      (2 * m + 1) * (moveTypes m).card := by
    intro y
    classical
    set E : Finset (ℤ × Lex (Pattern m)) :=
      (Finset.Icc (-(m : ℤ)) m).image (fun d => rep M (y - d)) ×ˢ moveTypes m with hE'
    have h : (Finset.univ.filter fun k => y ∈ s k).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn c (fun k hk => ?_) hc.injective.injOn
      obtain ⟨z, hz, e⟩ := mem_image.1 (Finset.mem_filter.1 hk).2
      have hz' := mem_Icc.1 hz
      refine Finset.mem_product.2 ⟨mem_image.2 ⟨z - (c k).1, mem_Icc.2 (by omega), ?_⟩,
        (hclock k).2⟩
      change rep M (y - (z - (c k).1)) = (c k).1
      rw [← hx k]
      refine rep_congr ?_
      rw [← e, Int.cast_sub, Int.cast_sub, rep_cast, rep_cast]
      ring
    refine h.trans ?_
    rw [hE', Finset.card_product]
    refine Nat.mul_le_mul_right _ (card_image_le.trans_eq ?_)
    rw [Int.card_Icc]
    omega
  have hdiam : ∀ k, ¬ src k → ∀ y ∈ s k, ∀ z ∈ s k, |(y : ℝ) - z| ≤ r := by
    intro k hk y hy z hz
    rw [hins k hk] at hy hz
    exact sites_dist c k y hy z hz
  have hsources : ∑ k ∈ Finset.univ.filter (fun k => src k), siteWeight (s k) ≤ σ := by
    set w : ℤ → ℝ := fun x => (2 * m + 1 : ℕ) * Real.exp r * Real.exp (-(N : ℝ) / 2) * Real.exp (-|(x : ℝ)| / 2)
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
          have h3 : |((c k).1 : ℝ)| - (m : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hfar k y hy
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          rw [hr]
          linarith
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
      rw [nsmul_eq_mul, hw]
      have h3 : Real.exp (-|((c k).1 : ℝ)|) ≤
          Real.exp (-(N : ℝ) / 2) * Real.exp (-|((c k).1 : ℝ)| / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have h4 : ((s k).card : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast hcard k
      calc ((s k).card : ℝ) * (Real.exp r * Real.exp (-|((c k).1 : ℝ)|))
          ≤ (2 * m + 1 : ℕ) * (Real.exp r * (Real.exp (-(N : ℝ) / 2) * Real.exp (-|((c k).1 : ℝ)| / 2))) :=
            mul_le_mul h4 (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le) (by positivity)
              (Nat.cast_nonneg _)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => w0 _).trans ?_
    have h2 : ∑ k, w (c k).1 = ∑ z ∈ loopSet m M, w z.1 := by
      have e : Finset.univ.image c = loopSet m M := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, hc.mem z, loopSet,
          Finset.mem_product, Finset.mem_Ico]
      rw [← e, Finset.sum_image hc.injective.injOn]
    rw [h2, loopSet, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, hσ, hA]
    have h3 : ∑ x ∈ Finset.Ico (-(M : ℤ)) M, w x ≤
        (2 * m + 1 : ℕ) * Real.exp r * Real.exp (-(N : ℝ) / 2) * T := by
      rw [hw, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact summable_exp_half.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans ?_
    have : 0 ≤ (2 * m + 1 : ℕ) * Real.exp r * (moveTypes m).card * T *
        Real.exp (-(N : ℝ) / 2) := by positivity
    nlinarith
  have hstep : ∀ D, ∑ k, (siteWeight (spoil s src D k) - siteWeight D) ≤
      K * siteWeight D + σ := by
    intro D
    refine (step_bound s src r (2 * m + 1) ((2 * m + 1) * (moveTypes m).card) hcard hdiam hQ D).trans
      (add_le_add ?_ hsources)
    refine mul_le_mul_of_nonneg_right ?_ (siteWeight_nonneg _)
    rw [hK, damageRate, hr]
    exact le_add_of_nonneg_right zero_le_one
  set bad : Set (Waits n) :=
    {w | ∃ l, Hist ((generalRule m V).bound * t) l w ∧ ∃ y ∈ damage s src l, |(y : ℝ)| ≤ L'} with hbad
  have hm := measure_damage_le s src hK0 hσ0 hstep hd L'
  have hmp := measurePreserving_pick c hc.injective
  have good : ∀ᵐ ω ∂(clockLaw (Lex (Pattern m))), ω ∈ {ω | ¬ AgreeOn L
      (runFinite (generalRule m V) ω N t (proj h).1)
      (proj (stateAt (accept V c) (ringMove c M) (ringSeen c M) ((generalRule m V).bound * t) h
          (pick c ω)))} →
      ω ∈ pick c ⁻¹' bad := by
    filter_upwards [hmp.quasiMeasurePreserving.ae ae_positive,
      hmp.quasiMeasurePreserving.ae (ae_exists_hist hd)] with ω hpos ⟨l, hl⟩ hne
    refine ⟨l, hl, ?_⟩
    by_contra hcon
    push_neg at hcon
    apply hne
    have e1 := runFinite_inner c hV (N := N) (fun k => (hclock k).2)
      (fun z hz hs' => (hc.mem z).2 ⟨by omega, hs'⟩) ω hpos hl (proj h).1
    have e2 : proj (stateAt (accept V c) (ringMove c M) (ringSeen c M)
          ((generalRule m V).bound * t) h (pick c ω)) =
        runW (accept V c) (perMove c M) (seenAt c) l (marks l (pick c ω)) (proj h) := by
      rw [stateAt_eq (accept V c) (ringMove c M) (ringSeen c M) hl]
      exact proj_runW c hV hc hmM _ _ _
    have start : ((proj h).1, (0 : ℤ)) = proj h := by
      refine Prod.ext rfl ?_
      change 0 = h.1 0 / 2
      rw [h0]
      rfl
    rw [e1, e2, start]
    have key := agree_general s src (perMove c M) (innerMove c N)
      (Set.Ico (-(M : ℤ)) M) (m : ℤ) ?_ ?_ ?_ ?_ ?_ ?_ (accept V c) (seenAt c)
      (fun k hk S T hST => seenAt_congr c k S T (hins k hk ▸ hST)) l
      (marks l (pick c ω)) (proj h) (length_marks l (pick c ω))
    · refine ⟨fun y hy => (key.1 y ?_ fun hD => ?_).symm, (key.2 fun y hD => ?_).symm⟩
      · have : |(y : ℝ)| < M := hy.trans_lt hLm
        have : |y| < (M : ℤ) := by exact_mod_cast this
        rw [abs_lt] at this
        exact ⟨this.1.le, this.2⟩
      · exact absurd (hy.trans (le_max_left _ _)) (not_le.2 (hcon y hD))
      · have h1 := (le_max_right L r).trans_lt (hcon y hD)
        have h2 : (m : ℝ) < |(y : ℝ)| := by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          rw [hr] at h1
          linarith
        exact_mod_cast h2
    · intro k hk y hy
      have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
      rw [hins k hk] at hy
      have h2 := mem_Icc.1 hy
      constructor <;> omega
    · intro k S y hy hk
      unfold perMove
      split
      case isFalse => rfl
      case isTrue =>
        refine if_neg fun e => hk ?_
        obtain ⟨z, hz, e'⟩ := mem_image.1 e
        refine mem_image.2 ⟨z, flipSet_subset_sites c k hz, ?_⟩
        rw [← rep_of_mem (m := M) hy.1 hy.2]
        exact rep_congr e'
    · intro k S y hy hk
      unfold innerMove
      split
      case isFalse => rfl
      case isTrue h1 =>
        refine move_config c k S fun hy' => hk ?_
        rw [hins k (not_lt.2 h1)]
        exact hy'
    · intro k hk S T hST
      have h1 : (c k).1.natAbs ≤ N := not_lt.1 hk
      rw [hins k hk] at hST ⊢
      have hF : ∀ y ∈ flipSet (c k).1 (c k).2, S.1 y = T.1 y := fun y hy =>
        hST y (flipSet_subset_sites c k hy)
      have keep : Keeps (c k).1 (c k).2 S.1 ↔ Keeps (c k).1 (c k).2 T.1 := by
        unfold Keeps
        rw [sum_congr rfl fun y hy => by rw [hF y hy]]
      have eg : gain S.1 (flipSet (c k).1 (c k).2) = gain T.1 (flipSet (c k).1 (c k).2) := by
        unfold gain
        exact sum_congr rfl fun y hy => by rw [hF y (mem_filter.1 hy).1]
      have mem : ∀ y ∈ sites c k, ((y : ZMod (2 * M)) ∈ (flipSet (c k).1 (c k).2).image
          (fun z : ℤ => (z : ZMod (2 * M)))) ↔ y ∈ flipSet (c k).1 (c k).2 := by
        intro y hy
        refine ⟨fun e => ?_, fun e => mem_image_of_mem _ e⟩
        obtain ⟨z, hz, e'⟩ := mem_image.1 e
        have h2 := mem_Icc.1 hy
        have h3 := mem_flipSet_bounds hz
        have h4 : (y : ZMod (2 * M)) = (z : ZMod (2 * M)) := e'.symm
        have h5 := rep_congr h4
        rwa [rep_of_mem (by omega) (by omega), rep_of_mem (by omega) (by omega)] at h5 ▸ hz
      unfold innerMove
      rw [if_pos h1]
      unfold perMove move
      by_cases d : Keeps (c k).1 (c k).2 S.1
      · rw [if_pos d, if_pos (keep.1 d)]
        refine ⟨fun y hy => ?_, ?_⟩
        · change (if _ then _ else _) = flipSites T.1 _ y
          unfold flipSites
          rw [hST y hy]
          exact if_congr (mem y hy) rfl rfl
        · change S.2 + gain S.1 _ - S.2 = T.2 + gain T.1 _ - T.2
          rw [eg]
          omega
      · rw [if_neg d, if_neg fun e => d (keep.2 e)]
        exact ⟨hST, by omega⟩
    · intro k S far
      have hx' : (m : ℤ) < |(c k).1| := by
        have := far (rep M (c k).1) (mem_image_of_mem _ (mem_Icc.2 (by omega)))
        rwa [hx k] at this
      unfold perMove
      split
      case isFalse => rfl
      case isTrue d =>
        change S.2 + gain S.1 (flipSet (c k).1 (c k).2) = S.2
        rw [gain_far d hx', add_zero]
    · intro k S far
      have hx' : (m : ℤ) < |(c k).1| := by
        have := far (rep M (c k).1) (mem_image_of_mem _ (mem_Icc.2 (by omega)))
        rwa [hx k] at this
      unfold innerMove move
      split
      case isFalse => rfl
      case isTrue =>
        split
        case isFalse => rfl
        case isTrue d =>
          change S.2 + gain S.1 (flipSet (c k).1 (c k).2) = S.2
          rw [gain_far d hx', add_zero]
  refine (measure_mono_ae good).trans ?_
  refine (hmp.measure_preimage_le bad).trans (hm.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  rw [hσ]
  ring

end FiniteRangeExclusion.Bridge.Dep
