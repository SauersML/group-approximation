/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.General.Ring
public import FiniteRangeExclusion.Bridge.Invariance

/-!
# The uniform law on closed paths is invariant for a rule `L + V`
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Finset
open FiniteRangeExclusion.Growth FiniteRangeExclusion.Growth.Window
open FiniteRangeExclusion.Growth.General
open scoped ENNReal NNReal Topology Nat

namespace FiniteRangeExclusion.Bridge.Dep

/-- Two families of rings with the same rates, intertwined by `π` on the clocks that ring. -/
theorem semi_comp {Ω Ω' I : Type*} [Fintype I] (R : Rings Ω I) (T : Rings Ω' I) (π : Ω → Ω')
    (hr : ∀ i, R.rate i = T.rate i)
    (hm : ∀ i x, R.rate i ≠ 0 → π (R.move i x) = T.move i (π x))
    {f : Ω' → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M) (t : ℝ) (x : Ω) :
    R.semi t (fun z => f (π z)) x = T.semi t f (π x) := by
  have once : ∀ g : Ω' → ℝ, R.once (fun z => g (π z)) = fun z => T.once g (π z) := by
    intro g
    funext z
    rw [R.once_apply, T.once_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : R.rate i = 0
    · rw [← hr i, h, zero_mul, zero_mul]
    · rw [hm i z h, hr i]
  have powers : ∀ (k : ℕ) (g : Ω' → ℝ),
      (R.once ^ k) (fun z => g (π z)) = fun z => (T.once ^ k) g (π z) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, once]
      exact ih _
  have tot : R.total = T.total := sum_congr rfl fun i _ => hr i
  have h1 := Rings.hasSum_semi_once (R := R)
    (Rings.tame_of_bounded (f := fun z => f (π z)) fun z => hf (π z)) t x
  have h2 := Rings.hasSum_semi_once (R := T) (Rings.tame_of_bounded hf) t (π x)
  rw [tot] at h1
  simp only [powers] at h1
  exact h1.unique h2

variable {m : ℕ} {V : Pattern m → Pattern m → ℝ} {M n : ℕ}
  (c : Fin (n + 1) → ℤ × Lex (Pattern m))

/-- The places changed by clock `k` on the ring. -/
def ringFlips (M : ℕ) (k : Fin (n + 1)) : Finset (ZMod (2 * M)) :=
  (flipSet (c k).1 (c k).2).image fun z : ℤ => (z : ZMod (2 * M))

/-- The occupations after the change of clock `k`. -/
def flipOcc (M : ℕ) (k : Fin (n + 1)) (τ : ZMod (2 * M) → Bool) : ZMod (2 * M) → Bool :=
  fun z => xor (τ z) (decide (z ∈ ringFlips c M k))

theorem flipOcc_flipOcc (k : Fin (n + 1)) (τ : ZMod (2 * M) → Bool) :
    flipOcc c M k (flipOcc c M k τ) = τ := by
  funext z
  unfold flipOcc
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The window of the occupations around clock `k`. -/
def occSeen (M : ℕ) (k : Fin (n + 1)) (τ : ZMod (2 * M) → Bool) : Seen m := fun j =>
  τ (((c k).1 + (((j : ℕ) : ℤ) - m) : ℤ) : ZMod (2 * M))

/-- The configuration around clock `k`. -/
def occCfg (M : ℕ) (k : Fin (n + 1)) (τ : ZMod (2 * M) → Bool) : Config := fun y =>
  τ (((c k).1 + y : ℤ) : ZMod (2 * M))

theorem localCfg_occSeen (k : Fin (n + 1)) (τ : ZMod (2 * M) → Bool) {y : ℤ}
    (hy : -(m : ℤ) ≤ y) (hy' : y ≤ m) :
    localCfg (occSeen c M k τ) y = occCfg c M k τ y :=
  localCfg_seenAt c k (fun z => τ (z : ZMod (2 * M)), 0) hy hy'

/-- The rings on the occupations. -/
noncomputable def occRings (V : Pattern m → Pattern m → ℝ) (M : ℕ) :
    Rings (ZMod (2 * M) → Bool) (Fin (n + 1) × Seen m) where
  rate e := (generalRule m V).bound * accept V c e.1 e.2
  move e τ := if occSeen c M e.1 τ = e.2 then flipOcc c M e.1 τ else τ

theorem cast_inj_near (hmM : 4 * m + 4 < 2 * M) {x y z : ℤ} (h : y - z ≤ 2 * m)
    (h' : z - y ≤ 2 * m) (e : ((x + y : ℤ) : ZMod (2 * M)) = ((x + z : ℤ) : ZMod (2 * M))) :
    y = z := by
  have dvd : ((2 * M : ℕ) : ℤ) ∣ (x + z) - (x + y) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have : (x + z) - (x + y) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ?_)
    constructor <;> omega
  omega

theorem mem_ringFlips (hmM : 4 * m + 4 < 2 * M) (k : Fin (n + 1)) {y : ℤ}
    (hy : -(m : ℤ) ≤ y) (hy' : y ≤ m) :
    (((c k).1 + y : ℤ) : ZMod (2 * M)) ∈ ringFlips c M k ↔ y ∈ moveSites m (c k).2 := by
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := mem_image.1 h
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hz
    have hd' : 0 ≤ d ∧ d ≤ m := by
      obtain ⟨i, _, rfl⟩ := mem_image.1 hd
      have := i.isLt
      omega
    have : d = y := cast_inj_near hmM (by omega) (by omega) e
    exact this ▸ hd
  · intro h
    exact mem_image_of_mem _ (mem_image_of_mem _ h)

theorem sum_ringFlips (hmM : 4 * m + 4 < 2 * M) (k : Fin (n + 1)) (g : ZMod (2 * M) → ℤ) :
    ∑ z ∈ ringFlips c M k, g z =
      ∑ i : Fin (m + 1), if ofLex (c k).2 i then
        g (((c k).1 + ((i : ℕ) : ℤ) : ℤ) : ZMod (2 * M)) else 0 := by
  have e : ringFlips c M k = (univ.filter fun i => ofLex (c k).2 i = true).image
      fun i : Fin (m + 1) => (((c k).1 + ((i : ℕ) : ℤ) : ℤ) : ZMod (2 * M)) := by
    unfold ringFlips flipSet moveSites
    rw [Finset.image_image, Finset.image_image]
    rfl
  rw [e, sum_image, sum_filter]
  intro i _ j _ h
  have hi := i.isLt
  have hj := j.isLt
  have := cast_inj_near (m := m) hmM (x := (c k).1) (y := ((i : ℕ) : ℤ)) (z := ((j : ℕ) : ℤ))
    (by omega) (by omega) h
  exact Fin.ext (by omega)

/-- A move that keeps the number of particles keeps the number of empty places. -/
theorem card_false_flipOcc [NeZero (2 * M)] (hmM : 4 * m + 4 < 2 * M) (k : Fin (n + 1))
    (τ : ZMod (2 * M) → Bool) (b : moveBal (c k).2 (occCfg c M k τ) = 0) :
    (univ.filter fun i => flipOcc c M k τ i = false).card =
      (univ.filter fun i => τ i = false).card := by
  have split : ∀ σ : ZMod (2 * M) → Bool, ((univ.filter fun i => σ i = false).card : ℤ) =
      ∑ z, (1 - if σ z = true then (1 : ℤ) else 0) := by
    intro σ
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun z _ => ?_
    cases σ z <;> simp
  have diff : ∀ z, (if flipOcc c M k τ z = true then (1 : ℤ) else 0) =
      (if τ z = true then (1 : ℤ) else 0) +
        if z ∈ ringFlips c M k then (if τ z then -1 else 1) else 0 := by
    intro z
    unfold flipOcc
    by_cases d : z ∈ ringFlips c M k
    · rw [decide_eq_true d, if_pos d]
      cases τ z <;> simp
    · rw [decide_eq_false d, if_neg d, Bool.xor_false, add_zero]
  have zero : ∑ z, (if z ∈ ringFlips c M k then (if τ z then (-1 : ℤ) else 1) else 0) = 0 := by
    rw [sum_ite_mem, Finset.univ_inter, sum_ringFlips c hmM]
    exact b
  have : ((univ.filter fun i => flipOcc c M k τ i = false).card : ℤ) =
      ((univ.filter fun i => τ i = false).card : ℤ) := by
    rw [split, split]
    simp only [diff, sum_sub_distrib, sum_add_distrib, zero, add_zero]
  exact_mod_cast this

/-- The clocks of the ring are the places and the types. -/
theorem sum_loop (hc : IsLoop c M) [NeZero (2 * M)]
    (F : ZMod (2 * M) → Lex (Pattern m) → ℝ) :
    ∑ k, F (((c k).1 : ℤ) : ZMod (2 * M)) (c k).2 = ∑ x : ZMod (2 * M), ∑ w ∈ moveTypes m, F x w := by
  have hM : 0 < M := by
    have := NeZero.ne (2 * M)
    omega
  have hclock := fun k => (hc.mem (c k)).1 ⟨k, rfl⟩
  rw [← sum_product' univ (moveTypes m) F]
  refine sum_bij (fun k _ => ((((c k).1 : ℤ) : ZMod (2 * M)), (c k).2))
    (fun k _ => mem_product.2 ⟨Finset.mem_univ _, (hclock k).2⟩) (fun a _ b _ e => ?_)
    (fun z hz => ?_) (fun _ _ => rfl)
  · rw [Prod.mk.injEq] at e
    have h := rep_congr e.1
    rw [rep_of_mem (hclock a).1.1 (hclock a).1.2,
      rep_of_mem (hclock b).1.1 (hclock b).1.2] at h
    exact hc.injective (Prod.ext h e.2)
  · obtain ⟨x, w⟩ := z
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective x
    have bounds : -(M : ℤ) ≤ rep M y ∧ rep M y < M := by
      unfold rep
      have h1 := Int.emod_nonneg (y + M) (b := ((2 * M : ℕ) : ℤ)) (by omega)
      have h2 := Int.emod_lt_of_pos (y + M) (b := ((2 * M : ℕ) : ℤ)) (by omega)
      omega
    obtain ⟨k, hk⟩ := (hc.mem (rep M y, w)).2 ⟨bounds, (mem_product.1 hz).2⟩
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [hk]
    exact Prod.ext ((rep_cast y).trans hy) rfl

theorem rate_occRings (hV : Admissible m V) (e : Fin (n + 1) × Seen m) :
    (occRings c V M).rate e = generalRate m V (c e.1).2 (localCfg e.2) := by
  change (generalRule m V).bound * accept V c e.1 e.2 = _
  unfold accept
  exact mul_div_cancel₀ _ (bound_pos (V := V)).ne'

/-- The generator of clock `k` on the occupations. -/
theorem sum_occRings (hV : Admissible m V) (f : (ZMod (2 * M) → Bool) → ℝ)
    (τ : ZMod (2 * M) → Bool) :
    ∑ e, (occRings c V M).rate e * (f ((occRings c V M).move e τ) - f τ) =
      ∑ k, generalRate m V (c k).2 (occCfg c M k τ) * (f (flipOcc c M k τ) - f τ) := by
  have hm := hV.one_le
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (occSeen c M k τ)]
  · rw [rate_occRings c hV]
    change _ * (f (if occSeen c M k τ = occSeen c M k τ then flipOcc c M k τ else τ) - f τ) = _
    rw [if_pos rfl]
    congr 1
    exact generalRate_congr hm fun y a b => localCfg_occSeen c k τ a b
  · intro q _ hq
    change _ * (f (if occSeen c M k τ = q then flipOcc c M k τ else τ) - f τ) = 0
    rw [if_neg (Ne.symm hq), sub_self, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The uniform law on closed paths is invariant.** -/
theorem ringAverage_semi [NeZero (2 * M)] (hV : Admissible m V) (hc : IsLoop c M)
    (hmM : 4 * m + 4 < 2 * M) (t : ℝ) (obs : (ZMod (2 * M) → Bool) → ℝ) :
    ringAverage (2 * M)
        ((rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound).semi t
          (fun h => obs (occupation h))) =
      ringAverage (2 * M) (fun h => obs (occupation h)) := by
  classical
  have hm := hV.one_le
  set R := rulesOf (accept V c) (ringMove c M) (ringSeen c M) (generalRule m V).bound with hR
  set T := occRings c V M with hT
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ τ, |obs τ| ≤ B := by
    refine ⟨∑ τ, |obs τ|, fun τ => ?_⟩
    exact single_le_sum (f := fun y => |obs y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)
  have semi : ∀ h, R.semi t (fun h => obs (occupation h)) h = T.semi t obs (occupation h) := by
    intro h
    refine semi_comp R T occupation (fun _ => rfl) (fun e g ne => ?_) hB t h
    have ne' : generalRate m V (c e.1).2 (localCfg e.2) ≠ 0 := by
      rw [← rate_occRings c (M := M) hV]
      exact ne
    have es : ringSeen c M e.1 g = occSeen c M e.1 (occupation g) := rfl
    change occupation (if ringSeen c M e.1 g = e.2 then ringMove c M e.1 g else g) =
      if occSeen c M e.1 (occupation g) = e.2 then flipOcc c M e.1 (occupation g)
        else occupation g
    rw [es]
    by_cases hq : occSeen c M e.1 (occupation g) = e.2
    swap
    · rw [if_neg hq, if_neg hq]
    rw [if_pos hq, if_pos hq]
    have same : ∀ y : ℤ, -(m : ℤ) ≤ y → y ≤ m →
        localCfg e.2 y = seen g (((c e.1).1 : ℤ) : ZMod (2 * M)) y := by
      intro y a b
      rw [← hq, localCfg_occSeen c e.1 _ a b]
      change occ g (((c e.1).1 + y : ℤ) : ZMod (2 * M)) = _
      rw [Int.cast_add]
      rfl
    have bal : moveBal (c e.1).2 (seen g (((c e.1).1 : ℤ) : ZMod (2 * M))) = 0 := by
      rw [← moveBal_congr same]
      exact moveBal_eq_zero hV ((hc.mem (c e.1)).1 ⟨e.1, rfl⟩).2 ne'
    funext z
    change occ (moveH (((c e.1).1 : ℤ) : ZMod (2 * M)) (c e.1).2 g) z =
      xor (occ g z) (decide (z ∈ ringFlips c M e.1))
    rw [(occ_moveH hmM bal).1 z]
    congr 1
    refine decide_eq_decide.2 ?_
    constructor
    · rintro ⟨i, hi, ei⟩
      refine mem_image.2 ⟨(c e.1).1 + ((i : ℕ) : ℤ), mem_image_of_mem _ ?_, ?_⟩
      · exact (mem_moveSites _ _).2 ⟨i, hi, rfl⟩
      · rw [ei, Int.cast_add, Int.cast_natCast]
    · intro hz
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hy
      obtain ⟨i, hi, rfl⟩ := (mem_moveSites _ _).1 hd
      exact ⟨i, hi, by rw [Int.cast_add, Int.cast_natCast]⟩
  have fin : {h : RingHeight (2 * M) | h.1 0 = 0}.Finite :=
    (finite_heights (N := 2 * M) 0).subset fun h hh => by
      change |h.1 0| ≤ 0
      rw [show h.1 0 = 0 from hh, abs_zero]
  set w : (ZMod (2 * M) → Bool) → ℝ :=
    fun τ => if (univ.filter fun i => τ i = false).card = M then 1 else 0 with hw
  -- exactly one closed path for each balanced occupation
  have count : ∀ τ, (((fin.toFinset.filter fun h => occupation h = τ).card : ℕ) : ℝ) = w τ := by
    intro τ
    set U : Finset (ZMod (2 * M)) := univ.filter fun i => τ i = false with hU
    have ups_eq : ∀ h : RingHeight (2 * M), occupation h = τ ↔ ups h = U := by
      intro h
      have down : ∀ i, occupation h i = false ↔ i ∈ ups h := by
        intro i
        unfold occupation
        rw [decide_eq_false_iff_not, ← h.2.not_up, not_not]
        simp only [ups, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl
        ext i
        rw [hU, Finset.mem_filter, ← down]
        simp
      · intro e
        funext i
        have : occupation h i = false ↔ τ i = false := by
          rw [down, e, hU, Finset.mem_filter]
          simp
        revert this
        cases occupation h i <;> cases τ i <;> simp
    have card : (fin.toFinset.filter fun h => occupation h = τ).card =
        Nat.card {h : RingHeight (2 * M) // h.1 0 = 0 ∧ ups h ∩ univ = U} := by
      refine (Nat.subtype_card _ fun h => ?_).symm
      rw [Finset.mem_filter, fin.mem_toFinset, mem_setOf_eq, ups_eq, Finset.inter_univ]
    rw [card]
    by_cases hb : U.card = M
    · rw [hw]
      simp only [← hU, if_pos hb]
      have h := card_paths (N := 2 * M) (u := 0) ⟨0, rfl⟩ rfl (subset_univ U) hb.le
      rw [h, card_univ, ZMod.card, hb, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one]
    · rw [hw]
      simp only [← hU, if_neg hb]
      have : IsEmpty {h : RingHeight (2 * M) // h.1 0 = 0 ∧ ups h ∩ univ = U} := by
        refine ⟨fun h => hb ?_⟩
        have e := h.2.2
        rw [Finset.inter_univ] at e
        have := card_ups h.1
        rw [e] at this
        omega
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have sums : ∀ ψ : (ZMod (2 * M) → Bool) → ℝ,
      (∑' h : RingHeight (2 * M), if h.1 0 = 0 then ψ (occupation h) else 0) =
        ∑ τ, w τ * ψ τ := by
    intro ψ
    rw [tsum_eq_sum (s := fin.toFinset)
      (f := fun h : RingHeight (2 * M) => if h.1 0 = 0 then ψ (occupation h) else 0)
      (fun h hh => if_neg fun a => hh (fin.mem_toFinset.2 a))]
    have e0 : ∀ h ∈ fin.toFinset,
        (if h.1 0 = 0 then ψ (occupation h) else 0) = ψ (occupation h) :=
      fun h hh => if_pos (show h.1 0 = 0 from fin.mem_toFinset.1 hh)
    rw [sum_congr rfl e0,
      ← sum_fiberwise_of_maps_to (g := fun h => occupation h) (t := univ) (fun h _ => Finset.mem_univ _)]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_congr rfl fun h hh => congrArg ψ (Finset.mem_filter.1 hh).2, sum_const, nsmul_eq_mul,
      count]
  -- the weight and the rate of a move, before and after it
  have keep : ∀ k τ, w (flipOcc c M k τ) *
        generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) =
      w τ * generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) := by
    intro k τ
    by_cases z : generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) = 0
    · rw [z, mul_zero, mul_zero]
    have b := moveBal_eq_zero hV ((hc.mem (c k)).1 ⟨k, rfl⟩).2 z
    have h := card_false_flipOcc c hmM k (flipOcc c M k τ) b
    rw [flipOcc_flipOcc] at h
    simp only [hw, h]
  have balance : ∀ τ, w τ ≠ 0 →
      ∑ k, generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) =
        ∑ k, generalRate m V (c k).2 (occCfg c M k τ) := by
    intro τ hτ
    have pos : 0 < (fin.toFinset.filter fun h => occupation h = τ).card := by
      refine Nat.pos_of_ne_zero fun z => hτ ?_
      rw [← count, z, Nat.cast_zero]
    obtain ⟨g, hg⟩ := card_pos.1 pos
    have hg' := (mem_filter.1 hg).2
    have e1 : ∀ k, generalRate m V (c k).2 (occCfg c M k τ) =
        generalRate m V (c k).2 (seen g (((c k).1 : ℤ) : ZMod (2 * M))) := by
      intro k
      refine generalRate_congr hm fun y _ _ => ?_
      unfold occCfg
      rw [← hg', Int.cast_add]
      rfl
    have e2 : ∀ k, generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) =
        generalRate m V (c k).2 (flipSites (seen g (((c k).1 : ℤ) : ZMod (2 * M)))
          (moveSites m (c k).2)) := by
      intro k
      refine generalRate_congr hm fun y a b => ?_
      have es : τ (((c k).1 + y : ℤ) : ZMod (2 * M)) =
          seen g (((c k).1 : ℤ) : ZMod (2 * M)) y := by
        rw [← hg', Int.cast_add]
        rfl
      unfold occCfg flipOcc flipSites
      rw [es]
      have hf := mem_ringFlips c hmM k a b
      by_cases d : y ∈ moveSites m (c k).2
      · rw [decide_eq_true (hf.2 d), if_pos d, Bool.xor_true]
      · rw [decide_eq_false fun a => d (hf.1 a), if_neg d, Bool.xor_false]
    rw [sum_congr rfl fun k _ => e2 k, sum_congr rfl fun k _ => e1 k,
      sum_loop c hc (fun x u => generalRate m V u (flipSites (seen g x) (moveSites m u))),
      sum_loop c hc (fun x u => generalRate m V u (seen g x))]
    exact (balance_rates hV g).symm
  have gen : ∀ f : (ZMod (2 * M) → Bool) → ℝ,
      ∑ τ, w τ * ∑ e, T.rate e * (f (T.move e τ) - f τ) = 0 := by
    intro f
    have e1 : ∀ τ, w τ * ∑ e, T.rate e * (f (T.move e τ) - f τ) =
        ∑ k, (w τ * generalRate m V (c k).2 (occCfg c M k τ) * f (flipOcc c M k τ) -
          w τ * f τ * generalRate m V (c k).2 (occCfg c M k τ)) := by
      intro τ
      rw [hT, sum_occRings c hV, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have e2 : ∀ k, ∑ τ, w τ * generalRate m V (c k).2 (occCfg c M k τ) * f (flipOcc c M k τ) =
        ∑ τ, w τ * f τ * generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) := by
      intro k
      have inv : Function.Involutive (flipOcc c M k) := flipOcc_flipOcc c k
      rw [← Equiv.sum_comp (inv.toPerm _)
        (fun τ => w τ * generalRate m V (c k).2 (occCfg c M k τ) * f (flipOcc c M k τ))]
      refine sum_congr rfl fun τ _ => ?_
      change w (flipOcc c M k τ) * generalRate m V (c k).2 (occCfg c M k (flipOcc c M k τ)) *
        f (flipOcc c M k (flipOcc c M k τ)) = _
      rw [flipOcc_flipOcc, keep]
      ring
    rw [sum_congr rfl fun τ _ => e1 τ, sum_comm]
    simp only [sum_sub_distrib]
    rw [sum_congr rfl fun k _ => e2 k, sub_eq_zero, sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    rw [← mul_sum, ← mul_sum]
    by_cases z : w τ = 0
    · rw [z, zero_mul, zero_mul, zero_mul]
    · rw [balance τ z]
  unfold ringAverage
  congr 1
  have a := sums (T.semi t obs)
  have b := sums obs
  have l : (∑' h : RingHeight (2 * M),
        if h.1 0 = 0 then R.semi t (fun h => obs (occupation h)) h else 0) =
      ∑' h : RingHeight (2 * M), if h.1 0 = 0 then T.semi t obs (occupation h) else 0 :=
    tsum_congr fun h => by rw [semi]
  rw [l, a]
  exact (sum_semi_eq T w gen t obs).trans b.symm

end FiniteRangeExclusion.Bridge.Dep
