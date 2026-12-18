/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Price.Boxes

/-!
# Prices with the time turned around

Hear the clocks backwards through the first `n` units of time (`turn n ω`).  This has two
properties.

* Independent Poisson clocks heard backwards are independent Poisson clocks (`map_turn`).
* A way from `x` to `y`, followed backwards, is a way from `y` to `x`.  It meets the same rings, and
  its steps to the right are now steps to the left.  So the price from `y` to `x` in the time turned
  around, with the prices `a` and `b` of the steps exchanged, is the price from `x` to `y`
  (`price_turn`).

The second property needs that no clock rings at a rational moment of a unit of time (`Between`),
since a ring at the end of a part of a unit counts for this part, and backwards it would count for
the next one.  With probability one there is no such ring (`ae_between`).

`price_turn` is an equation for each such reading `ω`, for all places, times and regions at once.
So the prices from many places to many places have the same joint law in both directions, if the
prices of the steps to the right and to the left are exchanged.

In a height of K-exclusion ways run from the start of the heights to the place where one looks.
With the time turned around they run from this place into the past.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading ae_forall_ring field poissonClock)

variable {a b : ℝ} {n : ℕ} {ω : Blocks}

/-! ### One clock -/

/-- The rings of a clock in one unit of time, heard backwards. -/
def backwards (r : Reading) : Reading :=
  ⟨r.1, fun j ↦ 1 - r.2 j⟩

theorem backwards_backwards (r : Reading) : backwards (backwards r) = r :=
  Sigma.ext rfl (heq_of_eq (funext fun j ↦ sub_sub_cancel 1 (r.2 j)))

theorem measurable_one_sub : Measurable fun v : ℝ ↦ 1 - v :=
  measurable_const.sub measurable_id

theorem measurable_backwards : Measurable backwards :=
  measurable_retime measurable_one_sub

theorem map_one_sub : (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun v ↦ 1 - v) =
    volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  have h2 : (fun v : ℝ ↦ 1 - v) ⁻¹' Set.Ioc 0 1 = Set.Ico 0 1 := by
    ext v
    constructor
    · intro h
      have h3 : 0 < 1 - v ∧ 1 - v ≤ 1 := h
      exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
    · intro h
      have h3 : 0 < 1 - v ∧ 1 - v ≤ 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
      exact h3
  rw [h2, restrict_Ico_eq_restrict_Ioc] at h1
  exact h1.map_eq

/-- **A Poisson clock heard backwards is a Poisson clock.** -/
theorem map_backwards : (poissonClock (volume.restrict (Set.Ioc (0 : ℝ) 1))).map backwards =
    poissonClock (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  (map_poissonClock _ measurable_one_sub).trans (congrArg poissonClock map_one_sub)

/-- The clock does not ring at a rational moment of the unit of time. -/
def OffBeat (r : Reading) : Prop :=
  ∀ (j : Fin r.1) (q : ℚ), r.2 j ≠ (q : ℝ)

theorem OffBeat.backwards {r : Reading} (hr : OffBeat r) : OffBeat (backwards r) := by
  intro j q h
  have h1 : 1 - r.2 j = (q : ℝ) := h
  refine hr j (1 - q) ?_
  rw [Rat.cast_sub, Rat.cast_one]
  linarith

/-- A part of the unit of time has the same rings, if it is heard backwards. -/
theorem rings_backwards {r : Reading} {s t : ℝ} (hs : ∀ j, r.2 j ≠ s) (ht : ∀ j, r.2 j ≠ t) :
    rings (backwards r) (1 - t) (1 - s) = rings r s t := by
  have each : ∀ j : Fin r.1,
      (1 - t < 1 - r.2 j ∧ 1 - r.2 j ≤ 1 - s) ↔ (s < r.2 j ∧ r.2 j ≤ t) := by
    intro j
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨lt_of_le_of_ne (by linarith) (hs j).symm, by linarith⟩
    · rintro ⟨h1, h2⟩
      have h3 : r.2 j < t := lt_of_le_of_ne h2 (ht j)
      exact ⟨by linarith, by linarith⟩
  have key : (Finset.univ.filter fun j : Fin r.1 ↦ 1 - t < 1 - r.2 j ∧ 1 - r.2 j ≤ 1 - s) =
      Finset.univ.filter fun j : Fin r.1 ↦ s < r.2 j ∧ r.2 j ≤ t :=
    Finset.filter_congr fun j _ ↦ each j
  have h := congrArg Finset.card key
  first
  | exact h
  | trace "rings_backwards: second way"
    unfold rings
    refine Finset.card_bij (fun j _ ↦ j) (fun j hj ↦ ?_) (fun _ _ _ _ e ↦ e) fun j hj ↦ ⟨j, ?_, rfl⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (each j).1 (Finset.mem_filter.1 hj).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (each j).2 (Finset.mem_filter.1 hj).2⟩

/-! ### Ways through one unit of time -/

theorem toll_back (a b : ℝ) (x y : ℤ) : toll b a y x = toll a b x y :=
  max_comm _ _

/-- A way through a unit of time, followed backwards. -/
def wayBack (w : Way) : Way :=
  ⟨w.1, fun j ↦ w.2 j.rev⟩

/-- **A way followed backwards has the same price,** if steps to the right and to the left change
their prices. -/
theorem wayPrice_back (a b : ℝ) {r : ℤ → Reading} (hr : ∀ i, OffBeat (r i)) (x y : ℤ) (w : Way) :
    wayPrice b a (fun i ↦ backwards (r i)) y x (wayBack w) = wayPrice a b r x y w := by
  obtain ⟨k, p⟩ := w
  have hk : (0 : ℝ) < (k : ℝ) + 1 := Nat.cast_add_one_pos k
  have h1 : ∑ j : Fin (k + 1), (rings (backwards (r (p j.rev))) ((j : ℕ) / ((k : ℝ) + 1))
      (((j : ℕ) + 1) / ((k : ℝ) + 1)) : ℝ) = ∑ j : Fin (k + 1), (rings (r (p j))
        ((j : ℕ) / ((k : ℝ) + 1)) (((j : ℕ) + 1) / ((k : ℝ) + 1)) : ℝ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    change (rings (backwards (r (p j.rev))) (((j : ℕ) : ℝ) / ((k : ℝ) + 1))
      ((((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ) =
        (rings (r (p j.rev)) ((((j.rev : Fin (k + 1)) : ℕ) : ℝ) / ((k : ℝ) + 1))
          (((((j.rev : Fin (k + 1)) : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ)
    have e1 : ((j.rev : Fin (k + 1)) : ℕ) + (j : ℕ) = k := by
      have h2 : (j : ℕ) < k + 1 := j.2
      have h3 : ((j.rev : Fin (k + 1)) : ℕ) = k + 1 - ((j : ℕ) + 1) := Fin.val_rev j
      omega
    have e2 : (((j.rev : Fin (k + 1)) : ℕ) : ℝ) + ((j : ℕ) : ℝ) = k := by
      rw [← Nat.cast_add, e1]
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ((j.rev : Fin (k + 1)) : ℕ) := ⟨_, rfl⟩
    rw [← hi] at e2 ⊢
    have e3 : ((j : ℕ) : ℝ) / ((k : ℝ) + 1) = 1 - ((i : ℝ) + 1) / ((k : ℝ) + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hk.ne']
      linarith
    have e4 : (((j : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 - (i : ℝ) / ((k : ℝ) + 1) := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hk.ne']
      linarith
    rw [e3, e4]
    refine congrArg (Nat.cast (R := ℝ)) (rings_backwards (fun j' h ↦ ?_) fun j' h ↦ ?_)
    · exact hr (p j.rev) j' ((i : ℚ) / ((k : ℚ) + 1)) (h.trans (by simp))
    · exact hr (p j.rev) j' (((i : ℚ) + 1) / ((k : ℚ) + 1)) (h.trans (by simp))
  have h2 : ∑ j : Fin k, toll b a (p j.castSucc.rev) (p j.succ.rev) =
      ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    change toll b a (p j.castSucc.rev) (p j.succ.rev) = toll a b (p j.rev.castSucc) (p j.rev.succ)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact toll_back a b _ _
  have h3 : toll b a y (p (Fin.rev 0)) = toll a b (p (Fin.last k)) y := by
    rw [Fin.rev_zero]
    exact toll_back a b _ _
  have h4 : toll b a (p (Fin.last k).rev) x = toll a b x (p 0) := by
    rw [Fin.rev_last]
    exact toll_back a b _ _
  have h5 : wayPrice b a (fun i ↦ backwards (r i)) y x (wayBack ⟨k, p⟩) =
      toll b a y (p (Fin.rev 0)) +
        ((∑ j : Fin (k + 1), (rings (backwards (r (p j.rev))) ((j : ℕ) / ((k : ℝ) + 1))
          (((j : ℕ) + 1) / ((k : ℝ) + 1)) : ℝ)) +
          ∑ j : Fin k, toll b a (p j.castSucc.rev) (p j.succ.rev)) +
        toll b a (p (Fin.last k).rev) x := rfl
  rw [h5, h1, h2, h3, h4, wayPrice_mk]
  ring

theorem unitCost_back (a b : ℝ) (A : Set ℤ) {r : ℤ → Reading} (hr : ∀ i, OffBeat (r i))
    (x y : ℤ) : unitCost b a A (fun i ↦ backwards (r i)) y x = unitCost a b A r x y := by
  refine le_antisymm (le_iInf fun w ↦ ?_) (le_iInf fun w ↦ ?_)
  · refine iInf_le_of_le ⟨wayBack w.1, fun j ↦ w.2 j.rev⟩ ?_
    exact (congrArg ENNReal.ofReal (wayPrice_back a b hr x y w.1)).le
  · refine iInf_le_of_le ⟨wayBack w.1, fun j ↦ w.2 j.rev⟩ ?_
    have h1 := wayPrice_back b a (fun i ↦ (hr i).backwards) y x w.1
    simp only [backwards_backwards] at h1
    exact (congrArg ENNReal.ofReal h1).le

theorem unitCost_le_toll_add (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set ℤ) (r : ℤ → Reading)
    (x y z : ℤ) :
    unitCost a b A r x z ≤ ENNReal.ofReal (toll a b x y) + unitCost a b A r y z := by
  unfold unitCost
  rw [ENNReal.add_iInf]
  refine le_iInf fun w ↦ iInf_le_of_le w ?_
  rw [← ENNReal.ofReal_add (toll_nonneg ha hb x y)
    ((toll_nonneg ha hb y z).trans (toll_le_wayPrice a b r y z w))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := toll_triangle a b x y (w.1.2 0)
  unfold wayPrice
  linarith

/-- The least price through one unit of time. -/
theorem cost_one (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m : ℕ) (x y : ℤ) :
    cost a b A ω m 1 x y = unitCost a b {i | (i, m) ∈ A} (fun i ↦ ω (i, m)) x y := by
  have h1 : cost a b A ω m 1 x y = ⨅ z, ENNReal.ofReal (toll a b x z) +
      unitCost a b {i | (i, m) ∈ A} (fun i ↦ ω (i, m)) z y := rfl
  rw [h1]
  refine le_antisymm (iInf_le_of_le x (le_of_eq ?_)) (le_iInf fun z ↦ ?_)
  · rw [toll_self, ENNReal.ofReal_zero, zero_add]
  · exact unitCost_le_toll_add ha hb _ _ x z y

/-! ### All clocks -/

/-- The units of time from `0` to `n - 1` in the opposite order. -/
def back (n k : ℕ) : ℕ :=
  if k < n then n - 1 - k else k

theorem back_of_lt {k : ℕ} (h : k < n) : back n k = n - 1 - k :=
  if_pos h

theorem back_back (n k : ℕ) : back n (back n k) = k := by
  by_cases h : k < n
  · rw [back_of_lt h, back_of_lt (show n - 1 - k < n by omega)]
    omega
  · have h1 : back n k = k := if_neg h
    rw [h1, h1]

/-- The units of time from `0` to `n - 1` in the opposite order, and every clock heard backwards.
The units from `n` on keep their places; they play no role for ways through the first `n` units. -/
def turn (n : ℕ) (ω : Blocks) : Blocks :=
  fun e ↦ backwards (ω (e.1, back n e.2))

/-- The region `A` in the time turned around. -/
def turned (n : ℕ) (A : Set (ℤ × ℕ)) : Set (ℤ × ℕ) :=
  {e | (e.1, back n e.2) ∈ A}

theorem turn_turn (n : ℕ) (ω : Blocks) : turn n (turn n ω) = ω := by
  funext e
  change backwards (backwards (ω (e.1, back n (back n e.2)))) = ω e
  rw [back_back, backwards_backwards]

theorem measurable_order (n : ℕ) :
    Measurable fun (ω : Blocks) (e : ℤ × ℕ) ↦ ω (e.1, back n e.2) :=
  measurable_pi_iff.2 fun e ↦ measurable_pi_apply (e.1, back n e.2)

theorem measurable_turn (n : ℕ) : Measurable (turn n) :=
  measurable_pi_iff.2 fun e ↦ measurable_backwards.comp (measurable_pi_apply (e.1, back n e.2))

theorem map_order (n : ℕ) :
    blockLaw.map (fun (ω : Blocks) (e : ℤ × ℕ) ↦ ω (e.1, back n e.2)) = blockLaw := by
  have h : Function.Injective fun e : ℤ × ℕ ↦ (e.1, back n e.2) := by
    intro e e' he
    have h0 : (e.1, back n e.2) = (e'.1, back n e'.2) := he
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have h3 := congrArg (back n) h2
    rw [back_back, back_back] at h3
    exact Prod.ext h1 h3
  unfold blockLaw field
  exact Measure.map_infinitePi_infinitePi_of_inj h

/-- **Independent Poisson clocks heard backwards are independent Poisson clocks.** -/
theorem map_turn (n : ℕ) : blockLaw.map (turn n) = blockLaw := by
  have h1 : Measurable fun (ω : Blocks) (e : ℤ × ℕ) ↦ backwards (ω e) :=
    measurable_pi_iff.2 fun e ↦ measurable_backwards.comp (measurable_pi_apply e)
  have h2 : blockLaw.map (fun (ω : Blocks) (e : ℤ × ℕ) ↦ backwards (ω e)) = blockLaw := by
    unfold blockLaw field
    exact (Measure.infinitePi_map_pi _ (f := fun _ : ℤ × ℕ ↦ backwards)
      fun _ ↦ measurable_backwards).trans
        (congrArg Measure.infinitePi (funext fun _ ↦ map_backwards))
  have h3 := Measure.map_map (μ := blockLaw) h1 (measurable_order n)
  rw [map_order, h2] at h3
  exact h3.symm

/-- A mean is the same if the clocks are heard backwards. -/
theorem integral_turn {F : Blocks → ℝ} (hF : Measurable F) (n : ℕ) :
    ∫ ω, F (turn n ω) ∂blockLaw = ∫ ω, F ω ∂blockLaw := by
  have h1 := integral_map (μ := blockLaw) (measurable_turn n).aemeasurable
    (hF.aestronglyMeasurable (μ := blockLaw.map (turn n)))
  rw [map_turn] at h1
  exact h1.symm

/-- No clock rings at a rational moment of its unit of time. -/
def Between (ω : Blocks) : Prop :=
  ∀ e, OffBeat (ω e)

theorem Between.turn (hω : Between ω) (n : ℕ) : Between (turn n ω) :=
  fun e ↦ (hω (e.1, back n e.2)).backwards

/-- With probability one no clock rings at a rational moment of its unit of time. -/
theorem ae_between : ∀ᵐ ω ∂blockLaw, Between ω := by
  have h0 : (Set.range fun q : ℚ ↦ (q : ℝ)).Countable := Set.countable_range _
  change ∀ᵐ ω ∂blockLaw, ∀ e, OffBeat (ω e)
  refine ae_all_iff.2 fun e ↦ ?_
  have h1 : ∀ᵐ v ∂volume.restrict (Set.Ioc (0 : ℝ) 1), v ∉ Set.range fun q : ℚ ↦ (q : ℝ) :=
    h0.ae_notMem _
  have h2 := ae_forall_ring (fun _ : ℤ × ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) e
    (Q := fun v _ ↦ v ∉ Set.range fun q : ℚ ↦ (q : ℝ)) (measurable_fst h0.measurableSet.compl)
    (h1.mono fun _ hv ↦ ae_of_all _ fun _ ↦ hv)
  exact h2.mono fun ω h j q hq ↦ h j ⟨q, hq.symm⟩

/-! ### Clocks that are silent -/

theorem hush_turn (n : ℕ) (A : Set (ℤ × ℕ)) (ω : Blocks) :
    hush (turned n A) (turn n ω) = turn n (hush A ω) := by
  funext e
  change hush (turned n A) (turn n ω) e = backwards (hush A ω (e.1, back n e.2))
  by_cases he : (e.1, back n e.2) ∈ A
  · have h1 : e ∈ turned n A := he
    rw [hush_of_mem h1, hush_of_mem he]
    rfl
  · have h1 : e ∉ turned n A := he
    rw [hush_of_notMem h1, hush_of_notMem he]
    exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ i.elim0))

/-- In the time turned around the clocks at the places in `s` are the same clocks. -/
theorem hush_columns_turn (n : ℕ) (s : Finset ℤ) (ω : Blocks) :
    hush (columns s) (turn n ω) = turn n (hush (columns s) ω) :=
  hush_turn n (columns s) ω

theorem Between.hush (hω : Between ω) (A : Set (ℤ × ℕ)) : Between (hush A ω) := by
  intro e
  by_cases he : e ∈ A
  · rw [hush_of_mem he]
    exact hω e
  · rw [hush_of_notMem he]
    exact fun j ↦ j.elim0

/-! ### Prices -/

theorem cost_turn (ha : 0 ≤ a) (hb : 0 ≤ b) (hω : Between ω) (A : Set (ℤ × ℕ)) (n k : ℕ) :
    ∀ m m' : ℕ, m + k + m' = n → ∀ x y,
      cost b a (turned n A) (turn n ω) m' k y x = cost a b A ω m k x y := by
  induction k with
  | zero =>
    intro m m' _ x y
    rw [cost_zero, cost_zero, toll_back]
  | succ k ih =>
    intro m m' h x y
    have e1 : cost b a (turned n A) (turn n ω) m' (k + 1) y x =
        ⨅ z, cost b a (turned n A) (turn n ω) m' 1 y z +
          cost b a (turned n A) (turn n ω) (m' + 1) k z x := by
      rw [Nat.add_comm k 1]
      exact cost_add hb ha (turned n A) (turn n ω) m' 1 k y x
    rw [e1, cost_succ]
    refine iInf_congr fun z ↦ ?_
    rw [ih m (m' + 1) (by omega) x z, cost_one hb ha]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) rfl ?_)
    have e2 : back n m' = m + k := by
      rw [back_of_lt (show m' < n by omega)]
      omega
    have e3 : {i : ℤ | (i, m') ∈ turned n A} = {i | (i, m + k) ∈ A} := by
      ext i
      change (i, back n m') ∈ A ↔ (i, m + k) ∈ A
      rw [e2]
    have e4 : (fun i ↦ turn n ω (i, m')) = fun i ↦ backwards (ω (i, m + k)) := by
      funext i
      change backwards (ω (i, back n m')) = backwards (ω (i, m + k))
      rw [e2]
    rw [e3, e4]
    exact unitCost_back a b _ (fun i ↦ hω (i, m + k)) z y

/-- **Prices with the time turned around.**  Let `m`, `k` and `m'` be the times before, during and
after a way, `n` together.  The price from `x` to `y` is the price from `y` to `x` with the clocks
heard backwards, if steps to the right and to the left change their prices. -/
theorem price_turn (ha : 0 ≤ a) (hb : 0 ≤ b) (hω : Between ω) (A : Set (ℤ × ℕ)) {m k m' n : ℕ}
    (h : m + k + m' = n) (x y : ℤ) :
    price b a (turned n A) (turn n ω) m' k y x = price a b A ω m k x y :=
  congrArg ENNReal.toReal (cost_turn ha hb hω A n k m m' h x y)

/-- The same for ways through all units of time, with all clocks. -/
theorem price_turn_univ (ha : 0 ≤ a) (hb : 0 ≤ b) (hω : Between ω) (n : ℕ) (x y : ℤ) :
    price b a Set.univ (turn n ω) 0 n y x = price a b Set.univ ω 0 n x y :=
  price_turn ha hb hω Set.univ (by omega) x y

end KExclusionFlux.KExclusion.Price
