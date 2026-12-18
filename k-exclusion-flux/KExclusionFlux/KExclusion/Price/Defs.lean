/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.Growth.Line.Field
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Prices of ways through independent rings

Every place `i` of `ℤ` has a clock that rings at rate one.  A *way* runs forward in time from place
to place.  It pays one for each ring at the place where it is, `a` for a step to the right and `b`
for a step to the left.  The *price* from one point of space and time to a later one is the least
price of a way between them.  With `a + b = K` the heights of K-exclusion are least values of such
prices; this is not in this file.

*Time in units.*  `Blocks` lists for every place `i` and every whole number `n` the rings in the
unit of time number `n`, each at a time in `(0, 1]` from the beginning of this unit.  All these
lists are independent and have the same law (`blockLaw`).

*Ways through one unit.*  A `Way` cuts the unit into finitely many equal parts and spends each part
at one place.  There are only countably many such ways, so the price is a measurable function,
without any exceptional readings of the clocks.

*Regions.*  `price a b A ω m n x y` is the least price from the place `x` at the time `m` to the
place `y` at the time `m + n`, if the way may listen only to the clocks in the region `A`, a set of
pairs of a place and a unit of time.  It depends on the rings in `A` only (`price_congr`).

* `price_add_le`, `exists_split`: prices add up along a way.
* `price_le_price`: a larger region has smaller prices.
* `toll_le_price`: a way pays at least for its steps.
* `price_le_add_toll`, `price_le_toll_add`: moving one end costs at most the steps.
* `price_shift`, `map_shift`: all places and all units of time are alike.

Prices of this kind are due to T. Seppäläinen (Ann. Probab. 27 (1999), 361-415).
-/

@[expose] public section

set_option autoImplicit false

open Finset MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

open Growth.Line (Reading field measurableSet_rings)

/-! ### The clocks -/

/-- What all clocks show, in units of time: the entry `(i, n)` lists the rings of the place `i` in
the unit of time number `n`, at times in `(0, 1]` from its beginning. -/
abbrev Blocks : Type :=
  ℤ × ℕ → Reading

/-- The law of the clocks: independent Poisson processes with rate one. -/
noncomputable def blockLaw : Measure Blocks :=
  field fun _ : ℤ × ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)

instance isProbabilityMeasure_blockLaw : IsProbabilityMeasure blockLaw := by
  unfold blockLaw
  infer_instance

/-- How many times a clock rings after the time `s` and not later than `t`. -/
noncomputable def rings (r : Reading) (s t : ℝ) : ℕ :=
  (univ.filter fun j : Fin r.1 ↦ s < r.2 j ∧ r.2 j ≤ t).card

theorem measurable_rings (s t : ℝ) : Measurable fun r : Reading ↦ (rings r s t : ℝ) := by
  intro B hB
  refine measurableSet_rings.2 fun k ↦ ?_
  have e : (fun g : Fin k → ℝ ↦ (rings ⟨k, g⟩ s t : ℝ)) =
      fun g ↦ ∑ j : Fin k, if s < g j ∧ g j ≤ t then (1 : ℝ) else 0 :=
    funext fun g ↦ Finset.natCast_card_filter _ _
  have h : Measurable fun g : Fin k → ℝ ↦ (rings ⟨k, g⟩ s t : ℝ) := by
    rw [e]
    refine Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)
  exact h hB

/-! ### The price of the steps -/

variable {a b : ℝ}

/-- The price of the steps from `x` to `y`: `a` for each step to the right, `b` for each step to the
left. -/
def toll (a b : ℝ) (x y : ℤ) : ℝ :=
  max (a * ((y : ℝ) - x)) (b * ((x : ℝ) - y))

theorem toll_self (a b : ℝ) (x : ℤ) : toll a b x x = 0 := by
  unfold toll
  rw [sub_self, mul_zero, mul_zero, max_self]

theorem toll_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℤ) : 0 ≤ toll a b x y := by
  rcases le_total (x : ℝ) y with h | h
  · exact (mul_nonneg ha (sub_nonneg.2 h)).trans (le_max_left _ _)
  · exact (mul_nonneg hb (sub_nonneg.2 h)).trans (le_max_right _ _)

theorem toll_triangle (a b : ℝ) (x y z : ℤ) : toll a b x z ≤ toll a b x y + toll a b y z := by
  refine max_le ?_ ?_
  · have h1 : a * ((y : ℝ) - x) ≤ toll a b x y := le_max_left _ _
    have h2 : a * ((z : ℝ) - y) ≤ toll a b y z := le_max_left _ _
    linarith
  · have h1 : b * ((x : ℝ) - y) ≤ toll a b x y := le_max_right _ _
    have h2 : b * ((y : ℝ) - z) ≤ toll a b y z := le_max_right _ _
    linarith

theorem toll_add (a b : ℝ) (x y u : ℤ) : toll a b (x + u) (y + u) = toll a b x y := by
  unfold toll
  rw [Int.cast_add, Int.cast_add, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-! ### Ways through one unit of time -/

/-- A way through a unit of time: the unit is cut into `k + 1` equal parts, and the way spends the
part number `j` at the place `p j`. -/
abbrev Way : Type :=
  Σ k : ℕ, (Fin (k + 1) → ℤ)

/-- The price of a way from `x` to `y`, if the clock of the place `i` shows `r i`. -/
noncomputable def wayPrice (a b : ℝ) (r : ℤ → Reading) (x y : ℤ) (w : Way) : ℝ :=
  toll a b x (w.2 0) +
    ((∑ j : Fin (w.1 + 1), (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ)) +
      ∑ j : Fin w.1, toll a b (w.2 j.castSucc) (w.2 j.succ)) +
    toll a b (w.2 (Fin.last w.1)) y

theorem toll_le_sum (a b : ℝ) (k : ℕ) : ∀ p : Fin (k + 1) → ℤ,
    toll a b (p 0) (p (Fin.last k)) ≤ ∑ j : Fin k, toll a b (p j.castSucc) (p j.succ) := by
  induction k with
  | zero => exact fun p ↦ (toll_self a b (p 0)).le.trans (Finset.sum_nonneg fun j _ ↦ j.elim0)
  | succ k ih =>
    intro p
    rw [Fin.sum_univ_castSucc]
    exact (toll_triangle a b _ (p (Fin.last k).castSucc) _).trans
      (add_le_add (ih fun j ↦ p j.castSucc) le_rfl)

/-- A way pays at least for its steps. -/
theorem toll_le_wayPrice (a b : ℝ) (r : ℤ → Reading) (x y : ℤ) (w : Way) :
    toll a b x y ≤ wayPrice a b r x y w := by
  have h1 := toll_le_sum a b w.1 w.2
  have h2 := toll_triangle a b x (w.2 0) y
  have h3 := toll_triangle a b (w.2 0) (w.2 (Fin.last w.1)) y
  have h4 : (0 : ℝ) ≤ ∑ j : Fin (w.1 + 1),
      (rings (r (w.2 j)) (j / (w.1 + 1)) ((j + 1) / (w.1 + 1)) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  unfold wayPrice
  linarith

theorem wayPrice_congr {r r' : ℤ → Reading} {w : Way} (h : ∀ j, r (w.2 j) = r' (w.2 j)) (x y : ℤ) :
    wayPrice a b r x y w = wayPrice a b r' x y w := by
  unfold wayPrice
  simp only [h]

/-- The price of staying at the place `z`. -/
theorem wayPrice_stay (a b : ℝ) (r : ℤ → Reading) (x y z : ℤ) :
    wayPrice a b r x y ⟨0, fun _ ↦ z⟩ = toll a b x z + rings (r z) 0 1 + toll a b z y := by
  have h1 : ∑ j : Fin (0 + 1), (rings (r z) ((j : ℕ) / ((0 : ℕ) + 1))
      (((j : ℕ) + 1) / ((0 : ℕ) + 1)) : ℝ) = rings (r z) 0 1 := by
    refine (Fin.sum_univ_succ _).trans ?_
    rw [Fin.sum_univ_zero, add_zero]
    simp
  have h2 : wayPrice a b r x y ⟨0, fun _ ↦ z⟩ = toll a b x z +
      (∑ j : Fin (0 + 1), (rings (r z) ((j : ℕ) / ((0 : ℕ) + 1))
        (((j : ℕ) + 1) / ((0 : ℕ) + 1)) : ℝ) + ∑ _j : Fin 0, toll a b z z) + toll a b z y := rfl
  rw [h2, h1, Fin.sum_univ_zero, add_zero]

theorem wayPrice_shift (a b : ℝ) (r : ℤ → Reading) (x y u : ℤ) (w : Way) :
    wayPrice a b r (x + u) (y + u) ⟨w.1, fun j ↦ w.2 j + u⟩ =
      wayPrice a b (fun i ↦ r (i + u)) x y w := by
  unfold wayPrice
  simp only [toll_add]

theorem measurable_wayPrice (a b : ℝ) (x y : ℤ) (w : Way) :
    Measurable fun r : ℤ → Reading ↦ wayPrice a b r x y w := by
  unfold wayPrice
  refine (measurable_const.add (Measurable.add ?_ measurable_const)).add measurable_const
  exact Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_rings _ _).comp (measurable_pi_apply (w.2 j))

/-- The least price from `x` to `y` through one unit of time, if the way stays in the places `A`. -/
noncomputable def unitCost (a b : ℝ) (A : Set ℤ) (r : ℤ → Reading) (x y : ℤ) : ℝ≥0∞ :=
  ⨅ w : {w : Way // ∀ j, w.2 j ∈ A}, ENNReal.ofReal (wayPrice a b r x y w)

theorem toll_le_unitCost (a b : ℝ) (A : Set ℤ) (r : ℤ → Reading) (x y : ℤ) :
    ENNReal.ofReal (toll a b x y) ≤ unitCost a b A r x y :=
  le_iInf fun w ↦ ENNReal.ofReal_le_ofReal (toll_le_wayPrice a b r x y w)

theorem unitCost_le_unitCost {A B : Set ℤ} (h : A ⊆ B) (r : ℤ → Reading) (x y : ℤ) :
    unitCost a b B r x y ≤ unitCost a b A r x y :=
  le_iInf fun w ↦ iInf_le_of_le ⟨w.1, fun j ↦ h (w.2 j)⟩ le_rfl

theorem unitCost_congr {A : Set ℤ} {r r' : ℤ → Reading} (h : ∀ i ∈ A, r i = r' i) (x y : ℤ) :
    unitCost a b A r x y = unitCost a b A r' x y :=
  iInf_congr fun w ↦ congrArg ENNReal.ofReal (wayPrice_congr (fun j ↦ h _ (w.2 j)) x y)

theorem unitCost_le_stay {A : Set ℤ} {z : ℤ} (hz : z ∈ A) (r : ℤ → Reading) (x y : ℤ) :
    unitCost a b A r x y ≤ ENNReal.ofReal (toll a b x z + rings (r z) 0 1 + toll a b z y) :=
  iInf_le_of_le ⟨⟨0, fun _ ↦ z⟩, fun _ ↦ hz⟩ (by rw [wayPrice_stay])

theorem unitCost_le_add_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set ℤ) (r : ℤ → Reading)
    (x y z : ℤ) :
    unitCost a b A r x z ≤ unitCost a b A r x y + ENNReal.ofReal (toll a b y z) := by
  unfold unitCost
  rw [ENNReal.iInf_add]
  refine le_iInf fun w ↦ iInf_le_of_le w ?_
  rw [← ENNReal.ofReal_add ((toll_nonneg ha hb x y).trans (toll_le_wayPrice a b r x y w))
    (toll_nonneg ha hb y z)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := toll_triangle a b (w.1.2 (Fin.last w.1.1)) y z
  unfold wayPrice
  linarith

theorem unitCost_shift (a b : ℝ) (A : Set ℤ) (r : ℤ → Reading) (x y u : ℤ) :
    unitCost a b {i | i + u ∈ A} (fun i ↦ r (i + u)) x y = unitCost a b A r (x + u) (y + u) := by
  refine le_antisymm (le_iInf fun w ↦ ?_) (le_iInf fun w ↦ ?_)
  · have e : ∀ j, w.1.2 j - u + u = w.1.2 j := fun j ↦ sub_add_cancel _ _
    refine iInf_le_of_le ⟨⟨w.1.1, fun j ↦ w.1.2 j - u⟩, fun j ↦ ?_⟩ ?_
    · change w.1.2 j - u + u ∈ A
      rw [e]
      exact w.2 j
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      refine (wayPrice_shift a b r x y u ⟨w.1.1, fun j ↦ w.1.2 j - u⟩).symm.trans ?_
      exact congrArg (wayPrice a b r (x + u) (y + u)) (Sigma.ext rfl (heq_of_eq (funext e)))
  · exact iInf_le_of_le ⟨⟨w.1.1, fun j ↦ w.1.2 j + u⟩, w.2⟩
      (ENNReal.ofReal_le_ofReal (wayPrice_shift a b r x y u w.1).le)

theorem measurable_unitCost (a b : ℝ) (A : Set ℤ) (x y : ℤ) :
    Measurable fun r : ℤ → Reading ↦ unitCost a b A r x y := by
  unfold unitCost
  exact Measurable.iInf fun w ↦ (measurable_wayPrice a b x y w).ennreal_ofReal

/-! ### Ways through several units of time -/

/-- The least price from `x` at the time `m` to `y` at the time `m + n`, if the way listens only to
the clocks in `A`.  It is infinite if there is no such way. -/
noncomputable def cost (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (m : ℕ) : ℕ → ℤ → ℤ → ℝ≥0∞
  | 0, x, y => ENNReal.ofReal (toll a b x y)
  | n + 1, x, y => ⨅ z, cost a b A ω m n x z +
      unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y

theorem cost_zero (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (m : ℕ) (x y : ℤ) :
    cost a b A ω m 0 x y = ENNReal.ofReal (toll a b x y) :=
  rfl

theorem cost_succ (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    cost a b A ω m (n + 1) x y = ⨅ z, cost a b A ω m n x z +
      unitCost a b {i | (i, m + n) ∈ A} (fun i ↦ ω (i, m + n)) z y :=
  rfl

theorem toll_le_cost (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ) :
    ∀ x y, ENNReal.ofReal (toll a b x y) ≤ cost a b A ω m n x y := by
  induction n with
  | zero => exact fun x y ↦ le_rfl
  | succ n ih =>
    intro x y
    rw [cost_succ]
    refine le_iInf fun z ↦ (ENNReal.ofReal_le_ofReal (toll_triangle a b x z y)).trans ?_
    rw [ENNReal.ofReal_add (toll_nonneg ha hb x z) (toll_nonneg ha hb z y)]
    exact add_le_add (ih x z) (toll_le_unitCost a b _ _ z y)

theorem cost_le_add_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ)
    (x y z : ℤ) :
    cost a b A ω m n x z ≤ cost a b A ω m n x y + ENNReal.ofReal (toll a b y z) := by
  cases n with
  | zero =>
    rw [cost_zero, cost_zero, ← ENNReal.ofReal_add (toll_nonneg ha hb x y) (toll_nonneg ha hb y z)]
    exact ENNReal.ofReal_le_ofReal (toll_triangle a b x y z)
  | succ n =>
    rw [cost_succ, cost_succ, ENNReal.iInf_add]
    refine iInf_mono fun u ↦ ?_
    rw [add_assoc]
    exact add_le_add le_rfl (unitCost_le_add_toll ha hb _ _ u y z)

theorem cost_le_toll_add (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ)
    (x y : ℤ) : ∀ z,
    cost a b A ω m n x z ≤ ENNReal.ofReal (toll a b x y) + cost a b A ω m n y z := by
  induction n with
  | zero =>
    intro z
    rw [cost_zero, cost_zero, ← ENNReal.ofReal_add (toll_nonneg ha hb x y) (toll_nonneg ha hb y z)]
    exact ENNReal.ofReal_le_ofReal (toll_triangle a b x y z)
  | succ n ih =>
    intro z
    rw [cost_succ, cost_succ, ENNReal.add_iInf]
    refine iInf_mono fun u ↦ ?_
    rw [← add_assoc]
    exact add_le_add (ih u) le_rfl

/-- **Prices add up along a way.** -/
theorem cost_add (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n n' : ℕ) (x : ℤ) :
    ∀ z, cost a b A ω m (n + n') x z =
      ⨅ y, cost a b A ω m n x y + cost a b A ω (m + n) n' y z := by
  induction n' with
  | zero =>
    intro z
    refine le_antisymm (le_iInf fun y ↦ cost_le_add_toll ha hb A ω m n x y z) ?_
    refine iInf_le_of_le z ?_
    simp only [cost_zero, toll_self, ENNReal.ofReal_zero, add_zero, le_refl]
  | succ n' ih =>
    intro z
    obtain ⟨U, hU⟩ : ∃ U : ℤ → ℝ≥0∞, U = fun u ↦
        unitCost a b {i | (i, m + (n + n')) ∈ A} (fun i ↦ ω (i, m + (n + n'))) u z := ⟨_, rfl⟩
    calc cost a b A ω m (n + (n' + 1)) x z = ⨅ u, cost a b A ω m (n + n') x u + U u := by
          rw [hU]
          rfl
      _ = ⨅ u, ⨅ y, cost a b A ω m n x y + cost a b A ω (m + n) n' y u + U u :=
          iInf_congr fun u ↦ by rw [ih u, ENNReal.iInf_add]
      _ = ⨅ y, ⨅ u, cost a b A ω m n x y + cost a b A ω (m + n) n' y u + U u := iInf_comm
      _ = ⨅ y, cost a b A ω m n x y + cost a b A ω (m + n) (n' + 1) y z :=
          iInf_congr fun y ↦ by
            rw [cost_succ, ENNReal.add_iInf, Nat.add_assoc m n n', hU]
            exact iInf_congr fun u ↦ add_assoc _ _ _

theorem cost_le_cost {A B : Set (ℤ × ℕ)} (h : A ⊆ B) (ω : Blocks) (m n : ℕ) (x : ℤ) :
    ∀ y, cost a b B ω m n x y ≤ cost a b A ω m n x y := by
  induction n with
  | zero => exact fun y ↦ le_rfl
  | succ n ih =>
    intro y
    rw [cost_succ, cost_succ]
    exact iInf_mono fun z ↦ add_le_add (ih z) (unitCost_le_unitCost (fun _ hi ↦ h hi) _ z y)

/-- The price depends only on the rings in the region. -/
theorem cost_congr {A : Set (ℤ × ℕ)} {ω ω' : Blocks} (h : ∀ e ∈ A, ω e = ω' e) (m n : ℕ) (x : ℤ) :
    ∀ y, cost a b A ω m n x y = cost a b A ω' m n x y := by
  induction n with
  | zero => exact fun y ↦ rfl
  | succ n ih =>
    intro y
    rw [cost_succ, cost_succ]
    exact iInf_congr fun z ↦ congrArg₂ (· + ·) (ih z) (unitCost_congr (fun _ hi ↦ h _ hi) z y)

theorem cost_ne_top {A : Set (ℤ × ℕ)} (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks) (m n : ℕ) (x : ℤ) :
    ∀ y, cost a b A ω m n x y ≠ ∞ := by
  induction n with
  | zero => exact fun y ↦ ENNReal.ofReal_ne_top
  | succ n ih =>
    intro y
    obtain ⟨i, hi⟩ := hA (m + n)
    rw [cost_succ]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih x, ENNReal.ofReal_ne_top⟩)
      (iInf_le_of_le x (add_le_add le_rfl (unitCost_le_stay (z := i) hi _ x y)))

theorem measurable_cost (a b : ℝ) (A : Set (ℤ × ℕ)) (m n : ℕ) (x : ℤ) :
    ∀ y, Measurable fun ω : Blocks ↦ cost a b A ω m n x y := by
  induction n with
  | zero => exact fun y ↦ measurable_const
  | succ n ih =>
    intro y
    simp only [cost_succ]
    exact Measurable.iInf fun z ↦ (ih z).add ((measurable_unitCost a b _ z y).comp
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i, m + n)))

/-! ### All places and all units of time are alike -/

/-- The clocks, seen from the place `u` and the time `k`. -/
def shift (u : ℤ) (k : ℕ) (ω : Blocks) : Blocks :=
  fun e ↦ ω (e.1 + u, e.2 + k)

theorem map_shift (u : ℤ) (k : ℕ) : blockLaw.map (shift u k) = blockLaw := by
  have h : Function.Injective fun e : ℤ × ℕ ↦ (e.1 + u, e.2 + k) := by
    intro e e' he
    have h1 : e.1 + u = e'.1 + u := congrArg Prod.fst he
    have h2 : e.2 + k = e'.2 + k := congrArg Prod.snd he
    exact Prod.ext (add_right_cancel h1) (Nat.add_right_cancel h2)
  unfold blockLaw field
  exact Measure.map_infinitePi_infinitePi_of_inj h

theorem cost_shift (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (u : ℤ) (k m n : ℕ) (x : ℤ) :
    ∀ y, cost a b {e | (e.1 + u, e.2 + k) ∈ A} (shift u k ω) m n x y =
      cost a b A ω (m + k) n (x + u) (y + u) := by
  induction n with
  | zero => exact fun y ↦ by rw [cost_zero, cost_zero, toll_add]
  | succ n ih =>
    intro y
    rw [cost_succ, cost_succ]
    refine (Equiv.addRight u).iInf_congr fun z ↦ ?_
    have h := unitCost_shift a b {i | (i, m + n + k) ∈ A} (fun i ↦ ω (i, m + n + k)) z y u
    have e : m + k + n = m + n + k := Nat.add_right_comm m k n
    rw [e, ih z]
    exact congrArg₂ (· + ·) rfl h.symm

/-! ### Prices as real numbers -/

/-- **The price** from the place `x` at the time `m` to the place `y` at the time `m + n`: the least
price of a way that listens only to the clocks in `A`.  It makes sense if `A` has a clock in every
unit of time. -/
noncomputable def price (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ) (x y : ℤ) : ℝ :=
  (cost a b A ω m n x y).toReal

theorem price_nonneg (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    0 ≤ price a b A ω m n x y :=
  ENNReal.toReal_nonneg

theorem measurable_price (a b : ℝ) (A : Set (ℤ × ℕ)) (m n : ℕ) (x y : ℤ) :
    Measurable fun ω : Blocks ↦ price a b A ω m n x y :=
  (measurable_cost a b A m n x y).ennreal_toReal

/-- The price depends only on the rings in the region. -/
theorem price_congr {A : Set (ℤ × ℕ)} {ω ω' : Blocks} (h : ∀ e ∈ A, ω e = ω' e) (m n : ℕ)
    (x y : ℤ) : price a b A ω m n x y = price a b A ω' m n x y :=
  congrArg ENNReal.toReal (cost_congr h m n x y)

theorem price_shift (a b : ℝ) (A : Set (ℤ × ℕ)) (ω : Blocks) (u : ℤ) (k m n : ℕ) (x y : ℤ) :
    price a b {e | (e.1 + u, e.2 + k) ∈ A} (shift u k ω) m n x y =
      price a b A ω (m + k) n (x + u) (y + u) :=
  congrArg ENNReal.toReal (cost_shift a b A ω u k m n x y)

section Region

variable {A B : Set (ℤ × ℕ)}

/-- A larger region has smaller prices. -/
theorem price_le_price (hA : ∀ k, ∃ i, (i, k) ∈ A) (h : A ⊆ B) (ω : Blocks) (m n : ℕ) (x y : ℤ) :
    price a b B ω m n x y ≤ price a b A ω m n x y :=
  ENNReal.toReal_mono (cost_ne_top hA ω m n x y) (cost_le_cost h ω m n x y)

/-- **A way pays at least for its steps.** -/
theorem toll_le_price (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks) (m n : ℕ)
    (x y : ℤ) : toll a b x y ≤ price a b A ω m n x y := by
  have h := ENNReal.toReal_mono (cost_ne_top hA ω m n x y) (toll_le_cost ha hb A ω m n x y)
  rwa [ENNReal.toReal_ofReal (toll_nonneg ha hb x y)] at h

theorem price_le_add_toll (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m n : ℕ) (x y z : ℤ) :
    price a b A ω m n x z ≤ price a b A ω m n x y + toll a b y z := by
  have h1 := cost_ne_top (a := a) (b := b) hA ω m n x y
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
    (cost_le_add_toll ha hb A ω m n x y z)
  rwa [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (toll_nonneg ha hb y z)] at h

theorem price_le_toll_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m n : ℕ) (x y z : ℤ) :
    price a b A ω m n x z ≤ toll a b x y + price a b A ω m n y z := by
  have h1 := cost_ne_top (a := a) (b := b) hA ω m n y z
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, h1⟩)
    (cost_le_toll_add ha hb A ω m n x y z)
  rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top h1,
    ENNReal.toReal_ofReal (toll_nonneg ha hb x y)] at h

/-- **Prices add up:** a way over the place `y` is a way. -/
theorem price_add_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m n n' : ℕ) (x y z : ℤ) :
    price a b A ω m (n + n') x z ≤ price a b A ω m n x y + price a b A ω (m + n) n' y z := by
  have h1 := cost_ne_top (a := a) (b := b) hA ω m n x y
  have h2 := cost_ne_top (a := a) (b := b) hA ω (m + n) n' y z
  have h : cost a b A ω m (n + n') x z ≤ cost a b A ω m n x y + cost a b A ω (m + n) n' y z := by
    rw [cost_add ha hb]
    exact iInf_le _ y
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) h
  rwa [ENNReal.toReal_add h1 h2] at h3

/-- **Prices add up:** at every time between, a nearly best way is somewhere. -/
theorem exists_split (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : ∀ k, ∃ i, (i, k) ∈ A) (ω : Blocks)
    (m n n' : ℕ) (x z : ℤ) {ε : ℝ} (hε : 0 < ε) : ∃ y,
    price a b A ω m n x y + price a b A ω (m + n) n' y z ≤ price a b A ω m (n + n') x z + ε := by
  have h0 := cost_ne_top (a := a) (b := b) hA ω m (n + n') x z
  have h1 : ⨅ y, cost a b A ω m n x y + cost a b A ω (m + n) n' y z <
      cost a b A ω m (n + n') x z + ENNReal.ofReal ε := by
    rw [← cost_add ha hb]
    exact ENNReal.lt_add_right h0 (ENNReal.ofReal_pos.2 hε).ne'
  obtain ⟨y, hy⟩ := iInf_lt_iff.1 h1
  refine ⟨y, ?_⟩
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h0, ENNReal.ofReal_ne_top⟩) hy.le
  rwa [ENNReal.toReal_add (cost_ne_top hA ω m n x y) (cost_ne_top hA ω (m + n) n' y z),
    ENNReal.toReal_add h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h2

end Region

end KExclusionFlux.KExclusion.Price
