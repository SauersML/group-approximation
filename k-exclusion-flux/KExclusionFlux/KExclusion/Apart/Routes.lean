/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Clocks
public import KExclusionFlux.KExclusion.Price.Defs

set_option autoImplicit false

/-!
# Two routes that never spend time at the same place at the same moment

A `Route` runs through finitely many units of time, and through each unit on a `Way`. It hears the
clock of the place where it is, so its price is the price of its steps and the number of rings that
it hears (`Route.price_eq`). Two routes that never spend time at the same place at the same moment
(`Route.Apart`) hear different rings. Hence the probability that there are two such routes, each
cheaper than its bound, is at most the product of the probabilities that there is a cheap one
(`blockLaw_apart_lt`, `blockLaw_apart_le`). The routes may be taken from any two sets, and the bound
may depend on the route.

This is the inequality of van den Berg and Kesten for routes, see `field_apart_le`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion

open Growth.Line (Reading field)

/-- Finitely many disjoint cells: the numbers of rings add up. -/
theorem sum_ringsIn_eq_heardBy {E I : Type*} [DecidableEq E] [Fintype I] (φ : I → E) (C : I → Set ℝ)
    (hd : ∀ i i', φ i = φ i' → i ≠ i' → Disjoint (C i) (C i')) (ω : E → Reading) :
    ∑ i, ringsIn (ω (φ i)) (C i) =
      heardBy (fun e ↦ {t | ∃ i, φ i = e ∧ t ∈ C i}) (Finset.univ.image φ) ω := by
  classical
  have h1 : ∀ (r : Reading) (K : Set ℝ),
      ringsIn r K = ∑ j : Fin r.1, if r.2 j ∈ K then 1 else 0 := fun r K ↦ Finset.card_filter _ _
  unfold heardBy
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image φ) (g := φ)
    fun _ hi ↦ Finset.mem_image_of_mem φ hi]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = e), ringsIn (ω (φ i)) (C i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ φ i = e), ∑ j : Fin (ω e).1,
        if (ω e).2 j ∈ C i then 1 else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2, h1]
  rw [h2, h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : ∃ i, φ i = e ∧ (ω e).2 j ∈ C i
  · obtain ⟨i, hi, hj⟩ := h
    have h3 : (ω e).2 j ∈ {t | ∃ i, φ i = e ∧ t ∈ C i} := ⟨i, hi, hj⟩
    rw [if_pos h3]
    refine (Finset.sum_eq_single i (fun i' hi' hne ↦ if_neg fun h' ↦ ?_) fun hn ↦
      absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) hn).trans (if_pos hj)
    exact disjoint_left.1 (hd i' i ((Finset.mem_filter.1 hi').2.trans hi.symm) hne) h' hj
  · have h3 : (ω e).2 j ∉ {t | ∃ i, φ i = e ∧ t ∈ C i} := h
    rw [if_neg h3]
    exact Finset.sum_eq_zero fun i hi ↦ if_neg fun h' ↦ h ⟨i, (Finset.mem_filter.1 hi).2, h'⟩

namespace Price

/-! ### Moments -/

/-- The part number `j` of a unit of time that is cut into `k + 1` equal parts. -/
noncomputable def cell (k : ℕ) (j : Fin (k + 1)) : Set ℝ :=
  Ioc ((j : ℝ) / (k + 1)) ((j + 1) / (k + 1))

theorem disjoint_cell {k : ℕ} {j j' : Fin (k + 1)} (h : j ≠ j') :
    Disjoint (cell k j) (cell k j') := by
  have key : ∀ i i' : Fin (k + 1), i < i' → ∀ t, t ∈ cell k i → t ∉ cell k i' := by
    intro i i' hi t ht ht'
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have h2 : (((i : ℕ) : ℝ) + 1) / (k + 1) ≤ ((i' : ℕ) : ℝ) / (k + 1) := by gcongr
    exact absurd (ht.2.trans h2) (not_le.2 ht'.1)
  refine disjoint_left.2 fun t ht ht' ↦ ?_
  rcases lt_or_gt_of_ne h with h | h
  · exact key j j' h t ht ht'
  · exact key j' j h t ht' ht

theorem rings_eq_ringsIn (r : Reading) (s t : ℝ) : rings r s t = ringsIn r (Ioc s t) := by
  have key : ∀ (p : Fin r.1 → Prop) (d d' : DecidablePred p),
      (@Finset.filter _ p d Finset.univ).card = (@Finset.filter _ p d' Finset.univ).card :=
    fun p d d' ↦ by rw [Subsingleton.elim d d']
  unfold rings ringsIn
  exact key _ _ _

/-- The moments of a unit of time at which a way is at the place `i`. -/
def Way.times (w : Way) (i : ℤ) : Set ℝ :=
  {t | ∃ j, w.2 j = i ∧ t ∈ cell w.1 j}

/-- The price of the steps of a way from `x` to `y`. -/
def waySteps (a b : ℝ) (x y : ℤ) (w : Way) : ℝ :=
  toll a b x (w.2 0) + ∑ j : Fin w.1, toll a b (w.2 j.castSucc) (w.2 j.succ) +
    toll a b (w.2 (Fin.last w.1)) y

/-! ### Routes -/

/-- A route from the place `x` at the time `m` to the place `y` at the time `m + n`. It passes the
place `z k` at the time `m + k`, and it runs through the following unit of time on the way `w k`. -/
structure Route where
  /-- the first unit of time -/
  m : ℕ
  /-- the number of units of time -/
  n : ℕ
  /-- the first place -/
  x : ℤ
  /-- the last place -/
  y : ℤ
  /-- the places at whole times -/
  z : Fin (n + 1) → ℤ
  /-- the ways through the units of time -/
  w : Fin n → Way

namespace Route

instance : Countable Route :=
  (Function.LeftInverse.injective
    (f := fun ρ : Route ↦ ((ρ.m, ρ.x, ρ.y, ⟨ρ.n, ρ.z, ρ.w⟩) :
      ℕ × ℤ × ℤ × Σ n : ℕ, (Fin (n + 1) → ℤ) × (Fin n → Way)))
    (g := fun p ↦ ⟨p.1, p.2.2.2.1, p.2.1, p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    fun _ ↦ rfl).countable

/-- The price of a route. -/
noncomputable def price (a b : ℝ) (ω : Blocks) (ρ : Route) : ℝ :=
  toll a b ρ.x (ρ.z 0) + ∑ k : Fin ρ.n, wayPrice a b (fun i ↦ ω (i, ρ.m + k)) (ρ.z k.castSucc)
    (ρ.z k.succ) (ρ.w k) + toll a b (ρ.z (Fin.last ρ.n)) ρ.y

/-- The price of the steps of a route. -/
def steps (a b : ℝ) (ρ : Route) : ℝ :=
  toll a b ρ.x (ρ.z 0) + ∑ k : Fin ρ.n, waySteps a b (ρ.z k.castSucc) (ρ.z k.succ) (ρ.w k) +
    toll a b (ρ.z (Fin.last ρ.n)) ρ.y

/-- The moments of the unit of time number `e.2` that the route spends at the place `e.1`. -/
def times (ρ : Route) (e : ℤ × ℕ) : Set ℝ :=
  {t | ∃ k : Fin ρ.n, ρ.m + k = e.2 ∧ t ∈ Way.times (ρ.w k) e.1}

/-- The routes never spend time at the same place at the same moment. Places that a route only
passes (its ends, the places `z k`, places jumped over) do not count, so two routes may start at one
place or cross. -/
def Apart (ρ ρ' : Route) : Prop :=
  ∀ e, Disjoint (ρ.times e) (ρ'.times e)

/-- The parts of all units of time of a route. -/
abbrev Part (ρ : Route) : Type :=
  Σ k : Fin ρ.n, Fin ((ρ.w k).1 + 1)

/-- The clock that a route hears in a part of a unit of time. -/
def clock (ρ : Route) (i : ρ.Part) : ℤ × ℕ :=
  ((ρ.w i.1).2 i.2, ρ.m + i.1)

theorem times_eq (ρ : Route) :
    ρ.times = fun e ↦ {t | ∃ i : ρ.Part, ρ.clock i = e ∧ t ∈ cell (ρ.w i.1).1 i.2} := by
  funext e
  ext t
  constructor
  · rintro ⟨k, hk, j, hj, ht⟩
    exact ⟨⟨k, j⟩, Prod.ext hj hk, ht⟩
  · rintro ⟨⟨k, j⟩, h, ht⟩
    exact ⟨k, congrArg Prod.snd h, j, congrArg Prod.fst h, ht⟩

theorem measurableSet_times (ρ : Route) (e : ℤ × ℕ) : MeasurableSet (ρ.times e) := by
  have h1 : ρ.times e = ⋃ i : ρ.Part, ⋃ _ : ρ.clock i = e, cell (ρ.w i.1).1 i.2 := by
    rw [times_eq]
    ext t
    simp only [mem_setOf_eq, mem_iUnion, exists_prop]
  rw [h1]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc

/-- **A route pays for its steps and for the rings that it hears.** -/
theorem price_eq (a b : ℝ) (ω : Blocks) (ρ : Route) :
    ρ.price a b ω = ρ.steps a b + heardBy ρ.times (Finset.univ.image ρ.clock) ω := by
  have hd : ∀ i i' : ρ.Part, ρ.clock i = ρ.clock i' → i ≠ i' →
      Disjoint (cell (ρ.w i.1).1 i.2) (cell (ρ.w i'.1).1 i'.2) := by
    rintro ⟨k, j⟩ ⟨k', j'⟩ h hne
    obtain rfl : k = k' := Fin.ext (Nat.add_left_cancel (congrArg Prod.snd h))
    exact disjoint_cell fun e ↦ hne (congrArg (fun i ↦ (⟨k, i⟩ : ρ.Part)) e)
  have h1 : ∑ k : Fin ρ.n, wayPrice a b (fun i ↦ ω (i, ρ.m + k)) (ρ.z k.castSucc) (ρ.z k.succ)
      (ρ.w k) = ∑ k : Fin ρ.n, waySteps a b (ρ.z k.castSucc) (ρ.z k.succ) (ρ.w k) +
        ∑ k : Fin ρ.n, ∑ j : Fin ((ρ.w k).1 + 1), (rings (ω ((ρ.w k).2 j, ρ.m + k))
          (j / ((ρ.w k).1 + 1)) ((j + 1) / ((ρ.w k).1 + 1)) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold wayPrice waySteps
    ring
  have h2 : heardBy ρ.times (Finset.univ.image ρ.clock) ω =
      ∑ k : Fin ρ.n, ∑ j : Fin ((ρ.w k).1 + 1), rings (ω ((ρ.w k).2 j, ρ.m + k))
        (j / ((ρ.w k).1 + 1)) ((j + 1) / ((ρ.w k).1 + 1)) := by
    rw [times_eq, ← sum_ringsIn_eq_heardBy ρ.clock _ hd, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      (rings_eq_ringsIn _ _ _).symm
  have h3 : ((heardBy ρ.times (Finset.univ.image ρ.clock) ω : ℕ) : ℝ) =
      ∑ k : Fin ρ.n, ∑ j : Fin ((ρ.w k).1 + 1), (rings (ω ((ρ.w k).2 j, ρ.m + k))
        (j / ((ρ.w k).1 + 1)) ((j + 1) / ((ρ.w k).1 + 1)) : ℝ) := by
    rw [h2, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Nat.cast_sum _ _
  rw [h3]
  unfold price steps
  rw [h1]
  ring

end Route

/-! ### The inequality -/

/-- The inequality for lower sets of prices. -/
theorem blockLaw_apart (a b : ℝ) {H H' : Route → Set ℝ} (hH : ∀ ρ, IsLowerSet (H ρ))
    (hH' : ∀ ρ, IsLowerSet (H' ρ)) :
    blockLaw {ω | ∃ ρ ρ' : Route, ρ.Apart ρ' ∧ ρ.price a b ω ∈ H ρ ∧ ρ'.price a b ω ∈ H' ρ'} ≤
      blockLaw {ω | ∃ ρ : Route, ρ.price a b ω ∈ H ρ} *
        blockLaw {ω | ∃ ρ : Route, ρ.price a b ω ∈ H' ρ} := by
  have hlow : ∀ {L : Route → Set ℝ}, (∀ ρ, IsLowerSet (L ρ)) →
      ∀ ρ, IsLowerSet {n : ℕ | ρ.steps a b + n ∈ L ρ} := fun hL ρ _ _ hle hn ↦
    hL ρ (add_le_add le_rfl (Nat.cast_le.2 hle)) hn
  have h := field_apart_le (fun _ : ℤ × ℕ ↦ volume.restrict (Ioc (0 : ℝ) 1))
    (K := fun ρ : Route ↦ ρ.times) (fun ρ e ↦ ρ.measurableSet_times e)
    (fun ρ ↦ Finset.univ.image ρ.clock) (hlow hH) (hlow hH')
  simp only [mem_setOf_eq, ← Route.price_eq] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨ρ, ρ', h1, h2⟩
  exact ⟨ρ, ρ', fun e _ _ ↦ h1 e, h2⟩

/-- **Two routes that never spend time at the same place at the same moment**, each cheaper than its
bound: the probability is at most the product. -/
theorem blockLaw_apart_lt (a b : ℝ) (R R' : Set Route) (s s' : Route → ℝ) :
    blockLaw {ω | ∃ ρ ∈ R, ∃ ρ' ∈ R', ρ.Apart ρ' ∧ ρ.price a b ω < s ρ ∧
        ρ'.price a b ω < s' ρ'} ≤
      blockLaw {ω | ∃ ρ ∈ R, ρ.price a b ω < s ρ} *
        blockLaw {ω | ∃ ρ ∈ R', ρ.price a b ω < s' ρ} := by
  refine le_trans (measure_mono ?_) (blockLaw_apart a b (H := fun ρ ↦ {p | ρ ∈ R ∧ p < s ρ})
    (H' := fun ρ ↦ {p | ρ ∈ R' ∧ p < s' ρ}) (fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans_lt hp.2⟩)
    fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans_lt hp.2⟩)
  rintro ω ⟨ρ, hρ, ρ', hρ', h, h1, h2⟩
  exact ⟨ρ, ρ', h, ⟨hρ, h1⟩, hρ', h2⟩

/-- The same with prices that are at most the bound. -/
theorem blockLaw_apart_le (a b : ℝ) (R R' : Set Route) (s s' : Route → ℝ) :
    blockLaw {ω | ∃ ρ ∈ R, ∃ ρ' ∈ R', ρ.Apart ρ' ∧ ρ.price a b ω ≤ s ρ ∧
        ρ'.price a b ω ≤ s' ρ'} ≤
      blockLaw {ω | ∃ ρ ∈ R, ρ.price a b ω ≤ s ρ} *
        blockLaw {ω | ∃ ρ ∈ R', ρ.price a b ω ≤ s' ρ} := by
  refine le_trans (measure_mono ?_) (blockLaw_apart a b (H := fun ρ ↦ {p | ρ ∈ R ∧ p ≤ s ρ})
    (H' := fun ρ ↦ {p | ρ ∈ R' ∧ p ≤ s' ρ}) (fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans hp.2⟩)
    fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans hp.2⟩)
  rintro ω ⟨ρ, hρ, ρ', hρ', h, h1, h2⟩
  exact ⟨ρ, ρ', h, ⟨hρ, h1⟩, hρ', h2⟩

end Price

end KExclusionFlux.KExclusion
