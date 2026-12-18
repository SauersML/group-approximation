/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Routes
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-!
# Pieces of routes, cut at the first and the last visit to a region

A `Spot` is one place during one part of a unit of time. A `Piece` goes from the place `x` over
finitely many spots, one after the other, to the place `y`. It pays for its steps and for the rings
in its spots (`pathPrice`). It may begin and end at any part of a unit of time, not only at whole
times.

* `blockLaw_piece_apart`, `blockLaw_piece_apart_le`: the inequality of van den Berg and Kesten for
  two pieces that never spend time at the same place at the same moment.
* `Piece.exists_visit`: a piece that visits a region is cut into three, before the first visit,
  between the first and the last visit, and after the last visit. The prices of the three add up,
  and the first and the third part never visit the region.
* `pathPrice_congr`: the price depends on the clocks of the visited blocks only.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Spots -/

/-- One place during the part number `j` of a unit of time that is cut into `k + 1` equal parts. -/
structure Spot where
  /-- the place -/
  place : ℤ
  /-- the number of the unit of time -/
  unit : ℕ
  /-- the unit of time is cut into `k + 1` equal parts -/
  k : ℕ
  /-- the number of the part -/
  j : Fin (k + 1)

namespace Spot

instance : Countable Spot :=
  (Function.LeftInverse.injective
    (f := fun s : Spot ↦ ((s.place, s.unit, ⟨s.k, s.j⟩) : ℤ × ℕ × Σ k : ℕ, Fin (k + 1)))
    (g := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩) fun _ ↦ rfl).countable

/-- The clock that is heard in a spot: the place and the unit of time. -/
def block (s : Spot) : ℤ × ℕ :=
  (s.place, s.unit)

/-- The moments of a spot, counted from the beginning of its unit of time. -/
noncomputable def span (s : Spot) : Set ℝ :=
  cell s.k s.j

/-- The spot `s` is over when the spot `s'` begins. -/
def Before (s s' : Spot) : Prop :=
  s.unit < s'.unit ∨ s.unit = s'.unit ∧ ((s.j : ℝ) + 1) / (s.k + 1) ≤ (s'.j : ℝ) / (s'.k + 1)

theorem Before.disjoint {s s' : Spot} (h : s.Before s') (e : s.block = s'.block) :
    Disjoint s.span s'.span := by
  rcases h with h | ⟨-, h⟩
  · exact absurd (congrArg Prod.snd e) h.ne
  · exact disjoint_left.2 fun t ht ht' ↦ absurd (ht.2.trans h) (not_le.2 ht'.1)

end Spot

/-! ### The price of a list of spots -/

/-- The price of going from `x` over the spots of a list to `y`. -/
noncomputable def pathPrice (a b : ℝ) (ω : Blocks) : ℤ → List Spot → ℤ → ℝ
  | x, [], y => toll a b x y
  | x, s :: l, y =>
    toll a b x s.place + ringsIn (ω s.block) s.span + pathPrice a b ω s.place l y

/-- The price of the steps on the way from `x` over the spots of a list to `y`. -/
def pathSteps (a b : ℝ) : ℤ → List Spot → ℤ → ℝ
  | x, [], y => toll a b x y
  | x, s :: l, y => toll a b x s.place + pathSteps a b s.place l y

section PathPrice

variable (a b : ℝ) (ω : Blocks)

theorem pathPrice_nil (x y : ℤ) : pathPrice a b ω x [] y = toll a b x y :=
  rfl

theorem pathPrice_cons (x y : ℤ) (s : Spot) (l : List Spot) : pathPrice a b ω x (s :: l) y =
    toll a b x s.place + ringsIn (ω s.block) s.span + pathPrice a b ω s.place l y :=
  rfl

theorem pathPrice_eq (y : ℤ) (l : List Spot) : ∀ x, pathPrice a b ω x l y =
    pathSteps a b x l y + ((l.map fun s ↦ ringsIn (ω s.block) s.span).sum : ℕ) := by
  induction l with
  | nil =>
    intro x
    rw [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero]
    rfl
  | cons s l ih =>
    intro x
    have h : pathSteps a b x (s :: l) y = toll a b x s.place + pathSteps a b s.place l y := rfl
    rw [pathPrice_cons, ih, h, List.map_cons, List.sum_cons, Nat.cast_add]
    ring

/-- A way pays at least for its steps. -/
theorem toll_le_pathPrice (y : ℤ) (l : List Spot) : ∀ x, toll a b x y ≤ pathPrice a b ω x l y := by
  induction l with
  | nil => exact fun x ↦ le_rfl
  | cons s l ih =>
    intro x
    have h1 := toll_triangle a b x s.place y
    have h2 := ih s.place
    have h3 : (0 : ℝ) ≤ ringsIn (ω s.block) s.span := Nat.cast_nonneg _
    rw [pathPrice_cons]
    linarith

/-- The first step may be made over another place. -/
theorem pathPrice_le_toll_add (x y z : ℤ) (l : List Spot) :
    pathPrice a b ω x l y ≤ toll a b x z + pathPrice a b ω z l y := by
  cases l with
  | nil => exact toll_triangle a b x z y
  | cons s l =>
    have h := toll_triangle a b x z s.place
    rw [pathPrice_cons, pathPrice_cons]
    linarith

/-- The last step may be made over another place. -/
theorem pathPrice_le_add_toll (y z : ℤ) (l : List Spot) : ∀ x,
    pathPrice a b ω x l y ≤ pathPrice a b ω x l z + toll a b z y := by
  induction l with
  | nil => exact fun x ↦ toll_triangle a b x z y
  | cons s l ih =>
    intro x
    have h := ih s.place
    rw [pathPrice_cons, pathPrice_cons]
    linarith

/-- One way after the other. -/
theorem pathPrice_append_le (y z : ℤ) (l l' : List Spot) : ∀ x,
    pathPrice a b ω x (l ++ l') y ≤ pathPrice a b ω x l z + pathPrice a b ω z l' y := by
  induction l with
  | nil => exact fun x ↦ pathPrice_le_toll_add a b ω x y z l'
  | cons s l ih =>
    intro x
    have h := ih s.place
    rw [List.cons_append, pathPrice_cons, pathPrice_cons]
    linarith

/-- **Cut before a spot:** the prices add up. -/
theorem pathPrice_append_cons (y : ℤ) (l l' : List Spot) (s : Spot) : ∀ x,
    pathPrice a b ω x (l ++ s :: l') y =
      pathPrice a b ω x l s.place + pathPrice a b ω s.place (s :: l') y := by
  induction l with
  | nil =>
    intro x
    rw [List.nil_append, pathPrice_cons, pathPrice_nil, pathPrice_cons, toll_self]
    ring
  | cons r l ih =>
    intro x
    rw [List.cons_append, pathPrice_cons, ih, pathPrice_cons a b ω x]
    ring

/-- **Cut after a spot:** the prices add up. -/
theorem pathPrice_append_singleton (y : ℤ) (l l' : List Spot) (s : Spot) : ∀ x,
    pathPrice a b ω x (l ++ s :: l') y =
      pathPrice a b ω x (l ++ [s]) s.place + pathPrice a b ω s.place l' y := by
  induction l with
  | nil =>
    intro x
    rw [List.nil_append, List.nil_append, pathPrice_cons, pathPrice_cons, pathPrice_nil, toll_self]
    ring
  | cons r l ih =>
    intro x
    rw [List.cons_append, List.cons_append, pathPrice_cons, pathPrice_cons, ih]
    ring

variable {ω}

/-- The price depends on the clocks of the visited blocks only. -/
theorem pathPrice_congr {ω' : Blocks} (y : ℤ) (l : List Spot) :
    (∀ s ∈ l, ω s.block = ω' s.block) → ∀ x, pathPrice a b ω x l y = pathPrice a b ω' x l y := by
  induction l with
  | nil => exact fun _ x ↦ rfl
  | cons s l ih =>
    intro h x
    rw [pathPrice_cons, pathPrice_cons, h s List.mem_cons_self,
      ih fun r hr ↦ h r (List.mem_cons_of_mem s hr)]

end PathPrice

/-! ### Pieces -/

/-- A way from the place `x` over finitely many spots, one after the other, to the place `y`. -/
structure Piece where
  /-- the first place -/
  x : ℤ
  /-- the last place -/
  y : ℤ
  /-- the spots where the piece spends its time -/
  spots : List Spot
  /-- the spots are in the order of time -/
  ordered : spots.Pairwise Spot.Before

namespace Piece

instance : Countable Piece := by
  refine Function.Injective.countable
    (f := fun p : Piece ↦ ((p.x, p.y, p.spots) : ℤ × ℤ × List Spot)) ?_
  rintro ⟨x, y, l, h⟩ ⟨x', y', l', h'⟩ e
  obtain rfl : x = x' := congrArg Prod.fst e
  obtain rfl : y = y' := congrArg (fun r : ℤ × ℤ × List Spot ↦ r.2.1) e
  obtain rfl : l = l' := congrArg (fun r : ℤ × ℤ × List Spot ↦ r.2.2) e
  rfl

/-- The price of a piece. -/
noncomputable def price (a b : ℝ) (ω : Blocks) (p : Piece) : ℝ :=
  pathPrice a b ω p.x p.spots p.y

/-- The moments of the unit of time number `e.2` that the piece spends at the place `e.1`. -/
def times (p : Piece) (e : ℤ × ℕ) : Set ℝ :=
  {t | ∃ s ∈ p.spots, s.block = e ∧ t ∈ s.span}

/-- The pieces never spend time at the same place at the same moment. Places that a piece only
passes (its ends `x` and `y`, places jumped over) do not count. -/
def Apart (p p' : Piece) : Prop :=
  ∀ e, Disjoint (p.times e) (p'.times e)

/-- Two pieces are apart if no spot of the one meets a spot of the other. -/
theorem apart_iff {p p' : Piece} : p.Apart p' ↔
    ∀ s ∈ p.spots, ∀ s' ∈ p'.spots, s.block = s'.block → Disjoint s.span s'.span := by
  constructor
  · intro h s hs s' hs' e
    exact disjoint_left.2 fun t ht ht' ↦
      disjoint_left.1 (h s'.block) ⟨s, hs, e, ht⟩ ⟨s', hs', rfl, ht'⟩
  · intro h e
    refine disjoint_left.2 ?_
    rintro t ⟨s, hs, he, ht⟩ ⟨s', hs', he', ht'⟩
    exact disjoint_left.1 (h s hs s' hs' (he.trans he'.symm)) ht ht'

/-- Parts of pieces that are apart are apart. -/
theorem Apart.of_subset {p p' q q' : Piece} (h : p.Apart p') (hq : q.spots ⊆ p.spots)
    (hq' : q'.spots ⊆ p'.spots) : q.Apart q' :=
  apart_iff.2 fun s hs s' hs' ↦ apart_iff.1 h s (hq hs) s' (hq' hs')

theorem measurableSet_times (p : Piece) (e : ℤ × ℕ) : MeasurableSet (p.times e) := by
  have h1 : p.times e = ⋃ s : Spot, ⋃ _ : s ∈ p.spots ∧ s.block = e, s.span := by
    ext t
    simp only [times, mem_setOf_eq, mem_iUnion, exists_prop, and_assoc]
  rw [h1]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_Ioc

/-- The clocks that a piece hears. -/
def clocks (p : Piece) : Finset (ℤ × ℕ) :=
  Finset.univ.image fun i : Fin p.spots.length ↦ (p.spots[i.1]).block

/-- **A piece pays for its steps and for the rings that it hears.** -/
theorem price_eq (a b : ℝ) (ω : Blocks) (p : Piece) :
    p.price a b ω = pathSteps a b p.x p.spots p.y + heardBy p.times p.clocks ω := by
  have hd : ∀ i i' : Fin p.spots.length, (p.spots[i.1]).block = (p.spots[i'.1]).block → i ≠ i' →
      Disjoint (p.spots[i.1]).span (p.spots[i'.1]).span := by
    intro i i' e hne
    have key := List.pairwise_iff_getElem.1 p.ordered
    rcases lt_or_gt_of_ne hne with h | h
    · exact (key i.1 i'.1 i.2 i'.2 h).disjoint e
    · exact ((key i'.1 i.1 i'.2 i.2 h).disjoint e.symm).symm
  have h1 : (fun e ↦ {t | ∃ i : Fin p.spots.length, (p.spots[i.1]).block = e ∧
      t ∈ (p.spots[i.1]).span}) = p.times := by
    funext e
    ext t
    constructor
    · rintro ⟨i, hi, ht⟩
      exact ⟨p.spots[i.1], List.getElem_mem i.2, hi, ht⟩
    · rintro ⟨s, hs, he, ht⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
      exact ⟨⟨i, hi⟩, he, ht⟩
  have h2 : (p.spots.map fun s ↦ ringsIn (ω s.block) s.span).sum = heardBy p.times p.clocks ω := by
    rw [← h1, ← Fin.sum_univ_fun_getElem]
    exact sum_ringsIn_eq_heardBy (fun i : Fin p.spots.length ↦ (p.spots[i.1]).block)
      (fun i ↦ (p.spots[i.1]).span) hd ω
  rw [← h2]
  exact pathPrice_eq a b ω p.y p.spots p.x

end Piece

/-! ### The inequality -/

/-- The inequality for pieces and lower sets of prices. -/
theorem blockLaw_piece_apart (a b : ℝ) {H H' : Piece → Set ℝ} (hH : ∀ p, IsLowerSet (H p))
    (hH' : ∀ p, IsLowerSet (H' p)) :
    blockLaw {ω | ∃ p p' : Piece, p.Apart p' ∧ p.price a b ω ∈ H p ∧ p'.price a b ω ∈ H' p'} ≤
      blockLaw {ω | ∃ p : Piece, p.price a b ω ∈ H p} *
        blockLaw {ω | ∃ p : Piece, p.price a b ω ∈ H' p} := by
  have hlow : ∀ {L : Piece → Set ℝ}, (∀ p, IsLowerSet (L p)) →
      ∀ p, IsLowerSet {n : ℕ | pathSteps a b p.x p.spots p.y + n ∈ L p} := fun hL p _ _ hle hn ↦
    hL p (add_le_add le_rfl (Nat.cast_le.2 hle)) hn
  have h := field_apart_le (fun _ : ℤ × ℕ ↦ volume.restrict (Ioc (0 : ℝ) 1))
    (K := fun p : Piece ↦ p.times) (fun p e ↦ p.measurableSet_times e) (fun p ↦ p.clocks)
    (hlow hH) (hlow hH')
  simp only [mem_setOf_eq, ← Piece.price_eq] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨p, p', h1, h2⟩
  exact ⟨p, p', fun e _ _ ↦ h1 e, h2⟩

/-- **Two pieces that never spend time at the same place at the same moment**, each with a price
that is at most its bound: the probability is at most the product. The pieces are taken from any two
sets, and the bound may depend on the piece. -/
theorem blockLaw_piece_apart_le (a b : ℝ) (S S' : Set Piece) (s s' : Piece → ℝ) :
    blockLaw {ω | ∃ p ∈ S, ∃ p' ∈ S', p.Apart p' ∧ p.price a b ω ≤ s p ∧ p'.price a b ω ≤ s' p'} ≤
      blockLaw {ω | ∃ p ∈ S, p.price a b ω ≤ s p} *
        blockLaw {ω | ∃ p ∈ S', p.price a b ω ≤ s' p} := by
  refine le_trans (measure_mono ?_) (blockLaw_piece_apart a b
    (H := fun p ↦ {r | p ∈ S ∧ r ≤ s p}) (H' := fun p ↦ {r | p ∈ S' ∧ r ≤ s' p})
    (fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans hp.2⟩) fun _ _ _ hle hp ↦ ⟨hp.1, hle.trans hp.2⟩)
  rintro ω ⟨p, hp, p', hp', h, h1, h2⟩
  exact ⟨p, p', h, ⟨hp, h1⟩, hp', h2⟩

/-! ### The first and the last visit -/

theorem exists_first {α : Type*} {V : α → Prop} {l : List α} (h : ∃ s ∈ l, V s) :
    ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ V s ∧ ∀ r ∈ l₁, ¬V r := by
  induction l with
  | nil =>
    obtain ⟨s, hs, -⟩ := h
    exact absurd hs List.not_mem_nil
  | cons r l ih =>
    by_cases hr : V r
    · exact ⟨[], r, l, rfl, hr, fun q hq ↦ absurd hq List.not_mem_nil⟩
    · obtain ⟨s, hs, hV⟩ := h
      have hs' : s ∈ l := (List.mem_cons.1 hs).resolve_left fun e ↦ hr (e ▸ hV)
      obtain ⟨l₁, s', l₂, e, h1, h2⟩ := ih ⟨s, hs', hV⟩
      refine ⟨r :: l₁, s', l₂, by rw [e, List.cons_append], h1, fun q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with hq | hq
      · rw [hq]
        exact hr
      · exact h2 q hq

theorem exists_last {α : Type*} {V : α → Prop} {l : List α} (h : ∃ s ∈ l, V s) :
    ∃ l₁ s l₂, l = l₁ ++ s :: l₂ ∧ V s ∧ ∀ r ∈ l₂, ¬V r := by
  induction l with
  | nil =>
    obtain ⟨s, hs, -⟩ := h
    exact absurd hs List.not_mem_nil
  | cons r l ih =>
    by_cases hl : ∃ s ∈ l, V s
    · obtain ⟨l₁, s, l₂, e, h1, h2⟩ := ih hl
      exact ⟨r :: l₁, s, l₂, by rw [e, List.cons_append], h1, h2⟩
    · obtain ⟨s, hs, hV⟩ := h
      have hs' : s = r := (List.mem_cons.1 hs).resolve_right fun h' ↦ hl ⟨s, h', hV⟩
      exact ⟨[], r, l, rfl, hs' ▸ hV, fun q hq hq' ↦ hl ⟨q, hq, hq'⟩⟩

/-- **A piece is cut at its first and at its last visit to a region.** The middle part `q` begins
and ends with a spot in the region, the outer parts never visit it, and the prices add up. -/
theorem Piece.exists_visit (p : Piece) (H : Set (ℤ × ℕ)) (h : ∃ s ∈ p.spots, s.block ∈ H) :
    ∃ (l₁ l₃ : List Spot) (q : Piece), p.spots = l₁ ++ q.spots ++ l₃ ∧
      (∀ s ∈ l₁, s.block ∉ H) ∧ (∀ s ∈ l₃, s.block ∉ H) ∧
      (∃ s l, q.spots = s :: l ∧ s.place = q.x ∧ s.block ∈ H) ∧
      (∃ s l, q.spots = l ++ [s] ∧ s.place = q.y ∧ s.block ∈ H) ∧
      ∀ (a b : ℝ) (ω : Blocks), p.price a b ω =
        pathPrice a b ω p.x l₁ q.x + q.price a b ω + pathPrice a b ω q.y l₃ p.y := by
  obtain ⟨l₁, s, m, e1, hs, h1⟩ := exists_first (V := fun s : Spot ↦ s.block ∈ H) h
  obtain ⟨m₁, s', l₃, e2, hs', h3⟩ := exists_last (V := fun s : Spot ↦ s.block ∈ H) (l := s :: m)
    ⟨s, List.mem_cons_self, hs⟩
  have e : p.spots = l₁ ++ (m₁ ++ [s']) ++ l₃ := by
    rw [e1, e2, List.append_assoc, List.append_assoc, List.singleton_append]
  have ho := p.ordered
  rw [e] at ho
  have hfirst : ∃ r l, m₁ ++ [s'] = r :: l ∧ r = s := by
    cases m₁ with
    | nil => exact ⟨s', [], rfl, (List.cons.inj e2).1.symm⟩
    | cons c m' => exact ⟨c, m' ++ [s'], rfl, (List.cons.inj e2).1.symm⟩
  obtain ⟨r, l, hr, hrs⟩ := hfirst
  refine ⟨l₁, l₃, ⟨s.place, s'.place, m₁ ++ [s'],
    (List.pairwise_append.1 (List.pairwise_append.1 ho).1).2.1⟩, e, h1, h3,
    ⟨r, l, hr, congrArg Spot.place hrs, by rw [hrs]; exact hs⟩,
    ⟨s', m₁, rfl, rfl, hs'⟩, fun a b ω ↦ ?_⟩
  have h4 : p.price a b ω = pathPrice a b ω p.x (l₁ ++ s :: m) p.y := by
    rw [← e1]
    rfl
  rw [h4, pathPrice_append_cons, e2, pathPrice_append_singleton]
  exact (add_assoc _ _ _).symm

end KExclusionFlux.KExclusion.Price
