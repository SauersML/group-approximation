/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Pieces
public import KExclusionFlux.KExclusion.Apart.RouteCost
public import Mathlib.Data.List.OfFn

set_option autoImplicit false

/-!
# Routes as pieces

A route is a piece (`Route.toPiece`): it goes from `x` over the parts of all its ways to `y`. Its
price as a piece is at most its price as a route (`Route.price_toPiece_le`), since a route may make
a detour over the places `z k`. It spends its time at the same places at the same moments
(`Route.times_toPiece`). So a route can be cut at its first and at its last visit to a region
(`Route.exists_visit`), also if these are not at whole times.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-- The spots of a way through the unit of time number `u`. -/
def Way.spots (w : Way) (u : ℕ) : List Spot :=
  List.ofFn fun j : Fin (w.1 + 1) ↦ ⟨w.2 j, u, w.1, j⟩

/-- The price of finitely many spots in a row. -/
theorem pathPrice_ofFn (a b : ℝ) (ω : Blocks) (y : ℤ) (n : ℕ) : ∀ (f : Fin (n + 1) → Spot) (x : ℤ),
    pathPrice a b ω x (List.ofFn f) y = toll a b x (f 0).place +
      ((∑ j, (ringsIn (ω (f j).block) (f j).span : ℝ)) +
        ∑ j : Fin n, toll a b (f j.castSucc).place (f j.succ).place) +
      toll a b (f (Fin.last n)).place y := by
  induction n with
  | zero =>
    intro f x
    have h1 : List.ofFn f = [f 0] := by rw [List.ofFn_succ, List.ofFn_zero]
    have h2 : ∑ j : Fin (0 + 1), (ringsIn (ω (f j).block) (f j).span : ℝ) =
        ringsIn (ω (f 0).block) (f 0).span := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    have h3 : (f (Fin.last 0)).place = (f 0).place := rfl
    rw [h1, h2, h3, Fin.sum_univ_zero, pathPrice_cons, pathPrice_nil]
    ring
  | succ n ih =>
    intro f x
    have h2 : ∑ j : Fin (n + 1 + 1), (ringsIn (ω (f j).block) (f j).span : ℝ) =
        ringsIn (ω (f 0).block) (f 0).span +
          ∑ j : Fin (n + 1), (ringsIn (ω (f j.succ).block) (f j.succ).span : ℝ) :=
      Fin.sum_univ_succ _
    have h3 : ∑ j : Fin (n + 1), toll a b (f j.castSucc).place (f j.succ).place =
        toll a b (f 0).place (f (Fin.succ 0)).place +
          ∑ j : Fin n, toll a b (f j.castSucc.succ).place (f j.succ.succ).place :=
      Fin.sum_univ_succ _
    have h4 : (f (Fin.last n).succ).place = (f (Fin.last (n + 1))).place := rfl
    rw [List.ofFn_succ, pathPrice_cons, ih fun j ↦ f j.succ, h2, h3, h4]
    ring

theorem pathPrice_spots (a b : ℝ) (ω : Blocks) (u : ℕ) (x y : ℤ) (w : Way) :
    pathPrice a b ω x (Way.spots w u) y = wayPrice a b (fun i ↦ ω (i, u)) x y w := by
  have h := pathPrice_ofFn a b ω y w.1 (fun j ↦ ⟨w.2 j, u, w.1, j⟩) x
  refine h.trans ?_
  unfold wayPrice
  simp only [rings_eq_ringsIn]
  rfl

namespace Route

/-- The spots of a route. -/
def spots (ρ : Route) : List Spot :=
  (List.ofFn fun k : Fin ρ.n ↦ Way.spots (ρ.w k) (ρ.m + k)).flatten

theorem mem_spots {ρ : Route} {s : Spot} : s ∈ ρ.spots ↔
    ∃ (k : Fin ρ.n) (j : Fin ((ρ.w k).1 + 1)), s = ⟨(ρ.w k).2 j, ρ.m + k, (ρ.w k).1, j⟩ := by
  unfold spots
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hs⟩
    obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hl
    rw [← hk] at hs
    obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hs
    exact ⟨k, j, hj.symm⟩
  · rintro ⟨k, j, h⟩
    exact ⟨_, (List.mem_ofFn' _ _).2 ⟨k, rfl⟩, (List.mem_ofFn' _ _).2 ⟨j, h.symm⟩⟩

theorem pairwise_spots (ρ : Route) : ρ.spots.Pairwise Spot.Before := by
  unfold spots
  refine List.pairwise_flatten.2 ⟨fun l hl ↦ ?_, List.pairwise_ofFn.2 fun k k' h s hs s' hs' ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (List.mem_ofFn' _ _).1 hl
    rw [← hk]
    refine List.pairwise_ofFn.2 fun j j' h ↦ Or.inr ⟨rfl, ?_⟩
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.1 h)
    have h2 : (((j : ℕ) : ℝ) + 1) / ((ρ.w k).1 + 1) ≤ ((j' : ℕ) : ℝ) / ((ρ.w k).1 + 1) := by gcongr
    exact h2
  · obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hs
    obtain ⟨j', hj'⟩ := (List.mem_ofFn' _ _).1 hs'
    rw [← hj, ← hj']
    exact Or.inl (Nat.add_lt_add_left (Fin.lt_def.1 h) ρ.m)

/-- A route as a piece. -/
def toPiece (ρ : Route) : Piece :=
  ⟨ρ.x, ρ.y, ρ.spots, ρ.pairwise_spots⟩

/-- As a piece a route is at most as expensive. -/
theorem price_toPiece_le (a b : ℝ) (ω : Blocks) (ρ : Route) :
    ρ.toPiece.price a b ω ≤ ρ.price a b ω := by
  obtain ⟨m, n, x, y, z, w⟩ := ρ
  have key : ∀ (n : ℕ) (y : ℤ) (z : Fin (n + 1) → ℤ) (w : Fin n → Way),
      pathPrice a b ω x (List.ofFn fun k : Fin n ↦ Way.spots (w k) (m + k)).flatten y ≤
        price a b ω ⟨m, n, x, y, z, w⟩ := by
    intro n
    induction n with
    | zero =>
      intro y z w
      have h1 : price a b ω ⟨m, 0, x, y, z, w⟩ = toll a b x (z 0) +
          ∑ k : Fin 0, wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc) (z k.succ) (w k) +
            toll a b (z 0) y := rfl
      rw [h1, Fin.sum_univ_zero, add_zero, List.ofFn_zero, List.flatten_nil]
      exact toll_triangle a b x (z 0) y
    | succ n ih =>
      intro y z w
      have h1 : (List.ofFn fun k : Fin (n + 1) ↦ Way.spots (w k) (m + k)).flatten =
          (List.ofFn fun k : Fin n ↦ Way.spots (w k.castSucc) (m + k)).flatten ++
            Way.spots (w (Fin.last n)) (m + n) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        rfl
      have h2 := ih (z (Fin.last n).castSucc) (fun k ↦ z k.castSucc) fun k ↦ w k.castSucc
      have h3 := pathPrice_append_le a b ω y (z (Fin.last n).castSucc)
        (List.ofFn fun k : Fin n ↦ Way.spots (w k.castSucc) (m + k)).flatten
        (Way.spots (w (Fin.last n)) (m + n)) x
      have h4 := pathPrice_le_add_toll a b ω y (z (Fin.last (n + 1)))
        (Way.spots (w (Fin.last n)) (m + n)) (z (Fin.last n).castSucc)
      rw [pathPrice_spots a b ω (m + n) _ (z (Fin.last (n + 1)))] at h4
      rw [h1, price_succ]
      linarith
  exact key n y z w

/-- As a piece a route spends its time at the same places at the same moments. -/
theorem times_toPiece (ρ : Route) : ρ.toPiece.times = ρ.times := by
  funext e
  ext t
  constructor
  · rintro ⟨s, hs, he, ht⟩
    obtain ⟨k, j, rfl⟩ := (mem_spots (ρ := ρ)).1 hs
    exact ⟨k, congrArg Prod.snd he, j, congrArg Prod.fst he, ht⟩
  · rintro ⟨k, hk, j, hj, ht⟩
    exact ⟨⟨(ρ.w k).2 j, ρ.m + k, (ρ.w k).1, j⟩, (mem_spots (ρ := ρ)).2 ⟨k, j, rfl⟩,
      Prod.ext hj hk, ht⟩

theorem Apart.toPiece {ρ ρ' : Route} (h : ρ.Apart ρ') : ρ.toPiece.Apart ρ'.toPiece := fun e ↦ by
  rw [times_toPiece, times_toPiece]
  exact h e

/-- A route that stays in a region has its spots there. -/
theorem StaysIn.block_mem {ρ : Route} {A : Set (ℤ × ℕ)} (h : ρ.StaysIn A) :
    ∀ s ∈ ρ.toPiece.spots, s.block ∈ A := fun s hs ↦ by
  obtain ⟨k, j, e⟩ := (mem_spots (ρ := ρ)).1 hs
  rw [e]
  exact h k j

/-- **A route is cut at its first and at its last visit to a region.** The part `q` between them
begins and ends in the region, the outer parts never visit it, and together the three parts are at
most as expensive as the route. -/
theorem exists_visit (ρ : Route) (H : Set (ℤ × ℕ)) (h : ∃ s ∈ ρ.toPiece.spots, s.block ∈ H) :
    ∃ (l₁ l₃ : List Spot) (q : Piece), ρ.toPiece.spots = l₁ ++ q.spots ++ l₃ ∧
      (∀ s ∈ l₁, s.block ∉ H) ∧ (∀ s ∈ l₃, s.block ∉ H) ∧
      (∃ s l, q.spots = s :: l ∧ s.place = q.x ∧ s.block ∈ H) ∧
      (∃ s l, q.spots = l ++ [s] ∧ s.place = q.y ∧ s.block ∈ H) ∧
      ∀ (a b : ℝ) (ω : Blocks), pathPrice a b ω ρ.x l₁ q.x + q.price a b ω +
        pathPrice a b ω q.y l₃ ρ.y ≤ ρ.price a b ω := by
  obtain ⟨l₁, l₃, q, h1, h2, h3, h4, h5, h6⟩ := ρ.toPiece.exists_visit H h
  exact ⟨l₁, l₃, q, h1, h2, h3, h4, h5, fun a b ω ↦ (h6 a b ω).symm.trans_le
    (ρ.price_toPiece_le a b ω)⟩

end Route

end KExclusionFlux.KExclusion.Price
