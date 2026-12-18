/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.RouteCost
public import KExclusionFlux.KExclusion.Price.Strand

/-!
# Two routes that don't meet

Take four prices for the same units of time, from `x` and `x'` to `y` and `y'`.  Suppose that the
prices from `x` to `y` and from `x'` to `y'` are together smaller than those from `x` to `y'` and
from `x'` to `y`.  Then there are nearly best routes from `x` to `y` and from `x'` to `y'` that are
never at the same place at the same moment (`exists_apart_routes`).

*Proof.*  Cut all units of time into the same number of cells, so that both routes are strands: each
stays at one place during each cell.  If the two are at the same place in some cell, then they can
change partners there (`exists_exchange`).  This gives a way from `x` to `y'` and one from `x'` to
`y`, together at the same price, which is too cheap.

The case in use is a border of two families of ways: the first family reaches `z` at a lower price
than the second one, and `z + 1` not.
-/

@[expose] public section

set_option autoImplicit false

open Finset (range)
open MeasureTheory
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ}

/-! ### Two strands change partners -/

/-- Two strands that are at the same place in one cell can change partners there. -/
theorem exists_exchange (a b : ℝ) (X : ℤ × ℕ → ℕ) (x x' : ℤ) {P P' : ℕ → ℤ} {T c : ℕ} (hc : c < T)
    (h : P c = P' c) : ∃ Q Q' : ℕ → ℤ, Q T = P' T ∧ Q' T = P T ∧
      strandPrice a b X x Q T + strandPrice a b X x' Q' T =
        strandPrice a b X x P T + strandPrice a b X x' P' T := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℤ, ∀ i, Q i = if i ≤ c then P i else P' i := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℕ → ℤ, ∀ i, Q' i = if i ≤ c then P' i else P i := ⟨_, fun _ ↦ rfl⟩
  have q1 : ∀ i ≤ c, Q i = P i := fun i hi ↦ by rw [hQ, if_pos hi]
  have q1' : ∀ i ≤ c, Q' i = P' i := fun i hi ↦ by rw [hQ', if_pos hi]
  have q2 : ∀ i, c ≤ i → Q i = P' i := by
    intro i hi
    rcases hi.eq_or_lt with e | e
    · rw [← e, q1 c le_rfl, h]
    · rw [hQ, if_neg (not_le.2 e)]
  have q2' : ∀ i, c ≤ i → Q' i = P i := by
    intro i hi
    rcases hi.eq_or_lt with e | e
    · rw [← e, q1' c le_rfl, h]
    · rw [hQ', if_neg (not_le.2 e)]
  refine ⟨Q, Q', q2 T hc.le, q2' T hc.le, ?_⟩
  have key : ∑ i ∈ range T, ((X (Q i, i) : ℝ) + toll a b (Q i) (Q (i + 1))) +
      ∑ i ∈ range T, ((X (Q' i, i) : ℝ) + toll a b (Q' i) (Q' (i + 1))) =
        ∑ i ∈ range T, ((X (P i, i) : ℝ) + toll a b (P i) (P (i + 1))) +
          ∑ i ∈ range T, ((X (P' i, i) : ℝ) + toll a b (P' i) (P' (i + 1))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_or_ge i c with hi | hi
    · rw [q1 i hi.le, q1 (i + 1) hi, q1' i hi.le, q1' (i + 1) hi]
    · have hi' : c ≤ i + 1 := hi.trans (Nat.le_succ i)
      rw [q2 i hi, q2 (i + 1) hi', q2' i hi, q2' (i + 1) hi']
      exact add_comm _ _
  unfold strandPrice
  rw [q1 0 (Nat.zero_le c), q1' 0 (Nat.zero_le c)]
  linarith

/-! ### A strand as a route -/

/-- The strand `P` with `L` cells in each of `n` units of time, as a route. -/
def strandRoute (L n : ℕ) (x : ℤ) (P : ℕ → ℤ) : Route :=
  ⟨0, n, x, P (n * L), fun k ↦ P (k * L), fun k ↦ ⟨L - 1, fun j ↦ P (k * L + j)⟩⟩

theorem price_strandRoute {L : ℕ} (hL : 0 < L) (ω : Blocks) (n : ℕ) (x : ℤ) (P : ℕ → ℤ) :
    (strandRoute L n x P).price a b ω =
      strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L) := by
  have hN : ∀ _ : ℕ, 0 < L := fun _ ↦ hL
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = ∑ j ∈ range L,
      ((cells (fun _ ↦ L) ω (P (k * L + j), k * L + j) : ℝ) +
        toll a b (P (k * L + j)) (P (k * L + j + 1))) := ⟨_, fun _ ↦ rfl⟩
  have h1 : ∀ k : ℕ, wayPrice a b (fun i ↦ ω (i, 0 + k)) (P (k * L)) (P ((k + 1) * L))
      ⟨L - 1, fun j ↦ P (k * L + j)⟩ = g k := by
    intro k
    have h := wayPrice_strand (a := a) (b := b) (N := fun _ ↦ L) hN ω P k
    rw [start_const, start_const] at h
    rw [Nat.zero_add, hg]
    exact h
  have h2 : ∀ n, strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L) =
      toll a b x (P 0) + ∑ k ∈ range n, g k := by
    intro n
    induction n with
    | zero => rw [Nat.zero_mul, strandPrice_zero, Finset.sum_range_zero, add_zero]
    | succ n ih => rw [Nat.succ_mul, strandPrice_add, ih, Finset.sum_range_succ, hg n, add_assoc]
  have h3 : (strandRoute L n x P).price a b ω = toll a b x (P (0 * L)) +
      ∑ k : Fin n, wayPrice a b (fun i ↦ ω (i, 0 + (k : ℕ))) (P ((k : ℕ) * L))
        (P (((k : ℕ) + 1) * L)) ⟨L - 1, fun j ↦ P ((k : ℕ) * L + j)⟩ +
          toll a b (P (n * L)) (P (n * L)) := rfl
  rw [h3, h2, toll_self, add_zero, Nat.zero_mul, ← Fin.sum_univ_eq_sum_range g n]
  exact congrArg (toll a b x (P 0) + ·) (Finset.sum_congr rfl fun k _ ↦ h1 k)

/-- Strands that are at different places in every cell are never at the same place at the same
moment. -/
theorem apart_strandRoute {L n : ℕ} (hL : 0 < L) (x x' : ℤ) {P P' : ℕ → ℤ}
    (h : ∀ c < n * L, P c ≠ P' c) : (strandRoute L n x P).Apart (strandRoute L n x' P') := by
  intro e
  refine Set.disjoint_left.2 ?_
  rintro t ⟨k, hk, j, hj, ht⟩ ⟨k', hk', j', hj', ht'⟩
  obtain rfl : k = k' := Fin.ext (Nat.add_left_cancel (hk.trans hk'.symm))
  obtain rfl : j = j' := by
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_cell hne) ht ht'
  have h1 : (j : ℕ) < L - 1 + 1 := j.2
  have h2 : ((k : ℕ) + 1) * L ≤ n * L := Nat.mul_le_mul_right L k.2
  rw [Nat.succ_mul] at h2
  exact h _ (by omega) (hj.trans hj'.symm)

theorem price_le_strandPrice (ha : 0 ≤ a) (hb : 0 ≤ b) {L : ℕ} (hL : 0 < L) (ω : Blocks) (n : ℕ)
    (x : ℤ) (P : ℕ → ℤ) : price a b Set.univ ω 0 n x (P (n * L)) ≤
      strandPrice a b (cells (fun _ ↦ L) ω) x P (n * L) := by
  have h := cost_le_strandPrice (N := fun _ ↦ L) ha hb (fun _ ↦ hL) (A := Set.univ) ω x P n
    fun _ _ ↦ Set.mem_univ _
  rw [start_const] at h
  exact ENNReal.toReal_le_of_le_ofReal (strandPrice_nonneg ha hb _ x P _) h

/-! ### Two routes that don't meet -/

/-- **Two nearly best routes that are never at the same place at the same moment.** -/
theorem exists_apart_routes (ha : 0 ≤ a) (hb : 0 ≤ b) (ω : Blocks) {n : ℕ} {x x' y y' : ℤ}
    {s s' : ℝ} (h : price a b Set.univ ω 0 n x y + price a b Set.univ ω 0 n x' y' <
      price a b Set.univ ω 0 n x y' + price a b Set.univ ω 0 n x' y)
    (hs : price a b Set.univ ω 0 n x y < s) (hs' : price a b Set.univ ω 0 n x' y' < s') :
    ∃ ρ ρ' : Route, ρ.Apart ρ' ∧ (ρ.m = 0 ∧ ρ.n = n ∧ ρ.x = x ∧ ρ.y = y) ∧
      (ρ'.m = 0 ∧ ρ'.n = n ∧ ρ'.x = x' ∧ ρ'.y = y') ∧
        ρ.price a b ω < s ∧ ρ'.price a b ω < s' := by
  have hA : ∀ k : ℕ, ∃ i : ℤ, (i, k) ∈ (Set.univ : Set (ℤ × ℕ)) := fun _ ↦ ⟨0, Set.mem_univ _⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (price a b Set.univ ω 0 n x y' + price a b Set.univ ω 0 n x' y -
      (price a b Set.univ ω 0 n x y + price a b Set.univ ω 0 n x' y')) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  -- the same bounds, but closer to the prices
  have near : ∀ {u v : ℤ} {r : ℝ}, price a b Set.univ ω 0 n u v < r → ∃ D : ℕ, 0 < D ∧
      ∀ L : ℕ, 0 < L → D ∣ L → ∃ P : ℕ → ℤ, P (n * L) = v ∧
        strandPrice a b (cells (fun _ ↦ L) ω) u P (n * L) < r ∧
          strandPrice a b (cells (fun _ ↦ L) ω) u P (n * L) <
            price a b Set.univ ω 0 n u v + δ := by
    intro u v r hr
    have h1 : price a b Set.univ ω 0 n u v < min r (price a b Set.univ ω 0 n u v + δ) :=
      lt_min hr (by linarith)
    obtain ⟨D, hD, h2⟩ := exists_strand Set.univ ω u n v _
      ((ENNReal.lt_ofReal_iff_toReal_lt (cost_ne_top hA ω 0 n u v)).2 h1)
    refine ⟨D, hD, fun L hL hDL ↦ ?_⟩
    obtain ⟨P, -, h3, h4⟩ := h2 L hL hDL
    exact ⟨P, h3, h4.trans_le (min_le_left _ _), h4.trans_le (min_le_right _ _)⟩
  obtain ⟨D, hD, h1⟩ := near hs
  obtain ⟨D', hD', h2⟩ := near hs'
  have hL : 0 < D * D' := Nat.mul_pos hD hD'
  obtain ⟨P, p1, p2, p3⟩ := h1 (D * D') hL (Dvd.intro _ rfl)
  obtain ⟨P', p1', p2', p3'⟩ := h2 (D * D') hL (Dvd.intro_left _ rfl)
  refine ⟨strandRoute (D * D') n x P, strandRoute (D * D') n x' P',
    apart_strandRoute hL x x' fun c hc hPc ↦ ?_, ⟨rfl, rfl, rfl, p1⟩, ⟨rfl, rfl, rfl, p1'⟩, ?_, ?_⟩
  · obtain ⟨Q, Q', q1, q2, q3⟩ := exists_exchange a b (cells (fun _ ↦ D * D') ω) x x' hc hPc
    have q4 := price_le_strandPrice ha hb hL ω n x Q
    have q5 := price_le_strandPrice ha hb hL ω n x' Q'
    rw [q1, p1'] at q4
    rw [q2, p1] at q5
    linarith
  · rw [price_strandRoute hL]
    exact p2
  · rw [price_strandRoute hL]
    exact p2'

end KExclusionFlux.KExclusion.Price
