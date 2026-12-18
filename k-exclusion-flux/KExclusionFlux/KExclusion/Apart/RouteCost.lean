/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Routes

set_option autoImplicit false

/-!
# The price is the least price of a route

`price a b A ω m n x y` is defined step by step, one unit of time after the other. Here it is
compared with whole routes: it is less than `s` exactly if there is a route from `x` at the time `m`
to `y` at the time `m + n` that stays in the region `A` and is cheaper than `s` (`cost_lt_iff`,
`price_lt_iff`). So statements on routes, such as `blockLaw_apart_lt`, are statements on prices.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

variable {a b : ℝ}

namespace Route

/-- The route listens only to the clocks in the region `A`. -/
def StaysIn (ρ : Route) (A : Set (ℤ × ℕ)) : Prop :=
  ∀ (k : Fin ρ.n) (j : Fin ((ρ.w k).1 + 1)), ((ρ.w k).2 j, ρ.m + k) ∈ A

/-- The last step of a route. -/
theorem price_end (a b : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) (z : Fin (n + 1) → ℤ)
    (w : Fin n → Way) : price a b ω ⟨m, n, x, y, z, w⟩ =
      price a b ω ⟨m, n, x, z (Fin.last n), z, w⟩ + toll a b (z (Fin.last n)) y := by
  unfold price
  simp only [toll_self, add_zero]

/-- The last unit of time of a route. -/
theorem price_succ (a b : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) (z : Fin (n + 2) → ℤ)
    (w : Fin (n + 1) → Way) : price a b ω ⟨m, n + 1, x, y, z, w⟩ =
      price a b ω ⟨m, n, x, z (Fin.last n).castSucc, fun k ↦ z k.castSucc, fun k ↦ w k.castSucc⟩ +
        wayPrice a b (fun i ↦ ω (i, m + n)) (z (Fin.last n).castSucc) (z (Fin.last (n + 1)))
          (w (Fin.last n)) + toll a b (z (Fin.last (n + 1))) y := by
  have h1 : ∑ k : Fin (n + 1), wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc) (z k.succ) (w k) =
      ∑ k : Fin n, wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc.castSucc) (z k.succ.castSucc)
        (w k.castSucc) + wayPrice a b (fun i ↦ ω (i, m + n)) (z (Fin.last n).castSucc)
          (z (Fin.last (n + 1))) (w (Fin.last n)) := Fin.sum_univ_castSucc _
  have h2 : price a b ω ⟨m, n + 1, x, y, z, w⟩ = toll a b x (z 0) +
      ∑ k : Fin (n + 1), wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc) (z k.succ) (w k) +
        toll a b (z (Fin.last (n + 1))) y := rfl
  have h3 : price a b ω ⟨m, n, x, z (Fin.last n).castSucc, fun k ↦ z k.castSucc,
      fun k ↦ w k.castSucc⟩ = toll a b x (z 0) +
        ∑ k : Fin n, wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc.castSucc)
          (z k.succ.castSucc) (w k.castSucc) +
            toll a b (z (Fin.last n).castSucc) (z (Fin.last n).castSucc) := rfl
  rw [h2, h1, h3, toll_self]
  ring

/-- One more unit of time at the end of a route. -/
theorem price_snoc (a b : ℝ) (ω : Blocks) (m n : ℕ) (x y : ℤ) (z : Fin (n + 1) → ℤ)
    (w : Fin n → Way) (v : Way) :
    price a b ω ⟨m, n + 1, x, y, Fin.snoc (α := fun _ ↦ ℤ) z y, Fin.snoc (α := fun _ ↦ Way) w v⟩ =
      price a b ω ⟨m, n, x, z (Fin.last n), z, w⟩ +
        wayPrice a b (fun i ↦ ω (i, m + n)) (z (Fin.last n)) y v := by
  obtain ⟨z', hz'⟩ : ∃ z' : Fin (n + 2) → ℤ, z' = Fin.snoc (α := fun _ ↦ ℤ) z y := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : Fin (n + 1) → Way, w' = Fin.snoc (α := fun _ ↦ Way) w v := ⟨_, rfl⟩
  have h1 : ∀ k : Fin (n + 1), z' k.castSucc = z k := fun k ↦ by rw [hz', Fin.snoc_castSucc]
  have h2 : ∀ k : Fin n, w' k.castSucc = w k := fun k ↦ by rw [hw', Fin.snoc_castSucc]
  have h3 : z' (Fin.last (n + 1)) = y := by rw [hz', Fin.snoc_last]
  have h4 : w' (Fin.last n) = v := by rw [hw', Fin.snoc_last]
  have h5 : (fun k : Fin (n + 1) ↦ z' k.castSucc) = z := funext h1
  have h6 : (fun k : Fin n ↦ w' k.castSucc) = w := funext h2
  rw [← hz', ← hw', price_succ, h5, h6, h1, h3, h4, toll_self, add_zero]

end Route

/-- A route pays at least the price of the region. -/
theorem cost_le_ofReal_price (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m : ℕ)
    (x : ℤ) (n : ℕ) : ∀ (y : ℤ) (z : Fin (n + 1) → ℤ) (w : Fin n → Way),
      Route.StaysIn ⟨m, n, x, y, z, w⟩ A → 0 ≤ Route.price a b ω ⟨m, n, x, y, z, w⟩ ∧
        cost a b A ω m n x y ≤ ENNReal.ofReal (Route.price a b ω ⟨m, n, x, y, z, w⟩) := by
  induction n with
  | zero =>
    intro y z w _
    have h1 : Route.price a b ω ⟨m, 0, x, y, z, w⟩ = toll a b x (z 0) + toll a b (z 0) y := by
      have h2 : Route.price a b ω ⟨m, 0, x, y, z, w⟩ = toll a b x (z 0) +
          ∑ k : Fin 0, wayPrice a b (fun i ↦ ω (i, m + k)) (z k.castSucc) (z k.succ) (w k) +
            toll a b (z 0) y := rfl
      rw [h2, Fin.sum_univ_zero, add_zero]
    rw [h1, cost_zero]
    exact ⟨add_nonneg (toll_nonneg ha hb _ _) (toll_nonneg ha hb _ _),
      ENNReal.ofReal_le_ofReal (toll_triangle a b x (z 0) y)⟩
  | succ n ih =>
    intro y z w hs
    obtain ⟨h1, h2⟩ := ih (z (Fin.last n).castSucc) (fun k ↦ z k.castSucc) (fun k ↦ w k.castSucc)
      fun k j ↦ hs k.castSucc j
    have h3 := (toll_nonneg ha hb _ _).trans (toll_le_wayPrice a b (fun i ↦ ω (i, m + n))
      (z (Fin.last n).castSucc) (z (Fin.last (n + 1))) (w (Fin.last n)))
    have h4 := toll_nonneg ha hb (z (Fin.last (n + 1))) y
    rw [Route.price_succ]
    refine ⟨add_nonneg (add_nonneg h1 h3) h4, ?_⟩
    rw [ENNReal.ofReal_add (add_nonneg h1 h3) h4, ENNReal.ofReal_add h1 h3, cost_succ]
    refine iInf_le_of_le (z (Fin.last n).castSucc) ?_
    refine (add_le_add h2 ((unitCost_le_add_toll ha hb _ _ _ (z (Fin.last (n + 1))) y).trans
      (add_le_add ?_ le_rfl))).trans (add_assoc _ _ _).symm.le
    exact iInf_le_of_le ⟨w (Fin.last n), fun j ↦ hs (Fin.last n) j⟩ le_rfl

theorem exists_route_of_cost_lt (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m : ℕ)
    (x : ℤ) (n : ℕ) : ∀ (y : ℤ) {s : ℝ}, cost a b A ω m n x y < ENNReal.ofReal s →
      ∃ (z : Fin (n + 1) → ℤ) (w : Fin n → Way), Route.StaysIn ⟨m, n, x, y, z, w⟩ A ∧
        Route.price a b ω ⟨m, n, x, y, z, w⟩ < s := by
  induction n with
  | zero =>
    intro y s h
    rw [cost_zero] at h
    refine ⟨fun _ ↦ x, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
    have h1 : Route.price a b ω ⟨m, 0, x, y, fun _ ↦ x, fun k ↦ k.elim0⟩ = toll a b x x +
        ∑ k : Fin 0, wayPrice a b (fun i ↦ ω (i, m + k)) x x (k.elim0 : Way) + toll a b x y := rfl
    rw [h1, Fin.sum_univ_zero, toll_self, zero_add, zero_add]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (toll_nonneg ha hb x y)).1 h
  | succ n ih =>
    intro y s h
    rw [cost_succ] at h
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 h
    unfold unitCost at hu
    rw [ENNReal.add_iInf] at hu
    obtain ⟨⟨v, hv⟩, hv'⟩ := iInf_lt_iff.1 hu
    have hw : 0 ≤ wayPrice a b (fun i ↦ ω (i, m + n)) u y v :=
      (toll_nonneg ha hb u y).trans (toll_le_wayPrice a b _ u y v)
    have hc : cost a b A ω m n x u ≠ ∞ := (le_self_add.trans_lt hv').ne_top
    have h1 : (cost a b A ω m n x u).toReal + wayPrice a b (fun i ↦ ω (i, m + n)) u y v < s := by
      rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hw] at hv'
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg ENNReal.toReal_nonneg hw)).1 hv'
    obtain ⟨z, w, hs, hp⟩ := ih u ((ENNReal.lt_ofReal_iff_toReal_lt hc).2 (lt_sub_iff_add_lt.2 h1))
    refine ⟨Fin.snoc (α := fun _ ↦ ℤ) z y, Fin.snoc (α := fun _ ↦ Way) w v, fun k ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun k ↦ ?_) k
      · have h3 : (Fin.snoc (α := fun _ ↦ Way) w v : Fin (n + 1) → Way) (Fin.last n) = v :=
          Fin.snoc_last ..
        exact (congrArg (fun v' : Way ↦ ∀ j, (v'.2 j, m + n) ∈ A) h3).mpr hv
      · have h3 : (Fin.snoc (α := fun _ ↦ Way) w v : Fin (n + 1) → Way) k.castSucc = w k :=
          Fin.snoc_castSucc ..
        exact (congrArg (fun v' : Way ↦ ∀ j, (v'.2 j, m + (k : ℕ)) ∈ A) h3).mpr (hs k)
    · rw [Route.price_snoc]
      rw [Route.price_end] at hp
      have h4 : wayPrice a b (fun i ↦ ω (i, m + n)) (z (Fin.last n)) y v ≤
          toll a b (z (Fin.last n)) u + wayPrice a b (fun i ↦ ω (i, m + n)) u y v := by
        have h5 := toll_triangle a b (z (Fin.last n)) u (v.2 0)
        unfold wayPrice
        linarith
      linarith

/-- **A price is less than `s` exactly if there is a route cheaper than `s`.** -/
theorem cost_lt_iff (ha : 0 ≤ a) (hb : 0 ≤ b) (A : Set (ℤ × ℕ)) (ω : Blocks) (m n : ℕ) (x y : ℤ)
    (s : ℝ) : cost a b A ω m n x y < ENNReal.ofReal s ↔
      ∃ (z : Fin (n + 1) → ℤ) (w : Fin n → Way), Route.StaysIn ⟨m, n, x, y, z, w⟩ A ∧
        Route.price a b ω ⟨m, n, x, y, z, w⟩ < s := by
  refine ⟨exists_route_of_cost_lt ha hb A ω m x n y, ?_⟩
  rintro ⟨z, w, hs, hp⟩
  obtain ⟨h1, h2⟩ := cost_le_ofReal_price ha hb A ω m x n y z w hs
  exact h2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h1).2 hp)

/-- The same for the price as a real number. -/
theorem price_lt_iff (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Set (ℤ × ℕ)} (hA : ∀ k, ∃ i, (i, k) ∈ A)
    (ω : Blocks) (m n : ℕ) (x y : ℤ) (s : ℝ) : price a b A ω m n x y < s ↔
      ∃ (z : Fin (n + 1) → ℤ) (w : Fin n → Way), Route.StaysIn ⟨m, n, x, y, z, w⟩ A ∧
        Route.price a b ω ⟨m, n, x, y, z, w⟩ < s :=
  (ENNReal.lt_ofReal_iff_toReal_lt (cost_ne_top hA ω m n x y)).symm.trans
    (cost_lt_iff ha hb A ω m n x y s)

end KExclusionFlux.KExclusion.Price
