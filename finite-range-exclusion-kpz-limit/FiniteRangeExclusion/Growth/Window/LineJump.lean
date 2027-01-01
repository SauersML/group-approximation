/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteRangeExclusion.Growth.Window.LineStatement

/-!
# Jumps of particles on the line

A particle is a step down.  `lineJump i v` is the move of a front when a particle jumps from step `i` to
step `i + v`.  `lineRings q K` is the exclusion process with jump law `q` in which only the particles on
the steps `-K, ..., K` move.

* `lineRings_short`: its clocks are slow and local, with bounds that do not depend on `K`.
* `sees_gen`: its generator sends functions of the heights in `[-L, L]` to functions of the heights in
  `[-(L + 2 r + 2), L + 2 r + 2]`, if no jump is longer than `r`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Growth.Window

open Line (Sees IsShort)

/-- The heights after a particle has jumped from step `i` to step `i + v`. -/
def lineHop (i v : ℤ) (h : ℤ → ℤ) (j : ℤ) : ℤ :=
  h j + (if i < j ∧ j ≤ i + v then 2 else 0) - if i + v < j ∧ j ≤ i then 2 else 0

/-- There is a particle on step `i` and none on step `i + v`. -/
abbrev LineAllowed (i v : ℤ) (h : Front) : Prop :=
  h (i + 1) = h i - 1 ∧ h (i + v + 1) = h (i + v) + 1

theorem lineHop_front {i v : ℤ} {h : Front} (e : LineAllowed i v h) :
    Even (lineHop i v h.1 0) ∧ ∀ x, lineHop i v h.1 (x + 1) = lineHop i v h.1 x + 1 ∨
      lineHop i v h.1 (x + 1) = lineHop i v h.1 x - 1 := by
  obtain ⟨e1, e2⟩ := e
  constructor
  · have h0 : h.1 0 % 2 = 0 := Int.even_iff.1 h.2.1
    rw [Int.even_iff]
    unfold lineHop
    split_ifs <;> omega
  · intro x
    have h1 := h.step x
    by_cases a : x = i
    · rw [← a] at e1
      unfold lineHop
      split_ifs <;> omega
    · by_cases b : x = i + v
      · rw [← b] at e2
        unfold lineHop
        split_ifs <;> omega
      · unfold lineHop
        split_ifs <;> omega

/-- The front after this jump.  If it is not possible, nothing happens. -/
def lineJump (i v : ℤ) (h : Front) : Front :=
  if e : LineAllowed i v h then ⟨lineHop i v h.1, lineHop_front e⟩ else h

theorem lineJump_apply (i v : ℤ) (h : Front) (j : ℤ) :
    lineJump i v h j = if LineAllowed i v h then lineHop i v h.1 j else h j := by
  by_cases e : LineAllowed i v h
  · have h1 : lineJump i v h = ⟨lineHop i v h.1, lineHop_front e⟩ := dif_pos e
    exact (congrArg (fun g : Front ↦ g j) h1).trans (if_pos e).symm
  · have h1 : lineJump i v h = h := dif_neg e
    exact (congrArg (fun g : Front ↦ g j) h1).trans (if_neg e).symm

/-- A jump of length at most `r` changes no height farther than `r` from its start. -/
theorem lineJump_unseen {r : ℕ} {i v x : ℤ} (hv : v.natAbs ≤ r) (hx : ¬ (x - r ≤ i ∧ i ≤ x + r))
    (h : Front) : lineJump i v h x = h x := by
  rw [lineJump_apply]
  split_ifs
  · unfold lineHop
    rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero]
  · rfl

theorem lineJump_congr {i v x : ℤ} {h g : Front} (h0 : h x = g x)
    (e : ∀ y ∈ ({i, i + 1, i + v, i + v + 1} : Finset ℤ), h y = g y) :
    lineJump i v h x = lineJump i v g x := by
  have e1 := e i (by simp)
  have e2 := e (i + 1) (by simp)
  have e3 := e (i + v) (by simp)
  have e4 := e (i + v + 1) (by simp)
  have h1 : LineAllowed i v h ↔ LineAllowed i v g := by
    unfold LineAllowed
    rw [e1, e2, e3, e4]
  have h2 : lineHop i v h.1 x = lineHop i v g.1 x := by
    unfold lineHop
    rw [h0]
  rw [lineJump_apply, lineJump_apply, h2, h0]
  exact if_congr h1 rfl rfl

/-- The exclusion process with jump law `q` on the line, in which only the particles on the steps
`-K, ..., K` move. -/
def lineRings (q : ℤ →₀ ℝ) (K : ℕ) : Rings Front (Icc (-(K : ℤ)) K × q.support) where
  rate e := q e.2.1
  move e := lineJump e.1.1 e.2.1

theorem natAbs_le_of_mem {q : ℤ →₀ ℝ} {r : ℕ} (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (v : q.support) :
    (v : ℤ).natAbs ≤ r :=
  hr v (Finsupp.mem_support_iff.1 v.2)

/-- **The clocks are slow and local**, with bounds that do not depend on `K`. -/
theorem lineRings_short {q : ℤ →₀ ℝ} (hq : ∀ v, 0 ≤ q v) {r : ℕ}
    (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (K : ℕ) :
    IsShort (lineRings q K) ((2 * r + 1) * #q.support) 4 (∑ v ∈ q.support, q v) where
  nonneg := sum_nonneg fun v _ ↦ hq v
  rate_nonneg := fun e ↦ hq e.2.1
  rate_le := fun e ↦ single_le_sum (f := fun v ↦ q v) (fun v _ ↦ hq v) e.2.2
  near := by
    refine ⟨fun x ↦ univ.filter fun e ↦ x - r ≤ e.1.1 ∧ e.1.1 ≤ x + r, fun x ↦ ?_, ?_⟩
    · have h1 : #(Icc (x - r) (x + r) ×ˢ (univ : Finset q.support)) = (2 * r + 1) * #q.support := by
        have h2 : #(Icc (x - r) (x + r)) = 2 * r + 1 := by
          rw [Int.card_Icc]
          omega
        rw [card_product, h2, card_univ, Fintype.card_coe]
      rw [← h1]
      refine card_le_card_of_injOn (fun e ↦ (e.1.1, e.2)) (fun e he ↦ ?_) ?_
      · exact mem_coe.2 (mem_product.2 ⟨mem_Icc.2 (mem_filter.1 (mem_coe.1 he)).2, mem_univ _⟩)
      · intro e _ e' _ h2
        have h3 := Prod.mk.inj h2
        exact Prod.ext (Subtype.ext h3.1) h3.2
    · intro e h x hx
      exact lineJump_unseen (natAbs_le_of_mem hr e.2)
        (fun h1 ↦ hx (mem_filter.2 ⟨mem_univ _, h1⟩)) h
  look := ⟨fun e ↦ {e.1.1, e.1.1 + 1, e.1.1 + e.2.1, e.1.1 + e.2.1 + 1}, fun _ ↦ card_le_four,
    fun _ _ _ _ h0 e ↦ lineJump_congr h0 e⟩

/-- What the generator sees. -/
theorem sees_gen {q : ℤ →₀ ℝ} {r : ℕ} (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (K : ℕ) {L : ℕ}
    {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) :
    Sees (Icc (-((L + (2 * r + 2) : ℕ) : ℤ)) ((L + (2 * r + 2) : ℕ) : ℤ)) ((lineRings q K).gen F) := by
  intro h g e
  have e' : ∀ x : ℤ, -((L : ℤ) + (2 * r + 2)) ≤ x → x ≤ (L : ℤ) + (2 * r + 2) → h x = g x := by
    intro x h1 h2
    refine e x (mem_Icc.2 ?_)
    push_cast
    exact ⟨h1, h2⟩
  have h0 : F h = F g := hF h g fun x hx ↦ by
    rw [mem_Icc] at hx
    exact e' x (by omega) (by omega)
  rw [Rings.gen_apply, Rings.gen_apply]
  refine sum_congr rfl fun c _ ↦ ?_
  have hv := natAbs_le_of_mem hr c.2
  have h1 : F ((lineRings q K).move c h) - F h = F ((lineRings q K).move c g) - F g := by
    by_cases hc : -((L : ℤ) + r) ≤ c.1.1 ∧ c.1.1 ≤ (L : ℤ) + r
    · rw [h0]
      refine congrArg (fun z ↦ z - F g) (hF _ _ fun x hx ↦ ?_)
      rw [mem_Icc] at hx
      refine lineJump_congr (e' x (by omega) (by omega)) fun y hy ↦ ?_
      simp only [mem_insert, mem_singleton] at hy
      exact e' y (by omega) (by omega)
    · have h2 : ∀ f : Front, F ((lineRings q K).move c f) = F f := fun f ↦
        hF _ _ fun x hx ↦ by
          rw [mem_Icc] at hx
          exact lineJump_unseen hv (by omega) f
      rw [h2, h2, sub_self, sub_self]
  exact congrArg (fun z ↦ (lineRings q K).rate c * z) h1

/-- The powers of the generator see farther by `2 r + 2` with each step. -/
theorem sees_gen_pow {q : ℤ →₀ ℝ} {r : ℕ} (hr : ∀ v, q v ≠ 0 → v.natAbs ≤ r) (K : ℕ) {L : ℕ}
    {F : Front → ℝ} (hF : Sees (Icc (-(L : ℤ)) L) F) (n : ℕ) :
    Sees (Icc (-((L + n * (2 * r + 2) : ℕ) : ℤ)) ((L + n * (2 * r + 2) : ℕ) : ℤ))
      (((lineRings q K).gen ^ n) F) := by
  induction n with
  | zero =>
    rw [pow_zero, Module.End.one_apply, zero_mul, add_zero]
    exact hF
  | succ n ih =>
    have h1 : L + (n + 1) * (2 * r + 2) = L + n * (2 * r + 2) + (2 * r + 2) := by ring
    rw [pow_succ', Module.End.mul_apply, h1]
    exact sees_gen hr K ih

end FiniteRangeExclusion.Growth.Window
