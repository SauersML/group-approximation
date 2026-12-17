/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Contours
public import ColdIsingPlusStart.Ising.Torus.Contours
public import ColdIsingPlusStart.Ising.Torus.Defs
public import ColdIsingPlusStart.Ising.Torus.Peierls
public import ColdIsingPlusStart.Ising.Torus.Roll

/-!
# The plus phase on the torus

`plusPhase d n m` is the set of the configurations without a connected set of `m` bonds with
unequal spins that are plus after all islands are taken away.

* `mirror_notMem`: the mirror image of such a configuration does not belong to the set.
* `mem_of_agree`: a short configuration belongs to the set if it differs from an element of the set
  only in a cube that is not too large.
* `flip_notMem`: a flip of one spin does not lead from the set to its mirror image.
* `chance_rest_le`: the configurations that belong neither to the set nor to its mirror image are
  rare.
* `plusPhase_of_above`: so the set is a `PlusPhase`, if the chance of a plus is as large as it
  should be.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ} [NeZero n]

open scoped Classical in
/-- The short configurations that are plus after all islands are taken away. -/
def plusPhase (d n m : ℕ) [NeZero n] : Finset (Config d n) :=
  Finset.univ.filter fun σ ↦ Short m σ ∧ ground m σ 0 = 0

open scoped Classical in
theorem mem_plusPhase {m : ℕ} {σ : Config d n} :
    σ ∈ plusPhase d n m ↔ Short m σ ∧ ground m σ 0 = 0 := by
  unfold plusPhase
  rw [Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ σ, h⟩⟩

theorem ground_eq_zero (hd : 2 ≤ d) {m : ℕ} (hn : 2 * m + 1 ≤ n) {σ : Config d n}
    (h : σ ∈ plusPhase d n m) (x : Site d n) : ground m σ x = 0 :=
  (ground_const hd hn (mem_plusPhase.1 h).1 x 0).trans (mem_plusPhase.1 h).2

theorem mirror_notMem {m : ℕ} {σ : Config d n} (h : σ ∈ plusPhase d n m) :
    mirror σ ∉ plusPhase d n m := by
  intro h'
  have h₁ := (mem_plusPhase.1 h').2
  rw [ground_mirror, (mem_plusPhase.1 h).2, zero_add] at h₁
  exact Contours.one_ne h₁

/-- **A change of a few spins does not change the phase**, if the configuration stays short. -/
theorem mem_of_agree (hd : 2 ≤ d) {m r : ℕ} (hn : 2 * (2 * m + 1 + r) + 1 < n) {σ τ : Config d n}
    (h : σ ∈ plusPhase d n m) (hτ : Short m τ) {v : Site d n}
    (hv : ∀ y, y ∉ cube v r → σ y = τ y) : τ ∈ plusPhase d n m := by
  have hn' : 2 * m + 1 ≤ n := by omega
  obtain ⟨x, hx⟩ := exists_far (one_le_two.trans hd) v hn
  have h₁ : ground m σ x = ground m τ x :=
    ground_congr hd hn' fun y hy ↦ hv y fun hy' ↦ hx (cube_trans hy (cube_symm hy'))
  exact mem_plusPhase.2
    ⟨hτ, (ground_const hd hn' hτ 0 x).trans (h₁.symm.trans (ground_eq_zero hd hn' h x))⟩

omit [NeZero n] in
theorem mirror_mirror (σ : Config d n) : mirror (mirror σ) = σ :=
  funext fun x ↦ Bool.not_not (σ x)

/-- **A flip of one spin does not lead from the plus phase to its mirror image.** -/
theorem flip_notMem (hd : 2 ≤ d) {m : ℕ} (hn : 4 * m + 3 < n) {σ : Config d n}
    (h : σ ∈ plusPhase d n m) (v : Site d n) :
    mirror (Function.update σ v (!σ v)) ∉ plusPhase d n m := by
  intro h'
  have h₁ : Short m (Function.update σ v (!σ v)) := by
    have h₂ := (mem_plusPhase.1 h').1.mirrored
    rwa [mirror_mirror] at h₂
  refine mirror_notMem (mem_of_agree (r := 0) hd (by omega) h h₁ (v := v) fun y hy ↦ ?_) h'
  have hne : y ≠ v := by
    intro e
    rw [e] at hy
    exact hy (self_mem_cube v 0)
  exact (Function.update_of_ne hne _ _).symm

/-- A configuration that belongs neither to the plus phase nor to its mirror image is not short. -/
theorem not_short {m : ℕ} {σ : Config d n} (h : σ ∉ plusPhase d n m)
    (h' : mirror σ ∉ plusPhase d n m) : ¬ Short m σ := by
  intro hs
  by_cases h₀ : ground m σ 0 = 0
  · exact h (mem_plusPhase.2 ⟨hs, h₀⟩)
  · refine h' (mem_plusPhase.2 ⟨hs.mirrored, ?_⟩)
    rw [ground_mirror, Contours.eq_one_of_ne_zero _ h₀]
    exact one_add_one_eq_two.trans Contours.two_eq_zero

/-- **The configurations outside both phases are rare.** -/
theorem chance_rest_le (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) {b : ℝ}
    (hb : 8 * (d : ℝ) + 1 ≤ b) :
    chance b (Finset.univ.filter fun σ : Config d n ↦
      σ ∉ plusPhase d n m ∧ mirror σ ∉ plusPhase d n m) ≤
        2 * ((d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ))) := by
  refine chance_not_short_le hd hm hn hb fun σ hσ ↦ ?_
  have h := (Finset.mem_filter.1 hσ).2
  exact not_short h.1 h.2

/-- **The set `plusPhase d n m` is a plus phase**, as soon as the chance of a plus at each site is
as large as in the middle of a box with plus outside. -/
theorem plusPhase_of_above (hd : 2 ≤ d) {m : ℕ} (hm : 1 ≤ m) (hn : 4 * m + 3 < n) {b δ : ℝ}
    (hb : 8 * (d : ℝ) + 1 ≤ b) (hδ : 2 * ((d : ℝ) * (n : ℝ) ^ d * Real.exp (-(m : ℝ))) ≤ δ) {r : ℕ}
    (h : ∀ v, plusInBox d r b * chance b (plusPhase d n m) ≤
      ∑ σ ∈ plusPhase d n m, gibbs b σ * FiniteMarkov.spinAt v σ + δ) :
    PlusPhase b r δ (plusPhase d n m) where
  disjoint _ hσ := mirror_notMem hσ
  apart _ hσ v := flip_notMem hd hn hσ v
  rest := (chance_rest_le hd hm (by omega) hb).trans hδ
  above := h

end

end ColdIsing.Torus
