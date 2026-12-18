/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Columns
public import ColdIsingPlusStart.Ising.GroupGas
public import ColdIsingPlusStart.Ising.GroupsOfWalls
public import ColdIsingPlusStart.Ising.TypicalCells

/-!
# Plaquettes near one group and near two groups of walls

`Ising/GroupGas` bounds the change of the cluster sum by a sum over the plaquettes of an interface.
A plaquette over the cell `v` counts with the factor `exp (-α * dist v u)` for each cell `u` of the
group (`pull`).  Here these sums are bounded.

An interface may have very many plaquettes over one cell.  But if there are `m` of them and they
belong to another group, then this group has distance at least `m ^ (1 / k)`.  So the number is at
most the `k`-th power of the distance, and the exponential is stronger.

* `load_le_own`, `load_le_two`: the number of plaquettes over a cell against the distance from one
  group, or from two groups.
* `card_visible_le`: over each cell there is one plaquette, and those of the walls.
* `exists_one_group`: for one group the sum is at most a constant times the excess of the group.
* `exists_two_groups`: for two groups it is at most a constant times the sum of
  `exp (-(α / 2) * dist u u')` over the cells `u` of one group and `u'` of the other.
-/

@[expose] public section

set_option autoImplicit false

namespace ColdIsing.GroupGas

open Walls Walls.Compose
open Contours (Site Bond bd)
open Compare (visible)

variable {k : ℕ}

/-! ## 1. Sums over cells -/

section Cells

/-- A power is at most an exponential. -/
theorem pow_le_exp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t ^ k ≤ (k.factorial : ℝ) * Real.exp t := by
  have h : t ^ k / (k.factorial : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp (x := t) ht k
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 k.factorial_pos
  rw [div_le_iff₀ hpos] at h
  linarith

/-- If each cell of `Q` is a cell of `S` or next to one, then `S` pulls nearly as much as `Q`. -/
theorem pull_fat_le {α : ℝ} (hα : 0 ≤ α) {Q S : Finset (Site k)}
    (h : ∀ q ∈ Q, ∃ s ∈ S, dist q s ≤ 1) (v : Site k) :
    pull α Q v ≤ 3 ^ k * Real.exp α * pull α S v := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Site k → ℝ, ∀ q, E q = Real.exp (-(α * dist v q)) := ⟨_, fun _ ↦ rfl⟩
  have hpos : ∀ q, 0 ≤ E q := fun q ↦ by
    rw [hE]
    exact (Real.exp_pos _).le
  have hnn : ∀ q s : Site k, 0 ≤ if dist q s ≤ 1 then Real.exp α * E s else 0 := by
    intro q s
    split_ifs
    · exact mul_nonneg (Real.exp_pos α).le (hpos s)
    · exact le_rfl
  have h₁ : ∀ q ∈ Q, E q ≤ ∑ s ∈ S, if dist q s ≤ 1 then Real.exp α * E s else 0 := by
    intro q hq
    obtain ⟨s, hs, hqs⟩ := h q hq
    have h₂ : E q ≤ if dist q s ≤ 1 then Real.exp α * E s else 0 := by
      rw [ite_eq_left hqs, hE, hE, ← Real.exp_add]
      have h₃ := dist_triangle v q s
      have h₄ : dist v s ≤ dist v q + 1 := by linarith
      have h₅ := mul_le_mul_of_nonneg_left h₄ hα
      exact Real.exp_le_exp.2 (by linarith)
    exact h₂.trans (Finset.single_le_sum
      (f := fun s ↦ if dist q s ≤ 1 then Real.exp α * E s else 0) (fun s _ ↦ hnn q s) hs)
  have h₂ : ∀ s : Site k, ((Q.filter fun q ↦ dist q s ≤ 1).card : ℝ) ≤ 3 ^ k := by
    intro s
    have h₃ : (Q.filter fun q ↦ dist q s ≤ 1) ⊆ Groups.cube s 1 := by
      intro q hq
      have h₄ := (Finset.mem_filter.1 hq).2
      rw [dist_comm, Groups.dist_eq_gap] at h₄
      exact Groups.mem_cube.2 (by exact_mod_cast h₄)
    have h₅ := Finset.card_le_card h₃
    have h₆ : (2 * 1 + 1 : ℕ) ^ k = 3 ^ k := by norm_num
    rw [Groups.card_cube, h₆] at h₅
    exact_mod_cast h₅
  calc pull α Q v = ∑ q ∈ Q, E q := Finset.sum_congr rfl fun q _ ↦ (hE q).symm
    _ ≤ ∑ q ∈ Q, ∑ s ∈ S, (if dist q s ≤ 1 then Real.exp α * E s else 0) := Finset.sum_le_sum h₁
    _ = ∑ s ∈ S, ∑ q ∈ Q, (if dist q s ≤ 1 then Real.exp α * E s else 0) := Finset.sum_comm
    _ = ∑ s ∈ S, ((Q.filter fun q ↦ dist q s ≤ 1).card : ℝ) * (Real.exp α * E s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, 3 ^ k * (Real.exp α * E s) := Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_right (h₂ s) (mul_nonneg (Real.exp_pos α).le (hpos s))
    _ = 3 ^ k * Real.exp α * ∑ s ∈ S, E s := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    _ = 3 ^ k * Real.exp α * pull α S v :=
        congrArg (fun r : ℝ ↦ 3 ^ k * Real.exp α * r) (Finset.sum_congr rfl fun q _ ↦ hE q)

variable {A : ℝ} (hA : ∀ (u : Site k) (U : Finset (Site k)), ∑ v ∈ U, Real.exp (-dist u v) ≤ A)

include hA

/-- **One group.**  `S` is the set of its cells, `m v` counts its own plaquettes over `v`, and `M v`
all plaquettes of walls. -/
theorem sum_pull_le {α : ℝ} (hα : 2 ≤ α) {S : Finset (Site k)} {M m : Site k → ℕ} {B : ℝ}
    (hM : ∀ u ∈ S, ∀ v, (M v : ℝ) ≤ m v + dist v u ^ k) (hS : (S.card : ℝ) ≤ B)
    (hm : ∀ V : Finset (Site k), ∑ v ∈ V, (m v : ℝ) ≤ B) (V : Finset (Site k)) :
    ∑ v ∈ V, (1 + (M v : ℝ)) * pull α S v ≤ (2 + (k.factorial : ℝ)) * A * B := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (k.factorial : ℝ) := ⟨_, rfl⟩
  have hf₀ : 0 ≤ f := by
    rw [hf]
    exact Nat.cast_nonneg _
  have hA₀ : 0 ≤ A := by
    have h := hA 0 ∅
    rwa [Finset.sum_empty] at h
  have hterm : ∀ v, ∀ u ∈ S, (1 + (M v : ℝ)) * Real.exp (-(α * dist v u)) ≤
      m v * Real.exp (-dist v u) + (1 + f) * Real.exp (-dist u v) := by
    intro v u hu
    rw [dist_comm u v]
    have h₁ := hM u hu v
    have h₀ : 0 ≤ dist v u := dist_nonneg
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = dist v u := ⟨_, rfl⟩
    rw [← ht] at h₁ h₀ ⊢
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.exp (-t) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp t := ⟨_, rfl⟩
    have hx₀ : 0 < x := by
      rw [hx]
      exact Real.exp_pos _
    have hx₁ : x ≤ 1 := by
      rw [hx]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 h₀)
    have hxy : y * x = 1 := by
      rw [hx, hy, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h₂ : t ^ k ≤ f * y := by
      rw [hf, hy]
      exact pow_le_exp h₀ k
    have h₃ : Real.exp (-(α * t)) ≤ x * x := by
      rw [hx, ← Real.exp_add]
      have h₄ := mul_le_mul_of_nonneg_right hα h₀
      exact Real.exp_le_exp.2 (by linarith)
    have hm₀ : (0 : ℝ) ≤ m v := Nat.cast_nonneg _
    have hy₀ : 0 ≤ f * y := by
      rw [hy]
      exact mul_nonneg hf₀ (Real.exp_pos _).le
    have h₅ : (1 + (M v : ℝ)) * Real.exp (-(α * t)) ≤ (m v + 1 + f * y) * (x * x) :=
      mul_le_mul (by linarith) h₃ (Real.exp_pos _).le (by linarith)
    have h₆ : ((m v : ℝ) + 1 + f * y) * (x * x) = (m v + 1) * x * x + f * (y * x) * x := by ring
    have h₇ : ((m v : ℝ) + 1) * x * x ≤ (m v + 1) * x :=
      mul_le_of_le_one_right (mul_nonneg (by linarith) hx₀.le) hx₁
    rw [h₆, hxy, mul_one] at h₅
    rw [← hx]
    linarith
  have h₁ : ∑ v ∈ V, ∑ u ∈ S, (m v : ℝ) * Real.exp (-dist v u) ≤ A * B := by
    calc ∑ v ∈ V, ∑ u ∈ S, (m v : ℝ) * Real.exp (-dist v u)
        ≤ ∑ v ∈ V, (m v : ℝ) * A := Finset.sum_le_sum fun v _ ↦ by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hA v S) (Nat.cast_nonneg _)
      _ = A * ∑ v ∈ V, (m v : ℝ) := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ A * B := mul_le_mul_of_nonneg_left (hm V) hA₀
  have h₂ : ∑ v ∈ V, ∑ u ∈ S, (1 + f) * Real.exp (-dist u v) ≤ (1 + f) * A * B := by
    calc ∑ v ∈ V, ∑ u ∈ S, (1 + f) * Real.exp (-dist u v)
        = ∑ u ∈ S, (1 + f) * ∑ v ∈ V, Real.exp (-dist u v) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _u ∈ S, (1 + f) * A := Finset.sum_le_sum fun u _ ↦
          mul_le_mul_of_nonneg_left (hA u V) (by linarith)
      _ = (S.card : ℝ) * ((1 + f) * A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * ((1 + f) * A) :=
          mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) hA₀)
      _ = (1 + f) * A * B := mul_comm _ _
  calc ∑ v ∈ V, (1 + (M v : ℝ)) * pull α S v
      ≤ ∑ v ∈ V, ∑ u ∈ S, (m v * Real.exp (-dist v u) + (1 + f) * Real.exp (-dist u v)) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        rw [pull, Finset.mul_sum]
        exact Finset.sum_le_sum (hterm v)
    _ = ∑ v ∈ V, ∑ u ∈ S, (m v : ℝ) * Real.exp (-dist v u) +
          ∑ v ∈ V, ∑ u ∈ S, (1 + f) * Real.exp (-dist u v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_add_distrib
    _ ≤ A * B + (1 + f) * A * B := add_le_add h₁ h₂
    _ = (2 + (k.factorial : ℝ)) * A * B := by
        rw [← hf]
        ring

/-- **Two groups.**  `S` and `S'` are the sets of their cells, and `M v` counts all plaquettes of
walls over `v`. -/
theorem sum_pull_mul_le {α : ℝ} (hα : 4 ≤ α) {S S' : Finset (Site k)} {M : Site k → ℕ}
    (hM : ∀ u ∈ S, ∀ u' ∈ S', ∀ v, (M v : ℝ) ≤ dist v u ^ k + dist v u' ^ k)
    (V : Finset (Site k)) :
    ∑ v ∈ V, (1 + (M v : ℝ)) * (pull α S v * pull α S' v) ≤
      (1 + 2 * (k.factorial : ℝ)) * A *
        ∑ u ∈ S, ∑ u' ∈ S', Real.exp (-(α / 2 * dist u u')) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (k.factorial : ℝ) := ⟨_, rfl⟩
  have hf₀ : 0 ≤ f := by
    rw [hf]
    exact Nat.cast_nonneg _
  have hterm : ∀ v, ∀ u ∈ S, ∀ u' ∈ S',
      (1 + (M v : ℝ)) * (Real.exp (-(α * dist v u)) * Real.exp (-(α * dist v u'))) ≤
        Real.exp (-dist u v) * ((1 + 2 * f) * Real.exp (-(α / 2 * dist u u'))) := by
    intro v u hu u' hu'
    have h₁ := hM u hu u' hu' v
    have h₂ : dist u u' ≤ dist v u + dist v u' := dist_triangle_left u u' v
    rw [dist_comm u v]
    have h₀ : 0 ≤ dist v u := dist_nonneg
    have h₀' : 0 ≤ dist v u' := dist_nonneg
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = dist v u := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = dist v u' := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = dist u u' := ⟨_, rfl⟩
    rw [← hs] at h₀
    rw [← ht] at h₀'
    rw [← hs, ← ht] at h₁
    rw [← hs, ← ht, ← hr] at h₂
    rw [← hs, ← ht, ← hr]
    have h₃ : s ^ k ≤ f * Real.exp (s + t) := by
      rw [hf]
      exact (pow_le_exp h₀ k).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _))
    have h₄ : t ^ k ≤ f * Real.exp (s + t) := by
      rw [hf]
      exact (pow_le_exp h₀' k).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith)) (Nat.cast_nonneg _))
    have h₅ : 1 ≤ Real.exp (s + t) := Real.one_le_exp (by linarith)
    have h₆ : 1 + (M v : ℝ) ≤ (1 + 2 * f) * Real.exp (s + t) := by linarith
    have h₇ : (α / 2) * r ≤ (α / 2) * (s + t) := mul_le_mul_of_nonneg_left h₂ (by linarith)
    have h₈ : (2 : ℝ) * (s + t) ≤ (α / 2) * (s + t) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h₉ : (α / 2) * (s + t) + (α / 2) * (s + t) = α * s + α * t := by ring
    calc (1 + (M v : ℝ)) * (Real.exp (-(α * s)) * Real.exp (-(α * t)))
        ≤ (1 + 2 * f) * Real.exp (s + t) * (Real.exp (-(α * s)) * Real.exp (-(α * t))) :=
          mul_le_mul_of_nonneg_right h₆ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = (1 + 2 * f) * Real.exp (s + t + (-(α * s) + -(α * t))) := by
          rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
      _ ≤ (1 + 2 * f) * Real.exp (-s + -(α / 2 * r)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by linarith)
      _ = Real.exp (-s) * ((1 + 2 * f) * Real.exp (-(α / 2 * r))) := by
          rw [Real.exp_add]
          ring
  calc ∑ v ∈ V, (1 + (M v : ℝ)) * (pull α S v * pull α S' v)
      = ∑ v ∈ V, ∑ u ∈ S, ∑ u' ∈ S',
          (1 + (M v : ℝ)) * (Real.exp (-(α * dist v u)) * Real.exp (-(α * dist v u'))) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        unfold pull
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ v ∈ V, ∑ u ∈ S, ∑ u' ∈ S',
          Real.exp (-dist u v) * ((1 + 2 * f) * Real.exp (-(α / 2 * dist u u'))) :=
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u hu ↦
          Finset.sum_le_sum fun u' hu' ↦ hterm v u hu u' hu'
    _ = ∑ u ∈ S, (∑ v ∈ V, Real.exp (-dist u v)) *
          ∑ u' ∈ S', (1 + 2 * f) * Real.exp (-(α / 2 * dist u u')) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul_sum _ _ _ _).symm
    _ ≤ ∑ u ∈ S, A * ∑ u' ∈ S', (1 + 2 * f) * Real.exp (-(α / 2 * dist u u')) :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right (hA u V)
          (Finset.sum_nonneg fun u' _ ↦ mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ = (1 + 2 * (k.factorial : ℝ)) * A *
          ∑ u ∈ S, ∑ u' ∈ S', Real.exp (-(α / 2 * dist u u')) := by
        rw [← hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]
        ring

end Cells

/-! ## 2. The number of plaquettes and the distance -/

section Loads

variable {ι : Type*} {n : ι → Site k → ℕ} {F G G' : Finset ι}

theorem exists_of_load {u : Site k} (hu : Groups.load n G u ≠ 0) : ∃ b ∈ G, n b u ≠ 0 := by
  by_contra hcon
  refine hu (Finset.sum_eq_zero fun b hb ↦ ?_)
  by_contra hne
  exact hcon ⟨b, hb, hne⟩

/-- Seen from a cell of the group `G`, what is over `v` belongs to `G`, or it is at most the `k`-th
power of the distance. -/
theorem load_le_own (hk : 2 ≤ k) (hG : Groups.IsGroup n (Groups.root k) F G) {u : Site k}
    (hu : Groups.load n G u ≠ 0) (v : Site k) :
    (Groups.load n F v : ℝ) ≤ Groups.load n G v + dist v u ^ k := by
  obtain ⟨b, hb, hbu⟩ := exists_of_load hu
  have hroot : ∀ m : ℕ, 0 ≤ Groups.root k m := fun m ↦
    Real.rpow_nonneg (Nat.cast_nonneg m) _
  by_cases h : ∃ c ∈ F, c ∉ G ∧ n c v ≠ 0
  · obtain ⟨c, hcF, hcG, hcv⟩ := h
    have h₁ := hG.far hb hcF hcG hbu hcv
    have h₂ := hroot (Groups.load n F u)
    have h₃ : Groups.root k (Groups.load n F v) ≤ dist v u := by
      rw [dist_comm]
      linarith
    have h₄ : Groups.root k (Groups.load n F v) ^ k = (Groups.load n F v : ℝ) :=
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
    have h₅ := pow_le_pow_left₀ (hroot _) h₃ k
    rw [h₄] at h₅
    exact h₅.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · have h₁ : Groups.load n G v = Groups.load n F v := by
      refine Finset.sum_subset hG.subset fun c hcF hcG ↦ ?_
      by_contra hne
      exact h ⟨c, hcF, hcG, hne⟩
    rw [h₁]
    exact le_add_of_nonneg_right (pow_nonneg dist_nonneg k)

/-- Seen from two groups, what is over `v` is not in both. -/
theorem load_le_two (hk : 2 ≤ k) (hG : Groups.IsGroup n (Groups.root k) F G)
    (hG' : Groups.IsGroup n (Groups.root k) F G') (hne : G ≠ G') {u u' : Site k}
    (hu : Groups.load n G u ≠ 0) (hu' : Groups.load n G' u' ≠ 0) (v : Site k) :
    (Groups.load n F v : ℝ) ≤ dist v u ^ k + dist v u' ^ k := by
  have hpow : ∀ w : Site k, 0 ≤ dist v w ^ k := fun w ↦ pow_nonneg dist_nonneg k
  by_cases h : Groups.load n G v = 0
  · have h₁ := load_le_own hk hG hu v
    rw [h, Nat.cast_zero, zero_add] at h₁
    linarith [hpow u']
  · obtain ⟨b, hb, hbv⟩ := exists_of_load h
    have h₁ : Groups.load n G' v = 0 := Finset.sum_eq_zero fun c hc ↦
      hG.eq_zero (Groups.one_le_root hk) hb hbv (hG'.subset hc) fun hcG ↦
        hne (hG.eq_of_mem hG' hcG hc)
    have h₂ := load_le_own hk hG' hu' v
    rw [h₁, Nat.cast_zero, zero_add] at h₂
    linarith [hpow u]

end Loads

/-! ## 3. The plaquettes over one cell -/

section Count

variable {F F' G G' : Finset (Cell k → Col)} {Λ : Finset (Site (k + 1))}

open scoped Classical in
/-- The cell `v` and its faces: the pieces under the plaquettes whose first site is over `v`. -/
noncomputable def pieces (v : Cell k) : Finset (Piece k) :=
  insert (Piece.cell v) (Finset.univ.image fun i ↦ Piece.face v i)

theorem mem_pieces {v : Cell k} {p : Piece k} :
    p ∈ pieces v ↔ p = Piece.cell v ∨ ∃ i, p = Piece.face v i := by
  classical
  rw [pieces, Finset.mem_insert, Finset.mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨i, _, e⟩ ↦ ⟨i, e.symm⟩, fun ⟨i, e⟩ ↦ ⟨i, Finset.mem_univ i, e.symm⟩⟩

theorem near_pieces (P : Facts k) {v : Cell k} {p : Piece k} (hp : p ∈ pieces v) :
    v ∈ near {p} := by
  rcases mem_pieces.1 hp with e | ⟨i, e⟩
  · rw [e]
    exact P.near_cell (Set.mem_singleton _)
  · rw [e]
    exact (P.near_face (Set.mem_singleton _)).1

theorem flatCount_nonneg (p : Piece k) : 0 ≤ flatCount p := by
  cases p with
  | cell x => exact (zero_le_one : (0 : ℤ) ≤ 1)
  | face x i => exact (le_rfl : (0 : ℤ) ≤ 0)

theorem sum_flatCount (v : Cell k) : ∑ p ∈ pieces v, flatCount p = 1 := by
  classical
  have h₁ : Piece.cell v ∉ Finset.univ.image fun i ↦ Piece.face v i := by
    intro h
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 h
    cases e
  have h₂ : ∑ p ∈ Finset.univ.image (fun i ↦ Piece.face v i), flatCount p = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 hp
    rw [← e]
    rfl
  rw [pieces, Finset.sum_insert h₁, h₂]
  rfl

/-- What a wall adds over the cell `v` and its faces. -/
theorem sum_over_le (P : Facts k) {b : Cell k → Col} (hb : IsConfig 0 b) (v : Cell k) :
    ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p) ≤ (Groups.plaqs b v : ℤ) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Piece k), Q = (pieces v).filter fun p ↦ p ∈ bad b := ⟨_, rfl⟩
  have h₁ : ∀ p ∈ pieces v,
      ((platesOver b p : ℤ) - flatCount p) ≤ if p ∈ bad b then (platesOver b p : ℤ) else 0 := by
    intro p _
    split_ifs with h
    · linarith [flatCount_nonneg p]
    · rw [over_of_notMem h, sub_self]
  have h₂ := ncard_eq_sum_over hb.column Q
  have h₃ : {q ∈ surface b | q.under ∈ Q}.ncard ≤ Groups.plaqs b v := by
    refine Set.ncard_le_ncard (fun q hq ↦ ?_) ?_
    · have hq' : q.under ∈ Q := hq.2
      rw [hQ] at hq'
      have hq'' := Finset.mem_filter.1 hq'
      exact ⟨hq.1, hq''.2, near_pieces P hq''.1⟩
    · exact (Groups.finite_own hb).subset fun q hq ↦ ⟨hq.1, hq.2.1⟩
  calc ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p)
      ≤ ∑ p ∈ pieces v, (if p ∈ bad b then (platesOver b p : ℤ) else 0) := Finset.sum_le_sum h₁
    _ = ∑ p ∈ Q, (platesOver b p : ℤ) := by rw [hQ, Finset.sum_filter]
    _ = ((∑ p ∈ Q, platesOver b p : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
    _ ≤ (Groups.plaqs b v : ℤ) := by
        rw [← h₂]
        exact Nat.cast_le.2 h₃

/-- The piece under a plaquette whose first site is over the cell `v`. -/
theorem under_plaq (b : Bond (k + 1)) : (Columns.plaq b).under ∈ pieces (Fin.tail b.1) := by
  obtain ⟨y, i⟩ := b
  rcases Columns.zero_or_succ i with e | ⟨j, e⟩
  · subst e
    exact mem_pieces.2 (Or.inl rfl)
  · subst e
    exact mem_pieces.2 (Or.inr ⟨j, rfl⟩)

/-- **The plaquettes over one cell**: one, and those of the walls. -/
theorem card_visible_le (hk : 2 ≤ k) (hF : Groups.Separate F) (v : Site k) :
    (((visible Λ (Columns.spinsOf (Groups.conf F))).filter fun b ↦ Fin.tail b.1 = v).card : ℤ) ≤
      1 + (Groups.load Groups.plaqs F v : ℤ) := by
  classical
  have P : Facts k := facts_of_two_le hk
  have hfam := hF.isFamily
  have hconf : IsConfig 0 (Groups.conf F) := isConfig_compose P hfam
  have h01 : ∀ x z, Groups.conf F x z = 0 ∨ Groups.conf F x z = 1 := fun x ↦
    (hconf.column x).zero_or_one
  have h₁ : ((visible Λ (Columns.spinsOf (Groups.conf F))).filter fun b ↦ Fin.tail b.1 = v).card ≤
      {q ∈ surface (Groups.conf F) | q.under ∈ pieces v}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn Columns.plaq (fun b hb ↦ ?_) (fun b _ c _ e ↦ ?_) ?_
    · have hb₁ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
      have hb₂ := (Finset.mem_filter.1 hb₁.1).2
      have hb₃ := under_plaq b
      rw [hb₁.2] at hb₃
      exact ⟨(Columns.mem_surface_iff h01 b).2 hb₂, hb₃⟩
    · have h := congrArg Columns.bond e
      rwa [Columns.bond_plaq, Columns.bond_plaq] at h
    · exact ((pieces v).finite_toSet.biUnion fun p _ ↦ finite_fiber hconf.column p).subset
        fun q hq ↦ Set.mem_biUnion (Finset.mem_coe.2 hq.2) ⟨hq.1, rfl⟩
  have h₂ : ({q ∈ surface (Groups.conf F) | q.under ∈ pieces v}.ncard : ℤ) =
      ∑ p ∈ pieces v, (platesOver (Groups.conf F) p : ℤ) := by
    rw [ncard_eq_sum_over hconf.column (pieces v), Nat.cast_sum]
  have h₃ : ∀ p, (platesOver (Groups.conf F) p : ℤ) =
      flatCount p + ∑ b ∈ F, ((platesOver b p : ℤ) - flatCount p) := by
    intro p
    have h₀ : p ∉ bad (fun _ : Cell k ↦ flat 0) := by
      rw [bad_const]
      exact Set.notMem_empty p
    have h : (platesOver (Groups.conf F) p : ℤ) - flatCount p =
        ∑ b ∈ insert (fun _ : Cell k ↦ flat 0) F, ((platesOver b p : ℤ) - flatCount p) :=
      over_compose P hfam p
    rw [Finset.sum_insert (notMem_base P hfam), over_of_notMem h₀, sub_self, zero_add] at h
    linarith
  calc (((visible Λ (Columns.spinsOf (Groups.conf F))).filter fun b ↦ Fin.tail b.1 = v).card : ℤ)
      ≤ ({q ∈ surface (Groups.conf F) | q.under ∈ pieces v}.ncard : ℤ) := Nat.cast_le.2 h₁
    _ = ∑ p ∈ pieces v, (flatCount p + ∑ b ∈ F, ((platesOver b p : ℤ) - flatCount p)) := by
        rw [h₂]
        exact Finset.sum_congr rfl fun p _ ↦ h₃ p
    _ = 1 + ∑ b ∈ F, ∑ p ∈ pieces v, ((platesOver b p : ℤ) - flatCount p) := by
        rw [Finset.sum_add_distrib, sum_flatCount]
        exact congrArg (fun r : ℤ ↦ 1 + r) Finset.sum_comm
    _ ≤ 1 + ∑ b ∈ F, (Groups.plaqs b v : ℤ) :=
        add_le_add le_rfl (Finset.sum_le_sum fun b hb ↦ sum_over_le P (hF.1 b hb).config v)
    _ = 1 + (Groups.load Groups.plaqs F v : ℤ) := by
        rw [Groups.load, Nat.cast_sum]

/-- A sum over the plaquettes of an interface, some of whose walls may have been removed, as a sum
over cells. -/
theorem sum_visible_le (hk : 2 ≤ k) (hF : Groups.Separate F) (hF' : F' ⊆ F) {E : Site k → ℝ}
    (hE : ∀ v, 0 ≤ E v) :
    ∑ b ∈ visible Λ (Columns.spinsOf (Groups.conf F')), E (Fin.tail b.1) ≤
      ∑ v ∈ (visible Λ (Columns.spinsOf (Groups.conf F'))).image (fun b ↦ Fin.tail b.1),
        (1 + (Groups.load Groups.plaqs F v : ℝ)) * E v := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = visible Λ (Columns.spinsOf (Groups.conf F')) := ⟨_, rfl⟩
  have h₁ : ∀ v : Site k, ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℝ) ≤
      1 + (Groups.load Groups.plaqs F v : ℝ) := by
    intro v
    have h₂ : ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℤ) ≤
        1 + (Groups.load Groups.plaqs F' v : ℤ) := by
      rw [hT]
      exact card_visible_le hk (hF.subset hF') v
    have h₃ : Groups.load Groups.plaqs F' v ≤ Groups.load Groups.plaqs F v :=
      Finset.sum_le_sum_of_subset hF'
    have h₄ : (T.filter fun b ↦ Fin.tail b.1 = v).card ≤ 1 + Groups.load Groups.plaqs F v := by
      omega
    exact_mod_cast h₄
  have hmaps : ∀ b ∈ T, (Fin.tail b.1 : Site k) ∈
      T.image (fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k)) := fun b hb ↦
    Finset.mem_image_of_mem (fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k)) hb
  rw [← hT]
  calc ∑ b ∈ T, E (Fin.tail b.1)
      = ∑ v ∈ T.image (fun b ↦ Fin.tail b.1), ∑ b ∈ T with Fin.tail b.1 = v, E (Fin.tail b.1) :=
        (Finset.sum_fiberwise_of_maps_to (g := fun b : Bond (k + 1) ↦ (Fin.tail b.1 : Site k))
          hmaps fun b ↦ E (Fin.tail b.1)).symm
    _ ≤ ∑ v ∈ T.image (fun b ↦ Fin.tail b.1),
          (1 + (Groups.load Groups.plaqs F v : ℝ)) * E v := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h₂ : ∑ b ∈ T with Fin.tail b.1 = v, E (Fin.tail b.1) =
            ((T.filter fun b ↦ Fin.tail b.1 = v).card : ℝ) * E v := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun b hb ↦ congrArg E (Finset.mem_filter.1 hb).2
        rw [h₂]
        exact mul_le_mul_of_nonneg_right (h₁ v) (hE v)

/-! ## 4. One group and two groups -/

/-- The cells near the walls of a group. -/
noncomputable def cells (G : Finset (Cell k → Col)) : Finset (Site k) := G.biUnion Groups.support

theorem mem_cells (hG : ∀ b ∈ G, IsConfig 0 b) {u : Site k} :
    u ∈ cells G ↔ Groups.load Groups.plaqs G u ≠ 0 := by
  classical
  unfold cells
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hb, hu⟩
    have h := (Groups.plaqs_ne_zero (hG b hb)).2 ((Groups.mem_support (hG b hb)).1 hu)
    exact Nat.one_le_iff_ne_zero.1 (Groups.one_le_load hb h)
  · intro h
    obtain ⟨b, hb, hne⟩ := exists_of_load h
    exact ⟨b, hb, (Groups.mem_support (hG b hb)).2 ((Groups.plaqs_ne_zero (hG b hb)).1 hne)⟩

/-- The plaquettes of a group, counted for all cells near them. -/
theorem sum_load_le (hG : ∀ b ∈ G, IsConfig 0 b) (V : Finset (Site k)) :
    ∑ v ∈ V, (Groups.load Groups.plaqs G v : ℝ) ≤
      3 / 2 * 3 ^ k * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  have h₁ : ∑ v ∈ V, Groups.load Groups.plaqs G v ≤ (∑ b ∈ G, size b) * 3 ^ k := by
    unfold Groups.load
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun b hb ↦ Groups.sum_plaqs_le (hG b hb) V
  have h₂ := Groups.two_mul_sum_size_le hG
  have h₃ : (2 : ℝ) * ((∑ b ∈ G, size b : ℕ) : ℝ) ≤ 3 * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
    exact_mod_cast h₂
  have h₄ : ∑ v ∈ V, (Groups.load Groups.plaqs G v : ℝ) ≤
      ((∑ b ∈ G, size b : ℕ) : ℝ) * 3 ^ k := by
    exact_mod_cast h₁
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 3 ^ k := ⟨_, rfl⟩
  have ht₀ : 0 ≤ t := by
    rw [ht]
    positivity
  rw [← ht] at h₄ ⊢
  have h₅ := mul_le_mul_of_nonneg_right h₃ ht₀
  linarith

/-- **One group.**  The plaquettes of the interface, each with the pull of the group `G`.  The walls
in `F` that are not in `F'` have been removed. -/
theorem exists_one_group (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 2 ≤ α →
    ∀ (F F' G : Finset (Cell k → Col)) (Λ : Finset (Site (k + 1))), Groups.Separate F → F' ⊆ F →
      Groups.IsGroup Groups.plaqs (Groups.root k) F G →
        ∑ b ∈ visible Λ (Columns.spinsOf (Groups.conf F')), pull α (cells G) (Fin.tail b.1) ≤
          C * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
  obtain ⟨A, hA₀, hA, -⟩ := Typical.exists_sum_exp_neg_dist_le k
  refine ⟨(2 + (k.factorial : ℝ)) * A * (3 / 2 * 3 ^ k), by positivity,
    fun α hα F F' G Λ hF hF' hG ↦ ?_⟩
  have hconf : ∀ b ∈ G, IsConfig 0 b := fun b hb ↦ (hF.1 b (hG.subset hb)).config
  have hcard : ((cells G).card : ℝ) ≤ 3 / 2 * 3 ^ k * ((∑ b ∈ G, excess b : ℤ) : ℝ) := by
    refine le_trans ?_ (sum_load_le hconf (cells G))
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun v hv ↦
      Nat.cast_le.2 (Nat.one_le_iff_ne_zero.2 ((mem_cells hconf).1 hv))
  have h₁ := sum_visible_le (Λ := Λ) hk hF hF' (E := pull α (cells G)) fun v ↦ pull_nonneg α _ v
  have h₂ := sum_pull_le hA hα (M := Groups.load Groups.plaqs F) (m := Groups.load Groups.plaqs G)
    (fun u hu v ↦ load_le_own hk hG ((mem_cells hconf).1 hu) v) hcard
    (fun V ↦ sum_load_le hconf V)
    ((visible Λ (Columns.spinsOf (Groups.conf F'))).image fun b ↦ Fin.tail b.1)
  refine (h₁.trans h₂).trans (le_of_eq ?_)
  ring

/-- **Two groups.**  The plaquettes of the interface, each with the pull of both groups. -/
theorem exists_two_groups (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 4 ≤ α →
    ∀ (F F' G G' : Finset (Cell k → Col)) (Λ : Finset (Site (k + 1))), Groups.Separate F →
      F' ⊆ F → Groups.IsGroup Groups.plaqs (Groups.root k) F G →
        Groups.IsGroup Groups.plaqs (Groups.root k) F G' → G ≠ G' →
          ∑ b ∈ visible Λ (Columns.spinsOf (Groups.conf F')),
              pull α (cells G) (Fin.tail b.1) * pull α (cells G') (Fin.tail b.1) ≤
            C * ∑ u ∈ cells G, ∑ u' ∈ cells G', Real.exp (-(α / 2 * dist u u')) := by
  obtain ⟨A, hA₀, hA, -⟩ := Typical.exists_sum_exp_neg_dist_le k
  refine ⟨(1 + 2 * (k.factorial : ℝ)) * A, by positivity,
    fun α hα F F' G G' Λ hF hF' hG hG' hne ↦ ?_⟩
  have hconf : ∀ b ∈ G, IsConfig 0 b := fun b hb ↦ (hF.1 b (hG.subset hb)).config
  have hconf' : ∀ b ∈ G', IsConfig 0 b := fun b hb ↦ (hF.1 b (hG'.subset hb)).config
  have h₁ := sum_visible_le (Λ := Λ) hk hF hF'
    (E := fun v ↦ pull α (cells G) v * pull α (cells G') v) fun v ↦
      mul_nonneg (pull_nonneg α _ v) (pull_nonneg α _ v)
  exact h₁.trans (sum_pull_mul_le hA hα (M := Groups.load Groups.plaqs F)
    (fun u hu u' hu' v ↦ load_le_two hk hG hG' hne ((mem_cells hconf).1 hu)
      ((mem_cells hconf').1 hu') v) _)

end Count

end ColdIsing.GroupGas
