/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Flips
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Paths in plane binary trees and their generating series

For a function `ψ` of trees, `path ψ t h` is the sum of `ψ` over the side branches that hang at the
path from the root of `t` to its leaf number `h`. For `ψ = 1` this is the number `dep t h` of inner
nodes on the path. The file computes the series
`∑ over m, trees t with m inner nodes, leaves h, of p ^ h * Φ t h * z ^ m`
for `Φ = binom (dep + j, j)` and `Φ = path ψ * binom (dep + j, j)`, for any element `p` of a
commutative ring, and it computes how `path ψ` changes under rotations.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations

open Finset
open scoped BinaryTree

/-- The trees with `m` inner nodes. -/
abbrev trees (m : ℕ) : Finset (BinaryTree Unit) := BinaryTree.treesOfNumNodesEq m

section Basic

variable {R : Type*} [CommRing R]

/-- Sum of `ψ` over the side branches of the path from the root to the leaf number `h`. -/
def path (ψ : BinaryTree Unit → R) : BinaryTree Unit → ℕ → R
  | .nil, _ => 0
  | .node _ l r, h =>
    if h ≤ l.numNodes then ψ r + path ψ l h else ψ l + path ψ r (h - (l.numNodes + 1))

/-- The number of inner nodes on the path from the root to the leaf number `h`. -/
def dep : BinaryTree Unit → ℕ → ℕ
  | .nil, _ => 0
  | .node _ l r, h =>
    if h ≤ l.numNodes then dep l h + 1 else dep r (h - (l.numNodes + 1)) + 1

theorem path_nil (ψ : BinaryTree Unit → R) (h : ℕ) : path ψ .nil h = 0 := rfl

theorem path_left (ψ : BinaryTree Unit → R) (l r : BinaryTree Unit) {h : ℕ}
    (hh : h ≤ l.numNodes) : path ψ (l △ r) h = ψ r + path ψ l h := by
  rw [path, if_pos hh]

theorem path_right (ψ : BinaryTree Unit → R) (l r : BinaryTree Unit) (h : ℕ) :
    path ψ (l △ r) (l.numNodes + 1 + h) = ψ l + path ψ r h := by
  rw [path, if_neg (by omega), Nat.add_sub_cancel_left]

theorem dep_nil (h : ℕ) : dep .nil h = 0 := rfl

theorem dep_left (l r : BinaryTree Unit) {h : ℕ} (hh : h ≤ l.numNodes) :
    dep (l △ r) h = dep l h + 1 := by
  rw [dep, if_pos hh]

theorem dep_right (l r : BinaryTree Unit) (h : ℕ) :
    dep (l △ r) (l.numNodes + 1 + h) = dep r h + 1 := by
  rw [dep, if_neg (by omega), Nat.add_sub_cancel_left]

/-- A leaf of `l △ r` is a leaf of `l` or a leaf of `r`. -/
theorem leaf_cases {l r : BinaryTree Unit} {h : ℕ} (hh : h ≤ (l △ r).numNodes) :
    h ≤ l.numNodes ∨ ∃ k, k ≤ r.numNodes ∧ h = l.numNodes + 1 + k := by
  rw [numNodes_node] at hh
  by_cases h1 : h ≤ l.numNodes
  · exact Or.inl h1
  · exact Or.inr ⟨h - (l.numNodes + 1), by omega, by omega⟩

theorem map_path {S : Type*} [CommRing S] (f : R →+* S) (ψ : BinaryTree Unit → R)
    (t : BinaryTree Unit) : ∀ h, path (fun s => f (ψ s)) t h = f (path ψ t h) := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h; rw [path_nil, path_nil, map_zero]
  | ind l r ihl ihr =>
    intro h
    by_cases hh : h ≤ l.numNodes
    · rw [path_left _ _ _ hh, path_left _ _ _ hh, map_add, ihl]
    · obtain ⟨k, rfl⟩ : ∃ k, h = l.numNodes + 1 + k := ⟨h - (l.numNodes + 1), by omega⟩
      rw [path_right, path_right, map_add, ihr]

end Basic

section Series

variable {R : Type*} [CommRing R]

theorem sum_trees_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (F : BinaryTree Unit → M) :
    ∑ t ∈ trees (m + 1), F t =
      ∑ ij ∈ antidiagonal m, ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, F (l △ r) := by
  rw [trees, BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [sum_map, sum_product]
    rfl
  · intro x _ y _ hxy
    simp only [Function.onFun]
    rw [disjoint_left]
    intro t h1 h2
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_map.1 h1
    obtain ⟨⟨a', b'⟩, hab', h⟩ := mem_map.1 h2
    rw [mem_product, BinaryTree.mem_treesOfNumNodesEq, BinaryTree.mem_treesOfNumNodesEq]
      at hab hab'
    obtain ⟨h3, h4⟩ : a' = a ∧ b' = b := node_inj h
    exact hxy (Prod.ext
      (hab.1.symm.trans ((congrArg BinaryTree.numNodes h3.symm).trans hab'.1))
      (hab.2.symm.trans ((congrArg BinaryTree.numNodes h4.symm).trans hab'.2)))

/-- The coefficients of `series`. -/
def leafSum (p : R) (Φ : BinaryTree Unit → ℕ → R) (m : ℕ) : R :=
  ∑ t ∈ trees m, ∑ h ∈ range (m + 1), p ^ h * Φ t h

/-- The generating series of `Φ` over all trees and their leaves. -/
noncomputable def series (p : R) (Φ : BinaryTree Unit → ℕ → R) : PowerSeries R :=
  PowerSeries.mk (leafSum p Φ)

/-- The generating series of `ψ` over the side branches, on the right or on the left. -/
noncomputable def branch (p : R) (ψ : BinaryTree Unit → R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.mk fun m => (1 + p ^ (m + 1)) * ∑ t ∈ trees m, ψ t

theorem coeff_series (p : R) (Φ : BinaryTree Unit → ℕ → R) (m : ℕ) :
    PowerSeries.coeff m (series p Φ) = leafSum p Φ m := by
  rw [series, PowerSeries.coeff_mk]

theorem coeff_branch_succ (p : R) (ψ : BinaryTree Unit → R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (branch p ψ) = (1 + p ^ (m + 1)) * ∑ t ∈ trees m, ψ t := by
  rw [branch, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

theorem coeff_branch_zero (p : R) (ψ : BinaryTree Unit → R) :
    PowerSeries.coeff 0 (branch p ψ) = 0 := by
  rw [branch, PowerSeries.coeff_zero_X_mul]

theorem coeff_branch_mul_succ (p : R) (ψ : BinaryTree Unit → R) (S : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (m + 1) (branch p ψ * S) =
      ∑ ij ∈ antidiagonal m, ((1 + p ^ (ij.1 + 1)) * ∑ t ∈ trees ij.1, ψ t) *
        PowerSeries.coeff ij.2 S := by
  rw [branch, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun ij _ => ?_
  rw [PowerSeries.coeff_mk]

theorem coeff_branch_mul_zero (p : R) (ψ : BinaryTree Unit → R) (S : PowerSeries R) :
    PowerSeries.coeff 0 (branch p ψ * S) = 0 := by
  rw [branch, mul_assoc, PowerSeries.coeff_zero_X_mul]

/-- **Cutting off the root.** -/
theorem series_rec (p : R) {Φ Φ₁ Φ₂ : BinaryTree Unit → ℕ → R} {ψ : BinaryTree Unit → R} {c : R}
    (h0 : Φ .nil 0 = c)
    (hl : ∀ (l r : BinaryTree Unit) (h : ℕ), h ≤ l.numNodes →
      Φ (l △ r) h = ψ r * Φ₁ l h + Φ₂ l h)
    (hr : ∀ (l r : BinaryTree Unit) (h : ℕ),
      Φ (l △ r) (l.numNodes + 1 + h) = ψ l * Φ₁ r h + Φ₂ r h) :
    series p Φ = PowerSeries.C c + branch p ψ * series p Φ₁ +
      branch p (fun _ => 1) * series p Φ₂ := by
  ext m
  rw [map_add, map_add]
  rcases m with _ | m
  · rw [coeff_branch_mul_zero, coeff_branch_mul_zero, coeff_series, leafSum, PowerSeries.coeff_C,
      if_pos rfl, trees, BinaryTree.treesOfNumNodesEq_zero, sum_singleton, zero_add,
      sum_range_one, pow_zero, one_mul, h0, add_zero, add_zero]
  · rw [coeff_branch_mul_succ, coeff_branch_mul_succ, coeff_series, leafSum, PowerSeries.coeff_C,
      if_neg (by omega), zero_add, sum_trees_succ]
    have key : ∀ ij ∈ antidiagonal m,
        ∑ l ∈ trees ij.1, ∑ r ∈ trees ij.2, ∑ h ∈ range (m + 1 + 1), p ^ h * Φ (l △ r) h =
          ((∑ t ∈ trees ij.2, ψ t) * leafSum p Φ₁ ij.1 +
              (∑ _t ∈ trees ij.2, (1 : R)) * leafSum p Φ₂ ij.1) +
            (p ^ (ij.1 + 1) * ((∑ t ∈ trees ij.1, ψ t) * leafSum p Φ₁ ij.2) +
              p ^ (ij.1 + 1) * ((∑ _t ∈ trees ij.1, (1 : R)) * leafSum p Φ₂ ij.2)) := by
      rintro ⟨i, j⟩ hij
      rw [mem_antidiagonal] at hij
      dsimp only at hij ⊢
      have e1 : ∀ l ∈ trees i, ∀ r ∈ trees j,
          ∑ h ∈ range (m + 1 + 1), p ^ h * Φ (l △ r) h =
            (ψ r * ∑ h ∈ range (i + 1), p ^ h * Φ₁ l h +
              1 * ∑ h ∈ range (i + 1), p ^ h * Φ₂ l h) +
            (p ^ (i + 1) * ψ l * ∑ h ∈ range (j + 1), p ^ h * Φ₁ r h +
              p ^ (i + 1) * 1 * ∑ h ∈ range (j + 1), p ^ h * Φ₂ r h) := by
        intro l hl' r hr'
        rw [BinaryTree.mem_treesOfNumNodesEq] at hl' hr'
        rw [show m + 1 + 1 = (i + 1) + (j + 1) by omega, sum_range_add]
        congr 1
        · rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun h hh => ?_
          rw [mem_range] at hh
          rw [hl l r h (by omega)]
          ring
        · rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun h _ => ?_
          have := hr l r h
          rw [hl'] at this
          rw [this]
          ring
      rw [sum_congr rfl fun l hl' => sum_congr rfl fun r hr' => e1 l hl' r hr']
      simp only [sum_add_distrib]
      congr 1
      · congr 1
        · rw [sum_comm, leafSum, sum_mul_sum]
        · rw [sum_comm, leafSum, sum_mul_sum]
      · congr 1
        · rw [leafSum, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by ring
        · rw [leafSum, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by ring
    rw [sum_congr rfl key, sum_add_distrib]
    have swap : ∑ ij ∈ antidiagonal m, ((∑ t ∈ trees ij.2, ψ t) * leafSum p Φ₁ ij.1 +
          (∑ _t ∈ trees ij.2, (1 : R)) * leafSum p Φ₂ ij.1) =
        ∑ ij ∈ antidiagonal m, ((∑ t ∈ trees ij.1, ψ t) * leafSum p Φ₁ ij.2 +
          (∑ _t ∈ trees ij.1, (1 : R)) * leafSum p Φ₂ ij.2) :=
      Finset.Nat.sum_antidiagonal_swap (f := fun ij =>
        (∑ t ∈ trees ij.1, ψ t) * leafSum p Φ₁ ij.2 +
          (∑ _t ∈ trees ij.1, (1 : R)) * leafSum p Φ₂ ij.2)
    rw [swap, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ij _ => ?_
    rw [coeff_series, coeff_series]
    ring

theorem branch_zero (p : R) : branch p (fun _ => (0 : R)) = 0 := by
  rw [branch]
  ext m
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_X_mul, map_zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, sum_const_zero, mul_zero, map_zero]

theorem series_add (p : R) (Φ Φ' : BinaryTree Unit → ℕ → R) :
    series p (fun t h => Φ t h + Φ' t h) = series p Φ + series p Φ' := by
  ext m
  simp only [map_add, coeff_series, leafSum, mul_add, sum_add_distrib]

/-- The binomial coefficient `binom (dep + j, j)`. -/
def bin (j : ℕ) (t : BinaryTree Unit) (h : ℕ) : R := ((dep t h + j).choose j : ℕ)

/-- The same with `dep + 1` in place of `dep`. -/
def bin' (j : ℕ) (t : BinaryTree Unit) (h : ℕ) : R := ((dep t h + 1 + j).choose j : ℕ)

theorem bin'_zero : (bin' 0 : BinaryTree Unit → ℕ → R) = bin 0 := by
  funext t h
  simp [bin, bin']

theorem bin'_succ (j : ℕ) (t : BinaryTree Unit) (h : ℕ) :
    (bin' (j + 1) t h : R) = bin (j + 1) t h + bin' j t h := by
  have e : (dep t h + 1 + (j + 1)).choose (j + 1) =
      (dep t h + (j + 1)).choose (j + 1) + (dep t h + 1 + j).choose j := by
    rw [show dep t h + 1 + (j + 1) = (dep t h + (j + 1)) + 1 by omega,
      show dep t h + 1 + j = dep t h + (j + 1) by omega, Nat.choose_succ_succ']
    exact add_comm _ _
  rw [bin, bin', bin', e, Nat.cast_add]

theorem bin_left (j : ℕ) (l r : BinaryTree Unit) {h : ℕ} (hh : h ≤ l.numNodes) :
    (bin j (l △ r) h : R) = bin' j l h := by
  rw [bin, bin', dep_left l r hh]

theorem bin_right (j : ℕ) (l r : BinaryTree Unit) (h : ℕ) :
    (bin j (l △ r) (l.numNodes + 1 + h) : R) = bin' j r h := by
  rw [bin, bin', dep_right l r h]

theorem bin_nil (j : ℕ) (h : ℕ) : (bin j .nil h : R) = 1 := by
  rw [bin, dep_nil, zero_add, Nat.choose_self, Nat.cast_one]

theorem series_bin (p : R) (j : ℕ) :
    series p (bin j) = 1 + branch p (fun _ => 1) * series p (bin' j) := by
  have h := series_rec p (Φ := bin j) (Φ₁ := fun _ _ => 0) (Φ₂ := bin' j) (ψ := fun _ => 0)
    (bin_nil j 0) (fun l r h hh => by simp only [bin_left j l r hh, mul_zero, zero_add])
    (fun l r h => by simp only [bin_right j l r h, mul_zero, zero_add])
  rw [h, branch_zero, zero_mul, add_zero, map_one]

/-- The series of all trees with a marked leaf. -/
theorem series_bin_zero (p : R) :
    series p (bin 0) = 1 + branch p (fun _ => 1) * series p (bin 0) := by
  conv_lhs => rw [series_bin, bin'_zero]

theorem series_bin_eq_pow (p : R) (j : ℕ) : series p (bin j) = series p (bin 0) ^ (j + 1) := by
  induction j with
  | zero => rw [zero_add, pow_one]
  | succ j ih =>
    have h1 := series_bin_zero p
    have h2 := series_bin p (j + 1)
    have h3 := series_bin p j
    have h4 : series p (bin' (j + 1)) = series p (bin (j + 1)) + series p (bin' j) := by
      rw [← series_add]
      congr 1
      funext t h
      exact bin'_succ j t h
    rw [h4] at h2
    rw [pow_succ, ← ih]
    linear_combination series p (bin 0) * h2 - series p (bin (j + 1)) * h1 -
      series p (bin 0) * h3

theorem series_path_bin (p : R) (ψ : BinaryTree Unit → R) (j : ℕ) :
    series p (fun t h => path ψ t h * bin j t h) =
      branch p ψ * series p (bin' j) +
        branch p (fun _ => 1) * series p (fun t h => path ψ t h * bin' j t h) := by
  have h := series_rec p (Φ := fun t h => path ψ t h * bin j t h) (Φ₁ := bin' j)
    (Φ₂ := fun t h => path ψ t h * bin' j t h) (ψ := ψ) (c := 0)
    (by simp only [path_nil, zero_mul])
    (fun l r h hh => by simp only [bin_left j l r hh, path_left ψ l r hh]; ring)
    (fun l r h => by simp only [bin_right j l r h, path_right ψ l r h]; ring)
  rw [h, map_zero, zero_add]

theorem series_path_eq (p : R) (ψ : BinaryTree Unit → R) (j : ℕ) :
    series p (fun t h => path ψ t h * bin j t h) =
      ((j : PowerSeries R) + 1) * branch p ψ * series p (bin 0) ^ (j + 2) := by
  induction j with
  | zero =>
    have h1 := series_bin_zero p
    have h2 := series_path_bin p ψ 0
    rw [bin'_zero] at h2
    simp only [Nat.cast_zero, zero_add, one_mul]
    linear_combination series p (bin 0) * h2 -
      series p (fun t h => path ψ t h * bin 0 t h) * h1
  | succ j ih =>
    have h1 := series_bin_zero p
    have h2 := series_path_bin p ψ (j + 1)
    have h3 := series_path_bin p ψ j
    have h4 : series p (bin' (j + 1)) = series p (bin (j + 1)) + series p (bin' j) := by
      rw [← series_add]
      congr 1
      funext t h
      exact bin'_succ j t h
    have h5 : series p (fun t h => path ψ t h * bin' (j + 1) t h) =
        series p (fun t h => path ψ t h * bin (j + 1) t h) +
          series p (fun t h => path ψ t h * bin' j t h) := by
      rw [← series_add]
      congr 1
      funext t h
      rw [bin'_succ, mul_add]
    have h6 := series_bin_eq_pow p (j + 1)
    rw [h4, h5] at h2
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination series p (bin 0) * h2 -
      series p (fun t h => path ψ t h * bin (j + 1) t h) * h1 - series p (bin 0) * h3 +
      series p (bin 0) * ih + branch p ψ * series p (bin 0) * h6

end Series

section Rotation

/-- What `ψ` loses when the two branches of the root are joined, squared. -/
def join (ψ : BinaryTree Unit → ℝ) : BinaryTree Unit → ℝ
  | .nil => 0
  | .node _ b c => (ψ b + ψ c - ψ (b △ c)) ^ 2

/-- The squared changes of `ψ` under all rotations. -/
def inside (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ℝ :=
  ∑ x ∈ nb t, (ψ t - ψ x) ^ 2

theorem join_node (ψ : BinaryTree Unit → ℝ) (b c : BinaryTree Unit) :
    join ψ (b △ c) = (ψ b + ψ c - ψ (b △ c)) ^ 2 := rfl

/-- The rotations of `t` that make the path to the leaf `h` longer. -/
theorem sum_nb_longer (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ∀ h, h ≤ t.numNodes →
    ∑ x ∈ nb t, (if dep t h < dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) =
      path (join ψ) t h := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h _; rw [nb, sum_empty, path_nil]
  | ind l r ihl ihr =>
    intro h hh
    rw [sum_nb_node]
    rcases leaf_cases hh with h1 | ⟨k, h1, rfl⟩
    · have a1 : ∑ x ∈ nb l, (if dep (l △ r) h < dep (x △ r) h then
          (path ψ (l △ r) h - path ψ (x △ r) h) ^ 2 else 0) = path (join ψ) l h := by
        rw [← ihl h h1]
        refine sum_congr rfl fun x hx => ?_
        have hx' : h ≤ x.numNodes := by rw [numNodes_of_mem_nb l x hx]; exact h1
        rw [dep_left l r h1, dep_left x r hx', path_left ψ l r h1, path_left ψ x r hx']
        simp only [Nat.add_lt_add_iff_right, add_sub_add_left_eq_sub]
      have a2 : ∑ x ∈ nb r, (if dep (l △ r) h < dep (l △ x) h then
          (path ψ (l △ r) h - path ψ (l △ x) h) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x _ => ?_
        rw [dep_left l r h1, dep_left l x h1, if_neg (lt_irrefl _)]
      have a3 : ∑ x ∈ rotL l r, (if dep (l △ r) h < dep x h then
          (path ψ (l △ r) h - path ψ x h) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 hx
        rw [dep_left _ r h1]
        rcases leaf_cases h1 with h2 | ⟨k, h2, rfl⟩
        · rw [dep_left a b h2, dep_left a _ h2, if_neg (by omega)]
        · rw [dep_right a b k, dep_right a _ k, dep_left b r h2, if_neg (lt_irrefl _)]
      have a4 : ∑ x ∈ rotR l r, (if dep (l △ r) h < dep x h then
          (path ψ (l △ r) h - path ψ x h) ^ 2 else 0) = join ψ r := by
        rcases Nat.eq_zero_or_pos r.numNodes with h3 | h3
        · rw [eq_nil_of_numNodes h3, rotR, sum_empty, join]
        · obtain ⟨b, c, rfl⟩ := exists_node_of_numNodes h3
          have h4 : h ≤ (l △ b).numNodes := by rw [numNodes_node]; omega
          rw [rotR, sum_singleton, dep_left _ _ h1, dep_left _ _ h4, dep_left _ _ h1,
            if_pos (by omega), path_left _ _ _ h1, path_left _ _ _ h4,
            path_left _ _ _ h1, join_node]
          ring
      rw [a1, a2, a3, a4, path_left _ _ _ h1]
      ring
    · have a1 : ∑ x ∈ nb l, (if dep (l △ r) (l.numNodes + 1 + k) <
          dep (x △ r) (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ (x △ r) (l.numNodes + 1 + k)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have e := dep_right x r k
        rw [numNodes_of_mem_nb l x hx] at e
        rw [e, dep_right, if_neg (lt_irrefl _)]
      have a2 : ∑ x ∈ nb r, (if dep (l △ r) (l.numNodes + 1 + k) <
          dep (l △ x) (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ (l △ x) (l.numNodes + 1 + k)) ^ 2 else 0) = path (join ψ) r k := by
        rw [← ihr k h1]
        refine sum_congr rfl fun x _ => ?_
        rw [dep_right, dep_right, path_right, path_right]
        simp only [Nat.add_lt_add_iff_right, add_sub_add_left_eq_sub]
      have a3 : ∑ x ∈ rotL l r, (if dep (l △ r) (l.numNodes + 1 + k) <
          dep x (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ x (l.numNodes + 1 + k)) ^ 2 else 0) = join ψ l := by
        rcases Nat.eq_zero_or_pos l.numNodes with h3 | h3
        · rw [eq_nil_of_numNodes h3, rotL, sum_empty, join]
        · obtain ⟨a, b, rfl⟩ := exists_node_of_numNodes h3
          have e : (a △ b).numNodes + 1 + k = a.numNodes + 1 + (b.numNodes + 1 + k) := by
            rw [numNodes_node]
            omega
          have d1 : dep (a △ (b △ r)) ((a △ b).numNodes + 1 + k) = dep r k + 1 + 1 := by
            rw [e, dep_right, dep_right]
          have d2 : path ψ (a △ (b △ r)) ((a △ b).numNodes + 1 + k) =
              ψ a + (ψ b + path ψ r k) := by
            rw [e, path_right, path_right]
          rw [rotL, sum_singleton, d1, d2, dep_right, path_right,
            if_pos (by omega), join_node]
          ring
      have a4 : ∑ x ∈ rotR l r, (if dep (l △ r) (l.numNodes + 1 + k) <
          dep x (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ x (l.numNodes + 1 + k)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 hx
        rw [dep_right]
        rcases leaf_cases h1 with h2 | ⟨j, h2, rfl⟩
        · have h4 : l.numNodes + 1 + k ≤ (l △ b).numNodes := by rw [numNodes_node]; omega
          rw [dep_left b c h2, dep_left _ c h4, dep_right, if_neg (lt_irrefl _)]
        · have e : l.numNodes + 1 + (b.numNodes + 1 + j) = (l △ b).numNodes + 1 + j := by
            rw [numNodes_node]
            omega
          rw [dep_right b c j, e, dep_right, if_neg (by omega)]
      rw [a1, a2, a3, a4, path_right]
      ring

/-- The rotations of `t` that keep the length of the path to the leaf `h`. -/
theorem sum_nb_equal (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ∀ h, h ≤ t.numNodes →
    ∑ x ∈ nb t, (if dep t h = dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) =
      path (inside ψ) t h := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h _; rw [nb, sum_empty, path_nil]
  | ind l r ihl ihr =>
    intro h hh
    rw [sum_nb_node]
    rcases leaf_cases hh with h1 | ⟨k, h1, rfl⟩
    · have a1 : ∑ x ∈ nb l, (if dep (l △ r) h = dep (x △ r) h then
          (path ψ (l △ r) h - path ψ (x △ r) h) ^ 2 else 0) = path (inside ψ) l h := by
        rw [← ihl h h1]
        refine sum_congr rfl fun x hx => ?_
        have hx' : h ≤ x.numNodes := by rw [numNodes_of_mem_nb l x hx]; exact h1
        rw [dep_left l r h1, dep_left x r hx', path_left ψ l r h1, path_left ψ x r hx']
        simp only [add_left_inj, add_sub_add_left_eq_sub]
      have a2 : ∑ x ∈ nb r, (if dep (l △ r) h = dep (l △ x) h then
          (path ψ (l △ r) h - path ψ (l △ x) h) ^ 2 else 0) = inside ψ r := by
        rw [inside]
        refine sum_congr rfl fun x _ => ?_
        rw [dep_left l r h1, dep_left l x h1, if_pos rfl, path_left ψ l r h1, path_left ψ l x h1,
          add_sub_add_right_eq_sub]
      have a3 : ∑ x ∈ rotL l r, (if dep (l △ r) h = dep x h then
          (path ψ (l △ r) h - path ψ x h) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 hx
        rw [dep_left _ r h1, path_left _ _ r h1]
        rcases leaf_cases h1 with h2 | ⟨k, h2, rfl⟩
        · rw [dep_left a b h2, dep_left a _ h2, if_neg (by omega)]
        · rw [dep_right a b k, dep_right a _ k, dep_left b r h2, if_pos rfl, path_right,
            path_right, path_left _ b r h2]
          ring
      have a4 : ∑ x ∈ rotR l r, (if dep (l △ r) h = dep x h then
          (path ψ (l △ r) h - path ψ x h) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 hx
        have h4 : h ≤ (l △ b).numNodes := by rw [numNodes_node]; omega
        rw [dep_left _ _ h1, dep_left _ _ h4, dep_left _ _ h1, if_neg (by omega)]
      rw [a1, a2, a3, a4, path_left _ _ _ h1]
      ring
    · have a1 : ∑ x ∈ nb l, (if dep (l △ r) (l.numNodes + 1 + k) =
          dep (x △ r) (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ (x △ r) (l.numNodes + 1 + k)) ^ 2 else 0) = inside ψ l := by
        rw [inside]
        refine sum_congr rfl fun x hx => ?_
        have e := dep_right x r k
        have e' := path_right ψ x r k
        rw [numNodes_of_mem_nb l x hx] at e e'
        rw [e, e', dep_right, path_right, if_pos rfl, add_sub_add_right_eq_sub]
      have a2 : ∑ x ∈ nb r, (if dep (l △ r) (l.numNodes + 1 + k) =
          dep (l △ x) (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ (l △ x) (l.numNodes + 1 + k)) ^ 2 else 0) = path (inside ψ) r k := by
        rw [← ihr k h1]
        refine sum_congr rfl fun x _ => ?_
        rw [dep_right, dep_right, path_right, path_right]
        simp only [add_left_inj, add_sub_add_left_eq_sub]
      have a3 : ∑ x ∈ rotL l r, (if dep (l △ r) (l.numNodes + 1 + k) =
          dep x (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ x (l.numNodes + 1 + k)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨a, b, rfl, rfl⟩ := mem_rotL.1 hx
        have e : (a △ b).numNodes + 1 + k = a.numNodes + 1 + (b.numNodes + 1 + k) := by
          rw [numNodes_node]
          omega
        have d1 : dep (a △ (b △ r)) ((a △ b).numNodes + 1 + k) = dep r k + 1 + 1 := by
          rw [e, dep_right, dep_right]
        rw [d1, dep_right, if_neg (by omega)]
      have a4 : ∑ x ∈ rotR l r, (if dep (l △ r) (l.numNodes + 1 + k) =
          dep x (l.numNodes + 1 + k) then (path ψ (l △ r) (l.numNodes + 1 + k) -
            path ψ x (l.numNodes + 1 + k)) ^ 2 else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        obtain ⟨b, c, rfl, rfl⟩ := mem_rotR.1 hx
        rw [dep_right, path_right]
        rcases leaf_cases h1 with h2 | ⟨j, h2, rfl⟩
        · have h4 : l.numNodes + 1 + k ≤ (l △ b).numNodes := by rw [numNodes_node]; omega
          rw [dep_left b c h2, dep_left _ c h4, dep_right, if_pos rfl, path_left _ b c h2,
            path_left _ _ c h4, path_right]
          ring
        · have e : l.numNodes + 1 + (b.numNodes + 1 + j) = (l △ b).numNodes + 1 + j := by
            rw [numNodes_node]
            omega
          rw [dep_right b c j, e, dep_right, if_neg (by omega)]
      rw [a1, a2, a3, a4, path_right]
      ring

theorem mem_nb_comm {t x : BinaryTree Unit} : x ∈ nb t ↔ t ∈ nb x := by
  have key : ∀ s y : BinaryTree Unit, y ∈ nb s → s ∈ nb y := by
    intro s y hy
    have hn := numNodes_of_mem_nb s y hy
    have h1 := (mem_nb_iff s y 0 hn.symm).2 hy
    rw [card_sdiff_comm (by rw [card_chords, card_chords, hn])] at h1
    exact (mem_nb_iff y s 0 hn).1 h1
  exact ⟨key t x, key x t⟩

/-- **The energy of `path ψ`,** summed over all trees with `m` inner nodes. -/
theorem sum_energy (ψ : BinaryTree Unit → ℝ) (m : ℕ) {h : ℕ} (hh : h ≤ m) :
    ∑ t ∈ trees m, ∑ x ∈ nb t, (path ψ t h - path ψ x h) ^ 2 =
      ∑ t ∈ trees m, path (fun s => inside ψ s + 2 * join ψ s) t h := by
  have hsplit : ∀ t x : BinaryTree Unit, (path ψ t h - path ψ x h) ^ 2 =
      (if dep t h < dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) +
      (if dep t h = dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) +
      (if dep x h < dep t h then (path ψ x h - path ψ t h) ^ 2 else 0) := by
    intro t x
    rcases lt_trichotomy (dep t h) (dep x h) with h1 | h1 | h1
    · rw [if_pos h1, if_neg (by omega), if_neg (by omega), add_zero, add_zero]
    · rw [if_neg (by omega), if_pos h1, if_neg (by omega), zero_add, add_zero]
    · rw [if_neg (by omega), if_neg (by omega), if_pos h1, zero_add, zero_add]
      ring
  have hrev : ∑ t ∈ trees m, ∑ x ∈ nb t,
        (if dep x h < dep t h then (path ψ x h - path ψ t h) ^ 2 else 0) =
      ∑ t ∈ trees m, ∑ x ∈ nb t,
        (if dep t h < dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) := by
    refine sum_comm' fun t x => ?_
    rw [BinaryTree.mem_treesOfNumNodesEq, BinaryTree.mem_treesOfNumNodesEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mem_nb_comm.1 h2, by rw [numNodes_of_mem_nb _ _ h2, h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [numNodes_of_mem_nb _ _ h1, h2], mem_nb_comm.1 h1⟩
  have hadd : ∀ t : BinaryTree Unit, ∀ k, path (fun s => inside ψ s + 2 * join ψ s) t k =
      path (inside ψ) t k + 2 * path (join ψ) t k := by
    intro t
    induction t using BinaryTree.unitRecOn with
    | base => intro k; rw [path_nil, path_nil, path_nil]; ring
    | ind l r ihl ihr =>
      intro k
      by_cases hk : k ≤ l.numNodes
      · rw [path_left _ _ _ hk, path_left _ _ _ hk, path_left _ _ _ hk, ihl]
        ring
      · obtain ⟨j, rfl⟩ : ∃ j, k = l.numNodes + 1 + j := ⟨k - (l.numNodes + 1), by omega⟩
        rw [path_right, path_right, path_right, ihr]
        ring
  rw [sum_congr rfl fun t _ => sum_congr rfl fun x _ => hsplit t x]
  simp only [hadd, sum_add_distrib]
  rw [hrev, ← mul_sum]
  have e1 : ∑ t ∈ trees m, ∑ x ∈ nb t,
        (if dep t h < dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) =
      ∑ t ∈ trees m, path (join ψ) t h := by
    refine sum_congr rfl fun t ht => ?_
    rw [BinaryTree.mem_treesOfNumNodesEq] at ht
    exact sum_nb_longer ψ t h (by omega)
  have e2 : ∑ t ∈ trees m, ∑ x ∈ nb t,
        (if dep t h = dep x h then (path ψ t h - path ψ x h) ^ 2 else 0) =
      ∑ t ∈ trees m, path (inside ψ) t h := by
    refine sum_congr rfl fun t ht => ?_
    rw [BinaryTree.mem_treesOfNumNodesEq] at ht
    exact sum_nb_equal ψ t h (by omega)
  rw [e1, e2]
  ring

end Rotation

end SlowWalksOnTriangulations
