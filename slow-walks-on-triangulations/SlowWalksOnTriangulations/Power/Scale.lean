/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Paths
public import SlowWalksOnTriangulations.Power.Kernel

/-!
# One scale

A function `ψ` of trees is made smaller in many steps. This file is about one step, for any `ψ`
that loses at every node: `drop ψ a b = ψ a + ψ b - ψ (a △ b)` is not negative.

The height of a leaf is `ψ .nil - ψ t` plus the sum of `ψ` over the side branches of its path. A
leaf at height `h` counts `kern (h / r)`, and `next` replaces a part `θ` of `ψ` by the number of
leaves counted in this way, divided by a constant `N`. The step keeps the losses nonnegative and
makes them smaller by a factor, `drop_next_le`. The changes of `ψ` between two trees with equally
many leaves are treated in the same way, `abs_next_sub_le`; there the sum `cross` over the leaves
comes in, which has the exact recursions `cross_left` and `cross_right`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open Finset Real
open scoped BinaryTree

/-- What `ψ` loses at a node. -/
noncomputable def drop (ψ : BinaryTree Unit → ℝ) (a b : BinaryTree Unit) : ℝ :=
  ψ a + ψ b - ψ (a △ b)

/-- The height of the leaf number `h`. -/
noncomputable def height (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) (h : ℕ) : ℝ :=
  path ψ t h + ψ .nil - ψ t

theorem sum_leaves (a b : BinaryTree Unit) (F : ℕ → ℝ) :
    ∑ h ∈ range ((a △ b).numNodes + 1), F h =
      ∑ h ∈ range (a.numNodes + 1), F h +
        ∑ h ∈ range (b.numNodes + 1), F (a.numNodes + 1 + h) := by
  rw [numNodes_node, show a.numNodes + b.numNodes + 1 + 1 = (a.numNodes + 1) + (b.numNodes + 1) by
    omega, sum_range_add]

section Heights

variable (ψ : BinaryTree Unit → ℝ)

theorem height_nil (h : ℕ) : height ψ .nil h = 0 := by
  rw [height, path_nil, zero_add, sub_self]

theorem height_left (a b : BinaryTree Unit) {h : ℕ} (hh : h ≤ a.numNodes) :
    height ψ (a △ b) h = height ψ a h + drop ψ a b := by
  rw [height, height, drop, path_left _ _ _ hh]
  ring

theorem height_right (a b : BinaryTree Unit) (h : ℕ) :
    height ψ (a △ b) (a.numNodes + 1 + h) = height ψ b h + drop ψ a b := by
  rw [height, height, drop, path_right]
  ring

variable {ψ}

theorem height_nonneg (hψ : ∀ a b, 0 ≤ drop ψ a b) (t : BinaryTree Unit) :
    ∀ h, h ≤ t.numNodes → 0 ≤ height ψ t h := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h _; exact (height_nil ψ h).ge
  | ind l r ihl ihr =>
    intro h hh
    rcases leaf_cases hh with h1 | ⟨k, h1, rfl⟩
    · rw [height_left ψ l r h1]
      exact add_nonneg (ihl h h1) (hψ l r)
    · rw [height_right]
      exact add_nonneg (ihr k h1) (hψ l r)

end Heights

section Count

variable (r : ℝ) (ψ : BinaryTree Unit → ℝ)

/-- The leaves, each with the weight `exp (-height / r)`. -/
noncomputable def gain (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), exp (-(height ψ t h / r))

/-- The leaves, each with the weight `kern (height / r)`. -/
noncomputable def count (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), kern (height ψ t h / r)

theorem exp_height_add (x d : ℝ) : exp (-((x + d) / r)) = exp (-(d / r)) * exp (-(x / r)) := by
  rw [← exp_add]
  congr 1
  ring

theorem gain_nil : gain r ψ .nil = 1 := by
  rw [gain, show (BinaryTree.nil : BinaryTree Unit).numNodes = 0 from rfl, zero_add, sum_range_one,
    height_nil, zero_div, neg_zero, exp_zero]

theorem gain_node (a b : BinaryTree Unit) :
    gain r ψ (a △ b) = exp (-(drop ψ a b / r)) * (gain r ψ a + gain r ψ b) := by
  rw [gain, gain, gain, sum_leaves, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [height_left ψ a b (h := h) (by omega), exp_height_add]
  · refine sum_congr rfl fun h _ => ?_
    rw [height_right, exp_height_add]

theorem gain_pos (t : BinaryTree Unit) : 0 < gain r ψ t :=
  sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.2 (Nat.succ_pos _)⟩

theorem count_nonneg (t : BinaryTree Unit) : 0 ≤ count r ψ t :=
  sum_nonneg fun _ _ => kern_nonneg _

theorem count_le_gain (t : BinaryTree Unit) : count r ψ t ≤ gain r ψ t :=
  sum_le_sum fun _ _ => kern_le_exp _

variable {r ψ}

theorem count_add_sub (a b : BinaryTree Unit) :
    count r ψ a + count r ψ b - count r ψ (a △ b) =
      ∑ h ∈ range (a.numNodes + 1),
          (kern (height ψ a h / r) - kern ((height ψ a h + drop ψ a b) / r)) +
        ∑ h ∈ range (b.numNodes + 1),
          (kern (height ψ b h / r) - kern ((height ψ b h + drop ψ a b) / r)) := by
  have l1 : ∑ h ∈ range (a.numNodes + 1), kern (height ψ (a △ b) h / r) =
      ∑ h ∈ range (a.numNodes + 1), kern ((height ψ a h + drop ψ a b) / r) := by
    refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [height_left ψ a b (h := h) (by omega)]
  have l2 : ∑ h ∈ range (b.numNodes + 1), kern (height ψ (a △ b) (a.numNodes + 1 + h) / r) =
      ∑ h ∈ range (b.numNodes + 1), kern ((height ψ b h + drop ψ a b) / r) := by
    refine sum_congr rfl fun h _ => ?_
    rw [height_right]
  have l3 : count r ψ (a △ b) =
      ∑ h ∈ range (a.numNodes + 1), kern ((height ψ a h + drop ψ a b) / r) +
        ∑ h ∈ range (b.numNodes + 1), kern ((height ψ b h + drop ψ a b) / r) := by
    rw [count, sum_leaves, l1, l2]
  rw [l3, count, count, sum_sub_distrib, sum_sub_distrib]
  ring

theorem count_add_sub_nonneg (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (a b : BinaryTree Unit) :
    0 ≤ count r ψ a + count r ψ b - count r ψ (a △ b) := by
  have h1 : ∀ x : ℝ, 0 ≤ kern (x / r) - kern ((x + drop ψ a b) / r) := fun x =>
    sub_nonneg.2 (kern_anti (div_le_div_of_nonneg_right (by linarith [hψ a b]) hr.le))
  rw [count_add_sub]
  exact add_nonneg (sum_nonneg fun _ _ => h1 _) (sum_nonneg fun _ _ => h1 _)

theorem count_add_sub_le (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (a b : BinaryTree Unit) :
    count r ψ a + count r ψ b - count r ψ (a △ b) ≤
      drop ψ a b / r * (gain r ψ a + gain r ψ b) := by
  have h1 : ∀ x : ℝ, kern (x / r) - kern ((x + drop ψ a b) / r) ≤
      drop ψ a b / r * exp (-(x / r)) := by
    intro x
    have h2 : x / r ≤ (x + drop ψ a b) / r :=
      div_le_div_of_nonneg_right (by linarith [hψ a b]) hr.le
    refine (kern_sub_le h2).trans (le_of_eq ?_)
    congr 1
    ring
  rw [count_add_sub, gain, gain, mul_add, mul_sum, mul_sum]
  exact add_le_add (sum_le_sum fun _ _ => h1 _) (sum_le_sum fun _ _ => h1 _)

end Count

section Next

/-- One step: the part `θ` of `ψ` is replaced by the number of leaves, divided by `N`. -/
noncomputable def next (θ N r : ℝ) (ψ : BinaryTree Unit → ℝ) (t : BinaryTree Unit) : ℝ :=
  (1 - θ) * ψ t + θ / N * count r ψ t

variable {θ N r : ℝ} {ψ : BinaryTree Unit → ℝ}

theorem next_nonneg (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hN : 0 ≤ N) {t : BinaryTree Unit} (ht : 0 ≤ ψ t) :
    0 ≤ next θ N r ψ t :=
  add_nonneg (mul_nonneg (sub_nonneg.2 h1) ht)
    (mul_nonneg (div_nonneg h0 hN) (count_nonneg r ψ t))

theorem drop_next (a b : BinaryTree Unit) :
    drop (next θ N r ψ) a b =
      (1 - θ) * drop ψ a b +
        θ / N * (count r ψ a + count r ψ b - count r ψ (a △ b)) := by
  rw [drop, drop, next, next, next]
  ring

theorem drop_next_nonneg (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hN : 0 ≤ N) (hr : 0 < r)
    (hψ : ∀ a b, 0 ≤ drop ψ a b) (a b : BinaryTree Unit) : 0 ≤ drop (next θ N r ψ) a b := by
  rw [drop_next]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) (hψ a b))
    (mul_nonneg (div_nonneg h0 hN) (count_add_sub_nonneg hr hψ a b))

/-- **The losses get smaller by a factor.** -/
theorem drop_next_le (h0 : 0 ≤ θ) (hN : 0 ≤ N) (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b)
    (a b : BinaryTree Unit) :
    drop (next θ N r ψ) a b ≤
      drop ψ a b * (1 - θ + θ / (N * r) * (gain r ψ a + gain r ψ b)) := by
  have h2 := mul_le_mul_of_nonneg_left (count_add_sub_le hr hψ a b) (div_nonneg h0 hN)
  have h3 : θ / N * (drop ψ a b / r * (gain r ψ a + gain r ψ b)) =
      drop ψ a b * (θ / (N * r) * (gain r ψ a + gain r ψ b)) := by
    ring
  rw [drop_next]
  rw [h3] at h2
  linarith

end Next

section Cross

variable (r : ℝ) (ψ : BinaryTree Unit → ℝ)

/-- The changes of the path sums from `t` to `x`, over all leaves, with the weights of `x`. -/
noncomputable def cross (t x : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), |path ψ x h - path ψ t h| * exp (-(height ψ x h / r))

theorem cross_nonneg (t x : BinaryTree Unit) : 0 ≤ cross r ψ t x :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (exp_pos _).le

theorem cross_left {t x : BinaryTree Unit} (hn : t.numNodes = x.numNodes) (u : BinaryTree Unit) :
    cross r ψ (t △ u) (x △ u) =
      exp (-(drop ψ x u / r)) * (cross r ψ t x + |ψ x - ψ t| * gain r ψ u) := by
  rw [cross, cross, gain, sum_leaves, mul_add, mul_sum, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    have h1 : h ≤ t.numNodes := by omega
    have h2 : h ≤ x.numNodes := by omega
    rw [path_left ψ x u h2, path_left ψ t u h1, height_left ψ x u h2, exp_height_add,
      add_sub_add_left_eq_sub]
    ring
  · refine sum_congr rfl fun h _ => ?_
    have e1 := path_right ψ x u h
    have e2 := height_right ψ x u h
    rw [← hn] at e1 e2
    rw [e1, e2, path_right, exp_height_add, add_sub_add_right_eq_sub]
    ring

theorem cross_right (t x u : BinaryTree Unit) :
    cross r ψ (u △ t) (u △ x) =
      exp (-(drop ψ u x / r)) * (cross r ψ t x + |ψ x - ψ t| * gain r ψ u) := by
  rw [cross, cross, gain, sum_leaves, add_comm (∑ h ∈ range (t.numNodes + 1), _), mul_add, mul_sum,
    mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    have h1 : h ≤ u.numNodes := by omega
    rw [path_left ψ u x h1, path_left ψ u t h1, height_left ψ u x h1, exp_height_add,
      add_sub_add_right_eq_sub]
    ring
  · refine sum_congr rfl fun h _ => ?_
    rw [path_right, path_right, height_right, exp_height_add, add_sub_add_left_eq_sub]
    ring

variable {r ψ}

theorem sum_split (s : Finset ℕ) (c D : ℝ) (e f p q : ℕ → ℝ) :
    ∑ h ∈ s, c * (D * (e h + f h) + p h + q h) =
      c * (D * (∑ h ∈ s, e h + ∑ h ∈ s, f h) + ∑ h ∈ s, p h + ∑ h ∈ s, q h) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib]

theorem abs_count_sub_le (hr : 0 < r) {t x : BinaryTree Unit} (hn : t.numNodes = x.numNodes) :
    |count r ψ x - count r ψ t| ≤
      r⁻¹ * (|ψ x - ψ t| * (gain r ψ t + gain r ψ x) + cross r ψ t x + cross r ψ x t) := by
  rw [count, count, gain, gain, cross, cross, ← hn, ← sum_split, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
  have h1 := abs_kern_sub_le (height ψ x h / r) (height ψ t h / r)
  have h2 : |height ψ x h / r - height ψ t h / r| ≤
      r⁻¹ * (|path ψ x h - path ψ t h| + |ψ x - ψ t|) := by
    have e : height ψ x h / r - height ψ t h / r =
        r⁻¹ * ((path ψ x h - path ψ t h) - (ψ x - ψ t)) := by
      rw [height, height]
      ring
    have h4 := abs_add_le (path ψ x h - path ψ t h) (-(ψ x - ψ t))
    rw [← sub_eq_add_neg, abs_neg] at h4
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hr)]
    exact mul_le_mul_of_nonneg_left h4 (inv_pos.2 hr).le
  have h3 := mul_le_mul_of_nonneg_right h2
    (add_pos (exp_pos (-(height ψ x h / r))) (exp_pos (-(height ψ t h / r)))).le
  rw [abs_sub_comm (path ψ t h) (path ψ x h)]
  refine (h1.trans h3).trans (le_of_eq ?_)
  ring

/-- **The changes of `ψ` between two trees get smaller by a factor,** up to the sums `cross`. -/
theorem abs_next_sub_le {θ N : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hN : 0 ≤ N) (hr : 0 < r)
    {t x : BinaryTree Unit} (hn : t.numNodes = x.numNodes) :
    |next θ N r ψ x - next θ N r ψ t| ≤
      |ψ x - ψ t| * (1 - θ + θ / (N * r) * (gain r ψ t + gain r ψ x)) +
        θ / (N * r) * (cross r ψ t x + cross r ψ x t) := by
  have e : next θ N r ψ x - next θ N r ψ t =
      (1 - θ) * (ψ x - ψ t) + θ / N * (count r ψ x - count r ψ t) := by
    rw [next, next]
    ring
  have h2 := mul_le_mul_of_nonneg_left (abs_count_sub_le (ψ := ψ) hr hn) (div_nonneg h0 hN)
  have h3 : θ / N * (r⁻¹ * (|ψ x - ψ t| * (gain r ψ t + gain r ψ x) + cross r ψ t x +
      cross r ψ x t)) = θ / (N * r) * (|ψ x - ψ t| * (gain r ψ t + gain r ψ x) + cross r ψ t x +
      cross r ψ x t) := by
    ring
  rw [h3] at h2
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (div_nonneg h0 hN)]
  linarith

end Cross

section Rotation

variable {r : ℝ} {ψ : BinaryTree Unit → ℝ}

theorem numNodes_rot (a b c : BinaryTree Unit) :
    ((a △ b) △ c).numNodes = (a △ (b △ c)).numNodes := by
  simp only [numNodes_node]
  omega

theorem sum_leaves_three (a b c : BinaryTree Unit) (F : ℕ → ℝ) :
    ∑ h ∈ range ((a △ (b △ c)).numNodes + 1), F h =
      ∑ h ∈ range (a.numNodes + 1), F h +
        (∑ h ∈ range (b.numNodes + 1), F (a.numNodes + 1 + h) +
          ∑ h ∈ range (c.numNodes + 1), F (a.numNodes + 1 + (b.numNodes + 1 + h))) := by
  rw [sum_leaves a (b △ c) F, sum_leaves b c fun k => F (a.numNodes + 1 + k)]

/-- The common part of the two bounds for a rotation. -/
theorem cross_le_of_three (hr : 0 < r) (a b c : BinaryTree Unit) {t x : BinaryTree Unit}
    (ht : t.numNodes = (a △ (b △ c)).numNodes) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hA : ∀ h, h ≤ a.numNodes → |path ψ x h - path ψ t h| = p ∧ height ψ a h ≤ height ψ x h)
    (hB : ∀ h, h ≤ b.numNodes →
      path ψ x (a.numNodes + 1 + h) - path ψ t (a.numNodes + 1 + h) = 0)
    (hC : ∀ h, h ≤ c.numNodes →
      |path ψ x (a.numNodes + 1 + (b.numNodes + 1 + h)) -
        path ψ t (a.numNodes + 1 + (b.numNodes + 1 + h))| = q ∧
      height ψ c h ≤ height ψ x (a.numNodes + 1 + (b.numNodes + 1 + h))) :
    cross r ψ t x ≤ p * gain r ψ a + q * gain r ψ c := by
  have hexp : ∀ {y z : ℝ}, y ≤ z → exp (-(z / r)) ≤ exp (-(y / r)) := fun h =>
    exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h hr.le))
  rw [cross, ht, sum_leaves_three, gain, gain, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun h hh => ?_) ?_
  · rw [mem_range] at hh
    obtain ⟨h1, h2⟩ := hA h (by omega)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hexp h2) hp
  · have h3 : ∑ h ∈ range (b.numNodes + 1),
        |path ψ x (a.numNodes + 1 + h) - path ψ t (a.numNodes + 1 + h)| *
          exp (-(height ψ x (a.numNodes + 1 + h) / r)) = 0 := by
      refine sum_eq_zero fun h hh => ?_
      rw [mem_range] at hh
      rw [hB h (by omega), abs_zero, zero_mul]
    rw [h3, zero_add]
    refine sum_le_sum fun h hh => ?_
    rw [mem_range] at hh
    obtain ⟨h1, h2⟩ := hC h (by omega)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (hexp h2) hq

/-- The path sums of the two trees of a rotation. -/
theorem path_rot (a b c : BinaryTree Unit) :
    (∀ h, h ≤ a.numNodes → path ψ (a △ (b △ c)) h = ψ (b △ c) + path ψ a h ∧
      path ψ ((a △ b) △ c) h = ψ c + (ψ b + path ψ a h)) ∧
    (∀ h, h ≤ b.numNodes →
      path ψ (a △ (b △ c)) (a.numNodes + 1 + h) = ψ a + (ψ c + path ψ b h) ∧
      path ψ ((a △ b) △ c) (a.numNodes + 1 + h) = ψ c + (ψ a + path ψ b h)) ∧
    ∀ h, path ψ (a △ (b △ c)) (a.numNodes + 1 + (b.numNodes + 1 + h)) =
        ψ a + (ψ b + path ψ c h) ∧
      path ψ ((a △ b) △ c) (a.numNodes + 1 + (b.numNodes + 1 + h)) =
        ψ (a △ b) + path ψ c h := by
  have hab := numNodes_node a b
  refine ⟨fun h hh => ⟨path_left _ _ _ hh, ?_⟩, fun h hh => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [path_left ψ (a △ b) c (h := h) (by omega), path_left ψ a b hh]
  · rw [path_right, path_left ψ b c hh]
  · rw [path_left ψ (a △ b) c (h := a.numNodes + 1 + h) (by omega), path_right]
  · rw [path_right, path_right]
  · rw [show a.numNodes + 1 + (b.numNodes + 1 + h) = (a △ b).numNodes + 1 + h by omega, path_right]

/-- **A rotation at the root,** first direction. -/
theorem cross_rot (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (a b c : BinaryTree Unit) :
    cross r ψ ((a △ b) △ c) (a △ (b △ c)) ≤
      drop ψ b c * gain r ψ a + drop ψ a b * gain r ψ c := by
  obtain ⟨pA, pB, pC⟩ := path_rot (ψ := ψ) a b c
  have h1 := hψ a (b △ c)
  have h2 := hψ b c
  have h3 := hψ a b
  refine cross_le_of_three hr a b c (numNodes_rot a b c) h2 h3 (fun h hh => ⟨?_, ?_⟩)
    (fun h hh => ?_) fun h _ => ⟨?_, ?_⟩
  · have e : path ψ (a △ (b △ c)) h - path ψ ((a △ b) △ c) h = -drop ψ b c := by
      rw [(pA h hh).1, (pA h hh).2, drop]
      ring
    rw [e, abs_neg, abs_of_nonneg h2]
  · rw [drop] at h1
    rw [height, height, (pA h hh).1]
    linarith
  · rw [(pB h hh).1, (pB h hh).2]
    ring
  · have e : path ψ (a △ (b △ c)) (a.numNodes + 1 + (b.numNodes + 1 + h)) -
        path ψ ((a △ b) △ c) (a.numNodes + 1 + (b.numNodes + 1 + h)) = drop ψ a b := by
      rw [(pC h).1, (pC h).2, drop]
      ring
    rw [e, abs_of_nonneg h3]
  · rw [drop] at h1 h2
    rw [height, height, (pC h).1]
    linarith

/-- **A rotation at the root,** the other direction. -/
theorem cross_rot_symm (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (a b c : BinaryTree Unit) :
    cross r ψ (a △ (b △ c)) ((a △ b) △ c) ≤
      drop ψ b c * gain r ψ a + drop ψ a b * gain r ψ c := by
  obtain ⟨pA, pB, pC⟩ := path_rot (ψ := ψ) a b c
  have h1 := hψ (a △ b) c
  have h2 := hψ b c
  have h3 := hψ a b
  refine cross_le_of_three hr a b c rfl h2 h3 (fun h hh => ⟨?_, ?_⟩)
    (fun h hh => ?_) fun h _ => ⟨?_, ?_⟩
  · have e : path ψ ((a △ b) △ c) h - path ψ (a △ (b △ c)) h = drop ψ b c := by
      rw [(pA h hh).1, (pA h hh).2, drop]
      ring
    rw [e, abs_of_nonneg h2]
  · rw [drop] at h1 h3
    rw [height, height, (pA h hh).2]
    linarith
  · rw [(pB h hh).1, (pB h hh).2]
    ring
  · have e : path ψ ((a △ b) △ c) (a.numNodes + 1 + (b.numNodes + 1 + h)) -
        path ψ (a △ (b △ c)) (a.numNodes + 1 + (b.numNodes + 1 + h)) = -drop ψ a b := by
      rw [(pC h).1, (pC h).2, drop]
      ring
    rw [e, abs_neg, abs_of_nonneg h3]
  · rw [drop] at h1
    rw [height, height, (pC h).2]
    linarith

end Rotation

end SlowWalksOnTriangulations.Power
