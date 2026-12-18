/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The mean over random plane binary trees

In the critical random tree each node has no child or two children, each with probability 1/2. A
tree with `m` nodes that have children has the probability `2 ^ (-(2 m + 1))`. For a function `f`
with values in `[0, ∞]`, `mean f` is its mean value, and `meanTo L f` is the part of it that comes
from the trees with at most `L` nodes.

The root gives the equation `mean_eq`. For `meanTo` it gives the inequality `meanTo_succ_le`, and
with it bounds are proved by induction on `L`.
-/

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

open scoped BinaryTree ENNReal

/-- The probability of a tree. -/
noncomputable def wt (t : BinaryTree Unit) : ℝ≥0∞ := 2⁻¹ ^ (2 * t.numNodes + 1)

/-- The mean value of `f` over random trees. -/
noncomputable def mean (f : BinaryTree Unit → ℝ≥0∞) : ℝ≥0∞ := ∑' t, wt t * f t

theorem wt_nil : wt .nil = 2⁻¹ := by
  simp [wt]

theorem wt_node (a b : BinaryTree Unit) : wt (a △ b) = 2⁻¹ * (wt a * wt b) := by
  rw [wt, wt, wt, show (a △ b).numNodes = a.numNodes + b.numNodes + 1 from rfl, ← pow_add,
    ← pow_succ']
  congr 1
  ring

theorem mean_mono {f g : BinaryTree Unit → ℝ≥0∞} (h : ∀ t, f t ≤ g t) : mean f ≤ mean g :=
  ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (h t)

theorem mean_congr {f g : BinaryTree Unit → ℝ≥0∞} (h : ∀ t, f t = g t) : mean f = mean g :=
  congrArg mean (funext h)

theorem mean_add (f g : BinaryTree Unit → ℝ≥0∞) :
    mean (fun t => f t + g t) = mean f + mean g := by
  rw [mean, mean, mean, ← ENNReal.tsum_add]
  exact tsum_congr fun t => mul_add _ _ _

theorem mean_mul_left (c : ℝ≥0∞) (f : BinaryTree Unit → ℝ≥0∞) :
    mean (fun t => c * f t) = c * mean f := by
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun t => mul_left_comm _ _ _

theorem mean_mul_right (c : ℝ≥0∞) (f : BinaryTree Unit → ℝ≥0∞) :
    mean (fun t => f t * c) = mean f * c := by
  rw [mul_comm, ← mean_mul_left]
  exact mean_congr fun t => mul_comm _ _

theorem mean_zero : mean (fun _ => 0) = 0 := by
  rw [mean]
  exact ENNReal.tsum_eq_zero.2 fun t => mul_zero _

theorem mean_sum {ι : Type*} (s : Finset ι) (f : ι → BinaryTree Unit → ℝ≥0∞) :
    mean (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← mean_zero]
    exact mean_congr fun t => Finset.sum_empty
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih, ← mean_add]
    exact mean_congr fun t => Finset.sum_insert hi

theorem mean_tsum {ι : Type*} (f : ι → BinaryTree Unit → ℝ≥0∞) :
    mean (fun t => ∑' i, f i t) = ∑' i, mean (f i) := by
  have h : mean (fun t => ∑' i, f i t) = ∑' t, ∑' i, wt t * f i t :=
    tsum_congr fun t => ENNReal.tsum_mul_left.symm
  rw [h, ENNReal.tsum_comm]
  rfl

theorem mean_comm (F : BinaryTree Unit → BinaryTree Unit → ℝ≥0∞) :
    mean (fun a => mean fun b => F a b) = mean fun b => mean fun a => F a b := by
  have h : ∀ G : BinaryTree Unit → BinaryTree Unit → ℝ≥0∞,
      mean (fun a => mean fun b => G a b) = ∑' a, ∑' b, wt a * (wt b * G a b) :=
    fun G => tsum_congr fun a => ENNReal.tsum_mul_left.symm
  rw [h, h, ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

theorem mean_prod (f g : BinaryTree Unit → ℝ≥0∞) :
    mean (fun a => mean fun b => f a * g b) = mean f * mean g := by
  rw [← mean_mul_right]
  exact mean_congr fun a => mean_mul_left _ _

/-- **Taking away the root.** -/
theorem mean_eq (f : BinaryTree Unit → ℝ≥0∞) :
    mean f = 2⁻¹ * f .nil + 2⁻¹ * mean fun a => mean fun b => f (a △ b) := by
  have hinj : Function.Injective fun p : BinaryTree Unit × BinaryTree Unit => p.1 △ p.2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  have hs : (Function.support fun t : BinaryTree Unit =>
      if t = .nil then 0 else wt t * f t) ⊆
        Set.range fun p : BinaryTree Unit × BinaryTree Unit => p.1 △ p.2 := by
    intro t ht
    cases t with
    | nil => simp at ht
    | node u a b => exact ⟨(a, b), rfl⟩
  calc mean f = wt .nil * f .nil + ∑' t, (if t = .nil then 0 else wt t * f t) := by
        rw [mean, ENNReal.tsum_eq_add_tsum_ite .nil]
        congr 1
        refine tsum_congr fun t => ?_
        split_ifs <;> rfl
    _ = wt .nil * f .nil + ∑' p : BinaryTree Unit × BinaryTree Unit,
          (if p.1 △ p.2 = .nil then 0 else wt (p.1 △ p.2) * f (p.1 △ p.2)) := by
        rw [← hinj.tsum_eq hs]
    _ = wt .nil * f .nil + ∑' a, ∑' b, wt (a △ b) * f (a △ b) := by
        congr 1
        rw [ENNReal.tsum_prod']
        exact tsum_congr fun a => tsum_congr fun b => if_neg fun h => by cases h
    _ = 2⁻¹ * f .nil + 2⁻¹ * mean fun a => mean fun b => f (a △ b) := by
        rw [wt_nil, mean, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun a => ?_
        rw [mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [wt_node]
        ring

/-! ### Trees with at most `L` nodes -/

/-- `f` on the trees with at most `L` nodes, 0 on all others. -/
noncomputable def upTo (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) (t : BinaryTree Unit) : ℝ≥0∞ :=
  if t.numNodes ≤ L then f t else 0

/-- The part of the mean value that comes from the trees with at most `L` nodes. -/
noncomputable def meanTo (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) : ℝ≥0∞ := mean (upTo L f)

theorem upTo_le (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) (t : BinaryTree Unit) : upTo L f t ≤ f t := by
  rw [upTo]
  split_ifs
  · exact le_rfl
  · exact zero_le

theorem meanTo_le_mean (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) : meanTo L f ≤ mean f :=
  mean_mono (upTo_le L f)

theorem meanTo_mono (L : ℕ) {f g : BinaryTree Unit → ℝ≥0∞} (h : ∀ t, f t ≤ g t) :
    meanTo L f ≤ meanTo L g :=
  mean_mono fun t => by
    rw [upTo, upTo]
    split_ifs
    · exact h t
    · exact le_rfl

theorem meanTo_add (L : ℕ) (f g : BinaryTree Unit → ℝ≥0∞) :
    meanTo L (fun t => f t + g t) = meanTo L f + meanTo L g := by
  rw [meanTo, meanTo, meanTo, ← mean_add]
  refine mean_congr fun t => ?_
  rw [upTo, upTo, upTo]
  split_ifs
  · rfl
  · rw [add_zero]

theorem meanTo_mul_left (L : ℕ) (c : ℝ≥0∞) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo L (fun t => c * f t) = c * meanTo L f := by
  rw [meanTo, meanTo, ← mean_mul_left]
  refine mean_congr fun t => ?_
  rw [upTo, upTo]
  split_ifs
  · rfl
  · rw [mul_zero]

theorem meanTo_mul_right (L : ℕ) (c : ℝ≥0∞) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo L (fun t => f t * c) = meanTo L f * c := by
  rw [mul_comm, ← meanTo_mul_left]
  exact congrArg (meanTo L) (funext fun t => mul_comm _ _)

theorem meanTo_sum (L : ℕ) {ι : Type*} (s : Finset ι) (f : ι → BinaryTree Unit → ℝ≥0∞) :
    meanTo L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, meanTo L (f i) := by
  have h : meanTo L (fun t => ∑ i ∈ s, f i t) = mean fun t => ∑ i ∈ s, upTo L (f i) t := by
    refine mean_congr fun t => ?_
    rw [upTo]
    split_ifs with ht
    · exact Finset.sum_congr rfl fun i _ => by rw [upTo, if_pos ht]
    · exact (Finset.sum_eq_zero fun i _ => by rw [upTo, if_neg ht]).symm
  rw [h, mean_sum]
  rfl

theorem meanTo_prod (L : ℕ) (f g : BinaryTree Unit → ℝ≥0∞) :
    meanTo L (fun a => meanTo L fun b => f a * g b) = meanTo L f * meanTo L g := by
  rw [← meanTo_mul_right]
  exact congrArg (meanTo L) (funext fun a => meanTo_mul_left L _ _)

theorem meanTo_succ_le (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo (L + 1) f ≤
      2⁻¹ * f .nil + 2⁻¹ * meanTo L fun a => meanTo L fun b => f (a △ b) := by
  rw [meanTo, mean_eq]
  refine add_le_add (mul_le_mul' le_rfl (upTo_le _ _ _)) (mul_le_mul' le_rfl (mean_mono fun a => ?_))
  have hn : ∀ b : BinaryTree Unit, (a △ b).numNodes = a.numNodes + b.numNodes + 1 := fun _ => rfl
  by_cases ha : a.numNodes ≤ L
  · rw [upTo, if_pos ha]
    refine mean_mono fun b => ?_
    rw [upTo, upTo]
    split_ifs with h1 h2
    · exact le_rfl
    · rw [hn] at h1
      omega
    · exact zero_le
    · exact le_rfl
  · rw [upTo, if_neg ha, ← mean_zero]
    refine mean_mono fun b => ?_
    rw [upTo, if_neg]
    rw [hn]
    omega

theorem meanTo_zero_le (f : BinaryTree Unit → ℝ≥0∞) : meanTo 0 f ≤ 2⁻¹ * f .nil := by
  rw [meanTo, mean_eq]
  have h : (mean fun a => mean fun b => upTo 0 f (a △ b)) = 0 := by
    rw [← mean_zero]
    refine mean_congr fun a => ?_
    rw [← mean_zero]
    refine mean_congr fun b => ?_
    rw [upTo, if_neg]
    exact Nat.not_succ_le_zero _
  rw [h, mul_zero, add_zero]
  exact mul_le_mul' le_rfl (upTo_le _ _ _)

/-- A bound for all `meanTo L f` is a bound for `mean f`. -/
theorem mean_le_of_meanTo {f : BinaryTree Unit → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ L, meanTo L f ≤ c) :
    mean f ≤ c := by
  rw [mean, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans ?_ (h (s.sup BinaryTree.numNodes))
  rw [meanTo, mean]
  refine le_trans (Finset.sum_le_sum fun t ht => ?_) (ENNReal.sum_le_tsum s)
  exact le_of_eq (by rw [upTo, if_pos (Finset.le_sup (f := BinaryTree.numNodes) ht)])

/-- **The basic induction.** Let `f` grow at a new root by at most
`f a * u b + u a * f b + f a * f b`. If `u` has mean values below `v`, and `y` satisfies the
inequality `hy`, then the mean value of `f` stays below `y` from one size to the next. -/
theorem meanTo_succ_le_of_step {f u : BinaryTree Unit → ℝ≥0∞} {v y : ℝ≥0∞} {L : ℕ}
    (hf : ∀ a b, f (a △ b) ≤ f a * u b + u a * f b + f a * f b)
    (hu : meanTo L u ≤ v) (hy : 2⁻¹ * f .nil + (v * y + 2⁻¹ * (y * y)) ≤ y)
    (h : meanTo L f ≤ y) : meanTo (L + 1) f ≤ y := by
  refine le_trans (meanTo_succ_le L f) (le_trans (add_le_add le_rfl ?_) hy)
  have h1 : (meanTo L fun a => meanTo L fun b => f (a △ b)) ≤
      meanTo L f * meanTo L u + meanTo L u * meanTo L f + meanTo L f * meanTo L f := by
    rw [← meanTo_prod, ← meanTo_prod, ← meanTo_prod, ← meanTo_add, ← meanTo_add]
    refine meanTo_mono L fun a => ?_
    rw [← meanTo_add, ← meanTo_add]
    exact meanTo_mono L fun b => hf a b
  have h2 : meanTo L f * meanTo L u + meanTo L u * meanTo L f + meanTo L f * meanTo L f ≤
      y * v + v * y + y * y :=
    add_le_add (add_le_add (mul_le_mul' h hu) (mul_le_mul' hu h)) (mul_le_mul' h h)
  calc 2⁻¹ * (meanTo L fun a => meanTo L fun b => f (a △ b)) ≤ 2⁻¹ * (y * v + v * y + y * y) :=
        mul_le_mul' le_rfl (h1.trans h2)
    _ = (2⁻¹ + 2⁻¹) * (v * y) + 2⁻¹ * (y * y) := by ring
    _ = v * y + 2⁻¹ * (y * y) := by rw [ENNReal.inv_two_add_inv_two, one_mul]

/-! ### The total probability is 1 -/

theorem meanTo_one_le (L : ℕ) : meanTo L (fun _ => 1) ≤ 1 := by
  have h2 : (2⁻¹ : ℝ≥0∞) * 1 + 2⁻¹ * 1 = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]
  induction L with
  | zero =>
    refine (meanTo_zero_le _).trans ?_
    calc (2⁻¹ : ℝ≥0∞) * 1 ≤ 2⁻¹ * 1 + 2⁻¹ * 1 := le_self_add
      _ = 1 := h2
  | succ L ih =>
    refine (meanTo_succ_le L _).trans (le_trans (add_le_add le_rfl (mul_le_mul' le_rfl ?_)) h2.le)
    exact (meanTo_mono L fun _ => ih).trans ih

theorem mean_one : mean (fun _ => 1) = 1 := by
  have hle : mean (fun _ => 1) ≤ 1 := mean_le_of_meanTo meanTo_one_le
  have h : mean (fun _ => 1) = 2⁻¹ + 2⁻¹ * (mean (fun _ => 1) * mean (fun _ => 1)) := by
    conv_lhs => rw [mean_eq]
    rw [mul_one, ← mean_prod]
    simp only [mul_one]
  generalize mean (fun _ => 1) = p at hle h ⊢
  have hp : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  lift p to NNReal using hp
  have h3 : (p : ℝ≥0∞) + p = 1 + p * p := by
    calc (p : ℝ≥0∞) + p = 2 * p := (two_mul _).symm
      _ = 2 * (2⁻¹ + 2⁻¹ * (p * p)) := by rw [← h]
      _ = 2 * 2⁻¹ + 2 * 2⁻¹ * (p * p) := by ring
      _ = 1 + p * p := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have h4 : (p : ℝ) + p = 1 + p * p := by exact_mod_cast h3
  have h5 : ((p : ℝ) - 1) ^ 2 = 0 := by linear_combination (-1 : ℝ) * h4
  have h6 : (p : ℝ) = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
  exact_mod_cast h6

theorem mean_const (c : ℝ≥0∞) : mean (fun _ => c) = c := by
  have h := mean_mul_left c fun _ => 1
  rwa [mean_one, mul_one] at h

end SlowWalksOnTriangulations.Power
