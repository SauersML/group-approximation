import GroupApproximation.FlipWalk.Paths
import GroupApproximation.FlipWalk.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

section

/-!
# The kernel that counts leaves

`kern y = max 0 (exp (-y) - exp (-3))` decreases in `y`, it is at most `exp (-y)`, and it is 0 from
`y = 3` on. With it the leaves of a tree are counted: a leaf at height `h` counts `kern (h / r)`.
A leaf that is far away does not count at all, and all moments can be taken with `exp (-y)`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Real

/-- The kernel: `exp (-y)`, moved down so that it is 0 from `y = 3` on. -/
noncomputable def kern (y : ℝ) : ℝ := max 0 (exp (-y) - exp (-3))

theorem kern_nonneg (y : ℝ) : 0 ≤ kern y := le_max_left _ _

theorem kern_le_exp (y : ℝ) : kern y ≤ exp (-y) :=
  max_le (exp_pos _).le (by linarith [exp_pos (-3)])

theorem kern_anti {x y : ℝ} (h : x ≤ y) : kern y ≤ kern x :=
  max_le_max le_rfl (by linarith [exp_le_exp.2 (neg_le_neg h)])

theorem kern_eq_zero {y : ℝ} (h : 3 ≤ y) : kern y = 0 :=
  max_eq_left (by linarith [exp_le_exp.2 (neg_le_neg h)])

theorem exp_neg_sub_le {x y : ℝ} : exp (-x) - exp (-y) ≤ (y - x) * exp (-x) := by
  have h1 : exp (-y) = exp (-x) * exp (-(y - x)) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 := add_one_le_exp (-(y - x))
  have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos (-x)).le
  rw [h1]
  linarith

theorem kern_sub_le {x y : ℝ} (h : x ≤ y) : kern x - kern y ≤ (y - x) * exp (-x) := by
  have h1 : 0 ≤ (y - x) * exp (-x) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
  have h2 : exp (-y) - exp (-3) ≤ kern y := le_max_right _ _
  have h3 := exp_neg_sub_le (x := x) (y := y)
  have h4 : kern x ≤ kern y + (y - x) * exp (-x) :=
    max_le (add_nonneg (kern_nonneg y) h1) (by linarith)
  linarith

theorem abs_kern_sub_le (x y : ℝ) :
    |kern x - kern y| ≤ |x - y| * (exp (-x) + exp (-y)) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (kern_anti h)), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := kern_sub_le h
    have h2 : 0 ≤ (y - x) * exp (-y) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (kern_anti h)), abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := kern_sub_le h
    have h2 : 0 ≤ (x - y) * exp (-x) := mul_nonneg (sub_nonneg.2 h) (exp_pos _).le
    linarith

/-- A lower bound for the kernel by exponential functions. -/
theorem exp_sub_le_kern {y : ℝ} (hy : 0 ≤ y) :
    exp (-(2 * y)) - exp (-3) * exp (-y) ≤ kern y := by
  have h1 : exp (-(2 * y)) = exp (-y) * exp (-y) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 := exp_pos (-y)
  rw [h1]
  rcases le_total (exp (-3)) (exp (-y)) with h | h
  · have h4 : exp (-y) - exp (-3) ≤ kern y := le_max_right _ _
    have h5 := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h2)
    linarith
  · have h4 := mul_nonneg (sub_nonneg.2 h) h3.le
    linarith [kern_nonneg y]

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# The mean over random plane binary trees

In the critical random tree each node has no child or two children, each with probability 1/2. A
tree with `m` nodes that have children has the probability `2 ^ (-(2 m + 1))`. For a function `f`
with values in `[0, ∞]`, `mean f` is its mean value, and `meanTo L f` is the part of it that comes
from the trees with at most `L` nodes.

The root gives the equation `mean_eq`. For `meanTo` it gives the inequality `meanTo_succ_le`, and
with it bounds are proved by induction on `L`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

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

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Mean values of real functions

`av f` is the mean value of `f` over random trees, as a number in `[0, ∞]`, for a real function `f`;
negative values of `f` count as 0. `avTo L f` is the part that comes from the trees with at most `L`
nodes. The theorem `avTo_succ_le_of_step` is the basic induction for real functions.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open scoped BinaryTree ENNReal

/-- The mean value of a real function. -/
noncomputable def av (f : BinaryTree Unit → ℝ) : ℝ≥0∞ := mean fun t => ENNReal.ofReal (f t)

/-- The part of the mean value that comes from the trees with at most `L` nodes. -/
noncomputable def avTo (L : ℕ) (f : BinaryTree Unit → ℝ) : ℝ≥0∞ :=
  meanTo L fun t => ENNReal.ofReal (f t)

theorem av_mono {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t ≤ g t) : av f ≤ av g :=
  mean_mono fun t => ENNReal.ofReal_le_ofReal (h t)

theorem av_congr {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t = g t) : av f = av g :=
  congrArg av (funext h)

theorem avTo_mono (L : ℕ) {f g : BinaryTree Unit → ℝ} (h : ∀ t, f t ≤ g t) :
    avTo L f ≤ avTo L g :=
  meanTo_mono L fun t => ENNReal.ofReal_le_ofReal (h t)

theorem avTo_le_av (L : ℕ) (f : BinaryTree Unit → ℝ) : avTo L f ≤ av f := meanTo_le_mean L _

theorem av_le_of_avTo {f : BinaryTree Unit → ℝ} {c : ℝ≥0∞} (h : ∀ L, avTo L f ≤ c) : av f ≤ c :=
  mean_le_of_meanTo h

theorem av_const (c : ℝ) : av (fun _ => c) = ENNReal.ofReal c := mean_const _

theorem av_const_mul {c : ℝ} (hc : 0 ≤ c) (f : BinaryTree Unit → ℝ) :
    av (fun t => c * f t) = ENNReal.ofReal c * av f := by
  rw [av, av, ← mean_mul_left]
  exact mean_congr fun t => ENNReal.ofReal_mul hc

theorem avTo_const_mul (L : ℕ) {c : ℝ} (hc : 0 ≤ c) (f : BinaryTree Unit → ℝ) :
    avTo L (fun t => c * f t) = ENNReal.ofReal c * avTo L f := by
  rw [avTo, avTo, ← meanTo_mul_left]
  exact congrArg (meanTo L) (funext fun t => ENNReal.ofReal_mul hc)

theorem av_add {f g : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) :
    av (fun t => f t + g t) = av f + av g := by
  rw [av, av, av, ← mean_add]
  exact mean_congr fun t => ENNReal.ofReal_add (hf t) (hg t)

theorem avTo_add_le (L : ℕ) (f g : BinaryTree Unit → ℝ) :
    avTo L (fun t => f t + g t) ≤ avTo L f + avTo L g := by
  rw [avTo, avTo, avTo, ← meanTo_add]
  exact meanTo_mono L fun t => ENNReal.ofReal_add_le

theorem avTo_sum (L : ℕ) {ι : Type*} (s : Finset ι) {f : ι → BinaryTree Unit → ℝ}
    (hf : ∀ i ∈ s, ∀ t, 0 ≤ f i t) :
    avTo L (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, avTo L (f i) := by
  have h : ∀ t, ENNReal.ofReal (∑ i ∈ s, f i t) = ∑ i ∈ s, ENNReal.ofReal (f i t) := fun t =>
    ENNReal.ofReal_sum_of_nonneg fun i hi => hf i hi t
  rw [avTo, funext h, meanTo_sum]
  rfl

theorem inv_two_eq : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem avTo_zero_le {f : BinaryTree Unit → ℝ} {y : ℝ} (h : 2⁻¹ * f .nil ≤ y) :
    avTo 0 f ≤ ENNReal.ofReal y := by
  refine (meanTo_zero_le _).trans ?_
  rw [inv_two_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 two_pos.le)]
  exact ENNReal.ofReal_le_ofReal h

/-- **The basic induction,** for real functions. -/
theorem avTo_succ_le_of_step {f u : BinaryTree Unit → ℝ} {v y : ℝ} {L : ℕ}
    (hf0 : ∀ t, 0 ≤ f t) (hu0 : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) (hy0 : 0 ≤ y)
    (hf : ∀ a b, f (a △ b) ≤ f a * u b + u a * f b + f a * f b)
    (hu : avTo L u ≤ ENNReal.ofReal v)
    (hy : 2⁻¹ * f .nil + (v * y + 2⁻¹ * (y * y)) ≤ y)
    (h : avTo L f ≤ ENNReal.ofReal y) : avTo (L + 1) f ≤ ENNReal.ofReal y := by
  have h2 : (0 : ℝ) ≤ 2⁻¹ := inv_nonneg.2 two_pos.le
  refine meanTo_succ_le_of_step (u := fun t => ENNReal.ofReal (u t)) (fun a b => ?_) hu ?_ h
  · change ENNReal.ofReal (f (a △ b)) ≤ ENNReal.ofReal (f a) * ENNReal.ofReal (u b) +
      ENNReal.ofReal (u a) * ENNReal.ofReal (f b) + ENNReal.ofReal (f a) * ENNReal.ofReal (f b)
    rw [← ENNReal.ofReal_mul (hf0 a), ← ENNReal.ofReal_mul (hu0 a), ← ENNReal.ofReal_mul (hf0 a),
      ← ENNReal.ofReal_add (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b)))
        (mul_nonneg (hf0 a) (hf0 b))]
    exact ENNReal.ofReal_le_ofReal (hf a b)
  · rw [inv_two_eq, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul hv, ← ENNReal.ofReal_mul hy0,
      ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add (mul_nonneg hv hy0)
        (mul_nonneg h2 (mul_nonneg hy0 hy0)),
      ← ENNReal.ofReal_add (mul_nonneg h2 (hf0 _))
        (add_nonneg (mul_nonneg hv hy0) (mul_nonneg h2 (mul_nonneg hy0 hy0)))]
    exact ENNReal.ofReal_le_ofReal hy

/-- The same for a function that grows at a new root by at most `f a * u b + u a * f b`. -/
theorem avTo_succ_le_linear {f u : BinaryTree Unit → ℝ} {v y : ℝ} {L : ℕ}
    (hf0 : ∀ t, 0 ≤ f t) (hu0 : ∀ t, 0 ≤ u t) (hv : 0 ≤ v) (hy0 : 0 ≤ y)
    (hf : ∀ a b, f (a △ b) ≤ f a * u b + u a * f b)
    (hu : avTo L u ≤ ENNReal.ofReal v) (hy : 2⁻¹ * f .nil + v * y ≤ y)
    (h : avTo L f ≤ ENNReal.ofReal y) : avTo (L + 1) f ≤ ENNReal.ofReal y := by
  have h0 : (0 : ℝ) ≤ 2⁻¹ := inv_nonneg.2 two_pos.le
  have h1 : (meanTo L fun a => meanTo L fun b => ENNReal.ofReal (f (a △ b))) ≤
      avTo L f * avTo L u + avTo L u * avTo L f := by
    rw [avTo, avTo, ← meanTo_prod, ← meanTo_prod, ← meanTo_add]
    refine meanTo_mono L fun a => ?_
    rw [← meanTo_add]
    refine meanTo_mono L fun b => ?_
    rw [← ENNReal.ofReal_mul (hf0 a), ← ENNReal.ofReal_mul (hu0 a),
      ← ENNReal.ofReal_add (mul_nonneg (hf0 a) (hu0 b)) (mul_nonneg (hu0 a) (hf0 b))]
    exact ENNReal.ofReal_le_ofReal (hf a b)
  have h2 : avTo L f * avTo L u + avTo L u * avTo L f ≤
      ENNReal.ofReal y * ENNReal.ofReal v + ENNReal.ofReal v * ENNReal.ofReal y :=
    add_le_add (mul_le_mul' h hu) (mul_le_mul' hu h)
  calc avTo (L + 1) f ≤ 2⁻¹ * ENNReal.ofReal (f .nil) +
        2⁻¹ * (ENNReal.ofReal y * ENNReal.ofReal v + ENNReal.ofReal v * ENNReal.ofReal y) :=
        (meanTo_succ_le L _).trans (add_le_add le_rfl (mul_le_mul' le_rfl (h1.trans h2)))
    _ = 2⁻¹ * ENNReal.ofReal (f .nil) + (2⁻¹ + 2⁻¹) * (ENNReal.ofReal v * ENNReal.ofReal y) := by
        ring
    _ = ENNReal.ofReal (2⁻¹ * f .nil + v * y) := by
        rw [ENNReal.inv_two_add_inv_two, one_mul, inv_two_eq, ← ENNReal.ofReal_mul h0,
          ← ENNReal.ofReal_mul hv,
          ← ENNReal.ofReal_add (mul_nonneg h0 (hf0 _)) (mul_nonneg hv hy0)]
    _ ≤ ENNReal.ofReal y := ENNReal.ofReal_le_ofReal hy

/-- A bound for `f` from a bound for `g`, if `f ≤ c * g`. -/
theorem av_le_mul {f g : BinaryTree Unit → ℝ} {c b : ℝ} (hc : 0 ≤ c) (h : ∀ t, f t ≤ c * g t)
    (hg : av g ≤ ENNReal.ofReal b) : av f ≤ ENNReal.ofReal (c * b) := by
  refine (av_mono h).trans ?_
  rw [av_const_mul hc, ENNReal.ofReal_mul hc]
  exact mul_le_mul' le_rfl hg

theorem le_ofReal_sub {A : ℝ≥0∞} {B q : ℝ} (hq : 0 ≤ q) (hB : 0 ≤ B)
    (h : A + ENNReal.ofReal q ≤ ENNReal.ofReal B) : A ≤ ENNReal.ofReal (B - q) := by
  have hA : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans h)
  rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hq,
    ENNReal.ofReal_le_ofReal_iff hB] at h
  rw [← ENNReal.ofReal_toReal hA]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Exponential moments of many functions at once

Let `e 0, …, e (n - 1)` be functions of trees which at a new root become smaller than the sum of the
two old values, `e i (a △ b) = exp (-d) * (e i a + e i b)`, and let `p i` be functions with
`p i (a △ b) = p i a + p i b - d` for the same `d = d i a b ≥ 0`. Then
`part i = exp (e (i + 1) + … + e (n - 1)) * (exp (e i) - 1) * exp (-p i)`
satisfies at each root an inequality without any `d` (`part_node_le`). So the mean value of `part i`
is bounded by induction on the size of the trees (`avTo_part_le`), if the mean value of `exp (-p i)`
is a little below 1 and if the exponential functions themselves are bounded by the functions
`part i`. In this way the exponential moments of all `e i` come out together, `av_up_sub_one_le`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree

/-- `exp` is convex: between 0 and `y` it lies below the chord. -/
theorem exp_mul_sub_one_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (y : ℝ) :
    exp (s * y) - 1 ≤ s * (exp y - 1) := by
  have e1 : exp y = exp (s * y) * exp ((1 - s) * y) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp (s * y) * exp (-(s * y)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 := mul_nonneg h0 (sub_nonneg.2 (add_one_le_exp ((1 - s) * y)))
  have h3 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (add_one_le_exp (-(s * y))))
  have h4 := mul_nonneg (exp_pos (s * y)).le (add_nonneg h2 h3)
  have e3 : exp (s * y) * (s * (exp ((1 - s) * y) - ((1 - s) * y + 1)) +
      (1 - s) * (exp (-(s * y)) - (-(s * y) + 1))) = s * (exp y - 1) - (exp (s * y) - 1) := by
    rw [e1]
    linear_combination (1 - s) * e2
  rw [e3] at h4
  linarith

/-- The exponential function of `e h + … + e (n - 1)`. -/
noncomputable def up (e : ℕ → BinaryTree Unit → ℝ) (n h : ℕ) (t : BinaryTree Unit) : ℝ :=
  exp (∑ i ∈ Ico h n, e i t)

/-- `exp (e (i + 1) + … + e (n - 1)) * (exp (e i) - 1) * exp (-p i)`. -/
noncomputable def part (e p : ℕ → BinaryTree Unit → ℝ) (n i : ℕ) (t : BinaryTree Unit) : ℝ :=
  up e n (i + 1) t * (exp (e i t) - 1) * exp (-(p i t))

section Up

variable {e : ℕ → BinaryTree Unit → ℝ} {n : ℕ}

theorem up_pos (h : ℕ) (t : BinaryTree Unit) : 0 < up e n h t := exp_pos _

theorem up_top (t : BinaryTree Unit) : up e n n t = 1 := by
  rw [up, Ico_self, sum_empty, exp_zero]

theorem one_le_up (he : ∀ i t, 0 ≤ e i t) (h : ℕ) (t : BinaryTree Unit) : 1 ≤ up e n h t :=
  one_le_exp (sum_nonneg fun i _ => he i t)

theorem up_eq {h : ℕ} (hh : h < n) (t : BinaryTree Unit) :
    up e n h t = up e n (h + 1) t * exp (e h t) := by
  rw [up, up, sum_eq_sum_Ico_succ_bot hh, add_comm, exp_add]

theorem up_anti (he : ∀ i t, 0 ≤ e i t) {h h' : ℕ} (hh : h ≤ h') (t : BinaryTree Unit) :
    up e n h' t ≤ up e n h t :=
  exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hh le_rfl) fun i _ _ => he i t)

theorem up_sub_one {h : ℕ} (hh : h ≤ n) (t : BinaryTree Unit) :
    up e n h t - 1 = ∑ j ∈ Ico h n, up e n (j + 1) t * (exp (e j t) - 1) := by
  have h1 : ∀ j ∈ Ico h n, up e n (j + 1) t * (exp (e j t) - 1) =
      up e n j t - up e n (j + 1) t := by
    intro j hj
    rw [up_eq (mem_Ico.1 hj).2 t]
    ring
  rw [sum_congr rfl h1, sum_Ico_eq_sum_range]
  have h2 := sum_range_sub' (fun j => up e n (h + j) t) (n - h)
  have h3 : up e n (h + (n - h)) t = 1 := by
    rw [Nat.add_sub_cancel' hh, up_top]
  simp only [h3, add_zero] at h2
  exact h2.symm

theorem up_node_le {d : ℕ → BinaryTree Unit → BinaryTree Unit → ℝ} (he : ∀ i t, 0 ≤ e i t)
    (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b)) (h : ℕ)
    (a b : BinaryTree Unit) : up e n h (a △ b) ≤ up e n h a * up e n h b := by
  rw [up, up, up, ← exp_add, ← sum_add_distrib]
  refine exp_le_exp.2 (sum_le_sum fun i _ => ?_)
  rw [he2]
  exact mul_le_of_le_one_left (add_nonneg (he i a) (he i b))
    (exp_le_one_iff.2 (neg_nonpos.2 (hd i a b)))

end Up

section Part

variable {e p : ℕ → BinaryTree Unit → ℝ} {n : ℕ}
  {d : ℕ → BinaryTree Unit → BinaryTree Unit → ℝ}

theorem part_nonneg (he : ∀ i t, 0 ≤ e i t) (i : ℕ) (t : BinaryTree Unit) : 0 ≤ part e p n i t :=
  mul_nonneg (mul_nonneg (up_pos _ _).le (sub_nonneg.2 (one_le_exp (he i t)))) (exp_pos _).le

/-- **The inequality at a root.** The numbers `d i a b` have gone. -/
theorem part_node_le (he : ∀ i t, 0 ≤ e i t) (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b))
    (hp2 : ∀ i a b, p i (a △ b) = p i a + p i b - d i a b) (i : ℕ) (a b : BinaryTree Unit) :
    part e p n i (a △ b) ≤
      part e p n i a * (up e n (i + 1) b * exp (-(p i b))) +
        up e n (i + 1) a * exp (-(p i a)) * part e p n i b +
          part e p n i a * part e p n i b := by
  have h1 := up_node_le (n := n) he hd he2 (i + 1) a b
  have h2 := exp_mul_sub_one_le (exp_pos (-(d i a b))).le
    (exp_le_one_iff.2 (neg_nonpos.2 (hd i a b))) (e i a + e i b)
  have h3 : exp (-(p i (a △ b))) = exp (-(p i a)) * exp (-(p i b)) * exp (d i a b) := by
    rw [hp2, ← exp_add, ← exp_add]
    congr 1
    ring
  have h4 : exp (-(d i a b)) * exp (d i a b) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have h5 : 0 ≤ exp (e i (a △ b)) - 1 := sub_nonneg.2 (one_le_exp (he i _))
  have h6 : exp (e i (a △ b)) - 1 ≤ exp (-(d i a b)) * (exp (e i a) * exp (e i b) - 1) := by
    rw [he2, ← exp_add]
    exact h2
  have h7 := mul_le_mul h1 h6 h5 (mul_nonneg (up_pos (e := e) (n := n) (i + 1) a).le
    (up_pos (e := e) (n := n) (i + 1) b).le)
  have h8 := mul_le_mul_of_nonneg_right h7 (exp_pos (-(p i (a △ b)))).le
  rw [part]
  refine h8.trans (le_of_eq ?_)
  rw [h3, part, part]
  linear_combination up e n (i + 1) a * up e n (i + 1) b * (exp (e i a) * exp (e i b) - 1) *
    exp (-(p i a)) * exp (-(p i b)) * h4

variable {ε Y Z : ℕ → ℝ} {β : ℕ → ℕ → ℝ}

/-- The exponential functions are bounded by the functions `part`. -/
theorem avTo_up_sub_one_le (he : ∀ i t, 0 ≤ e i t) (hβ : ∀ i j, 0 ≤ β i j) (hY : ∀ i, 0 ≤ Y i)
    (hpt : ∀ j < n, ∀ t, up e n (j + 1) t * (exp (e j t) - 1) ≤
      ∑ i ∈ range (j + 1), β i j * part e p n i t)
    (hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i ≤ Z h) {L : ℕ}
    (hL : ∀ i < n, avTo L (part e p n i) ≤ ENNReal.ofReal (Y i)) {h : ℕ} (hh : h ≤ n) :
    avTo L (fun t => up e n h t - 1) ≤ ENNReal.ofReal (Z h) := by
  have h0 : ∀ j, ∀ i ∈ range (j + 1), ∀ t, 0 ≤ β i j * part e p n i t := fun j i _ t =>
    mul_nonneg (hβ i j) (part_nonneg he i t)
  calc avTo L (fun t => up e n h t - 1)
      ≤ avTo L (fun t => ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * part e p n i t) :=
        avTo_mono L fun t => by
          rw [up_sub_one hh t]
          exact sum_le_sum fun j hj => hpt j (mem_Ico.1 hj).2 t
    _ = ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), ENNReal.ofReal (β i j) * avTo L (part e p n i) := by
        rw [avTo_sum L (Ico h n) (f := fun j t => ∑ i ∈ range (j + 1), β i j * part e p n i t)
          fun j _ t => sum_nonneg fun i hi => h0 j i hi t]
        refine sum_congr rfl fun j _ => ?_
        rw [avTo_sum L (range (j + 1)) (f := fun i t => β i j * part e p n i t) (h0 j)]
        exact sum_congr rfl fun i _ => avTo_const_mul L (hβ i j) _
    _ ≤ ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), ENNReal.ofReal (β i j * Y i) := by
        refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
        rw [ENNReal.ofReal_mul (hβ i j)]
        have h1 := (mem_Ico.1 hj).2
        have h2 := mem_range.1 hi
        exact mul_le_mul' le_rfl (hL i (by omega))
    _ = ENNReal.ofReal (∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (f := fun j => ∑ i ∈ range (j + 1), β i j * Y i)
          fun j _ => sum_nonneg fun i _ => mul_nonneg (hβ i j) (hY i)]
        exact sum_congr rfl fun j _ =>
          (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hβ i j) (hY i)).symm
    _ ≤ ENNReal.ofReal (Z h) := ENNReal.ofReal_le_ofReal (hZ h hh)

/-- **The mean values of all functions `part i`,** by one induction on the size of the trees. -/
theorem avTo_part_le (he : ∀ i t, 0 ≤ e i t) (hd : ∀ i a b, 0 ≤ d i a b)
    (he2 : ∀ i a b, e i (a △ b) = exp (-(d i a b)) * (e i a + e i b))
    (hp2 : ∀ i a b, p i (a △ b) = p i a + p i b - d i a b) (hp : ∀ i t, 0 ≤ p i t)
    (hβ : ∀ i j, 0 ≤ β i j) (hY : ∀ i, 0 ≤ Y i)
    (hpt : ∀ j < n, ∀ t, up e n (j + 1) t * (exp (e j t) - 1) ≤
      ∑ i ∈ range (j + 1), β i j * part e p n i t)
    (hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1), β i j * Y i ≤ Z h)
    (hZ0 : ∀ h, 0 ≤ Z h) (hε1 : ∀ i < n, 2 * ε i ≤ 1)
    (hq : ∀ i < n, av (fun t => exp (-(p i t))) ≤ ENNReal.ofReal (1 - 2 * ε i))
    (hZε : ∀ i < n, Z (i + 1) ≤ ε i) (hYε : ∀ i < n, Y i ≤ ε i)
    (hnil : ∀ i < n, part e p n i .nil ≤ ε i * Y i) (L : ℕ) :
    ∀ i < n, avTo L (part e p n i) ≤ ENNReal.ofReal (Y i) := by
  induction L with
  | zero =>
    intro i hi
    refine avTo_zero_le ?_
    have h1 := mul_le_mul_of_nonneg_right (hε1 i hi) (hY i)
    linarith [hnil i hi, hY i]
  | succ L ih =>
    intro i hi
    have h2 : ∀ t, up e n (i + 1) t * exp (-(p i t)) ≤
        (up e n (i + 1) t - 1) + exp (-(p i t)) := by
      intro t
      have h3 := mul_nonneg (sub_nonneg.2 (one_le_up (n := n) he (i + 1) t))
        (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (hp i t))))
      linarith
    have hu : avTo L (fun t => up e n (i + 1) t * exp (-(p i t))) ≤
        ENNReal.ofReal (1 - ε i) := by
      refine (avTo_mono L h2).trans ((avTo_add_le L _ _).trans ?_)
      refine (add_le_add (avTo_up_sub_one_le he hβ hY hpt hZ ih (Nat.succ_le_of_lt hi))
        ((avTo_le_av L _).trans (hq i hi))).trans ?_
      have h6 : 0 ≤ 1 - 2 * ε i := by linarith [hε1 i hi]
      rw [← ENNReal.ofReal_add (hZ0 (i + 1)) h6]
      exact ENNReal.ofReal_le_ofReal (by linarith [hZε i hi])
    have h4 : 0 ≤ 1 - ε i := by linarith [hε1 i hi, (hY i).trans (hYε i hi)]
    refine avTo_succ_le_of_step (part_nonneg he i)
      (fun t => mul_nonneg (up_pos _ _).le (exp_pos _).le) h4 (hY i)
      (part_node_le he hd he2 hp2 i) hu ?_ (ih i hi)
    have h5 := mul_le_mul_of_nonneg_right (hYε i hi) (hY i)
    linarith [hnil i hi]

end Part

end GroupApproximation.FlipWalk.PowerAll

end

section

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

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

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

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Leaves that are far away do not count

To a tree `s` other trees are joined one after the other, on the left or on the right. In the tree
`hang s l` that comes out, `far ψ s l` is the height of the place where `s` hangs. If this height is
at least `3 r`, then no leaf of `s` is counted at the scale `r`, and so the number of leaves counted
in `hang s l` is at most the sum of these numbers for the joined trees (`count_hang_le`). The same
goes over to the next function `next θ N r ψ` (`next_hang_le`).
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree

/-- Join a tree to `s`, on the left for `true` and on the right for `false`. -/
def put (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) : BinaryTree Unit :=
  bif p.1 then p.2 △ s else s △ p.2

/-- Join the trees of a list to `s`, one after the other. -/
def hang (s : BinaryTree Unit) (l : List (Bool × BinaryTree Unit)) : BinaryTree Unit :=
  l.foldl put s

/-- The sum of `f` over the trees of a list. -/
def total (f : BinaryTree Unit → ℝ) (l : List (Bool × BinaryTree Unit)) : ℝ :=
  (l.map fun p => f p.2).sum

/-- The height of the place where `s` hangs in `hang s l`. -/
noncomputable def far (ψ : BinaryTree Unit → ℝ) (s : BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) : ℝ :=
  ψ s + total ψ l - ψ (hang s l)

/-- What `ψ` loses when one tree is joined to `s`. -/
noncomputable def putDrop (ψ : BinaryTree Unit → ℝ) (s : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) : ℝ :=
  bif p.1 then drop ψ p.2 s else drop ψ s p.2

theorem hang_nil (s : BinaryTree Unit) : hang s [] = s := rfl

theorem hang_cons (s : BinaryTree Unit) (p : Bool × BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) : hang s (p :: l) = hang (put s p) l := rfl

theorem hang_append (s : BinaryTree Unit) (l l' : List (Bool × BinaryTree Unit)) :
    hang s (l ++ l') = hang (hang s l) l' :=
  List.foldl_append

section Total

variable (f g : BinaryTree Unit → ℝ)

theorem total_nil : total f [] = 0 := rfl

theorem total_cons (p : Bool × BinaryTree Unit) (l : List (Bool × BinaryTree Unit)) :
    total f (p :: l) = f p.2 + total f l := List.sum_cons

theorem total_append (l l' : List (Bool × BinaryTree Unit)) :
    total f (l ++ l') = total f l + total f l' := by
  rw [total, List.map_append, List.sum_append]
  rfl

variable {f g}

theorem total_mono (h : ∀ t, f t ≤ g t) (l : List (Bool × BinaryTree Unit)) :
    total f l ≤ total g l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [total_cons, total_cons]
    exact add_le_add (h p.2) ih

theorem total_nonneg (h : ∀ t, 0 ≤ f t) (l : List (Bool × BinaryTree Unit)) : 0 ≤ total f l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [total_cons]
    exact add_nonneg (h p.2) ih

theorem total_add_mul (a b : ℝ) (l : List (Bool × BinaryTree Unit)) :
    total (fun t => a * f t + b * g t) l = a * total f l + b * total g l := by
  induction l with
  | nil => rw [total_nil, total_nil, total_nil, mul_zero, mul_zero, add_zero]
  | cons p l ih =>
    rw [total_cons, total_cons, total_cons, ih]
    ring

theorem total_one (l : List (Bool × BinaryTree Unit)) : total (fun _ => 1) l = l.length := by
  induction l with
  | nil => rw [total_nil, List.length_nil, Nat.cast_zero]
  | cons p l ih =>
    rw [total_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

end Total

section Far

variable (ψ : BinaryTree Unit → ℝ)

theorem far_nil (s : BinaryTree Unit) : far ψ s [] = 0 := by
  rw [far, hang_nil, total_nil, add_zero, sub_self]

theorem putDrop_eq (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) :
    putDrop ψ s p = ψ s + ψ p.2 - ψ (put s p) := by
  obtain ⟨_ | _, u⟩ := p
  · rfl
  · change ψ u + ψ s - ψ (u △ s) = ψ s + ψ u - ψ (u △ s)
    rw [add_comm (ψ u)]

theorem far_cons (s : BinaryTree Unit) (p : Bool × BinaryTree Unit)
    (l : List (Bool × BinaryTree Unit)) :
    far ψ s (p :: l) = putDrop ψ s p + far ψ (put s p) l := by
  rw [far, far, hang_cons, total_cons, putDrop_eq]
  ring

theorem far_append (s : BinaryTree Unit) (l l' : List (Bool × BinaryTree Unit)) :
    far ψ s (l ++ l') = far ψ s l + far ψ (hang s l) l' := by
  rw [far, far, far, hang_append, total_append]
  ring

variable {ψ}

theorem putDrop_nonneg (hψ : ∀ a b, 0 ≤ drop ψ a b) (s : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) : 0 ≤ putDrop ψ s p := by
  obtain ⟨_ | _, u⟩ := p
  · exact hψ s u
  · exact hψ u s

theorem far_nonneg (hψ : ∀ a b, 0 ≤ drop ψ a b) (l : List (Bool × BinaryTree Unit)) :
    ∀ s, 0 ≤ far ψ s l := by
  induction l with
  | nil => intro s; exact (far_nil ψ s).ge
  | cons p l ih =>
    intro s
    rw [far_cons]
    exact add_nonneg (putDrop_nonneg hψ s p) (ih _)

/-- The leaves of `t`, counted as if all of them were higher by `d`. -/
noncomputable def countUp (r : ℝ) (ψ : BinaryTree Unit → ℝ) (d : ℝ) (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), kern ((height ψ t h + d) / r)

theorem countUp_zero (r : ℝ) (t : BinaryTree Unit) : countUp r ψ 0 t = count r ψ t := by
  rw [countUp, count]
  simp only [add_zero]

theorem countUp_le {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (t : BinaryTree Unit) :
    countUp r ψ d t ≤ count r ψ t :=
  sum_le_sum fun _ _ => kern_anti (div_le_div_of_nonneg_right (by linarith) hr.le)

theorem countUp_eq_zero {r d : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) (hd : 3 * r ≤ d)
    (t : BinaryTree Unit) : countUp r ψ d t = 0 := by
  refine sum_eq_zero fun h hh => kern_eq_zero ?_
  rw [mem_range] at hh
  rw [le_div_iff₀ hr]
  linarith [height_nonneg hψ t h (by omega)]

theorem countUp_node (r d : ℝ) (a b : BinaryTree Unit) :
    countUp r ψ d (a △ b) =
      countUp r ψ (drop ψ a b + d) a + countUp r ψ (drop ψ a b + d) b := by
  rw [countUp, countUp, countUp, sum_leaves]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [height_left ψ a b (h := h) (by omega), add_assoc]
  · refine sum_congr rfl fun h _ => ?_
    rw [height_right, add_assoc]

theorem countUp_put (r d : ℝ) (s : BinaryTree Unit) (p : Bool × BinaryTree Unit) :
    countUp r ψ d (put s p) =
      countUp r ψ (putDrop ψ s p + d) s + countUp r ψ (putDrop ψ s p + d) p.2 := by
  obtain ⟨_ | _, u⟩ := p
  · exact countUp_node r d s u
  · exact (countUp_node r d u s).trans (add_comm _ _)

theorem countUp_hang_le {r : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b)
    (l : List (Bool × BinaryTree Unit)) : ∀ s d, 0 ≤ d →
      countUp r ψ d (hang s l) ≤ countUp r ψ (far ψ s l + d) s + total (count r ψ) l := by
  induction l with
  | nil =>
    intro s d _
    rw [hang_nil, far_nil, zero_add, total_nil, add_zero]
  | cons p l ih =>
    intro s d hd
    have h1 := ih (put s p) d hd
    have h2 : 0 ≤ putDrop ψ s p + (far ψ (put s p) l + d) :=
      add_nonneg (putDrop_nonneg hψ s p) (add_nonneg (far_nonneg hψ l _) hd)
    have h3 := countUp_le (ψ := ψ) hr h2 p.2
    rw [countUp_put] at h1
    rw [hang_cons, far_cons, total_cons, add_assoc (putDrop ψ s p)]
    linarith

/-- **Leaves that are far away do not count.** -/
theorem count_hang_le {r : ℝ} (hr : 0 < r) (hψ : ∀ a b, 0 ≤ drop ψ a b) {s : BinaryTree Unit}
    {l : List (Bool × BinaryTree Unit)} (hl : 3 * r ≤ far ψ s l) :
    count r ψ (hang s l) ≤ total (count r ψ) l := by
  have h1 := countUp_hang_le hr hψ l s 0 le_rfl
  rw [countUp_zero, add_zero, countUp_eq_zero hr hψ hl, zero_add] at h1
  exact h1

theorem next_hang_le {θ N r : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hN : 0 ≤ N) (hr : 0 < r)
    (hψ : ∀ a b, 0 ≤ drop ψ a b) {s : BinaryTree Unit} {l : List (Bool × BinaryTree Unit)}
    (hl : 3 * r ≤ far ψ s l) (h : ψ (hang s l) ≤ total ψ l) :
    next θ N r ψ (hang s l) ≤ total (next θ N r ψ) l := by
  have e : total (next θ N r ψ) l = (1 - θ) * total ψ l + θ / N * total (count r ψ) l :=
    total_add_mul _ _ l
  rw [e, next]
  exact add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1))
    (mul_le_mul_of_nonneg_left (count_hang_le hr hψ hl) (div_nonneg h0 hN))

end Far

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# All scales together

`psi K θ k` comes from the constant function 1 by `k` steps `next`, with the scales
`K, K ^ 2, …, K ^ k`; in every step the number of leaves is divided by its mean value. The function
`mass K θ i` is the sum of `exp (-height / K ^ (i + 1))` over the leaves, with the heights that
belong to `psi K θ i`.

The numbers `l * mass K θ i / K ^ (2 (i + 1))` have bounded exponential moments, for all `i < n` at
once (`av_up_le`). The reason is `up_mul_le`: if `psi K θ j` is large at a tree, then a mass on an
earlier scale is already very large there.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree

section Numbers

/-- If `P` holds at 0 and not at `j`, then there is a last step before which it still holds. -/
theorem exists_step {P : ℕ → Prop} (h0 : P 0) : ∀ {j : ℕ}, ¬P j → ∃ i < j, P i ∧ ¬P (i + 1)
  | 0, h => absurd h0 h
  | j + 1, h => by
    by_cases hj : P j
    · exact ⟨j, by omega, hj, h⟩
    · obtain ⟨i, hi, h1⟩ := exists_step h0 hj
      exact ⟨i, by omega, h1⟩

theorem sum_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (j : ℕ) :
    ∑ i ∈ range (j + 1), q ^ (2 * (j - i)) * q ^ (i + 1) ≤ 2 * q ^ (j + 1) := by
  induction j with
  | zero =>
    rw [zero_add, sum_range_one, Nat.sub_self, mul_zero, pow_zero, one_mul, zero_add, pow_one]
    linarith
  | succ j ih =>
    have e : ∑ i ∈ range (j + 1), q ^ (2 * (j + 1 - i)) * q ^ (i + 1) =
        q ^ 2 * ∑ i ∈ range (j + 1), q ^ (2 * (j - i)) * q ^ (i + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show 2 * (j + 1 - i) = 2 + 2 * (j - i) by omega, pow_add, mul_assoc]
    rw [sum_range_succ, e, Nat.sub_self, mul_zero, pow_zero, one_mul]
    have h2 := mul_le_mul_of_nonneg_left ih (sq_nonneg q)
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 (j + 1 + 1))
    have h4 : q ^ 2 * (2 * q ^ (j + 1)) = 2 * (q * q ^ (j + 1 + 1)) := by ring
    linarith

theorem sum_Ico_geom_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) {h n : ℕ} (hh : h ≤ n) :
    ∑ j ∈ Ico h n, q ^ (j + 1) ≤ 2 * q ^ (h + 1) := by
  have key : ∑ j ∈ Ico h n, q ^ (j + 1) ≤ 2 * q ^ (h + 1) - 2 * q ^ (n + 1) := by
    induction n, hh using Nat.le_induction with
    | base => rw [Ico_self, sum_empty, sub_self]
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 (n + 1))
      have h4 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      rw [h4]
      linarith
  linarith [pow_nonneg h0 (n + 1)]

end Numbers

section Psi

/-- The mean number of the leaves that are counted. -/
noncomputable def avCount (r : ℝ) (ψ : BinaryTree Unit → ℝ) : ℝ := (av (count r ψ)).toReal

/-- **The functions of all scales.** -/
noncomputable def psi (K θ : ℝ) : ℕ → BinaryTree Unit → ℝ
  | 0 => fun _ => 1
  | k + 1 => next θ (avCount (K ^ (k + 1)) (psi K θ k)) (K ^ (k + 1)) (psi K θ k)

/-- The leaves with the weights `exp (-height / K ^ (i + 1))`, for the heights of `psi K θ i`. -/
noncomputable def mass (K θ : ℝ) (i : ℕ) : BinaryTree Unit → ℝ := gain (K ^ (i + 1)) (psi K θ i)

/-- The mean number of the leaves that are counted at the scale `i`. -/
noncomputable def nor (K θ : ℝ) (i : ℕ) : ℝ := avCount (K ^ (i + 1)) (psi K θ i)

/-- The mass in the unit in which it has exponential moments. -/
noncomputable def ex (l K θ : ℝ) (i : ℕ) (t : BinaryTree Unit) : ℝ :=
  l * mass K θ i t / (K ^ (i + 1)) ^ 2

/-- The function `psi K θ i` in units of the scale. -/
noncomputable def pot (K θ : ℝ) (i : ℕ) (t : BinaryTree Unit) : ℝ := psi K θ i t / K ^ (i + 1)

variable {K θ : ℝ}

theorem psi_zero (t : BinaryTree Unit) : psi K θ 0 t = 1 := rfl

theorem psi_succ (k : ℕ) :
    psi K θ (k + 1) = next θ (nor K θ k) (K ^ (k + 1)) (psi K θ k) := rfl

theorem nor_nonneg (i : ℕ) : 0 ≤ nor K θ i := ENNReal.toReal_nonneg

theorem psi_nonneg (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) (t : BinaryTree Unit) : 0 ≤ psi K θ k t := by
  induction k with
  | zero =>
    rw [psi_zero]
    exact zero_le_one
  | succ k ih =>
    rw [psi_succ]
    exact next_nonneg h0 h1 (nor_nonneg k) ih

theorem drop_psi_nonneg (hK : 0 < K) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (k : ℕ) :
    ∀ a b, 0 ≤ drop (psi K θ k) a b := by
  induction k with
  | zero =>
    intro a b
    rw [drop, psi_zero, psi_zero, psi_zero]
    norm_num
  | succ k ih =>
    rw [psi_succ]
    exact drop_next_nonneg h0 h1 (nor_nonneg k) (pow_pos hK _) ih

theorem mass_pos (i : ℕ) (t : BinaryTree Unit) : 0 < mass K θ i t := gain_pos _ _ t

theorem mass_nil (i : ℕ) : mass K θ i .nil = 1 := gain_nil _ _

theorem ex_nonneg {l : ℝ} (hl : 0 ≤ l) (i : ℕ) (t : BinaryTree Unit) : 0 ≤ ex l K θ i t :=
  div_nonneg (mul_nonneg hl (mass_pos i t).le) (sq_nonneg _)

theorem ex_node (l : ℝ) (i : ℕ) (a b : BinaryTree Unit) :
    ex l K θ i (a △ b) =
      exp (-(drop (psi K θ i) a b / K ^ (i + 1))) * (ex l K θ i a + ex l K θ i b) := by
  rw [ex, ex, ex, mass, gain_node]
  ring

theorem pot_node (i : ℕ) (a b : BinaryTree Unit) :
    pot K θ i (a △ b) = pot K θ i a + pot K θ i b - drop (psi K θ i) a b / K ^ (i + 1) := by
  rw [pot, pot, pot, drop]
  ring

/-- One step raises `psi` by at most the mass, divided by the mean number of leaves. -/
theorem psi_succ_le (hK : 0 < K) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {c : ℝ} (hc : 0 < c) {i : ℕ}
    (hlow : c * K ^ (i + 1) ≤ nor K θ i) (t : BinaryTree Unit) :
    psi K θ (i + 1) t ≤ psi K θ i t + mass K θ i t / (c * K ^ (i + 1)) := by
  have hr : 0 < c * K ^ (i + 1) := mul_pos hc (pow_pos hK _)
  have h2 : θ / nor K θ i ≤ 1 / (c * K ^ (i + 1)) :=
    (div_le_div_of_nonneg_right h1 (hr.le.trans hlow)).trans (one_div_le_one_div_of_le hr hlow)
  have h3 : θ / nor K θ i * count (K ^ (i + 1)) (psi K θ i) t ≤
      1 / (c * K ^ (i + 1)) * mass K θ i t :=
    mul_le_mul h2 (count_le_gain _ _ t) (count_nonneg _ _ t) (one_div_pos.2 hr).le
  have h4 := mul_nonneg h0 (psi_nonneg (K := K) h0 h1 i t)
  have h5 : 1 / (c * K ^ (i + 1)) * mass K θ i t = mass K θ i t / (c * K ^ (i + 1)) := by ring
  rw [h5] at h3
  rw [psi_succ, next]
  linarith

end Psi

section Pointwise

variable {K θ c l : ℝ}

/-- The numbers in the main case of `up_mul_le`. -/
theorem numbers_step {k : ℕ} {A Q V : ℝ} (hK : 1 ≤ K) (hA : exp 3 * K ^ 2 ≤ exp A)
    (hQ : exp (((k : ℝ) + 1) * A) ≤ Q) (hV : exp (-((k : ℝ) + 1 + 1)) ≤ V) :
    (K ^ 2) ^ (k + 1) ≤ 3 * ((Q - 1) * V) := by
  have hX : 1 ≤ (K ^ 2) ^ (k + 1) := one_le_pow₀ (one_le_pow₀ hK)
  have h1 : exp (3 * ((k : ℝ) + 1)) * (K ^ 2) ^ (k + 1) ≤ Q := by
    have e1 : exp (3 * ((k : ℝ) + 1)) = exp 3 ^ (k + 1) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    have e2 : exp (((k : ℝ) + 1) * A) = exp A ^ (k + 1) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one]
    rw [e1, ← mul_pow]
    rw [e2] at hQ
    exact (pow_le_pow_left₀ (by positivity) hA (k + 1)).trans hQ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : exp ((k : ℝ) + 1 + 1) ≤ exp (3 * ((k : ℝ) + 1)) := exp_le_exp.2 (by linarith)
  have h3 : 2 ≤ exp (3 * ((k : ℝ) + 1)) := by linarith [add_one_le_exp (3 * ((k : ℝ) + 1))]
  have h4 : exp ((k : ℝ) + 1 + 1) * exp (-((k : ℝ) + 1 + 1)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hV0 : 0 < V := (exp_pos _).trans_le hV
  have h5 : 1 ≤ exp ((k : ℝ) + 1 + 1) * V := by
    rw [← h4]
    exact mul_le_mul_of_nonneg_left hV (exp_pos _).le
  have h6 := mul_le_mul h3 hX zero_le_one (exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hX)
  have h8 : exp ((k : ℝ) + 1 + 1) * (K ^ 2) ^ (k + 1) ≤ 3 * (Q - 1) := by linarith
  have h9 := mul_le_mul_of_nonneg_right h8 hV0.le
  have h10 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hX)
  linarith

/-- **If `psi` is large at the scale `j`, then a mass at an earlier scale is very large.** So the
exponential functions are bounded by the functions `part`. -/
theorem up_mul_le {n : ℕ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 4 ≤ K) (hc : 0 < c) (hl : 0 < l)
    (hA : exp 3 * K ^ 2 ≤ exp (l * c * K / 2))
    (hlow : ∀ i, i + 1 < n → c * K ^ (i + 1) ≤ nor K θ i) {j : ℕ} (hj : j < n)
    (t : BinaryTree Unit) :
    up (ex l K θ) n (j + 1) t * (exp (ex l K θ j t) - 1) ≤
      ∑ i ∈ range (j + 1),
        3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t := by
  have hK0 : 0 < K := by linarith
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hterm : ∀ i, i ≤ j → 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t ≤
      ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t :=
    fun i hi => single_le_sum
      (f := fun i => 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t)
      (fun i _ => mul_nonneg (by positivity) (part_nonneg he i t)) (mem_range.2 (by omega))
  by_cases hp : psi K θ j t ≤ K ^ (j + 1)
  · refine le_trans ?_ (hterm j le_rfl)
    have h2 : pot K θ j t ≤ 1 := (div_le_one (pow_pos hK0 _)).2 hp
    have h3 : exp (-(pot K θ j t)) * exp (pot K θ j t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h4 : exp (pot K θ j t) ≤ 3 := (exp_le_exp.2 h2).trans exp_one_lt_three.le
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos (-(pot K θ j t))).le
    have h6 := mul_nonneg (up_pos (e := ex l K θ) (n := n) (j + 1) t).le
      (sub_nonneg.2 (one_le_exp (he j t)))
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    rw [Nat.sub_self, mul_zero, pow_zero, mul_one, part]
    rw [h3] at h7
    linarith
  · have hP0 : psi K θ 0 t ≤ ((j : ℝ) - ((0 : ℕ) : ℝ) + 1) * K ^ (0 + 1) := by
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hK0.le
      rw [psi_zero, Nat.cast_zero, sub_zero, zero_add, pow_one]
      linarith
    have hPj : ¬psi K θ j t ≤ ((j : ℝ) - (j : ℝ) + 1) * K ^ (j + 1) := by
      rwa [sub_self, zero_add, one_mul]
    obtain ⟨i, hi, hi1, hi2⟩ := exists_step
      (P := fun i => psi K θ i t ≤ ((j : ℝ) - (i : ℝ) + 1) * K ^ (i + 1)) hP0 hPj
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    have h2 : psi K θ i t ≤ ((k : ℝ) + 1 + 1) * K ^ (i + 1) := by
      have e : (((i + (k + 1) : ℕ) : ℝ) - (i : ℝ) + 1) = (k : ℝ) + 1 + 1 := by
        push_cast
        ring
      have h : psi K θ i t ≤ (((i + (k + 1) : ℕ) : ℝ) - (i : ℝ) + 1) * K ^ (i + 1) := hi1
      rwa [e] at h
    have h3 : ((k : ℝ) + 1) * (K ^ (i + 1) * K) < psi K θ (i + 1) t := by
      have e : (((i + (k + 1) : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 1 := by
        push_cast
        ring
      have h : (((i + (k + 1) : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) + 1) * K ^ (i + 1 + 1) <
          psi K θ (i + 1) t := not_le.1 hi2
      rwa [e, pow_succ K (i + 1)] at h
    refine le_trans ?_ (hterm i (by omega))
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 < K ^ (i + 1) := pow_pos hK0 _
    have h4 := psi_succ_le hK0 h0 h1 hc (hlow i (by omega)) t
    obtain ⟨r, hrr⟩ : ∃ r, K ^ (i + 1) = r := ⟨_, rfl⟩
    rw [hrr] at h2 h3 h4 hr
    have h5 : r * (((k : ℝ) + 1) * K / 2) ≤ mass K θ i t / (c * r) := by
      have h6 := mul_le_mul_of_nonneg_left hK (show 0 ≤ (k : ℝ) + 1 by linarith)
      have h7 : 0 ≤ r * (((k : ℝ) + 1) * K / 2 - (k + 1) - 1) :=
        mul_nonneg hr.le (by linarith)
      linarith
    rw [le_div_iff₀ (mul_pos hc hr)] at h5
    have h6 : ((k : ℝ) + 1) * (l * c * K / 2) ≤ ex l K θ i t := by
      rw [ex, hrr, le_div_iff₀ (by positivity)]
      have h7 := mul_le_mul_of_nonneg_left h5 hl.le
      linarith
    have h7 : pot K θ i t ≤ (k : ℝ) + 1 + 1 := by
      rw [pot, hrr, div_le_iff₀ hr]
      linarith
    have h8 := numbers_step (by linarith) hA (exp_le_exp.2 h6) (exp_le_exp.2 (neg_le_neg h7))
    have h9 : up (ex l K θ) n (i + (k + 1) + 1) t * (exp (ex l K θ (i + (k + 1)) t) - 1) ≤
        up (ex l K θ) n (i + 1) t := by
      have h10 := up_eq (e := ex l K θ) hj t
      have h11 := up_anti (n := n) he (show i + 1 ≤ i + (k + 1) by omega) t
      have h12 := up_pos (e := ex l K θ) (n := n) (i + (k + 1) + 1) t
      linarith
    have h10 : K⁻¹ ^ (2 * (i + (k + 1) - i)) * (K ^ 2) ^ (k + 1) = 1 := by
      rw [Nat.add_sub_cancel_left, pow_mul, inv_pow, ← mul_pow, inv_mul_cancel₀ (by positivity),
        one_pow]
    have h11 : (0 : ℝ) ≤ K⁻¹ ^ (2 * (i + (k + 1) - i)) := by positivity
    have h12 := mul_le_mul_of_nonneg_left h8 h11
    rw [h10] at h12
    have h13 := mul_le_mul_of_nonneg_left h12 (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    rw [part]
    linarith

end Pointwise

section Moments

variable {K θ c l : ℝ} {n : ℕ}

theorem part_nil_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 4 ≤ K) (hl : 0 < l) (hl1 : l ≤ 1 / 4)
    (i : ℕ) (hi : i < n) :
    part (ex l K θ) (pot K θ) n i .nil ≤ 4 * l / (K ^ (i + 1)) ^ 2 := by
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have hq : ∀ j : ℕ, (0 : ℝ) ≤ K⁻¹ ^ j := fun j => pow_nonneg hq0 j
  have hq' : ∀ j : ℕ, K⁻¹ ^ j ≤ 1 := fun j => pow_le_one₀ hq0 (by linarith)
  have he : ∀ j, ex l K θ j .nil = l * (K⁻¹ ^ (j + 1) * K⁻¹ ^ (j + 1)) := by
    intro j
    rw [ex, mass_nil, inv_pow]
    generalize K ^ (j + 1) = r
    ring
  have hU : up (ex l K θ) n (i + 1) .nil ≤ 2 := by
    have h2 : ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil ≤ 1 / 2 := by
      have h3 : ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil ≤ ∑ j ∈ Ico (i + 1) n, l * K⁻¹ ^ (j + 1) := by
        refine sum_le_sum fun j _ => ?_
        rw [he]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hq _) (hq' _)) hl.le
      rw [← mul_sum] at h3
      have h4 := mul_le_mul hl1 ((sum_Ico_geom_le hq0 hq1 (Nat.succ_le_of_lt hi)).trans
        (mul_le_mul_of_nonneg_left (hq' (i + 1 + 1)) two_pos.le))
        (sum_nonneg fun j _ => hq (j + 1)) (by norm_num)
      linarith
    have h6 : 0 ≤ ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil := sum_nonneg fun j _ => ex_nonneg hl.le j _
    have h5 := (le_abs_self _).trans (abs_exp_sub_one_le
      (x := ∑ j ∈ Ico (i + 1) n, ex l K θ j .nil) (by rw [abs_of_nonneg h6]; linarith))
    rw [abs_of_nonneg h6] at h5
    rw [up]
    linarith
  have h2 : 0 ≤ ex l K θ i .nil := ex_nonneg hl.le i _
  have h3 : ex l K θ i .nil ≤ 1 := by
    have h4 := mul_le_mul hl1 (mul_le_one₀ (hq' (i + 1)) (hq _) (hq' (i + 1)))
      (mul_nonneg (hq _) (hq _)) (by norm_num)
    rw [he]
    linarith
  have h5 := (le_abs_self _).trans (abs_exp_sub_one_le (x := ex l K θ i .nil)
    (by rw [abs_of_nonneg h2]; exact h3))
  rw [abs_of_nonneg h2] at h5
  have h6 : 0 ≤ exp (ex l K θ i .nil) - 1 := sub_nonneg.2 (one_le_exp h2)
  have h7 : exp (-(pot K θ i .nil)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (psi_nonneg h0 h1 i _) (pow_pos hK0 _).le))
  have h9 : 4 * l / (K ^ (i + 1)) ^ 2 = 2 * (2 * ex l K θ i .nil) := by
    rw [ex, mass_nil]
    ring
  rw [h9, part]
  exact (mul_le_of_le_one_right (mul_nonneg (up_pos _ _).le h6) h7).trans
    (mul_le_mul hU h5 h6 two_pos.le)

/-- **The exponential moments of all scales.** -/
theorem moments (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 12 ≤ K) (hc : 0 < c) (hl : 0 < l)
    (hl1 : l ≤ 1 / 64) (hA : exp 3 * K ^ 2 ≤ exp (l * c * K / 2))
    (hlow : ∀ i, i + 1 < n → c * K ^ (i + 1) ≤ nor K θ i)
    (hdec : ∀ i < n, av (fun t => exp (-(pot K θ i t))) ≤
      ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2)) {h : ℕ} (hh : h ≤ n) :
    av (fun t => up (ex l K θ) n h t - 1) ≤ ENNReal.ofReal (192 * l * K⁻¹ ^ (h + 1)) := by
  have hK0 : 0 < K := by linarith
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 / 12 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hK
  have hq : ∀ j : ℕ, (0 : ℝ) ≤ K⁻¹ ^ j := fun j => pow_nonneg hq0 j
  have hq' : ∀ j : ℕ, K⁻¹ ^ j ≤ 1 := fun j => pow_le_one₀ hq0 (by linarith)
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hd : ∀ i a b, 0 ≤ drop (psi K θ i) a b / K ^ (i + 1) := fun i a b =>
    div_nonneg (drop_psi_nonneg hK0 h0 h1 i a b) (pow_pos hK0 _).le
  have hβ : ∀ i j : ℕ, (0 : ℝ) ≤ 3 * K⁻¹ ^ (2 * (j - i)) := fun i j =>
    mul_nonneg (by norm_num) (hq _)
  have hY : ∀ i : ℕ, 0 ≤ 16 * l * K⁻¹ ^ (i + 1) := fun i =>
    mul_nonneg (mul_nonneg (by norm_num) hl.le) (hq _)
  have hpt : ∀ j < n, ∀ t, up (ex l K θ) n (j + 1) t * (exp (ex l K θ j t) - 1) ≤
      ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * part (ex l K θ) (pot K θ) n i t :=
    fun j hj t => up_mul_le h0 h1 (by linarith) hc hl hA hlow hj t
  have hZ : ∀ h, h ≤ n → ∑ j ∈ Ico h n, ∑ i ∈ range (j + 1),
      3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) ≤ 192 * l * K⁻¹ ^ (h + 1) := by
    intro h hh
    have h2 : ∀ j ∈ Ico h n, ∑ i ∈ range (j + 1),
        3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) ≤ 96 * l * K⁻¹ ^ (j + 1) := by
      intro j _
      have e : ∑ i ∈ range (j + 1), 3 * K⁻¹ ^ (2 * (j - i)) * (16 * l * K⁻¹ ^ (i + 1)) =
          48 * l * ∑ i ∈ range (j + 1), K⁻¹ ^ (2 * (j - i)) * K⁻¹ ^ (i + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [e]
      have h3 := mul_le_mul_of_nonneg_left (sum_geom_le hq0 (by linarith) j)
        (show 0 ≤ 48 * l by linarith)
      linarith
    refine (sum_le_sum h2).trans ?_
    rw [← mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (sum_Ico_geom_le hq0 (by linarith) hh)
      (show 0 ≤ 96 * l by linarith)
    linarith
  have hpart : ∀ L, ∀ i < n, avTo L (part (ex l K θ) (pot K θ) n i) ≤
      ENNReal.ofReal (16 * l * K⁻¹ ^ (i + 1)) := by
    refine fun L => avTo_part_le (ε := fun i => K⁻¹ ^ (i + 1) / 4)
      (Y := fun i => 16 * l * K⁻¹ ^ (i + 1)) (Z := fun h => 192 * l * K⁻¹ ^ (h + 1))
      (β := fun i j => 3 * K⁻¹ ^ (2 * (j - i)))
      (d := fun i a b => drop (psi K θ i) a b / K ^ (i + 1)) he hd (ex_node l) pot_node
      (fun i t => div_nonneg (psi_nonneg h0 h1 i t) (pow_pos hK0 _).le) hβ hY hpt hZ
      (fun h => mul_nonneg (mul_nonneg (by norm_num) hl.le) (hq _)) (fun i _ => ?_)
      (fun i hi => ?_) (fun i _ => ?_) (fun i _ => ?_) (fun i hi => ?_) L
    · change 2 * (K⁻¹ ^ (i + 1) / 4) ≤ 1
      linarith [hq' (i + 1)]
    · change av (fun t => exp (-(pot K θ i t))) ≤ ENNReal.ofReal (1 - 2 * (K⁻¹ ^ (i + 1) / 4))
      rw [show 1 - 2 * (K⁻¹ ^ (i + 1) / 4) = 1 - K⁻¹ ^ (i + 1) / 2 by ring]
      exact hdec i hi
    · change 192 * l * K⁻¹ ^ (i + 1 + 1) ≤ K⁻¹ ^ (i + 1) / 4
      have h2 : 192 * l * K⁻¹ ≤ 1 / 4 := by
        have h3 := mul_le_mul hl1 hq1 hq0 (by norm_num)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (hq (i + 1))
      rw [pow_succ K⁻¹ (i + 1)]
      linarith
    · change 16 * l * K⁻¹ ^ (i + 1) ≤ K⁻¹ ^ (i + 1) / 4
      have h3 := mul_le_mul_of_nonneg_right hl1 (hq (i + 1))
      linarith
    · change part (ex l K θ) (pot K θ) n i .nil ≤ K⁻¹ ^ (i + 1) / 4 * (16 * l * K⁻¹ ^ (i + 1))
      refine (part_nil_le h0 h1 (by linarith) hl (by linarith) i hi).trans (le_of_eq ?_)
      rw [inv_pow]
      generalize K ^ (i + 1) = r
      ring
  exact av_le_of_avTo fun L => avTo_up_sub_one_le (β := fun i j => 3 * K⁻¹ ^ (2 * (j - i)))
    (Y := fun i => 16 * l * K⁻¹ ^ (i + 1)) (Z := fun h => 192 * l * K⁻¹ ^ (h + 1))
    he hβ hY hpt hZ (hpart L) hh

end Moments

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Mean values on all scales

For large `K` the functions `psi K θ k` have the mean value 1 and second moments of the order
`K ^ k`, and the mean number of leaves counted at the scale `K ^ (k + 1)` is at least
`K ^ (k + 1) / 10`. These statements are proved together, by induction on `k` (`level`): the
exponential moments up to the scale `k` need the lower bounds for the scales before it, and they give
the second moment, which in turn gives the lower bound for the scale `k`.

The numbers of leaves are counted through the sums `lsum` of `exp (-a * path / R)` over all leaves,
whose mean values satisfy a linear equation (`av_lsum`).
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree ENNReal

section Tools

theorem exp_neg_add_le {x : ℝ} (hx : 0 ≤ x) : exp (-x) + x ≤ 1 + x ^ 2 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg hx) (exp_pos (-x)).le
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 : 0 < 1 + x + x ^ 2 / 2 := by positivity
  have h4 : 1 ≤ (1 + x ^ 2 / 2 - x) * (1 + x + x ^ 2 / 2) := by
    have e : (1 + x ^ 2 / 2 - x) * (1 + x + x ^ 2 / 2) = 1 + (x ^ 2) ^ 2 / 4 := by ring
    rw [e]
    linarith [sq_nonneg (x ^ 2)]
  rw [h2] at h1
  linarith [le_of_mul_le_mul_right (h1.trans h4) h3]

theorem sq_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * (exp x - 1) := by
  linarith [quadratic_le_exp_of_nonneg hx]

theorem sq_mix_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (a b : ℝ) :
    ((1 - θ) * a + θ * b) ^ 2 ≤ (1 - θ) * a ^ 2 + θ * b ^ 2 := by
  have h2 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (a - b))
  have e : (1 - θ) * a ^ 2 + θ * b ^ 2 - ((1 - θ) * a + θ * b) ^ 2 =
      θ * (1 - θ) * (a - b) ^ 2 := by ring
  linarith

theorem exp_neg_three_le : exp (-3) ≤ 1 / 16 := by
  have h1 : exp 3 = exp 1 ^ 3 := by
    rw [← exp_nat_mul]
    norm_num
  have h2 : (16 : ℝ) ≤ exp 3 := by
    rw [h1]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3)
    norm_num
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

theorem path_nonneg {ψ : BinaryTree Unit → ℝ} (hψ : ∀ t, 0 ≤ ψ t) (t : BinaryTree Unit) :
    ∀ h, 0 ≤ path ψ t h := by
  induction t using BinaryTree.unitRecOn with
  | base => intro h; exact (path_nil ψ h).ge
  | ind x y ihx ihy =>
    intro h
    by_cases hh : h ≤ x.numNodes
    · rw [path_left ψ x y hh]
      exact add_nonneg (hψ y) (ihx h)
    · obtain ⟨k, rfl⟩ : ∃ k, h = x.numNodes + 1 + k := ⟨h - (x.numNodes + 1), by omega⟩
      rw [path_right]
      exact add_nonneg (hψ x) (ihy k)

end Tools

section LeafSums

variable (a R : ℝ) (ψ : BinaryTree Unit → ℝ)

/-- The sum of `exp (-a * path / R)` over the leaves. -/
noncomputable def lsum (t : BinaryTree Unit) : ℝ :=
  ∑ h ∈ range (t.numNodes + 1), exp (-(a * path ψ t h / R))

theorem lsum_nonneg (t : BinaryTree Unit) : 0 ≤ lsum a R ψ t :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem lsum_nil : lsum a R ψ .nil = 1 := by
  rw [lsum, show (BinaryTree.nil : BinaryTree Unit).numNodes = 0 from rfl, zero_add, sum_range_one,
    path_nil, mul_zero, zero_div, neg_zero, exp_zero]

theorem lsum_node (x y : BinaryTree Unit) :
    lsum a R ψ (x △ y) =
      lsum a R ψ x * exp (-(a * ψ y / R)) + exp (-(a * ψ x / R)) * lsum a R ψ y := by
  rw [lsum, lsum, lsum, sum_leaves, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun h hh => ?_
    rw [mem_range] at hh
    rw [path_left ψ x y (h := h) (by omega), ← exp_add]
    congr 1
    ring
  · refine sum_congr rfl fun h _ => ?_
    rw [path_right, ← exp_add]
    congr 1
    ring

/-- **The equation for the mean value of a leaf sum.** -/
theorem av_lsum : av (lsum a R ψ) =
    2⁻¹ + av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ) := by
  have h3 : ∀ x y : BinaryTree Unit, ENNReal.ofReal (lsum a R ψ (x △ y)) =
      ENNReal.ofReal (lsum a R ψ x) * ENNReal.ofReal (exp (-(a * ψ y / R))) +
        ENNReal.ofReal (exp (-(a * ψ x / R))) * ENNReal.ofReal (lsum a R ψ y) := by
    intro x y
    rw [lsum_node, ENNReal.ofReal_add (mul_nonneg (lsum_nonneg a R ψ x) (exp_pos _).le)
      (mul_nonneg (exp_pos _).le (lsum_nonneg a R ψ y)), ENNReal.ofReal_mul (lsum_nonneg a R ψ x),
      ENNReal.ofReal_mul (exp_pos _).le]
  have h4 : (mean fun x => mean fun y => ENNReal.ofReal (lsum a R ψ (x △ y))) =
      av (lsum a R ψ) * av (fun t => exp (-(a * ψ t / R))) +
        av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ) := by
    rw [mean_congr fun x => (mean_congr (h3 x)).trans (mean_add _ _), mean_add, mean_prod,
      mean_prod]
    rfl
  calc av (lsum a R ψ) = 2⁻¹ * ENNReal.ofReal (lsum a R ψ .nil) +
        2⁻¹ * mean fun x => mean fun y => ENNReal.ofReal (lsum a R ψ (x △ y)) := mean_eq _
    _ = 2⁻¹ + (2⁻¹ + 2⁻¹) * (av (fun t => exp (-(a * ψ t / R))) * av (lsum a R ψ)) := by
        rw [h4, lsum_nil, ENNReal.ofReal_one, mul_one]
        ring
    _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]

variable {R ψ}

/-- The upper bound for the leaf sum with `a = 1`. -/
theorem av_lsum_one_le (hR : 1 ≤ R)
    (hdec : av (fun t => exp (-(ψ t / R))) ≤ ENNReal.ofReal (1 - R⁻¹ / 2)) :
    av (lsum 1 R ψ) ≤ ENNReal.ofReal R := by
  have hR0 : 0 < R := by linarith
  have hi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR0.ne'
  have hi1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  refine av_le_of_avTo fun L => ?_
  induction L with
  | zero =>
    refine avTo_zero_le ?_
    rw [lsum_nil]
    linarith
  | succ L ih =>
    refine avTo_succ_le_linear (u := fun t => exp (-(1 * ψ t / R))) (v := 1 - R⁻¹ / 2)
      (lsum_nonneg 1 R ψ) (fun _ => (exp_pos _).le) (by linarith) hR0.le
      (fun x y => (lsum_node 1 R ψ x y).le) ?_ ?_ ih
    · simp only [one_mul]
      exact (avTo_le_av L _).trans hdec
    · rw [lsum_nil]
      linarith

/-- The lower bound for the leaf sum with `a = 2`. -/
theorem le_av_lsum_two (hR : 1 ≤ R) (hψ : ∀ t, 0 ≤ ψ t) (hone : av ψ = 1) :
    ENNReal.ofReal (R / 4) ≤ av (lsum 2 R ψ) := by
  have hR0 : 0 < R := by linarith
  have hx : 0 ≤ 2 / R := by positivity
  have h1 : 1 ≤ av (fun t => exp (-(2 * ψ t / R))) + ENNReal.ofReal (2 / R) := by
    calc (1 : ℝ≥0∞) = av (fun _ => 1) := by rw [av_const, ENNReal.ofReal_one]
      _ ≤ av (fun t => exp (-(2 * ψ t / R)) + 2 / R * ψ t) := av_mono fun t => by
          have h2 := add_one_le_exp (-(2 * ψ t / R))
          have h3 : 2 / R * ψ t = 2 * ψ t / R := by ring
          rw [h3]
          linarith
      _ = _ := by
          rw [av_add (fun _ => (exp_pos _).le) (fun t => mul_nonneg hx (hψ t)), av_const_mul hx,
            hone, mul_one]
  have h2 := av_lsum 2 R ψ
  generalize av (lsum 2 R ψ) = p at h2 ⊢
  generalize av (fun t => exp (-(2 * ψ t / R))) = Q at h1 h2
  by_cases hp : p = ⊤
  · rw [hp]
    exact le_top
  · have h3 : p + 2⁻¹ ≤ p + ENNReal.ofReal (2 / R) * p := by
      calc p + 2⁻¹ = 1 * p + 2⁻¹ := by rw [one_mul]
        _ ≤ (Q + ENNReal.ofReal (2 / R)) * p + 2⁻¹ := add_le_add (mul_le_mul' h1 le_rfl) le_rfl
        _ = (2⁻¹ + Q * p) + ENNReal.ofReal (2 / R) * p := by ring
        _ = p + ENNReal.ofReal (2 / R) * p := by rw [← h2]
    have h4 := (ENNReal.add_le_add_iff_left hp).1 h3
    rw [← ENNReal.ofReal_toReal hp, inv_two_eq, ← ENNReal.ofReal_mul hx,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx ENNReal.toReal_nonneg)] at h4
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have h5 := mul_le_mul_of_nonneg_right h4 hR0.le
    have h6 : 2 / R * p.toReal * R = 2 * p.toReal * (R / R) := by ring
    rw [h6, div_self hR0.ne'] at h5
    linarith

/-- The counted leaves and the leaf sums, at every tree. -/
theorem lsum_two_le (hR : 0 < R) (hψ : ∀ t, 0 ≤ ψ t) (t : BinaryTree Unit) :
    exp (-(2 * (ψ .nil / R))) * lsum 2 R ψ t ≤ count R ψ t + exp (-3) * lsum 1 R ψ t := by
  rw [lsum, lsum, count, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  have h1 := path_nonneg hψ t h
  have h2 : 0 ≤ (path ψ t h + ψ .nil) / R := div_nonneg (add_nonneg h1 (hψ _)) hR.le
  have h3 : kern ((path ψ t h + ψ .nil) / R) ≤ kern (height ψ t h / R) := by
    refine kern_anti (div_le_div_of_nonneg_right ?_ hR.le)
    rw [height]
    linarith [hψ t]
  have h4 := exp_sub_le_kern h2
  have h5 : exp (-(2 * ((path ψ t h + ψ .nil) / R))) =
      exp (-(2 * (ψ .nil / R))) * exp (-(2 * path ψ t h / R)) := by
    rw [← exp_add]
    congr 1
    ring
  have h6 : exp (-((path ψ t h + ψ .nil) / R)) ≤ exp (-(1 * path ψ t h / R)) := by
    refine exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hR.le))
    linarith [hψ .nil]
  have h7 := mul_le_mul_of_nonneg_left h6 (exp_pos (-3)).le
  rw [← h5]
  linarith

/-- **The mean number of counted leaves is at least `R / 10`.** -/
theorem le_avCount (hR : 20 ≤ R) (hψ : ∀ t, 0 ≤ ψ t) (hone : av ψ = 1) (hnil : ψ .nil ≤ 1)
    (hdec : av (fun t => exp (-(ψ t / R))) ≤ ENNReal.ofReal (1 - R⁻¹ / 2))
    (hfin : av (count R ψ) ≠ ⊤) : 1 / 10 * R ≤ avCount R ψ := by
  have hR0 : 0 < R := by linarith
  have h0 : 0 ≤ avCount R ψ := ENNReal.toReal_nonneg
  have h1 : ENNReal.ofReal (exp (-(2 * (ψ .nil / R))) * (R / 4)) ≤
      ENNReal.ofReal (avCount R ψ + exp (-3) * R) := by
    calc ENNReal.ofReal (exp (-(2 * (ψ .nil / R))) * (R / 4))
        ≤ ENNReal.ofReal (exp (-(2 * (ψ .nil / R)))) * av (lsum 2 R ψ) := by
          rw [ENNReal.ofReal_mul (exp_pos _).le]
          exact mul_le_mul' le_rfl (le_av_lsum_two (by linarith) hψ hone)
      _ = av (fun t => exp (-(2 * (ψ .nil / R))) * lsum 2 R ψ t) :=
          (av_const_mul (exp_pos _).le _).symm
      _ ≤ av (fun t => count R ψ t + exp (-3) * lsum 1 R ψ t) := av_mono (lsum_two_le hR0 hψ)
      _ = av (count R ψ) + ENNReal.ofReal (exp (-3)) * av (lsum 1 R ψ) := by
          rw [av_add (count_nonneg R ψ)
            (fun t => mul_nonneg (exp_pos _).le (lsum_nonneg 1 R ψ t)),
            av_const_mul (exp_pos _).le]
      _ ≤ ENNReal.ofReal (avCount R ψ) + ENNReal.ofReal (exp (-3)) * ENNReal.ofReal R :=
          add_le_add (ENNReal.ofReal_toReal hfin).ge
            (mul_le_mul' le_rfl (av_lsum_one_le (by linarith) hdec))
      _ = ENNReal.ofReal (avCount R ψ + exp (-3) * R) := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le,
            ← ENNReal.ofReal_add h0 (mul_nonneg (exp_pos _).le hR0.le)]
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 (mul_nonneg (exp_pos _).le hR0.le))] at h1
  have h2 : ψ .nil / R ≤ 1 / 20 := by
    rw [div_le_iff₀ hR0]
    linarith
  have h3 : 9 / 10 ≤ exp (-(2 * (ψ .nil / R))) := by
    linarith [add_one_le_exp (-(2 * (ψ .nil / R)))]
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ R / 4 by linarith)
  have h5 := mul_le_mul_of_nonneg_right exp_neg_three_le hR0.le
  linarith

end LeafSums

section MassMoments

variable {K θ l : ℝ} {n : ℕ}

/-- **The first two moments of a mass,** with the exponential functions of all later scales. -/
theorem up_mass_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hK : 12 ≤ K) (hl : 0 < l) (hl1 : l ≤ 1 / 64)
    (hA : exp 3 * K ^ 2 ≤ exp (l * (1 / 10) * K / 2))
    (hlow : ∀ i, i + 1 < n → 1 / 10 * K ^ (i + 1) ≤ nor K θ i)
    (hdec : ∀ i < n, av (fun t => exp (-(pot K θ i t))) ≤
      ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2)) {i : ℕ} (hi : i < n) :
    av (fun t => up (ex l K θ) n (i + 1) t * mass K θ i t) ≤
        ENNReal.ofReal (192 * K ^ (i + 1)) ∧
      av (fun t => up (ex l K θ) n (i + 1) t * mass K θ i t ^ 2) ≤
        ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) := by
  have hm := moments h0 h1 hK (by norm_num) hl hl1 hA hlow hdec hi.le
  have he : ∀ i t, 0 ≤ ex l K θ i t := ex_nonneg hl.le
  have hr : 0 < K ^ (i + 1) := pow_pos (by linarith) _
  have key : ∀ t, up (ex l K θ) n (i + 1) t * (exp (ex l K θ i t) - 1) ≤
      up (ex l K θ) n i t - 1 := by
    intro t
    have h2 := one_le_up (n := n) he (i + 1) t
    rw [up_eq hi t]
    linarith
  rw [inv_pow] at hm
  have hmass : ∀ t, mass K θ i t = (K ^ (i + 1)) ^ 2 / l * ex l K θ i t := by
    intro t
    have e : (K ^ (i + 1)) ^ 2 / l * ex l K θ i t =
        (K ^ (i + 1)) ^ 2 / (K ^ (i + 1)) ^ 2 * (l / l) * mass K θ i t := by
      rw [ex]
      ring
    rw [e, div_self (pow_ne_zero 2 hr.ne'), div_self hl.ne', one_mul, one_mul]
  generalize K ^ (i + 1) = r at hr hm hmass ⊢
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  have hll : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
  constructor
  · have e : r ^ 2 / l * (192 * l * r⁻¹) = 192 * r := by
      linear_combination 192 * r * hll + 192 * r * l * l⁻¹ * hrr
    rw [← e]
    refine av_le_mul (div_nonneg (sq_nonneg r) hl.le) (fun t => ?_) hm
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (ex l K θ i t))
      (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    have h3 : up (ex l K θ) n (i + 1) t * ex l K θ i t ≤ up (ex l K θ) n i t - 1 := by
      linarith [key t]
    have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (sq_nonneg r) hl.le)
    rw [hmass t]
    linarith
  · have e : 2 * (r ^ 2 / l) ^ 2 * (192 * l * r⁻¹) = 384 / l * r ^ 3 := by
      linear_combination 384 * r ^ 3 * l⁻¹ * hll + 384 * r ^ 3 * l⁻¹ * (l * l⁻¹) * hrr
    rw [← e]
    refine av_le_mul (by positivity) (fun t => ?_) hm
    have h2 := mul_le_mul_of_nonneg_left (sq_le_exp (he i t))
      (up_pos (e := ex l K θ) (n := n) (i + 1) t).le
    have h3 : up (ex l K θ) n (i + 1) t * ex l K θ i t ^ 2 ≤ 2 * (up (ex l K θ) n i t - 1) := by
      linarith [key t]
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (r ^ 2 / l))
    rw [hmass t]
    linarith

end MassMoments

section Level

/-- The conditions on the constants. -/
structure Params (K θ l : ℝ) : Prop where
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  l_pos : 0 < l
  l_le : l ≤ 1 / 64
  K_ge : 38400 / l ≤ K
  exp_le : exp 3 * K ^ 2 ≤ exp (l * (1 / 10) * K / 2)

/-- What is known about the scale `k`. -/
structure Level (K θ l : ℝ) (k : ℕ) : Prop where
  one : av (psi K θ k) = 1
  sq : av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k)
  nil : psi K θ k .nil ≤ 1
  decay : av (fun t => exp (-(pot K θ k t))) ≤ ENNReal.ofReal (1 - K⁻¹ ^ (k + 1) / 2)
  fin : av (count (K ^ (k + 1)) (psi K θ k)) ≠ ⊤
  lower : 1 / 10 * K ^ (k + 1) ≤ nor K θ k

variable {K θ l : ℝ}

theorem Params.K_large (hp : Params K θ l) : 38400 ≤ K := by
  refine le_trans ?_ hp.K_ge
  rw [le_div_iff₀ hp.l_pos]
  linarith [hp.l_le]

theorem Params.r_large (hp : Params K θ l) (k : ℕ) : 38400 ≤ K ^ (k + 1) := by
  have h1 := hp.K_large
  have h2 : 1 ≤ K ^ k := one_le_pow₀ (by linarith)
  rw [pow_succ]
  have h3 := mul_le_mul h2 h1 (by norm_num) (zero_le_one.trans h2)
  linarith

/-- The mean value stays 1. -/
theorem one_step (hp : Params K θ l) {i : ℕ} (h : Level K θ l i) : av (psi K θ (i + 1)) = 1 := by
  have hN : 0 < nor K θ i := lt_of_lt_of_le (by linarith [hp.r_large i]) h.lower
  have hf : av (count (K ^ (i + 1)) (psi K θ i)) = ENNReal.ofReal (nor K θ i) :=
    (ENNReal.ofReal_toReal h.fin).symm
  have h1 : 0 ≤ θ / nor K θ i := div_nonneg hp.θ_nonneg hN.le
  have h2 : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  calc av (psi K θ (i + 1)) =
        av (fun t => (1 - θ) * psi K θ i t +
          θ / nor K θ i * count (K ^ (i + 1)) (psi K θ i) t) := rfl
    _ = ENNReal.ofReal (1 - θ) * av (psi K θ i) +
          ENNReal.ofReal (θ / nor K θ i) * av (count (K ^ (i + 1)) (psi K θ i)) := by
        rw [av_add (fun t => mul_nonneg h2 (psi_nonneg hp.θ_nonneg hp.θ_le i t))
          (fun t => mul_nonneg h1 (count_nonneg _ _ t)), av_const_mul h2, av_const_mul h1]
    _ = 1 := by
        rw [h.one, hf, mul_one, ← ENNReal.ofReal_mul h1, div_mul_cancel₀ θ hN.ne',
          ← ENNReal.ofReal_add h2 hp.θ_nonneg, sub_add_cancel, ENNReal.ofReal_one]

/-- The second moment on the next scale. -/
theorem sq_step (hp : Params K θ l) {i : ℕ} (h : ∀ j ≤ i, Level K θ l j) :
    av (fun t => psi K θ (i + 1) t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ (i + 1)) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have h2 : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  have hr : 0 < K ^ (i + 1) := by linarith [hp.r_large i]
  have hc : 0 < 1 / 10 * K ^ (i + 1) := by linarith
  have hN : 0 < nor K θ i := hc.trans_le (h i le_rfl).lower
  have hm : av (fun t => mass K θ i t ^ 2) ≤ ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) := by
    have h3 := (up_mass_le (n := i + 1) hp.θ_nonneg hp.θ_le (by linarith) hl hp.l_le hp.exp_le
      (fun j hj => (h j (by omega)).lower) (fun j hj => (h j (by omega)).decay)
      (Nat.lt_succ_self i)).2
    refine le_trans (le_of_eq (av_congr fun t => ?_)) h3
    rw [up_top, one_mul]
  have hpt : ∀ t, psi K θ (i + 1) t ^ 2 ≤ (1 - θ) * psi K θ i t ^ 2 +
      θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2 := by
    intro t
    have h3 := sq_mix_le hp.θ_nonneg hp.θ_le (psi K θ i t)
      (count (K ^ (i + 1)) (psi K θ i) t / nor K θ i)
    have h4 : count (K ^ (i + 1)) (psi K θ i) t / nor K θ i ≤
        mass K θ i t / (1 / 10 * K ^ (i + 1)) :=
      (div_le_div_of_nonneg_right (count_le_gain _ _ t) hN.le).trans
        (div_le_div_of_nonneg_left (mass_pos i t).le hc (h i le_rfl).lower)
    have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (count_nonneg (K ^ (i + 1)) (psi K θ i) t) hN.le) h4 2) hp.θ_nonneg
    have e1 : psi K θ (i + 1) t = (1 - θ) * psi K θ i t +
        θ * (count (K ^ (i + 1)) (psi K θ i) t / nor K θ i) := by
      rw [psi_succ, next]
      ring
    have e2 : θ * (mass K θ i t / (1 / 10 * K ^ (i + 1))) ^ 2 =
        θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2 := by ring
    rw [e1]
    rw [e2] at h5
    linarith
  have h6 : 0 ≤ θ * (100 / (K ^ (i + 1)) ^ 2) := mul_nonneg hp.θ_nonneg (by positivity)
  have h7 : 0 ≤ 38400 / l * K ^ i := by positivity
  have h8 : 0 ≤ 384 / l * (K ^ (i + 1)) ^ 3 := by positivity
  calc av (fun t => psi K θ (i + 1) t ^ 2)
      ≤ av (fun t => (1 - θ) * psi K θ i t ^ 2 +
          θ * (100 / (K ^ (i + 1)) ^ 2) * mass K θ i t ^ 2) := av_mono hpt
    _ = ENNReal.ofReal (1 - θ) * av (fun t => psi K θ i t ^ 2) +
          ENNReal.ofReal (θ * (100 / (K ^ (i + 1)) ^ 2)) * av (fun t => mass K θ i t ^ 2) := by
        rw [av_add (fun t => mul_nonneg h2 (sq_nonneg _)) (fun t => mul_nonneg h6 (sq_nonneg _)),
          av_const_mul h2, av_const_mul h6]
    _ ≤ ENNReal.ofReal (1 - θ) * ENNReal.ofReal (38400 / l * K ^ i) +
          ENNReal.ofReal (θ * (100 / (K ^ (i + 1)) ^ 2)) *
            ENNReal.ofReal (384 / l * (K ^ (i + 1)) ^ 3) :=
        add_le_add (mul_le_mul' le_rfl (h i le_rfl).sq) (mul_le_mul' le_rfl hm)
    _ = ENNReal.ofReal ((1 - θ) * (38400 / l * K ^ i) +
          θ * (100 / (K ^ (i + 1)) ^ 2) * (384 / l * (K ^ (i + 1)) ^ 3)) := by
        rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h6,
          ← ENNReal.ofReal_add (mul_nonneg h2 h7) (mul_nonneg h6 h8)]
    _ ≤ ENNReal.ofReal (38400 / l * K ^ (i + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : θ * (100 / (K ^ (i + 1)) ^ 2) * (384 / l * (K ^ (i + 1)) ^ 3) =
            θ * (38400 / l * K ^ (i + 1)) * ((K ^ (i + 1)) ^ 2 / (K ^ (i + 1)) ^ 2) := by ring
        rw [e, div_self (pow_ne_zero 2 hr.ne'), mul_one]
        have h9 : K ^ i ≤ K ^ (i + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ i)
        have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9
          (show 0 ≤ 38400 / l by positivity)) h2
        linarith

theorem nil_step (hp : Params K θ l) {i : ℕ} (h : Level K θ l i) : psi K θ (i + 1) .nil ≤ 1 := by
  have hN : 1 ≤ nor K θ i := le_trans (by linarith [hp.r_large i]) h.lower
  have h1 : count (K ^ (i + 1)) (psi K θ i) .nil ≤ 1 :=
    (count_le_gain _ _ _).trans (gain_nil _ _).le
  have h2 := mul_le_mul (div_le_self hp.θ_nonneg hN) h1 (count_nonneg _ _ _) hp.θ_nonneg
  have h3 := mul_le_mul_of_nonneg_left h.nil (sub_nonneg.2 hp.θ_le)
  rw [psi_succ, next]
  linarith

/-- The mean value 1 and the second moment give the decay. -/
theorem decay_of (hp : Params K θ l) {k : ℕ} (hone : av (psi K θ k) = 1)
    (hsq : av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k)) :
    av (fun t => exp (-(pot K θ k t))) ≤ ENNReal.ofReal (1 - K⁻¹ ^ (k + 1) / 2) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have hψ := psi_nonneg (K := K) hp.θ_nonneg hp.θ_le k
  obtain ⟨q, hq⟩ : ∃ q, K⁻¹ ^ (k + 1) = q := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [← hq]
    positivity
  have hpot : ∀ t, pot K θ k t = q * psi K θ k t := by
    intro t
    rw [pot, ← hq, inv_pow]
    ring
  have hC : 0 ≤ 38400 / l * K ^ k := by positivity
  have h1 : av (fun t => exp (-(pot K θ k t))) + ENNReal.ofReal q ≤
      ENNReal.ofReal (1 + q ^ 2 / 2 * (38400 / l * K ^ k)) := by
    calc av (fun t => exp (-(pot K θ k t))) + ENNReal.ofReal q
        = av (fun t => exp (-(pot K θ k t)) + q * psi K θ k t) := by
          rw [av_add (fun _ => (exp_pos _).le) (fun t => mul_nonneg hq0 (hψ t)),
            av_const_mul hq0, hone, mul_one]
      _ ≤ av (fun t => 1 + q ^ 2 / 2 * psi K θ k t ^ 2) := av_mono fun t => by
          have h2 := exp_neg_add_le (mul_nonneg hq0 (hψ t))
          rw [hpot t]
          linarith
      _ = 1 + ENNReal.ofReal (q ^ 2 / 2) * av (fun t => psi K θ k t ^ 2) := by
          rw [av_add (fun _ => zero_le_one) (fun t => mul_nonneg (by positivity) (sq_nonneg _)),
            av_const, ENNReal.ofReal_one, av_const_mul (by positivity)]
      _ ≤ 1 + ENNReal.ofReal (q ^ 2 / 2) * ENNReal.ofReal (38400 / l * K ^ k) :=
          add_le_add le_rfl (mul_le_mul' le_rfl hsq)
      _ = ENNReal.ofReal (1 + q ^ 2 / 2 * (38400 / l * K ^ k)) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (by positivity)]
  have h2 : q * (38400 / l * K ^ k) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right hp.K_ge (pow_nonneg hK0.le k)
    have h4 := mul_le_mul_of_nonneg_left h3 hq0
    have h5 : q * (K * K ^ k) = 1 := by
      rw [← hq, inv_pow, ← pow_succ', inv_mul_cancel₀ (pow_ne_zero _ hK0.ne')]
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q / 2 by linarith)
  rw [hq]
  refine (le_ofReal_sub hq0 (by positivity) h1).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

/-- **All scales.** -/
theorem level (hp : Params K θ l) (k : ℕ) : Level K θ l k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hK := hp.K_large
    have hbase : av (psi K θ k) = 1 ∧
        av (fun t => psi K θ k t ^ 2) ≤ ENNReal.ofReal (38400 / l * K ^ k) ∧
          psi K θ k .nil ≤ 1 := by
      rcases k with _ | i
      · refine ⟨?_, ?_, le_of_eq (psi_zero _)⟩
        · rw [av_congr psi_zero, av_const, ENNReal.ofReal_one]
        · have h1 : ∀ t, psi K θ 0 t ^ 2 = 1 := fun t => by rw [psi_zero, one_pow]
          rw [av_congr h1, av_const, pow_zero, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hp.l_pos]
          linarith [hp.l_le]
      · exact ⟨one_step hp (ih i (Nat.lt_succ_self i)),
          sq_step hp fun j hj => ih j (Nat.lt_succ_of_le hj),
          nil_step hp (ih i (Nat.lt_succ_self i))⟩
    obtain ⟨hone, hsq, hnil⟩ := hbase
    have hdec := decay_of hp hone hsq
    have hdec' : ∀ i < k + 1, av (fun t => exp (-(pot K θ i t))) ≤
        ENNReal.ofReal (1 - K⁻¹ ^ (i + 1) / 2) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
      · exact (ih i h1).decay
      · exact hdec
    have hmass := (up_mass_le (n := k + 1) hp.θ_nonneg hp.θ_le (by linarith) hp.l_pos hp.l_le
      hp.exp_le (fun i hi => (ih i (by omega)).lower) hdec' (Nat.lt_succ_self k)).1
    have hfin : av (count (K ^ (k + 1)) (psi K θ k)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (av_mono fun t => ?_) hmass)
      rw [up_top, one_mul]
      exact count_le_gain _ _ t
    refine ⟨hone, hsq, hnil, hdec, hfin, ?_⟩
    refine le_avCount (by linarith [hp.r_large k]) (psi_nonneg hp.θ_nonneg hp.θ_le k) hone hnil ?_
      hfin
    rw [← inv_pow]
    exact hdec

end Level

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# The height of a tree to which many random trees are joined

Random trees are joined to a tree `s` one after the other, each on a random side. `lmean i F` is the
mean value of `F` over the lists of `i` such trees. The height at which `s` hangs then grows: at each
scale the mean value of `exp (-height / R)` decreases exponentially in `i / R` (`decay_list`), even
with weights whose mean value is a little above 1. For the proof the list is cut into two halves. If
all heights over the second half are large on the earlier scales, then the first half alone gives the
bound, by `Far`; otherwise an earlier scale gives it.

`green κ` is the sum over `i` of these mean values with the factors `κ ^ i`. It satisfies an equation
at the first joined tree (`green_eq`) and is bounded by a multiple of the scale (`green_le`).
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree ENNReal

section Lists

/-- The mean value over a random tree and a random side. -/
noncomputable def mix (F : Bool × BinaryTree Unit → ℝ≥0∞) : ℝ≥0∞ :=
  2⁻¹ * ((mean fun u => F (false, u)) + mean fun u => F (true, u))

theorem mix_mono {F G : Bool × BinaryTree Unit → ℝ≥0∞} (h : ∀ p, F p ≤ G p) : mix F ≤ mix G :=
  mul_le_mul' le_rfl (add_le_add (mean_mono fun _ => h _) (mean_mono fun _ => h _))

theorem mix_congr {F G : Bool × BinaryTree Unit → ℝ≥0∞} (h : ∀ p, F p = G p) : mix F = mix G :=
  congrArg mix (funext h)

theorem mix_add (F G : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => F p + G p) = mix F + mix G := by
  rw [mix, mix, mix, mean_add, mean_add]
  ring

theorem mix_mul_left (c : ℝ≥0∞) (F : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => c * F p) = c * mix F := by
  rw [mix, mix, mean_mul_left, mean_mul_left]
  ring

theorem mix_mul_right (c : ℝ≥0∞) (F : Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => F p * c) = mix F * c := by
  rw [mul_comm, ← mix_mul_left]
  exact mix_congr fun p => mul_comm _ _

/-- A function that does not see the side. -/
theorem mix_snd (f : BinaryTree Unit → ℝ≥0∞) : mix (fun p => f p.2) = mean f := by
  change 2⁻¹ * (mean f + mean f) = mean f
  rw [mul_add, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem mix_tsum {ι : Type*} (F : ι → Bool × BinaryTree Unit → ℝ≥0∞) :
    mix (fun p => ∑' i, F i p) = ∑' i, mix (F i) := by
  have h : ∀ i, mix (F i) =
      2⁻¹ * ((mean fun u => F i (false, u)) + mean fun u => F i (true, u)) := fun _ => rfl
  rw [mix, mean_tsum, mean_tsum, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (h i).symm

/-- The mean value over a list of `i` random trees, each with a random side. -/
noncomputable def lmean : ℕ → (List (Bool × BinaryTree Unit) → ℝ≥0∞) → ℝ≥0∞
  | 0, F => F []
  | i + 1, F => mix fun p => lmean i fun l => F (p :: l)

theorem lmean_zero (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) : lmean 0 F = F [] := rfl

theorem lmean_succ (i : ℕ) (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean (i + 1) F = mix fun p => lmean i fun l => F (p :: l) := rfl

/-- Only the lists of length `i` count. -/
theorem lmean_mono (i : ℕ) : ∀ {F G : List (Bool × BinaryTree Unit) → ℝ≥0∞},
    (∀ l, l.length = i → F l ≤ G l) → lmean i F ≤ lmean i G := by
  induction i with
  | zero => intro F G h; exact h [] rfl
  | succ i ih =>
    intro F G h
    exact mix_mono fun p => ih fun l hl => h (p :: l) (by rw [List.length_cons, hl])

theorem lmean_add (i : ℕ) : ∀ F G : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean i (fun l => F l + G l) = lmean i F + lmean i G := by
  induction i with
  | zero => intro F G; rfl
  | succ i ih =>
    intro F G
    rw [lmean_succ, lmean_succ, lmean_succ, ← mix_add]
    exact mix_congr fun p => ih _ _

theorem lmean_mul_left (i : ℕ) (c : ℝ≥0∞) : ∀ F : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean i (fun l => c * F l) = c * lmean i F := by
  induction i with
  | zero => intro F; rfl
  | succ i ih =>
    intro F
    rw [lmean_succ, lmean_succ, ← mix_mul_left]
    exact mix_congr fun p => ih _

theorem lmean_mul_right (i : ℕ) (c : ℝ≥0∞) (F : List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean i (fun l => F l * c) = lmean i F * c := by
  rw [mul_comm, ← lmean_mul_left]
  exact congrArg (lmean i) (funext fun l => mul_comm _ _)

theorem lmean_sum (i : ℕ) (s : Finset ℕ) (F : ℕ → List (Bool × BinaryTree Unit) → ℝ≥0∞) :
    lmean i (fun l => ∑ j ∈ s, F j l) = ∑ j ∈ s, lmean i (F j) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := lmean_mul_left i 0 fun _ => 0
    simp only [zero_mul] at h
    simp only [sum_empty]
    exact h
  | insert j s hj ih =>
    rw [sum_insert hj, ← ih, ← lmean_add]
    exact congrArg (lmean i) (funext fun l => sum_insert hj)

theorem lmean_append (i i' : ℕ) : ∀ F : List (Bool × BinaryTree Unit) → ℝ≥0∞,
    lmean (i + i') F = lmean i fun l => lmean i' fun l' => F (l ++ l') := by
  induction i with
  | zero => intro F; rw [zero_add]; rfl
  | succ i ih =>
    intro F
    rw [show i + 1 + i' = i + i' + 1 by omega, lmean_succ, lmean_succ]
    exact mix_congr fun p => ih _

/-- The product of `f` over the trees of a list. -/
noncomputable def prodL (f : BinaryTree Unit → ℝ) : List (Bool × BinaryTree Unit) → ℝ
  | [] => 1
  | p :: l => f p.2 * prodL f l

theorem prodL_nonneg {f : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t)
    (l : List (Bool × BinaryTree Unit)) : 0 ≤ prodL f l := by
  induction l with
  | nil => exact zero_le_one
  | cons p l ih => exact mul_nonneg (hf p.2) ih

theorem prodL_append (f : BinaryTree Unit → ℝ) (l l' : List (Bool × BinaryTree Unit)) :
    prodL f (l ++ l') = prodL f l * prodL f l' := by
  induction l with
  | nil => rw [List.nil_append, prodL, one_mul]
  | cons p l ih => rw [List.cons_append, prodL, prodL, ih, mul_assoc]

theorem prodL_mul (f g : BinaryTree Unit → ℝ) (l : List (Bool × BinaryTree Unit)) :
    prodL (fun t => f t * g t) l = prodL f l * prodL g l := by
  induction l with
  | nil => rw [prodL, prodL, prodL, one_mul]
  | cons p l ih =>
    rw [prodL, prodL, prodL, ih]
    ring

theorem prodL_exp (ψ : BinaryTree Unit → ℝ) (r : ℝ) (l : List (Bool × BinaryTree Unit)) :
    prodL (fun t => exp (-(ψ t / r))) l = exp (-(total ψ l / r)) := by
  induction l with
  | nil => rw [prodL, total_nil, zero_div, neg_zero, exp_zero]
  | cons p l ih =>
    rw [prodL, ih, total_cons, ← exp_add]
    congr 1
    ring

theorem lmean_prodL {f : BinaryTree Unit → ℝ} (hf : ∀ t, 0 ≤ f t) (i : ℕ) :
    lmean i (fun l => ENNReal.ofReal (prodL f l)) = av f ^ i := by
  induction i with
  | zero => rw [lmean_zero, prodL, ENNReal.ofReal_one, pow_zero]
  | succ i ih =>
    have h : ∀ p : Bool × BinaryTree Unit,
        (lmean i fun l => ENNReal.ofReal (prodL f (p :: l))) =
          ENNReal.ofReal (f p.2) * av f ^ i := by
      intro p
      rw [← ih, ← lmean_mul_left]
      exact congrArg (lmean i) (funext fun l => ENNReal.ofReal_mul (hf p.2))
    rw [lmean_succ, mix_congr h, mix_mul_right, mix_snd fun t => ENNReal.ofReal (f t), pow_succ']
    rfl

end Lists

section Alternative

variable {K θ l : ℝ}

/-- If the place of `s` is high on all earlier scales, then `psi` is at most the sum over the joined
trees. -/
theorem psi_hang_le (hp : Params K θ l) (s : BinaryTree Unit) {L : List (Bool × BinaryTree Unit)}
    (hL : 1 ≤ L.length) (j : ℕ) (h : ∀ i < j, 3 * K ^ (i + 1) ≤ far (psi K θ i) s L) :
    psi K θ j (hang s L) ≤ total (psi K θ j) L := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  induction j with
  | zero =>
    have h1 : total (psi K θ 0) L = L.length := total_one L
    rw [h1, psi_zero]
    exact_mod_cast hL
  | succ j ih =>
    rw [psi_succ]
    exact next_hang_le hp.θ_nonneg hp.θ_le (nor_nonneg j) (pow_pos hK0 _)
      (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) (h j (Nat.lt_succ_self j))
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- **The two cases.** Either the first part of the list gives the bound, or an earlier scale. -/
theorem exp_far_le (hp : Params K θ l) (j : ℕ) (s : BinaryTree Unit)
    (L : List (Bool × BinaryTree Unit)) {L' : List (Bool × BinaryTree Unit)}
    (hL : 1 ≤ L'.length) :
    exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) ≤
      exp (-(total (psi K θ j) L / K ^ (j + 1))) +
        ∑ i ∈ range j, exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hs : ∀ i ∈ range j,
      0 ≤ exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) :=
    fun i _ => (mul_pos (exp_pos _) (exp_pos _)).le
  by_cases h : ∀ i < j, 3 * K ^ (i + 1) ≤ far (psi K θ i) (hang s L) L'
  · have h1 := psi_hang_le hp (hang s L) hL j h
    have h2 : total (psi K θ j) L ≤ far (psi K θ j) s (L ++ L') := by
      rw [far, hang_append, total_append]
      linarith [psi_nonneg (K := K) hp.θ_nonneg hp.θ_le j s]
    have h3 := exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h2 (pow_pos hK0 (j + 1)).le))
    linarith [sum_nonneg hs]
  · push Not at h
    obtain ⟨i, hi, h1⟩ := h
    have h2 : 1 ≤ exp 3 * exp (-(far (psi K θ i) (hang s L) L' / K ^ (i + 1))) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have h3 := (div_le_iff₀ (pow_pos hK0 (i + 1))).2 h1.le
      linarith
    have h4 := single_le_sum hs (mem_range.2 hi)
    have h5 : exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
        (far_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) _ s) (pow_pos hK0 _).le))
    linarith [exp_pos (-(total (psi K θ j) L / K ^ (j + 1)))]

end Alternative

section DecayNumbers

theorem sum_half_le (j : ℕ) : ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j - i) ≤ 1 := by
  induction j with
  | zero => rw [range_zero, sum_empty]; exact zero_le_one
  | succ j ih =>
    have h : ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j + 1 - i) =
        1 / 2 * ∑ i ∈ range j, (1 / 2 : ℝ) ^ (j - i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [show j + 1 - i = j - i + 1 by omega, pow_succ']
    rw [sum_range_succ, h, Nat.add_sub_cancel_left, pow_one]
    linarith

theorem exp_neg_le_half_pow (m : ℕ) : exp (-(m : ℝ)) ≤ (1 / 2) ^ m := by
  have h1 : exp (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le two_pos (by linarith [add_one_le_exp (1 : ℝ)])
  have h2 : exp (-(m : ℝ)) = exp (-(1 : ℝ)) ^ m := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [h2]
  exact pow_le_pow_left₀ (exp_pos _).le h1 m

/-- `(1 + y) ^ i ≤ exp (y * i)`. -/
theorem pow_le_exp {y : ℝ} (hy : 0 ≤ 1 + y) (i : ℕ) : (1 + y) ^ i ≤ exp (y * i) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ hy (by linarith [add_one_le_exp y]) i

/-- One summand of the second case. Here `x = i q` is the length of the list in units of the scale,
`b` is the length of the second part, and `m` is the difference of the scales. -/
theorem second_case {x m y b A : ℝ} (hx : 1 ≤ x) (hm : 1 ≤ m) (hA : A ≤ x / 100)
    (hb : 400 * x * m ≤ y * b) :
    exp 3 * (exp A * (2 * exp (-(y * b)))) ≤ exp (-m) * exp (-(x / 16)) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have h3 : exp 3 * (exp A * (2 * exp (-(y * b)))) ≤
      exp 3 * (exp A * (exp 1 * exp (-(y * b)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (exp_pos _).le) (exp_pos _).le
  refine h3.trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have h4 := mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hm)
  linarith

end DecayNumbers

section Decay

variable {K θ l : ℝ}

/-- **The height grows on each scale.** -/
theorem decay_list (hp : Params K θ l) {v : BinaryTree Unit → ℝ} (hv : ∀ t, 1 ≤ v t) {k : ℕ}
    (hv1 : av (fun t => v t - 1) ≤ ENNReal.ofReal (K⁻¹ ^ (k + 1) / 100)) (j : ℕ) (hj : j ≤ k) :
    ∀ (i : ℕ) (s : BinaryTree Unit),
      lmean i (fun L => ENNReal.ofReal
        (exp (-(far (psi K θ j) s L / K ^ (j + 1))) * prodL v L)) ≤
      ENNReal.ofReal (2 * exp (-(i * K⁻¹ ^ (j + 1) / 16))) := by
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hv0 : ∀ t, 0 ≤ v t := fun t => zero_le_one.trans (hv t)
  have hq0 : 0 ≤ K⁻¹ := (inv_pos.2 hK0).le
  have hq1 : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i s
    obtain ⟨q, hq⟩ : ∃ q, K⁻¹ ^ (j + 1) = q := ⟨_, rfl⟩
    have hqp : 0 < q := by
      rw [← hq]
      positivity
    have hqk : K⁻¹ ^ (k + 1) ≤ q := by
      rw [← hq]
      exact pow_le_pow_of_le_one hq0 hq1 (by omega)
    have hqs : q ≤ 1 / 38400 := by
      rw [← hq, inv_pow, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (hp.r_large j)
    -- the mean value of `v`
    have hmv : av v ≤ ENNReal.ofReal (1 + q / 100) := by
      calc av v = av (fun t => 1 + (v t - 1)) := av_congr fun t => by ring
        _ = 1 + av (fun t => v t - 1) := by
            rw [av_add (fun _ => zero_le_one) (fun t => sub_nonneg.2 (hv t)), av_const,
              ENNReal.ofReal_one]
        _ ≤ 1 + ENNReal.ofReal (q / 100) := by
            refine add_le_add le_rfl (hv1.trans (ENNReal.ofReal_le_ofReal ?_))
            linarith
        _ = ENNReal.ofReal (1 + q / 100) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    have hmvpow : ∀ a : ℕ, av v ^ a ≤ ENNReal.ofReal (exp (q / 100 * a)) := by
      intro a
      calc av v ^ a ≤ ENNReal.ofReal (1 + q / 100) ^ a := pow_le_pow_left' hmv a
        _ = ENNReal.ofReal ((1 + q / 100) ^ a) := (ENNReal.ofReal_pow (by positivity) a).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_exp (by positivity) a)
    rw [hq]
    rcases le_or_gt ((i : ℝ) * q) 1 with hx | hx
    · -- short lists
      have h1 : lmean i (fun L => ENNReal.ofReal
          (exp (-(far (psi K θ j) s L / K ^ (j + 1))) * prodL v L)) ≤ av v ^ i := by
        rw [← lmean_prodL hv0]
        refine lmean_mono i fun L _ => ENNReal.ofReal_le_ofReal ?_
        refine mul_le_of_le_one_left (prodL_nonneg hv0 L) (exp_le_one_iff.2 (neg_nonpos.2 ?_))
        exact div_nonneg (far_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le j) _ s)
          (pow_pos hK0 _).le
      refine (h1.trans (hmvpow i)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : exp (q / 100 * i) ≤ exp (1 / 2 + -(i * q / 16)) :=
        exp_le_exp.2 (by linarith)
      have h3 : exp (1 / 2 : ℝ) ≤ 2 := by
        have h4 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
          rw [← exp_nat_mul]
          norm_num
        refine (pow_le_pow_iff_left₀ (exp_pos _).le two_pos.le two_ne_zero).1 ?_
        rw [h4]
        linarith [exp_one_lt_three]
      rw [exp_add] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
    · -- long lists
      have hi2 : 2 ≤ i := by
        by_contra h
        have h1 : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
        have h2 := mul_le_mul h1 hqs hqp.le zero_le_one
        linarith
      obtain ⟨a, b, hab, hb1, ha, hb⟩ : ∃ a b : ℕ, i = a + b ∧ 1 ≤ b ∧ i ≤ 2 * a ∧ i ≤ 3 * b :=
        ⟨i - i / 2, i / 2, by omega, by omega, by omega, by omega⟩
      have haR : (i : ℝ) ≤ 2 * a := by exact_mod_cast ha
      have hbR : (i : ℝ) ≤ 3 * b := by exact_mod_cast hb
      have habR : (i : ℝ) = a + b := by exact_mod_cast hab
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      -- the first part
      have hrho : av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ≤
          ENNReal.ofReal (1 + -(q / 4)) := by
        calc av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t)
            ≤ av (fun t => (v t - 1) + exp (-(pot K θ j t))) := av_mono fun t => by
              have h1 : exp (-(psi K θ j t / K ^ (j + 1))) ≤ 1 :=
                exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
                  (psi_nonneg hp.θ_nonneg hp.θ_le j t) (pow_pos hK0 _).le))
              have h2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (hv t))
              rw [pot]
              linarith
          _ = av (fun t => v t - 1) + av (fun t => exp (-(pot K θ j t))) :=
              av_add (fun t => sub_nonneg.2 (hv t)) fun _ => (exp_pos _).le
          _ ≤ ENNReal.ofReal (q / 100) + ENNReal.ofReal (1 - q / 2) := by
              refine add_le_add (hv1.trans (ENNReal.ofReal_le_ofReal (by linarith))) ?_
              have h1 := (level hp j).decay
              rwa [hq] at h1
          _ ≤ ENNReal.ofReal (1 + -(q / 4)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by linarith)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      have hfirst : av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ^ a * av v ^ b ≤
          ENNReal.ofReal (exp (-(i * q / 16))) := by
        calc av (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) ^ a * av v ^ b
            ≤ ENNReal.ofReal (exp (-(q / 4) * a)) * ENNReal.ofReal (exp (q / 100 * b)) := by
              refine mul_le_mul' ?_ (hmvpow b)
              refine (pow_le_pow_left' hrho a).trans ?_
              rw [← ENNReal.ofReal_pow (by linarith)]
              exact ENNReal.ofReal_le_ofReal (pow_le_exp (by linarith) a)
          _ = ENNReal.ofReal (exp (-(q / 4) * a + q / 100 * b)) := by
              rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
              have h1 := mul_le_mul_of_nonneg_right haR hqp.le
              have h2 : (i : ℝ) * q = a * q + b * q := by rw [habR]; ring
              have h3 := mul_nonneg ha0 hqp.le
              linarith
      -- the earlier scales
      have hsecond : ∀ j' ∈ range j, av v ^ a * (ENNReal.ofReal (exp 3) *
          ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16)))) ≤
          ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) := by
        intro j' hj'
        rw [mem_range] at hj'
        obtain ⟨m, hm⟩ : ∃ m, j = j' + (m + 1) := ⟨j - j' - 1, by omega⟩
        have hqq : (38400 * ((m : ℝ) + 1)) * q ≤ K⁻¹ ^ (j' + 1) := by
          have h1 : K⁻¹ ^ (j' + 1) = K ^ (m + 1) * q := by
            have h2 : K ^ (m + 1) * K⁻¹ ^ (m + 1) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hK0.ne', one_pow]
            rw [← hq, hm, show j' + (m + 1) + 1 = (m + 1) + (j' + 1) by omega, pow_add,
              ← mul_assoc, h2, one_mul]
          rw [h1]
          refine mul_le_mul_of_nonneg_right ?_ hqp.le
          have h3 : 1 + ((m + 1 : ℕ) : ℝ) * (K - 1) ≤ K ^ (m + 1) := by
            have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ K - 1 by linarith) (m + 1)
            rwa [add_sub_cancel] at h4
          rw [Nat.cast_add, Nat.cast_one] at h3
          have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          have h7 := hp.K_ge
          have h8 : 2 * 38400 ≤ 38400 / l := by
            rw [le_div_iff₀ hp.l_pos]
            linarith [hp.l_le]
          have h9 := mul_le_mul_of_nonneg_left (h8.trans h7) (show 0 ≤ (m : ℝ) + 1 by linarith)
          linarith
        calc av v ^ a * (ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16))))
            ≤ ENNReal.ofReal (exp (q / 100 * a)) * (ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16)))) :=
              mul_le_mul' (hmvpow a) le_rfl
          _ = ENNReal.ofReal (exp 3 * (exp (q / 100 * a) *
              (2 * exp (-(K⁻¹ ^ (j' + 1) / 16 * b))))) := by
              rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le,
                show (b : ℝ) * K⁻¹ ^ (j' + 1) / 16 = K⁻¹ ^ (j' + 1) / 16 * b by ring]
              congr 1
              ring
          _ ≤ ENNReal.ofReal (exp (-((m + 1 : ℕ) : ℝ)) * exp (-(i * q / 16))) := by
              refine ENNReal.ofReal_le_ofReal (second_case hx.le ?_ ?_ ?_)
              · rw [Nat.cast_add, Nat.cast_one]
                linarith [Nat.cast_nonneg (α := ℝ) m]
              · have h1 := mul_nonneg hb0 hqp.le
                have h2 : (i : ℝ) * q = a * q + b * q := by rw [habR]; ring
                linarith
              · rw [Nat.cast_add, Nat.cast_one]
                have h1 := mul_le_mul_of_nonneg_right hqq hb0
                have h2 : 0 ≤ ((m : ℝ) + 1) * q :=
                  mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]) hqp.le
                have h3 := mul_le_mul_of_nonneg_right hbR h2
                have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h2
                linarith
          _ ≤ ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) := by
              rw [show j - j' = m + 1 by omega]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (exp_neg_le_half_pow (m + 1)) (exp_pos _).le)
      -- both cases together
      have hpt : ∀ L L' : List (Bool × BinaryTree Unit), L'.length = b →
          ENNReal.ofReal (exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) *
            prodL v (L ++ L')) ≤
          ENNReal.ofReal (prodL (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) L) *
              ENNReal.ofReal (prodL v L') +
            ENNReal.ofReal (prodL v L) * ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) *
                prodL v L') := by
        intro L L' hL'
        have h1 := exp_far_le hp j s L (L' := L') (by omega)
        have hw := prodL_nonneg hv0 L
        have hw' := prodL_nonneg hv0 L'
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hw hw')
        have h3 : ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
            ENNReal.ofReal (exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) * prodL v L') =
            ENNReal.ofReal ((∑ j' ∈ range j, exp 3 *
              exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1)))) * prodL v L') := by
          have h5 : ∀ j' ∈ range j, 0 ≤ exp 3 *
              exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) * prodL v L' := fun _ _ =>
            mul_nonneg (mul_pos (exp_pos _) (exp_pos _)).le hw'
          rw [sum_mul, ENNReal.ofReal_sum_of_nonneg h5]
          refine sum_congr rfl fun j' _ => ?_
          rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
        have h4 : 0 ≤ ∑ j' ∈ range j, exp 3 *
            exp (-(far (psi K θ j') (hang s L) L' / K ^ (j' + 1))) :=
          sum_nonneg fun _ _ => (mul_pos (exp_pos _) (exp_pos _)).le
        rw [h3, prodL_mul, prodL_exp, prodL_append,
          ← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le hw), ← ENNReal.ofReal_mul hw,
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (exp_pos _).le hw) hw')
            (mul_nonneg hw (mul_nonneg h4 hw'))]
        refine ENNReal.ofReal_le_ofReal (h2.trans (le_of_eq ?_))
        ring
      have hinner : ∀ L : List (Bool × BinaryTree Unit),
          lmean b (fun L' => ENNReal.ofReal
            (exp (-(far (psi K θ j) s (L ++ L') / K ^ (j + 1))) * prodL v (L ++ L'))) ≤
          ENNReal.ofReal (prodL (fun t => exp (-(psi K θ j t / K ^ (j + 1))) * v t) L) *
              av v ^ b +
            ENNReal.ofReal (prodL v L) * ∑ j' ∈ range j, ENNReal.ofReal (exp 3) *
              ENNReal.ofReal (2 * exp (-(b * K⁻¹ ^ (j' + 1) / 16))) := by
        intro L
        refine (lmean_mono b fun L' hL' => hpt L L' hL').trans ?_
        rw [lmean_add, lmean_mul_left, lmean_mul_left, lmean_prodL hv0, lmean_sum]
        refine add_le_add le_rfl (mul_le_mul' le_rfl (sum_le_sum fun j' hj' => ?_))
        rw [lmean_mul_left]
        rw [mem_range] at hj'
        exact mul_le_mul' le_rfl (ih j' hj' (by omega) b (hang s L))
      have hf0 : ∀ t, 0 ≤ exp (-(psi K θ j t / K ^ (j + 1))) * v t := fun t =>
        mul_nonneg (exp_pos _).le (hv0 t)
      conv_lhs => rw [hab]
      rw [lmean_append]
      refine (lmean_mono a fun L _ => hinner L).trans ?_
      rw [lmean_add, lmean_mul_right, lmean_mul_right, lmean_prodL hf0, lmean_prodL hv0, mul_sum]
      calc _ ≤ ENNReal.ofReal (exp (-(i * q / 16))) +
            ∑ j' ∈ range j, ENNReal.ofReal ((1 / 2) ^ (j - j') * exp (-(i * q / 16))) :=
            add_le_add hfirst (sum_le_sum hsecond)
        _ = ENNReal.ofReal (exp (-(i * q / 16)) +
              (∑ j' ∈ range j, (1 / 2) ^ (j - j')) * exp (-(i * q / 16))) := by
            have h1 : ∀ j' ∈ range j, 0 ≤ (1 / 2 : ℝ) ^ (j - j') * exp (-(i * q / 16)) :=
              fun j' _ => by positivity
            rw [← ENNReal.ofReal_sum_of_nonneg h1, ← sum_mul,
              ← ENNReal.ofReal_add (exp_pos _).le]
            exact mul_nonneg (sum_nonneg fun _ _ => by positivity) (exp_pos _).le
        _ ≤ ENNReal.ofReal (2 * exp (-(i * q / 16))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := mul_le_mul_of_nonneg_right (sum_half_le j) (exp_pos (-(i * q / 16))).le
            linarith

end Decay

section Green

variable {K θ l : ℝ}

/-- The sum over all lengths of the lists, with the factors `κ ^ i`. -/
noncomputable def green (K θ : ℝ) (v : BinaryTree Unit → ℝ) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal κ ^ i * lmean i fun L => ENNReal.ofReal
    (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)

/-- **The equation at the first joined tree.** -/
theorem green_eq {v : BinaryTree Unit → ℝ} (hv : ∀ t, 0 ≤ v t) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) :
    green K θ v k κ s = 1 + ENNReal.ofReal κ * mix fun p =>
      ENNReal.ofReal (exp (-(putDrop (psi K θ k) s p / K ^ (k + 1))) * v p.2) *
        green K θ v k κ (put s p) := by
  have h0 : ENNReal.ofReal κ ^ 0 * lmean 0 (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) = 1 := by
    rw [pow_zero, one_mul, lmean_zero, far_nil, zero_div, neg_zero, exp_zero, prodL, one_mul,
      ENNReal.ofReal_one]
  have hstep : ∀ i, ENNReal.ofReal κ ^ (i + 1) * lmean (i + 1) (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) =
      ENNReal.ofReal κ * mix fun p =>
        ENNReal.ofReal (exp (-(putDrop (psi K θ k) s p / K ^ (k + 1))) * v p.2) *
          (ENNReal.ofReal κ ^ i * lmean i fun L => ENNReal.ofReal
            (exp (-(far (psi K θ k) (put s p) L / K ^ (k + 1))) * prodL v L)) := by
    intro i
    rw [lmean_succ, pow_succ', mul_assoc, ← mix_mul_left]
    congr 1
    refine mix_congr fun p => ?_
    rw [mul_left_comm, ← lmean_mul_left]
    refine congrArg (ENNReal.ofReal κ ^ i * ·) (congrArg (lmean i) (funext fun L => ?_))
    rw [← ENNReal.ofReal_mul (mul_nonneg (exp_pos _).le (hv p.2)), far_cons, prodL, add_div,
      neg_add, exp_add]
    congr 1
    ring
  rw [green, tsum_eq_zero_add' ENNReal.summable, h0, tsum_congr hstep, ENNReal.tsum_mul_left,
    ← mix_tsum]
  exact congrArg (1 + ENNReal.ofReal κ * ·) (mix_congr fun p => ENNReal.tsum_mul_left)

/-- The sum is bounded by a geometric series. -/
theorem green_le (hp : Params K θ l) {v : BinaryTree Unit → ℝ} (hv : ∀ t, 1 ≤ v t) {k : ℕ}
    (hv1 : av (fun t => v t - 1) ≤ ENNReal.ofReal (K⁻¹ ^ (k + 1) / 100)) {κ c : ℝ} (hκ : 0 ≤ κ)
    (hc : 0 < c) (hκc : κ * exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 - c) (s : BinaryTree Unit) :
    green K θ v k κ s ≤ ENNReal.ofReal (2 / c) := by
  obtain ⟨r, hr⟩ : ∃ r, κ * exp (-(K⁻¹ ^ (k + 1) / 16)) = r := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [← hr]
    exact mul_nonneg hκ (exp_pos _).le
  rw [hr] at hκc
  have h1 : ∀ i : ℕ, ENNReal.ofReal κ ^ i * lmean i (fun L => ENNReal.ofReal
      (exp (-(far (psi K θ k) s L / K ^ (k + 1))) * prodL v L)) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal (1 - c) ^ i := by
    intro i
    refine (mul_le_mul' le_rfl (decay_list hp hv hv1 k le_rfl i s)).trans ?_
    rw [← ENNReal.ofReal_pow hκ, ← ENNReal.ofReal_mul (pow_nonneg hκ i),
      ← ENNReal.ofReal_pow (hr0.trans hκc), ← ENNReal.ofReal_mul two_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : κ ^ i * (2 * exp (-(i * K⁻¹ ^ (k + 1) / 16))) = 2 * r ^ i := by
      rw [← hr, mul_pow, ← exp_nat_mul, show (i : ℝ) * -(K⁻¹ ^ (k + 1) / 16) =
        -(i * K⁻¹ ^ (k + 1) / 16) by ring]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hκc i) two_pos.le
  refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (hr0.trans hκc), sub_sub_cancel, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul two_pos.le, div_eq_mul_inv]

theorem one_le_green {v : BinaryTree Unit → ℝ} (hv : ∀ t, 0 ≤ v t) (k : ℕ) (κ : ℝ)
    (s : BinaryTree Unit) : 1 ≤ green K θ v k κ s := by
  rw [green_eq hv]
  exact le_self_add

end Green

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Sums over all rotations of a random tree

A rotation of a tree `t` takes place at one node. The branch at this node is a rotation at the root,
and `t` comes from it by joining other trees, one after the other. For a function `F` of two trees,
`root F` is the mean value over the rotations at the root, and `lift F` is the mean value of `F`
after one more tree has been joined to both trees on the same side. So the mean value of the sum of
`F` over all rotations is a quarter of the sum of all `stage i F = root (lift^[i] F)`
(`meanTo_nb_le`).

`run L κ F` is the sum of `κ ^ i * stage i F` over `i < L`. Two tools for such sums are proved here.
`run_telescope` is for a function `H` that decreases under `κ * lift` by at least `A - C`.
`run_sq_add` splits the square of a sum, with different factors `κ` for the two parts.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset
open scoped BinaryTree ENNReal

/-- Functions of two trees. -/
abbrev Pairs := BinaryTree Unit → BinaryTree Unit → ℝ≥0∞

/-- The mean value after the same random tree has been joined to both trees on the same side. -/
noncomputable def lift (F : Pairs) : Pairs := fun t x => mix fun p => F (put t p) (put x p)

/-- The mean value over the rotations at the root, in both directions. -/
noncomputable def root (F : Pairs) : ℝ≥0∞ :=
  mean fun a => mean fun b => mean fun c =>
    F ((a △ b) △ c) (a △ (b △ c)) + F (a △ (b △ c)) ((a △ b) △ c)

/-- The mean value over the rotations at a root to which `i` trees have been joined. -/
noncomputable def stage (i : ℕ) (F : Pairs) : ℝ≥0∞ := root (lift^[i] F)

/-- The sum over all rotations at a depth below `L`, with the factors `κ ^ i`. -/
noncomputable def run (L : ℕ) (κ : ℝ≥0∞) (F : Pairs) : ℝ≥0∞ := ∑ i ∈ range L, κ ^ i * stage i F

section Linear

theorem numNodes_put (t : BinaryTree Unit) (p : Bool × BinaryTree Unit) :
    (put t p).numNodes = t.numNodes + p.2.numNodes + 1 := by
  obtain ⟨_ | _, u⟩ := p
  · exact numNodes_node t u
  · exact (numNodes_node u t).trans (by rw [add_comm u.numNodes])

/-- Only pairs of trees of equal size count. -/
theorem lift_le {F G : Pairs} (h : ∀ t x, t.numNodes = x.numNodes → F t x ≤ G t x)
    (t x : BinaryTree Unit) (htx : t.numNodes = x.numNodes) : lift F t x ≤ lift G t x :=
  mix_mono fun p => h _ _ (by rw [numNodes_put, numNodes_put, htx])

theorem iter_le {F G : Pairs} (h : ∀ t x, t.numNodes = x.numNodes → F t x ≤ G t x) (i : ℕ) :
    ∀ t x, t.numNodes = x.numNodes → (lift^[i] F) t x ≤ (lift^[i] G) t x := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lift_le ih

theorem root_le {F G : Pairs} (h : ∀ t x, t.numNodes = x.numNodes → F t x ≤ G t x) :
    root F ≤ root G :=
  mean_mono fun a => mean_mono fun b => mean_mono fun c =>
    add_le_add (h _ _ (numNodes_rot a b c)) (h _ _ (numNodes_rot a b c).symm)

theorem stage_le {F G : Pairs} (h : ∀ t x, t.numNodes = x.numNodes → F t x ≤ G t x) (i : ℕ) :
    stage i F ≤ stage i G :=
  root_le (iter_le h i)

theorem lift_add (F G : Pairs) :
    lift (fun t x => F t x + G t x) = fun t x => lift F t x + lift G t x :=
  funext fun _ => funext fun _ => mix_add _ _

theorem lift_mul (c : ℝ≥0∞) (F : Pairs) :
    lift (fun t x => c * F t x) = fun t x => c * lift F t x :=
  funext fun _ => funext fun _ => mix_mul_left c _

theorem root_add (F G : Pairs) : root (fun t x => F t x + G t x) = root F + root G := by
  have h : ∀ a b c : BinaryTree Unit,
      F ((a △ b) △ c) (a △ (b △ c)) + G ((a △ b) △ c) (a △ (b △ c)) +
        (F (a △ (b △ c)) ((a △ b) △ c) + G (a △ (b △ c)) ((a △ b) △ c)) =
      F ((a △ b) △ c) (a △ (b △ c)) + F (a △ (b △ c)) ((a △ b) △ c) +
        (G ((a △ b) △ c) (a △ (b △ c)) + G (a △ (b △ c)) ((a △ b) △ c)) :=
    fun a b c => add_add_add_comm _ _ _ _
  rw [root, root, root, ← mean_add]
  refine mean_congr fun a => ?_
  rw [← mean_add]
  refine mean_congr fun b => ?_
  rw [← mean_add]
  exact mean_congr fun c => h a b c

theorem root_mul (c : ℝ≥0∞) (F : Pairs) : root (fun t x => c * F t x) = c * root F := by
  rw [root, root, ← mean_mul_left]
  refine mean_congr fun a => ?_
  rw [← mean_mul_left]
  refine mean_congr fun b => ?_
  rw [← mean_mul_left]
  exact mean_congr fun d => (mul_add _ _ _).symm

theorem iter_add (F G : Pairs) (i : ℕ) :
    lift^[i] (fun t x => F t x + G t x) = fun t x => (lift^[i] F) t x + (lift^[i] G) t x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply', lift_add]

theorem iter_mul (c : ℝ≥0∞) (F : Pairs) (i : ℕ) :
    lift^[i] (fun t x => c * F t x) = fun t x => c * (lift^[i] F) t x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', lift_mul]

theorem stage_add (F G : Pairs) (i : ℕ) :
    stage i (fun t x => F t x + G t x) = stage i F + stage i G := by
  rw [stage, iter_add, root_add]
  rfl

theorem stage_mul (c : ℝ≥0∞) (F : Pairs) (i : ℕ) :
    stage i (fun t x => c * F t x) = c * stage i F := by
  rw [stage, iter_mul, root_mul]
  rfl

theorem stage_zero (F : Pairs) : stage 0 F = root F := rfl

theorem stage_succ (F : Pairs) (i : ℕ) : stage (i + 1) F = stage i (lift F) := by
  rw [stage, Function.iterate_succ_apply]
  rfl

/-- The two directions of the rotations play the same part. -/
theorem stage_swap (F : Pairs) (i : ℕ) : stage i (fun t x => F x t) = stage i F := by
  have h : lift^[i] (fun t x => F x t) = fun t x => (lift^[i] F) x t := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  rw [stage, h, stage, root, root]
  exact mean_congr fun a => mean_congr fun b => mean_congr fun c => add_comm _ _

end Linear

section Run

variable {κ : ℝ≥0∞}

theorem run_le {F G : Pairs} (h : ∀ t x, t.numNodes = x.numNodes → F t x ≤ G t x) (L : ℕ) :
    run L κ F ≤ run L κ G :=
  sum_le_sum fun i _ => mul_le_mul' le_rfl (stage_le h i)

theorem run_le_run {κ' : ℝ≥0∞} (h : κ ≤ κ') (L : ℕ) (F : Pairs) : run L κ F ≤ run L κ' F :=
  sum_le_sum fun i _ => mul_le_mul' (pow_le_pow_left' h i) le_rfl

theorem run_add (F G : Pairs) (L : ℕ) :
    run L κ (fun t x => F t x + G t x) = run L κ F + run L κ G := by
  rw [run, run, run, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [stage_add, mul_add]

theorem run_mul (c : ℝ≥0∞) (F : Pairs) (L : ℕ) :
    run L κ (fun t x => c * F t x) = c * run L κ F := by
  rw [run, run, mul_sum]
  exact sum_congr rfl fun i _ => by rw [stage_mul, mul_left_comm]

theorem run_swap (F : Pairs) (L : ℕ) : run L κ (fun t x => F x t) = run L κ F :=
  sum_congr rfl fun i _ => by rw [stage_swap]

theorem run_succ (F : Pairs) (L : ℕ) :
    run (L + 1) κ F = root F + κ * run L κ (lift F) := by
  rw [run, sum_range_succ', pow_zero, one_mul, stage_zero, add_comm, run, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [stage_succ, pow_succ', mul_assoc]

/-- **Telescoping.** -/
theorem run_telescope {A H C : Pairs}
    (h : ∀ t x, t.numNodes = x.numNodes → A t x + κ * lift H t x ≤ H t x + C t x) (L : ℕ) :
    run L κ A ≤ root H + run L κ C := by
  have key : run L κ A + κ ^ L * stage L H ≤ root H + run L κ C := by
    induction L with
    | zero =>
      rw [run, run, range_zero, sum_empty, sum_empty, pow_zero, one_mul, stage_zero, zero_add,
        add_zero]
    | succ L ih =>
      have h1 : stage L A + κ * stage (L + 1) H ≤ stage L H + stage L C := by
        rw [stage_succ, ← stage_mul, ← stage_add, ← stage_add]
        exact stage_le h L
      have e1 : run (L + 1) κ A = run L κ A + κ ^ L * stage L A := sum_range_succ _ _
      have e2 : run (L + 1) κ C = run L κ C + κ ^ L * stage L C := sum_range_succ _ _
      calc run (L + 1) κ A + κ ^ (L + 1) * stage (L + 1) H
          = run L κ A + κ ^ L * (stage L A + κ * stage (L + 1) H) := by
            rw [e1, pow_succ]
            ring
        _ ≤ run L κ A + κ ^ L * (stage L H + stage L C) :=
            add_le_add le_rfl (mul_le_mul' le_rfl h1)
        _ = (run L κ A + κ ^ L * stage L H) + κ ^ L * stage L C := by ring
        _ ≤ (root H + run L κ C) + κ ^ L * stage L C := add_le_add ih le_rfl
        _ = root H + run (L + 1) κ C := by rw [e2, add_assoc]
  exact le_self_add.trans key

/-- The square of a sum, with a free number `s > 0`. -/
theorem add_sq_le_mul {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (a + b) ^ 2 ≤ (1 + s) * a ^ 2 + (1 + s⁻¹) * b ^ 2 := by
  have h1 := mul_nonneg (inv_pos.2 hs).le (sq_nonneg (s * a - b))
  have h2 : s⁻¹ * (s * a - b) ^ 2 =
      (s⁻¹ * s) * (s * a ^ 2 - 2 * (a * b)) + s⁻¹ * b ^ 2 := by ring
  rw [h2, inv_mul_cancel₀ hs.ne'] at h1
  linarith

/-- **The square of a sum, with different factors for the mixed term.** -/
theorem run_sq_add {κ₁ κ₂ κ₃ η : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂) (h3 : 0 < κ₃) (hη : 0 < η)
    (hκ : κ₁ ^ 2 = κ₂ * κ₃) {a b : BinaryTree Unit → BinaryTree Unit → ℝ} {F : Pairs}
    (hF : ∀ t x, t.numNodes = x.numNodes → F t x ≤ ENNReal.ofReal ((a t x + b t x) ^ 2)) (L : ℕ) :
    run L (ENNReal.ofReal κ₁) F ≤
      run L (ENNReal.ofReal κ₁) (fun t x => ENNReal.ofReal (a t x ^ 2)) +
        ENNReal.ofReal η * run L (ENNReal.ofReal κ₂) (fun t x => ENNReal.ofReal (a t x ^ 2)) +
      (run L (ENNReal.ofReal κ₁) (fun t x => ENNReal.ofReal (b t x ^ 2)) +
        ENNReal.ofReal η⁻¹ *
          run L (ENNReal.ofReal κ₃) (fun t x => ENNReal.ofReal (b t x ^ 2))) := by
  rw [run, run, run, run, run, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨s, hsd⟩ : ∃ s, η * (κ₂ / κ₁) ^ i = s := ⟨_, rfl⟩
  have hs : 0 < s := by
    rw [← hsd]
    positivity
  have e1 : κ₁ ^ i * s = η * κ₂ ^ i := by
    rw [← hsd, div_pow, mul_left_comm, mul_div_cancel₀ _ (pow_ne_zero i h1.ne')]
  have e2 : κ₁ ^ i * s⁻¹ = η⁻¹ * κ₃ ^ i := by
    have h4 : κ₁ ^ i * κ₁ ^ i = κ₂ ^ i * κ₃ ^ i := by
      rw [← mul_pow, ← mul_pow, ← hκ, sq]
    have h5 : η * κ₂ ^ i * (κ₁ ^ i * s⁻¹) = η * κ₂ ^ i * (η⁻¹ * κ₃ ^ i) := by
      calc η * κ₂ ^ i * (κ₁ ^ i * s⁻¹) = κ₁ ^ i * s * (κ₁ ^ i * s⁻¹) := by rw [e1]
        _ = κ₁ ^ i * κ₁ ^ i * (s * s⁻¹) := by ring
        _ = κ₂ ^ i * κ₃ ^ i * (η * η⁻¹) := by
            rw [h4, mul_inv_cancel₀ hs.ne', mul_inv_cancel₀ hη.ne']
        _ = η * κ₂ ^ i * (η⁻¹ * κ₃ ^ i) := by ring
    exact mul_left_cancel₀ (by positivity) h5
  have h6 : stage i F ≤ ENNReal.ofReal (1 + s) * stage i (fun t x => ENNReal.ofReal (a t x ^ 2)) +
      ENNReal.ofReal (1 + s⁻¹) * stage i (fun t x => ENNReal.ofReal (b t x ^ 2)) := by
    rw [← stage_mul, ← stage_mul, ← stage_add]
    refine stage_le (fun t x htx => (hF t x htx).trans ?_) i
    change ENNReal.ofReal ((a t x + b t x) ^ 2) ≤ ENNReal.ofReal (1 + s) *
      ENNReal.ofReal (a t x ^ 2) + ENNReal.ofReal (1 + s⁻¹) * ENNReal.ofReal (b t x ^ 2)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_sq_le_mul hs _ _)
  refine (mul_le_mul' le_rfl h6).trans (le_of_eq ?_)
  generalize stage i (fun t x => ENNReal.ofReal (a t x ^ 2)) = A
  generalize stage i (fun t x => ENNReal.ofReal (b t x ^ 2)) = B
  have f1 : ENNReal.ofReal κ₁ ^ i * ENNReal.ofReal s = ENNReal.ofReal η * ENNReal.ofReal κ₂ ^ i := by
    rw [← ENNReal.ofReal_pow h1.le, ← ENNReal.ofReal_pow h2.le,
      ← ENNReal.ofReal_mul (pow_nonneg h1.le i), ← ENNReal.ofReal_mul hη.le, e1]
  have f2 : ENNReal.ofReal κ₁ ^ i * ENNReal.ofReal s⁻¹ =
      ENNReal.ofReal η⁻¹ * ENNReal.ofReal κ₃ ^ i := by
    rw [← ENNReal.ofReal_pow h1.le, ← ENNReal.ofReal_pow h3.le,
      ← ENNReal.ofReal_mul (pow_nonneg h1.le i), ← ENNReal.ofReal_mul (inv_pos.2 hη).le, e2]
  rw [ENNReal.ofReal_add zero_le_one hs.le, ENNReal.ofReal_add zero_le_one (inv_pos.2 hs).le,
    ENNReal.ofReal_one]
  calc ENNReal.ofReal κ₁ ^ i * ((1 + ENNReal.ofReal s) * A + (1 + ENNReal.ofReal s⁻¹) * B)
      = ENNReal.ofReal κ₁ ^ i * A + ENNReal.ofReal κ₁ ^ i * ENNReal.ofReal s * A +
          (ENNReal.ofReal κ₁ ^ i * B + ENNReal.ofReal κ₁ ^ i * ENNReal.ofReal s⁻¹ * B) := by ring
    _ = _ := by rw [f1, f2, mul_assoc, mul_assoc]

end Run

section Rotations

theorem meanTo_eq (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo L f = mean fun t => (if t.numNodes ≤ L then 1 else 0) * f t := by
  refine mean_congr fun t => ?_
  rw [upTo]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

theorem meanTo_comm (L : ℕ) (G : BinaryTree Unit → BinaryTree Unit → ℝ≥0∞) :
    (meanTo L fun a => meanTo L fun b => G a b) = meanTo L fun b => meanTo L fun a => G a b := by
  have h : ∀ G : BinaryTree Unit → BinaryTree Unit → ℝ≥0∞,
      (meanTo L fun a => meanTo L fun b => G a b) = mean fun a => mean fun b =>
        (if a.numNodes ≤ L then 1 else 0) * ((if b.numNodes ≤ L then 1 else 0) * G a b) := by
    intro G
    rw [meanTo_eq]
    refine mean_congr fun a => ?_
    rw [meanTo_eq, ← mean_mul_left]
  rw [h, h, mean_comm]
  exact mean_congr fun b => mean_congr fun a => mul_left_comm _ _ _

theorem two_mul_lift (F : Pairs) (t x : BinaryTree Unit) :
    2 * lift F t x = (mean fun u => F (t △ u) (x △ u)) + mean fun u => F (u △ t) (u △ x) := by
  change 2 * (2⁻¹ * ((mean fun u => F (t △ u) (x △ u)) + mean fun u => F (u △ t) (u △ x))) = _
  rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- The rotations that are not at the root. -/
theorem inner_le (L : ℕ) (F : Pairs) :
    (meanTo L fun a => meanTo L fun b =>
      ∑ x ∈ nb a, F (a △ b) (x △ b) + ∑ x ∈ nb b, F (a △ b) (a △ x)) ≤
    2 * meanTo L fun t => ∑ x ∈ nb t, lift F t x := by
  have h1 : (meanTo L fun a => meanTo L fun b => ∑ x ∈ nb a, F (a △ b) (x △ b)) ≤
      meanTo L fun t => ∑ x ∈ nb t, mean fun u => F (t △ u) (x △ u) := by
    refine meanTo_mono L fun a => ?_
    rw [meanTo_sum L (nb a) fun x b => F (a △ b) (x △ b)]
    exact sum_le_sum fun x _ => meanTo_le_mean L _
  have h2 : (meanTo L fun a => meanTo L fun b => ∑ x ∈ nb b, F (a △ b) (a △ x)) ≤
      meanTo L fun t => ∑ x ∈ nb t, mean fun u => F (u △ t) (u △ x) := by
    rw [meanTo_comm]
    refine meanTo_mono L fun b => ?_
    rw [meanTo_sum L (nb b) fun x a => F (a △ b) (a △ x)]
    exact sum_le_sum fun x _ => meanTo_le_mean L _
  calc (meanTo L fun a => meanTo L fun b =>
        ∑ x ∈ nb a, F (a △ b) (x △ b) + ∑ x ∈ nb b, F (a △ b) (a △ x))
      = (meanTo L fun a => meanTo L fun b => ∑ x ∈ nb a, F (a △ b) (x △ b)) +
          meanTo L fun a => meanTo L fun b => ∑ x ∈ nb b, F (a △ b) (a △ x) := by
        rw [← meanTo_add]
        exact congrArg (meanTo L) (funext fun a => meanTo_add L _ _)
    _ ≤ (meanTo L fun t => ∑ x ∈ nb t, mean fun u => F (t △ u) (x △ u)) +
          meanTo L fun t => ∑ x ∈ nb t, mean fun u => F (u △ t) (u △ x) := add_le_add h1 h2
    _ = 2 * meanTo L fun t => ∑ x ∈ nb t, lift F t x := by
        rw [← meanTo_add, ← meanTo_mul_left]
        refine congrArg (meanTo L) (funext fun t => ?_)
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => (two_mul_lift F t x).symm

/-- The rotations at the root. -/
theorem outer_le (L : ℕ) (F : Pairs) :
    (meanTo L fun a => meanTo L fun b =>
      ∑ x ∈ rotL a b, F (a △ b) x + ∑ x ∈ rotR a b, F (a △ b) x) ≤ 2⁻¹ * root F := by
  have h1 : (mean fun a => mean fun b => ∑ x ∈ rotL a b, F (a △ b) x) =
      2⁻¹ * mean fun a => mean fun b => mean fun c => F ((a △ b) △ c) (a △ (b △ c)) := by
    rw [mean_eq]
    have h2 : (mean fun b => ∑ x ∈ rotL .nil b, F (.nil △ b) x) = 0 := by
      rw [← mean_zero]
      exact mean_congr fun b => sum_empty
    rw [h2, mul_zero, zero_add]
    congr 1
    exact mean_congr fun a => mean_congr fun b => mean_congr fun c => sum_singleton _ _
  have h3 : (mean fun a => mean fun b => ∑ x ∈ rotR a b, F (a △ b) x) =
      2⁻¹ * mean fun a => mean fun b => mean fun c => F (a △ (b △ c)) ((a △ b) △ c) := by
    rw [← mean_mul_left]
    refine mean_congr fun a => ?_
    rw [mean_eq]
    have h2 : ∑ x ∈ rotR a .nil, F (a △ .nil) x = 0 := sum_empty
    rw [h2, mul_zero, zero_add]
    congr 1
    exact mean_congr fun b => mean_congr fun c => sum_singleton _ _
  calc (meanTo L fun a => meanTo L fun b =>
        ∑ x ∈ rotL a b, F (a △ b) x + ∑ x ∈ rotR a b, F (a △ b) x)
      ≤ mean fun a => mean fun b => ∑ x ∈ rotL a b, F (a △ b) x + ∑ x ∈ rotR a b, F (a △ b) x :=
        (meanTo_le_mean L _).trans (mean_mono fun a => meanTo_le_mean L _)
    _ = (mean fun a => mean fun b => ∑ x ∈ rotL a b, F (a △ b) x) +
          mean fun a => mean fun b => ∑ x ∈ rotR a b, F (a △ b) x := by
        rw [← mean_add]
        exact mean_congr fun a => mean_add _ _
    _ = 2⁻¹ * root F := by
        rw [h1, h3, ← mul_add, root, ← mean_add]
        congr 1
        refine mean_congr fun a => ?_
        rw [← mean_add]
        refine mean_congr fun b => ?_
        rw [← mean_add]

/-- **The sum over all rotations of a random tree.** -/
theorem meanTo_nb_le (L : ℕ) : ∀ F : Pairs,
    (meanTo L fun t => ∑ x ∈ nb t, F t x) ≤ 2⁻¹ * 2⁻¹ * run L 1 F := by
  have hnil : ∀ F : Pairs, ∑ x ∈ nb .nil, F .nil x = 0 := fun F => sum_empty
  induction L with
  | zero =>
    intro F
    refine (meanTo_zero_le _).trans ?_
    rw [hnil F, mul_zero]
    exact zero_le
  | succ L ih =>
    intro F
    have hnode : ∀ a b : BinaryTree Unit, ∑ x ∈ nb (a △ b), F (a △ b) x =
        (∑ x ∈ nb a, F (a △ b) (x △ b) + ∑ x ∈ nb b, F (a △ b) (a △ x)) +
          (∑ x ∈ rotL a b, F (a △ b) x + ∑ x ∈ rotR a b, F (a △ b) x) := by
      intro a b
      rw [sum_nb_node, add_assoc]
    have h1 : (meanTo L fun a => meanTo L fun b => ∑ x ∈ nb (a △ b), F (a △ b) x) ≤
        2 * (2⁻¹ * 2⁻¹ * run L 1 (lift F)) + 2⁻¹ * root F := by
      calc (meanTo L fun a => meanTo L fun b => ∑ x ∈ nb (a △ b), F (a △ b) x)
          = (meanTo L fun a => meanTo L fun b =>
              ∑ x ∈ nb a, F (a △ b) (x △ b) + ∑ x ∈ nb b, F (a △ b) (a △ x)) +
            meanTo L fun a => meanTo L fun b =>
              ∑ x ∈ rotL a b, F (a △ b) x + ∑ x ∈ rotR a b, F (a △ b) x := by
            rw [← meanTo_add]
            refine congrArg (meanTo L) (funext fun a => ?_)
            rw [← meanTo_add]
            exact congrArg (meanTo L) (funext fun b => hnode a b)
        _ ≤ _ := add_le_add ((inner_le L F).trans (mul_le_mul' le_rfl (ih (lift F))))
            (outer_le L F)
    calc (meanTo (L + 1) fun t => ∑ x ∈ nb t, F t x)
        ≤ 2⁻¹ * ∑ x ∈ nb .nil, F .nil x +
            2⁻¹ * meanTo L fun a => meanTo L fun b => ∑ x ∈ nb (a △ b), F (a △ b) x :=
          meanTo_succ_le L _
      _ ≤ 2⁻¹ * 0 +
            2⁻¹ * (2 * (2⁻¹ * 2⁻¹ * run L 1 (lift F)) + 2⁻¹ * root F) :=
          add_le_add (mul_le_mul' le_rfl (hnil F).le) (mul_le_mul' le_rfl h1)
      _ = (2 * 2⁻¹) * (2⁻¹ * 2⁻¹) * run L 1 (lift F) + 2⁻¹ * 2⁻¹ * root F := by ring
      _ = 2⁻¹ * 2⁻¹ * run (L + 1) 1 F := by
          rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, run_succ, one_mul, one_mul]
          ring

end Rotations

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# The changes of `psi` get smaller from scale to scale

For `n` scales there are two quantities. `loss2 n k` is the mean value of the squared loss of
`psi K θ k` at a node, and `en n k` is the squared change of `psi K θ k` between two trees. Both
carry the exponential functions of the masses of the later scales `k, …, n - 1` as weights. A step
to the next scale multiplies the losses by `1 - θ` and a factor that these weights absorb. So
`loss2 n k` is at most `4 (1 - θ) ^ (2 k)` (`loss2_le`).

The changes under rotations need more. The step adds the sums `cross`, which collect the changes
along a whole path. `cross_lift_le` compares them with `green`, the sum of the decaying
exponentials: after one more tree has been joined, the product of the squared `cross` and `green`
has become smaller by half the square, up to the change of `psi` itself. Telescoping gives
`run_cross_le`, and the step from scale to scale is `energy_step`. In the mixed term the two factors
get different growth rates `κ`; this makes it small. The result is `energy_le`: the energy at the
scale `k` is at most `4 (1 - θ) ^ k`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real
open scoped BinaryTree ENNReal

/-- The conditions on the constants for the whole argument. -/
structure Small (K θ l : ℝ) : Prop where
  params : Params K θ l
  θ_pos : 0 < θ
  l_small : l ≤ 1 / 128
  θ_small : 64000000000000 * θ ≤ l
  K_big : 256000000000000 ≤ l * K

section Weights

variable {K θ l : ℝ} {n : ℕ}

theorem Small.θ_half (hs : Small K θ l) : θ ≤ 1 / 128 := by
  linarith [hs.θ_small, hs.l_small, hs.θ_pos]

theorem Small.θ_l (hs : Small K θ l) : 20 * θ ≤ l * (1 - θ) := by
  have h1 := mul_le_mul_of_nonneg_left hs.θ_half hs.params.l_pos.le
  linarith [hs.θ_small, hs.θ_pos, hs.params.l_pos]

theorem Small.double (hs : Small K θ l) : Params K θ (2 * l) where
  θ_nonneg := hs.params.θ_nonneg
  θ_le := hs.params.θ_le
  l_pos := by linarith [hs.params.l_pos]
  l_le := by linarith [hs.l_small]
  K_ge := (div_le_div_of_nonneg_left (by norm_num) hs.params.l_pos
    (by linarith [hs.params.l_pos])).trans hs.params.K_ge
  exp_le := by
    refine hs.params.exp_le.trans (exp_le_exp.2 ?_)
    have h1 := mul_nonneg hs.params.l_pos.le (show 0 ≤ K by linarith [hs.params.K_large])
    linarith

theorem up_two (k : ℕ) (t : BinaryTree Unit) :
    up (ex (2 * l) K θ) n k t = up (ex l K θ) n k t ^ 2 := by
  have h : ∑ i ∈ Ico k n, ex (2 * l) K θ i t =
      ∑ i ∈ Ico k n, ex l K θ i t + ∑ i ∈ Ico k n, ex l K θ i t := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ex, ex]
    ring
  rw [up, up, h, exp_add, sq]

theorem up_psi_node_le (hp : Params K θ l) (h : ℕ) (a b : BinaryTree Unit) :
    up (ex l K θ) n h (a △ b) ≤ up (ex l K θ) n h a * up (ex l K θ) n h b := by
  have hK0 : 0 < K := by linarith [hp.K_large]
  exact up_node_le (d := fun i a b => drop (psi K θ i) a b / K ^ (i + 1)) (ex_nonneg hp.l_pos.le)
    (fun i a b => div_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le i a b) (pow_pos hK0 _).le)
    (ex_node l) h a b

theorem up_psi_put_le (hp : Params K θ l) (h : ℕ) (t : BinaryTree Unit)
    (p : Bool × BinaryTree Unit) :
    up (ex l K θ) n h (put t p) ≤ up (ex l K θ) n h t * up (ex l K θ) n h p.2 := by
  obtain ⟨_ | _, u⟩ := p
  · exact up_psi_node_le hp h t u
  · exact (up_psi_node_le hp h u t).trans (mul_comm _ _).le

theorem one_le_up_psi (hp : Params K θ l) (h : ℕ) (t : BinaryTree Unit) :
    1 ≤ up (ex l K θ) n h t :=
  one_le_up (ex_nonneg hp.l_pos.le) h t

theorem cross_put (r : ℝ) (ψ : BinaryTree Unit → ℝ) {t x : BinaryTree Unit}
    (hn : t.numNodes = x.numNodes) (p : Bool × BinaryTree Unit) :
    cross r ψ (put t p) (put x p) =
      exp (-(putDrop ψ x p / r)) * (cross r ψ t x + |ψ x - ψ t| * gain r ψ p.2) := by
  obtain ⟨_ | _, u⟩ := p
  · exact cross_left r ψ hn u
  · exact cross_right r ψ t x u

/-- The exponential moments with the double constant. -/
theorem up_two_le (hs : Small K θ l) {h : ℕ} (hh : h ≤ n) :
    av (fun t => up (ex (2 * l) K θ) n h t - 1) ≤ ENNReal.ofReal (384 * l * K⁻¹ ^ (h + 1)) := by
  have hd := hs.double
  have h1 := moments (n := n) hd.θ_nonneg hd.θ_le (by linarith [hd.K_large]) (by norm_num) hd.l_pos
    hd.l_le hd.exp_le (fun i _ => (level hs.params i).lower) (fun i _ => (level hs.params i).decay)
    hh
  rwa [show 192 * (2 * l) * K⁻¹ ^ (h + 1) = 384 * l * K⁻¹ ^ (h + 1) by ring] at h1

theorem up_two_mass_le (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    av (fun t => up (ex (2 * l) K θ) n (k + 1) t * mass K θ k t) ≤
        ENNReal.ofReal (192 * K ^ (k + 1)) ∧
      av (fun t => up (ex (2 * l) K θ) n (k + 1) t * mass K θ k t ^ 2) ≤
        ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) := by
  have hd := hs.double
  have h1 := up_mass_le (n := n) hd.θ_nonneg hd.θ_le (by linarith [hd.K_large]) hd.l_pos
    hd.l_le hd.exp_le (fun i _ => (level hs.params i).lower) (fun i _ => (level hs.params i).decay)
    hk
  have e : 384 / (2 * l) = 192 / l := by
    have h2 : 384 / (2 * l) = 384 / 2 * (1 / l) := by ring
    rw [h2]
    ring
  rwa [e] at h1

/-- The weights absorb the factor of one step. -/
theorem factor_le (hs : Small K θ l) (k : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    1 - θ + θ / (nor K θ k * K ^ (k + 1)) * m ≤
      (1 - θ) * exp (l * m / (K ^ (k + 1)) ^ 2 / 2) := by
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have hlow := (level hs.params k).lower
  generalize K ^ (k + 1) = r at hr hlow ⊢
  have h0 := hs.params.θ_nonneg
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hs.params.θ_le
  have h2 : θ / (nor K θ k * r) ≤ θ / (1 / 10 * r * r) :=
    div_le_div_of_nonneg_left h0 (by positivity) (mul_le_mul_of_nonneg_right hlow hr.le)
  have h3 := mul_le_mul_of_nonneg_right h2 hm
  have h4 := mul_le_mul_of_nonneg_left (add_one_le_exp (l * m / r ^ 2 / 2)) h1
  have h5 := mul_le_mul_of_nonneg_right hs.θ_l (show 0 ≤ m / r ^ 2 / 2 by positivity)
  have e1 : θ / (1 / 10 * r * r) * m = 20 * θ * (m / r ^ 2 / 2) := by ring
  have e2 : l * (1 - θ) * (m / r ^ 2 / 2) = (1 - θ) * (l * m / r ^ 2 / 2) := by ring
  rw [e1] at h3
  rw [e2] at h5
  linarith

end Weights

section Losses

variable {K θ l : ℝ} {n : ℕ}

/-- The mean value of the squared loss at a node, with the weights of the later scales. -/
noncomputable def loss2 (K θ l : ℝ) (n k : ℕ) : ℝ≥0∞ :=
  mean fun a => mean fun b => ENNReal.ofReal
    (drop (psi K θ k) a b ^ 2 * (up (ex (2 * l) K θ) n k a * up (ex (2 * l) K θ) n k b))

theorem loss2_step (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    loss2 K θ l n (k + 1) ≤ ENNReal.ofReal ((1 - θ) ^ 2) * loss2 K θ l n k := by
  have hp := hs.params
  have hK0 : 0 < K := by linarith [hp.K_large]
  rw [loss2, loss2, ← mean_mul_left]
  refine mean_mono fun a => ?_
  rw [← mean_mul_left]
  refine mean_mono fun b => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd0 := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k a b
  have hd1 := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le (k + 1) a b
  have hma := mass_pos (K := K) (θ := θ) k a
  have hmb := mass_pos (K := K) (θ := θ) k b
  have h1 : drop (psi K θ (k + 1)) a b ≤ drop (psi K θ k) a b *
      ((1 - θ) * exp (l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2)) := by
    have h2 := drop_next_le hp.θ_nonneg (nor_nonneg (K := K) (θ := θ) k) (pow_pos hK0 (k + 1))
      (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k) a b
    exact h2.trans (mul_le_mul_of_nonneg_left (factor_le hs k (add_pos hma hmb).le) hd0)
  have h2 := pow_le_pow_left₀ hd1 h1 2
  have h3 : exp (l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2) ^ 2 ≤
      exp (ex (2 * l) K θ k a) * exp (ex (2 * l) K θ k b) := by
    rw [sq, ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have h4 := ex_nonneg (K := K) (θ := θ) hp.l_pos.le k a
    have h5 := ex_nonneg (K := K) (θ := θ) hp.l_pos.le k b
    have e : ex (2 * l) K θ k a + ex (2 * l) K θ k b =
        l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2 +
          l * (mass K θ k a + mass K θ k b) / (K ^ (k + 1)) ^ 2 / 2 +
            (ex l K θ k a + ex l K θ k b) := by
      rw [ex, ex, ex, ex]
      ring
    rw [e]
    linarith
  have hua := up_pos (e := ex (2 * l) K θ) (n := n) (k + 1) a
  have hub := up_pos (e := ex (2 * l) K θ) (n := n) (k + 1) b
  rw [up_eq hk a, up_eq hk b]
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_pos hua hub).le
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg (sq_nonneg (1 - θ))
    (sq_nonneg (drop (psi K θ k) a b))) (mul_pos hua hub).le)
  linarith

theorem av_le_one_add {v : BinaryTree Unit → ℝ} {y : ℝ} (hv : ∀ t, 1 ≤ v t) (hy : 0 ≤ y)
    (h : av (fun t => v t - 1) ≤ ENNReal.ofReal y) : av v ≤ ENNReal.ofReal (1 + y) := by
  calc av v = av (fun t => 1 + (v t - 1)) := av_congr fun t => by ring
    _ = 1 + av (fun t => v t - 1) := by
        rw [av_add (fun _ => zero_le_one) (fun t => sub_nonneg.2 (hv t)), av_const,
          ENNReal.ofReal_one]
    _ ≤ 1 + ENNReal.ofReal y := add_le_add le_rfl h
    _ = ENNReal.ofReal (1 + y) := by rw [ENNReal.ofReal_add zero_le_one hy, ENNReal.ofReal_one]

theorem loss2_zero (hs : Small K θ l) : loss2 K θ l n 0 ≤ ENNReal.ofReal 4 := by
  have hp := hs.params
  have hK := hp.K_large
  have hd := hs.double
  have h1 : av (up (ex (2 * l) K θ) n 0) ≤ ENNReal.ofReal 2 := by
    have h2 : 384 * l * K⁻¹ ^ (0 + 1) ≤ 1 := by
      rw [zero_add, pow_one]
      have h4 : K⁻¹ ≤ 1 / 384 := by
        rw [← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have h5 := mul_le_mul (show 384 * l ≤ 384 by linarith [hs.l_small]) h4
        (inv_pos.2 (by linarith)).le (by norm_num)
      linarith
    have h3 := (up_two_le (n := n) hs (Nat.zero_le n)).trans (ENNReal.ofReal_le_ofReal h2)
    have h4 := av_le_one_add (one_le_up_psi hd 0) zero_le_one h3
    rwa [show (1 : ℝ) + 1 = 2 by norm_num] at h4
  have h2 : loss2 K θ l n 0 = av (up (ex (2 * l) K θ) n 0) * av (up (ex (2 * l) K θ) n 0) := by
    rw [loss2, av, ← mean_prod]
    refine mean_congr fun a => mean_congr fun b => ?_
    rw [← ENNReal.ofReal_mul (up_pos _ _).le, drop, psi_zero, psi_zero, psi_zero]
    congr 1
    ring
  rw [h2]
  refine (mul_le_mul' h1 h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul two_pos.le]
  norm_num

/-- **The losses at all scales.** -/
theorem loss2_le (hs : Small K θ l) : ∀ k, k ≤ n →
    loss2 K θ l n k ≤ ENNReal.ofReal (4 * ((1 - θ) ^ k) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_pow, mul_one]
    exact loss2_zero hs
  | succ k ih =>
    intro hk
    refine (loss2_step hs (Nat.lt_of_succ_le hk)).trans
      ((mul_le_mul' le_rfl (ih (Nat.le_of_succ_le hk))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring

end Losses

section Cross

variable {K θ l : ℝ} {n : ℕ}

/-- The squared change of `psi` between two trees, with the weights of the later scales. -/
noncomputable def en (K θ l : ℝ) (n k : ℕ) : Pairs := fun t x => ENNReal.ofReal
  ((psi K θ k x - psi K θ k t) ^ 2 * (up (ex l K θ) n k t * up (ex l K θ) n k x))

/-- The squared sum `cross` at the scale `k`, with the weights of the scales after `k`. -/
noncomputable def cr (K θ l : ℝ) (n k : ℕ) : Pairs := fun t x => ENNReal.ofReal
  (cross (K ^ (k + 1)) (psi K θ k) t x ^ 2 *
    (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))

/-- The sum of the decaying exponentials that belongs to the scale `k`. -/
noncomputable abbrev gr (K θ l : ℝ) (n k : ℕ) (κ : ℝ) : BinaryTree Unit → ℝ≥0∞ :=
  green K θ (up (ex (2 * l) K θ) n (k + 1)) k κ

/-- **What one more joined tree does to `cross ^ 2 * green`.** -/
theorem cross_lift_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ Γ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal Γ) (t x : BinaryTree Unit)
    (htx : t.numNodes = x.numNodes) :
    2⁻¹ * cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
        gr K θ l n k κ x) t x ≤
      cr K θ l n k t x * gr K θ l n k κ x + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x := by
  have hp := hs.params
  have hd := hs.double
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have hl := hp.l_pos
  obtain ⟨hg1, hg2⟩ := up_two_mass_le hs hk
  have hv1 : ∀ s, 1 ≤ up (ex (2 * l) K θ) n (k + 1) s := one_le_up_psi hd (k + 1)
  have hv0 : ∀ s, 0 ≤ up (ex (2 * l) K θ) n (k + 1) s := fun s => zero_le_one.trans (hv1 s)
  have hm0 : ∀ s, 0 ≤ mass K θ k s := fun s => (mass_pos k s).le
  have hW : 0 < up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x :=
    mul_pos (up_pos _ _) (up_pos _ _)
  have hWk : up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x ≤
      up (ex l K θ) n k t * up (ex l K θ) n k x :=
    mul_le_mul (up_anti (ex_nonneg hl.le) (Nat.le_succ k) t)
      (up_anti (ex_nonneg hl.le) (Nat.le_succ k) x) (up_pos _ _).le (up_pos _ _).le
  have hX := cross_nonneg (K ^ (k + 1)) (psi K θ k) t x
  have hD := abs_nonneg (psi K θ k x - psi K θ k t)
  -- the value after joining the tree `p`
  have h1 : ∀ p : Bool × BinaryTree Unit, cr K θ l n k (put t p) (put x p) ≤
      ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
          up (ex (2 * l) K θ) n (k + 1) p.2) * cr K θ l n k t x +
        (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2) *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) +
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2 ^ 2) *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) := by
    intro p
    have hE0 := exp_pos (-(putDrop (psi K θ k) x p / K ^ (k + 1)))
    have hE1 : exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg
        (putDrop_nonneg (drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k) x p) hr.le))
    have hwt := up_psi_put_le (n := n) hp (k + 1) t p
    have hwx := up_psi_put_le (n := n) hp (k + 1) x p
    have hw := mul_le_mul hwt hwx (up_pos _ _).le
      (mul_pos (up_pos (e := ex l K θ) (n := n) (k + 1) t)
        (up_pos (e := ex l K θ) (n := n) (k + 1) p.2)).le
    have hv := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) p.2
    have hvp := hv0 p.2
    have hmp := hm0 p.2
    have hcr := cross_put (K ^ (k + 1)) (psi K θ k) htx p
    change cross (K ^ (k + 1)) (psi K θ k) (put t p) (put x p) =
      exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
        (cross (K ^ (k + 1)) (psi K θ k) t x + |psi K θ k x - psi K θ k t| * mass K θ k p.2) at hcr
    rw [cr, cr, hcr]
    generalize exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) = E at hE0 hE1 ⊢
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at hX ⊢
    generalize |psi K θ k x - psi K θ k t| = D at hD ⊢
    generalize mass K θ k p.2 = M at hmp ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) p.2 = V at hv hvp ⊢
    have hw' : up (ex l K θ) n (k + 1) (put t p) * up (ex l K θ) n (k + 1) (put x p) ≤
        V * (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x) := by
      rw [hv]
      refine hw.trans (le_of_eq ?_)
      ring
    generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hW hw' ⊢
    have hVW : 0 ≤ V * W := mul_nonneg hvp hW.le
    rw [← ENNReal.ofReal_mul (mul_nonneg hE0.le hvp), ← ENNReal.ofReal_mul (mul_nonneg hvp hmp),
      ← ENNReal.ofReal_mul (mul_nonneg hvp (sq_nonneg M)),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hvp hmp) (by positivity)) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 : (E * (X + D * M)) ^ 2 ≤ E * X ^ 2 + (2 * X * D * M + D ^ 2 * M ^ 2) := by
      have g1 : 0 ≤ 2 * X * D * M + D ^ 2 * M ^ 2 := by positivity
      have g2 : E ^ 2 ≤ E := by
        have := mul_le_mul_of_nonneg_left hE1 hE0.le
        linarith [sq E]
      have g3 := mul_le_mul_of_nonneg_right g2 (sq_nonneg X)
      have g4 := mul_le_mul_of_nonneg_right (g2.trans hE1) g1
      have e : (E * (X + D * M)) ^ 2 = E ^ 2 * X ^ 2 +
          E ^ 2 * (2 * X * D * M + D ^ 2 * M ^ 2) := by ring
      rw [e]
      linarith
    have f2 := mul_le_mul_of_nonneg_left hw' (sq_nonneg (E * (X + D * M)))
    have f3 := mul_le_mul_of_nonneg_right f1 hVW
    refine f2.trans (f3.trans (le_of_eq ?_))
    ring
  -- the mean value over `p`
  have h2 : lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x ≤
      (mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
          up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) * cr K θ l n k t x +
        (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) := by
    generalize ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
      |psi K θ k x - psi K θ k t| *
        (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) = P at h1 ⊢
    generalize ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
      (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)) = Q at h1 ⊢
    calc lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x
        ≤ mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
            up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p) * cr K θ l n k t x +
          (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2) *
              (ENNReal.ofReal Γ * P) +
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) p.2 * mass K θ k p.2 ^ 2) *
              (ENNReal.ofReal Γ * Q)) := by
          refine mix_mono fun p => ?_
          have h3 := mul_le_mul' (h1 p) (le_refl (gr K θ l n k κ (put x p)))
          refine h3.trans ?_
          rw [add_mul]
          refine add_le_add (le_of_eq (by ring)) ?_
          refine (mul_le_mul' le_rfl (hgr (put x p))).trans (le_of_eq (by ring))
      _ = (mix fun p => ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
            up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) * cr K θ l n k t x +
          (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s) * (ENNReal.ofReal Γ * P) +
            av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) *
              (ENNReal.ofReal Γ * Q)) := by
          rw [mix_add, mix_add, mix_mul_right, mix_mul_right, mix_mul_right,
            mix_snd fun s => ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s),
            mix_snd fun s => ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)]
          rfl
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' hg1 le_rfl) (mul_le_mul' hg2 le_rfl))
  -- the numbers
  have hgreen := green_eq (K := K) (θ := θ) hv0 k κ x
  have h3 : cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
        gr K θ l n k κ x) t x ≤
      cr K θ l n k t x * gr K θ l n k κ x + (2⁻¹ * cr K θ l n k t x + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x) := by
    have h4 : ENNReal.ofReal κ * (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) ≤
        2⁻¹ * cr K θ l n k t x + ENNReal.ofReal
          (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
            en K θ l n k t x := by
      rw [cr, en, ← sq_abs (psi K θ k x - psi K θ k t)]
      generalize up (ex l K θ) n k t * up (ex l K θ) n k x = W' at hWk ⊢
      generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hW hWk ⊢
      generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at hX ⊢
      generalize |psi K θ k x - psi K θ k t| = D at hD ⊢
      generalize K ^ (k + 1) = r at hr ⊢
      have hW0 := hW.le
      have hW0' := hW0.trans hWk
      rw [inv_two_eq, ← ENNReal.ofReal_mul hΓ, ← ENNReal.ofReal_mul hΓ,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hκ,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g1 := mul_nonneg (sq_nonneg (X - 2 * (κ * (192 * r) * Γ) * D)) hW0
      have g2 := mul_le_mul_of_nonneg_left hWk
        (show 0 ≤ (2 * (κ * (192 * r) * Γ) ^ 2 + κ * (192 / l * r ^ 3) * Γ) * D ^ 2 by positivity)
      linarith
    calc cr K θ l n k t x + ENNReal.ofReal κ * lift (fun t x => cr K θ l n k t x *
          gr K θ l n k κ x) t x
        ≤ cr K θ l n k t x + ENNReal.ofReal κ * _ := add_le_add le_rfl (mul_le_mul' le_rfl h2)
      _ = cr K θ l n k t x * (1 + ENNReal.ofReal κ * mix fun p =>
            ENNReal.ofReal (exp (-(putDrop (psi K θ k) x p / K ^ (k + 1))) *
              up (ex (2 * l) K θ) n (k + 1) p.2) * gr K θ l n k κ (put x p)) +
          ENNReal.ofReal κ * (ENNReal.ofReal (192 * K ^ (k + 1)) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (2 * cross (K ^ (k + 1)) (psi K θ k) t x *
              |psi K θ k x - psi K θ k t| *
                (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x))) +
          ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * (ENNReal.ofReal Γ *
            ENNReal.ofReal (|psi K θ k x - psi K θ k t| ^ 2 *
              (up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x)))) := by ring
      _ ≤ _ := add_le_add (le_of_eq (by rw [← hgreen])) h4
  -- half of the square is taken away on both sides
  have hfin : 2⁻¹ * cr K θ l n k t x ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) ENNReal.ofReal_ne_top
  refine (ENNReal.add_le_add_iff_left hfin).1 ?_
  calc 2⁻¹ * cr K θ l n k t x + (2⁻¹ * cr K θ l n k t x + ENNReal.ofReal κ *
        lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x)
      = (2⁻¹ + 2⁻¹) * cr K θ l n k t x + ENNReal.ofReal κ *
          lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x := by ring
    _ = cr K θ l n k t x + ENNReal.ofReal κ *
          lift (fun t x => cr K θ l n k t x * gr K θ l n k κ x) t x := by
        rw [ENNReal.inv_two_add_inv_two, one_mul]
    _ ≤ _ := h3
    _ = _ := by ring

/-- The squared sums `cross` for a rotation at the root. -/
theorem root_cross_le (hs : Small K θ l) {k : ℕ} (hk : k < n) :
    root (cr K θ l n k) ≤
      ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) * loss2 K θ l n k := by
  have hp := hs.params
  have hd := hs.double
  have hK0 : 0 < K := by linarith [hp.K_large]
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have hdrop := drop_psi_nonneg hK0 hp.θ_nonneg hp.θ_le k
  obtain ⟨-, hg2⟩ := up_two_mass_le hs hk
  have hv0 : ∀ s, 0 ≤ up (ex (2 * l) K θ) n (k + 1) s := fun s => (up_pos _ s).le
  -- the losses with the weights of the later scales
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0∞, (mean fun a => mean fun b => ENNReal.ofReal
      (drop (psi K θ k) a b ^ 2 *
        (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b))) = Λ := ⟨_, rfl⟩
  have hΛ1 : Λ ≤ loss2 K θ l n k := by
    rw [← hΛ]
    refine mean_mono fun a => mean_mono fun b => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (up_anti (ex_nonneg hd.l_pos.le) (Nat.le_succ k) a)
      (up_anti (ex_nonneg hd.l_pos.le) (Nat.le_succ k) b) (hv0 b) (up_pos _ _).le) (sq_nonneg _)
  -- one direction
  have key : ∀ (a b c t x : BinaryTree Unit),
      cross (K ^ (k + 1)) (psi K θ k) t x ≤
        drop (psi K θ k) b c * mass K θ k a + drop (psi K θ k) a b * mass K θ k c →
      up (ex l K θ) n (k + 1) t ≤ up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b *
        up (ex l K θ) n (k + 1) c →
      up (ex l K θ) n (k + 1) x ≤ up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b *
        up (ex l K θ) n (k + 1) c →
      cr K θ l n k t x ≤
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2)) := by
    intro a b c t x h1 h2 h3
    have hX := cross_nonneg (K ^ (k + 1)) (psi K θ k) t x
    have hwt := up_pos (e := ex l K θ) (n := n) (k + 1) t
    have hwx := up_pos (e := ex l K θ) (n := n) (k + 1) x
    have ha := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) a
    have hb := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) b
    have hc := up_two (K := K) (θ := θ) (l := l) (n := n) (k + 1) c
    have hva := hv0 a
    have hvb := hv0 b
    have hvc := hv0 c
    have hw := mul_le_mul h2 h3 hwx.le (hwt.le.trans h2)
    have hw' : up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x ≤
        up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b *
          up (ex (2 * l) K θ) n (k + 1) c := by
      rw [ha, hb, hc]
      refine hw.trans (le_of_eq ?_)
      ring
    have hmul := mul_pos hwt hwx
    rw [cr]
    generalize up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x = W at hw' hmul ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) a = A at hva hw' ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) b = B at hvb hw' ⊢
    generalize up (ex (2 * l) K θ) n (k + 1) c = C at hvc hw' ⊢
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X at h1 hX ⊢
    generalize drop (psi K θ k) b c = d₁ at h1 ⊢
    generalize drop (psi K θ k) a b = d₂ at h1 ⊢
    generalize mass K θ k a = M₁ at h1 ⊢
    generalize mass K θ k c = M₂ at h1 ⊢
    have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have f1 := pow_le_pow_left₀ hX h1 2
    have f2 : (d₁ * M₁ + d₂ * M₂) ^ 2 ≤ 2 * (d₁ * M₁) ^ 2 + 2 * (d₂ * M₂) ^ 2 := by
      linarith [sq_nonneg (d₁ * M₁ - d₂ * M₂)]
    have f3 := mul_le_mul (f1.trans f2) hw' hmul.le (by positivity)
    refine f3.trans (le_of_eq ?_)
    ring
  -- the mean value of the bound
  have hmean : (mean fun a => mean fun b => mean fun c =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) =
      4 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) := by
    have m1 : ∀ a b : BinaryTree Unit, (mean fun c =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) =
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          mean fun c => ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) := by
      intro a b
      rw [mean_add, mean_mul_left, mean_mul_left, mean_mul_left, mean_mul_left]
      rfl
    have m2 : ∀ a : BinaryTree Unit, (mean fun b =>
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
          mean fun c => ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
        2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2))) =
        2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) * Λ) +
        2 * ((mean fun b => ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
            (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b))) *
          av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) := by
      intro a
      rw [mean_add, mean_mul_left, mean_mul_left, mean_mul_left, mean_mul_right, hΛ]
    rw [mean_congr fun a => (mean_congr fun b => m1 a b).trans (m2 a), mean_add, mean_mul_left,
      mean_mul_right, mean_mul_left, mean_mul_right, hΛ]
    change 2 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) +
      2 * (Λ * av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2)) = _
    ring
  -- the weights of the two trees
  have w1 : ∀ a b c : BinaryTree Unit, up (ex l K θ) n (k + 1) ((a △ b) △ c) ≤
      up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b * up (ex l K θ) n (k + 1) c :=
    fun a b c => (up_psi_node_le hp (k + 1) (a △ b) c).trans
      (mul_le_mul_of_nonneg_right (up_psi_node_le hp (k + 1) a b) (up_pos _ _).le)
  have w2 : ∀ a b c : BinaryTree Unit, up (ex l K θ) n (k + 1) (a △ (b △ c)) ≤
      up (ex l K θ) n (k + 1) a * up (ex l K θ) n (k + 1) b * up (ex l K θ) n (k + 1) c :=
    fun a b c => ((up_psi_node_le hp (k + 1) a (b △ c)).trans
      (mul_le_mul_of_nonneg_left (up_psi_node_le hp (k + 1) b c) (up_pos _ _).le)).trans
        (mul_assoc _ _ _).ge
  calc root (cr K θ l n k)
      ≤ (mean fun a => mean fun b => mean fun c =>
          2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
            ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
          2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2))) +
        mean fun a => mean fun b => mean fun c =>
          2 * (ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) a * mass K θ k a ^ 2) *
            ENNReal.ofReal (drop (psi K θ k) b c ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) b * up (ex (2 * l) K θ) n (k + 1) c))) +
          2 * (ENNReal.ofReal (drop (psi K θ k) a b ^ 2 *
              (up (ex (2 * l) K θ) n (k + 1) a * up (ex (2 * l) K θ) n (k + 1) b)) *
            ENNReal.ofReal (up (ex (2 * l) K θ) n (k + 1) c * mass K θ k c ^ 2)) := by
        rw [← mean_add]
        refine mean_mono fun a => ?_
        rw [← mean_add]
        refine mean_mono fun b => ?_
        rw [← mean_add]
        exact mean_mono fun c => add_le_add
          (key a b c _ _ (cross_rot hr hdrop a b c) (w1 a b c) (w2 a b c))
          (key a b c _ _ (cross_rot_symm hr hdrop a b c) (w2 a b c) (w1 a b c))
    _ = 8 * (av (fun s => up (ex (2 * l) K θ) n (k + 1) s * mass K θ k s ^ 2) * Λ) := by
        rw [hmean]
        ring
    _ ≤ 8 * (ENNReal.ofReal (192 / l * (K ^ (k + 1)) ^ 3) * loss2 K θ l n k) :=
        mul_le_mul' le_rfl (mul_le_mul' hg2 hΛ1)
    _ = _ := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

/-- **The sum of all squared `cross`.** -/
theorem run_cross_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ Γ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal Γ) (L : ℕ) :
    run L (ENNReal.ofReal κ) (cr K θ l n k) ≤
      ENNReal.ofReal (16 * Γ * (192 / l * (K ^ (k + 1)) ^ 3)) * loss2 K θ l n k +
        ENNReal.ofReal (4 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
          2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ)) *
            run L (ENNReal.ofReal κ) (en K θ l n k) := by
  have hl := hs.params.l_pos
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have h1 := run_telescope (κ := ENNReal.ofReal κ) (A := fun t x => 2⁻¹ * cr K θ l n k t x)
    (H := fun t x => cr K θ l n k t x * gr K θ l n k κ x)
    (C := fun t x => ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          en K θ l n k t x) (cross_lift_le hs hk hκ hΓ hgr) L
  rw [run_mul, run_mul] at h1
  have h2 : root (fun t x => cr K θ l n k t x * gr K θ l n k κ x) ≤
      ENNReal.ofReal Γ * (ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
        loss2 K θ l n k) := by
    calc root (fun t x => cr K θ l n k t x * gr K θ l n k κ x)
        ≤ root (fun t x => ENNReal.ofReal Γ * cr K θ l n k t x) := root_le fun t x _ =>
          (mul_comm _ _).le.trans (mul_le_mul' (hgr x) le_rfl)
      _ = ENNReal.ofReal Γ * root (cr K θ l n k) := root_mul _ _
      _ ≤ _ := mul_le_mul' le_rfl (root_cross_le hs hk)
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  calc run L (ENNReal.ofReal κ) (cr K θ l n k)
      = 2 * (2⁻¹ * run L (ENNReal.ofReal κ) (cr K θ l n k)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (ENNReal.ofReal Γ * (ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
          loss2 K θ l n k) + ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          run L (ENNReal.ofReal κ) (en K θ l n k)) :=
        mul_le_mul' le_rfl (h1.trans (add_le_add h2 le_rfl))
    _ = ENNReal.ofReal 2 * ENNReal.ofReal Γ * ENNReal.ofReal (8 * (192 / l * (K ^ (k + 1)) ^ 3)) *
          loss2 K θ l n k + ENNReal.ofReal 2 * ENNReal.ofReal
        (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 + κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) *
          run L (ENNReal.ofReal κ) (en K θ l n k) := by
        rw [e2]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul two_pos.le,
          show 2 * Γ * (8 * (192 / l * (K ^ (k + 1)) ^ 3)) =
            16 * Γ * (192 / l * (K ^ (k + 1)) ^ 3) by ring,
          show 2 * (2 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
              κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) =
            4 * (κ * (192 * K ^ (k + 1)) * Γ) ^ 2 +
              2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * Γ) by ring]

end Cross

section Rates

variable {K θ l : ℝ} {n : ℕ}

/-- The growth rates that are allowed at the scale `k`. -/
noncomputable def kap (K : ℝ) (k : ℕ) : ℝ := 1 + K⁻¹ ^ k / 64

theorem inv_pow_bounds (hK : 38400 ≤ K) (k : ℕ) :
    0 < K⁻¹ ^ k ∧ K⁻¹ ^ k ≤ 1 ∧ 38400 * K⁻¹ ^ (k + 1) ≤ K⁻¹ ^ k := by
  have hK0 : 0 < K := by linarith
  have h1 : 0 < K⁻¹ ^ k := pow_pos (inv_pos.2 hK0) k
  have h2 : K⁻¹ ≤ 1 / 38400 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hK
  refine ⟨h1, pow_le_one₀ (inv_pos.2 hK0).le (h2.trans (by norm_num)), ?_⟩
  have h3 := mul_le_mul_of_nonneg_left h2 h1.le
  rw [pow_succ]
  linarith

theorem kap_first {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) :
    (1 + q / 64) * exp (-(q / 16)) ≤ 1 - q / 64 := by
  have h2 := exp_neg_add_le (x := q / 16) (by positivity)
  rw [show (q / 16) ^ 2 / 2 = q ^ 2 / 512 by ring] at h2
  have h3 : exp (-(q / 16)) ≤ 1 - q / 16 + q ^ 2 / 512 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + q / 64 by positivity)
  have h5 : q ^ 2 ≤ q := by
    have := mul_le_mul_of_nonneg_left h1 h0.le
    linarith [sq q]
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h1) h0.le
  have e : (1 + q / 64) * (1 - q / 16 + q ^ 2 / 512) =
      1 - 3 / 64 * q + q ^ 2 / 1024 + q * q ^ 2 / 32768 := by ring
  rw [e] at h4
  linarith

theorem kap_third {p q : ℝ} (h0 : 0 < q) (h1 : p ≤ 1) (hpq : 38400 * q ≤ p) :
    (1 + q / 64) ^ 2 / (1 + p / 64) ≤ 1 - p / 256 := by
  have hp0 : 0 < p := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h5 : q ^ 2 ≤ q := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 1 by linarith) h0.le
    linarith [sq q]
  have h6 : p ^ 2 ≤ p := by
    have := mul_le_mul_of_nonneg_left h1 hp0.le
    linarith [sq p]
  have e1 : (1 + q / 64) ^ 2 = 1 + q / 32 + q ^ 2 / 4096 := by ring
  have e2 : (1 - p / 256) * (1 + p / 64) = 1 + 3 / 256 * p - p ^ 2 / 16384 := by ring
  rw [e1, e2]
  linarith

theorem gr_le (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 < c)
    (hκc : κ * exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 - c) (s : BinaryTree Unit) :
    gr K θ l n k κ s ≤ ENNReal.ofReal (2 / c) := by
  have hK := hs.params.K_large
  have hq2 := (inv_pow_bounds hK (k + 1)).2.2
  refine green_le hs.params (one_le_up_psi hs.double (k + 1))
    ((up_two_le hs (Nat.succ_le_of_lt hk)).trans (ENNReal.ofReal_le_ofReal ?_)) hκ hc hκc s
  have hq3 : 0 ≤ K⁻¹ ^ (k + 1 + 1) := (inv_pow_bounds hK (k + 1 + 1)).1.le
  have h1 := mul_le_mul_of_nonneg_right (show 384 * l ≤ 384 by linarith [hs.l_small]) hq3
  linarith

/-- The sum of all squared `cross` in the units of the scale. -/
theorem cross_scale (hs : Small K θ l) {k : ℕ} (hk : k < n) {κ g C : ℝ} (hκ : 0 ≤ κ)
    (hκ2 : κ ≤ 2) (hκk : κ ≤ kap K k) (hg : 0 ≤ g)
    (hgr : ∀ s, gr K θ l n k κ s ≤ ENNReal.ofReal (g * K ^ (k + 1)))
    (hC : 3072 * (g / l) + 589824 * g ^ 2 ≤ C) (L : ℕ) :
    run L (ENNReal.ofReal κ) (cr K θ l n k) ≤ ENNReal.ofReal (C * (K ^ (k + 1)) ^ 4) *
      (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hl := hs.params.l_pos
  have hr : 0 < K ^ (k + 1) := by linarith [hs.params.r_large k]
  have h1 := run_cross_le hs hk hκ (mul_nonneg hg hr.le) hgr L
  have hgl : 0 ≤ g / l := div_nonneg hg hl.le
  have hA : 16 * (g * K ^ (k + 1)) * (192 / l * (K ^ (k + 1)) ^ 3) ≤ C * (K ^ (k + 1)) ^ 4 := by
    have e : 16 * (g * K ^ (k + 1)) * (192 / l * (K ^ (k + 1)) ^ 3) =
        3072 * (g / l) * (K ^ (k + 1)) ^ 4 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg g]) (pow_pos hr 4).le
  have hB : 4 * (κ * (192 * K ^ (k + 1)) * (g * K ^ (k + 1))) ^ 2 +
      2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * (g * K ^ (k + 1))) ≤ C * (K ^ (k + 1)) ^ 4 := by
    have e : 4 * (κ * (192 * K ^ (k + 1)) * (g * K ^ (k + 1))) ^ 2 +
        2 * (κ * (192 / l * (K ^ (k + 1)) ^ 3) * (g * K ^ (k + 1))) =
        (147456 * (κ ^ 2 * g ^ 2) + 384 * (κ * (g / l))) * (K ^ (k + 1)) ^ 4 := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (pow_pos hr 4).le
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hκ2 2) (sq_nonneg g)
    have h3 := mul_le_mul_of_nonneg_right hκ2 hgl
    linarith
  refine (h1.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA) le_rfl)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hB)
      (run_le_run (ENNReal.ofReal_le_ofReal hκk) L _)))).trans (le_of_eq ?_)
  ring

theorem one_le_kap (hK : 38400 ≤ K) (k : ℕ) : 1 ≤ kap K k := by
  rw [kap]
  linarith [(inv_pow_bounds hK k).1]

theorem kap_le_two (hK : 38400 ≤ K) (k : ℕ) : kap K k ≤ 2 := by
  rw [kap]
  linarith [(inv_pow_bounds hK k).2.1]

theorem kap_succ_le (hK : 38400 ≤ K) (k : ℕ) : kap K (k + 1) ≤ kap K k := by
  rw [kap, kap]
  linarith [(inv_pow_bounds hK (k + 1)).1, (inv_pow_bounds hK k).2.2]

theorem cr_first (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1))) (cr K θ l n k) ≤
      ENNReal.ofReal (100000000 / l * (K ^ (k + 1)) ^ 4) *
        (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hK := hs.params.K_large
  have hl := hs.params.l_pos
  have hκ := one_le_kap hK (k + 1)
  obtain ⟨h0, h1, -⟩ := inv_pow_bounds hK (k + 1)
  refine cross_scale hs hk (zero_le_one.trans hκ) (kap_le_two hK (k + 1)) (kap_succ_le hK k)
    (g := 128) (by norm_num) (fun s => ?_) ?_ L
  · have h2 := gr_le hs hk (zero_le_one.trans hκ) (div_pos h0 (by norm_num)) (kap_first h0 h1) s
    have e : 2 / (K⁻¹ ^ (k + 1) / 64) = 128 * K ^ (k + 1) := by
      rw [inv_pow, show 2 / ((K ^ (k + 1))⁻¹ / 64) = 128 * ((K ^ (k + 1))⁻¹)⁻¹ by ring, inv_inv]
    rwa [e] at h2
  · have h2 : 128 ≤ 1 / l := by
      rw [le_div_iff₀ hl]
      linarith [hs.l_small]
    have e1 : 3072 * (128 / l) = 393216 * (1 / l) := by ring
    have e2 : 100000000 / l = 100000000 * (1 / l) := by ring
    rw [e1, e2]
    linarith

theorem cr_third (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1) ^ 2 / kap K k)) (cr K θ l n k) ≤
      ENNReal.ofReal (10000000 / (l * K) * (K ^ (k + 1)) ^ 4) *
        (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hK := hs.params.K_large
  have hK0 : 0 < K := by linarith
  have hl := hs.params.l_pos
  have hκ := one_le_kap hK k
  have hκ0 : 0 ≤ kap K (k + 1) ^ 2 / kap K k := div_nonneg (sq_nonneg _) (by linarith)
  have h0 := (inv_pow_bounds hK (k + 1)).1
  obtain ⟨h3, h1, h2⟩ := inv_pow_bounds hK k
  have h4 : kap K (k + 1) ^ 2 / kap K k ≤ 1 - K⁻¹ ^ k / 256 := kap_third h0 h1 h2
  refine cross_scale hs hk hκ0 (by linarith) (by linarith) (g := 512 / K) (by positivity)
    (fun s => ?_) ?_ L
  · have h5 : exp (-(K⁻¹ ^ (k + 1) / 16)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg h0.le (by norm_num)))
    have h6 := mul_le_mul_of_nonneg_left h5 hκ0
    have h7 := gr_le hs hk hκ0 (div_pos h3 (show (0 : ℝ) < 256 by norm_num)) (by linarith) s
    have e : 2 / (K⁻¹ ^ k / 256) = 512 / K * K ^ (k + 1) := by
      have e1 : 512 / K * K ^ (k + 1) = 512 * K ^ k * (K⁻¹ * K) := by
        rw [pow_succ]
        ring
      rw [e1, inv_mul_cancel₀ hK0.ne', inv_pow,
        show 2 / ((K ^ k)⁻¹ / 256) = 512 * ((K ^ k)⁻¹)⁻¹ by ring, inv_inv, mul_one]
    rwa [e] at h7
  · have h5 : 128 ≤ 1 / l := by
      rw [le_div_iff₀ hl]
      linarith [hs.l_small]
    have h6 : 1 / K ≤ 1 / 38400 := one_div_le_one_div_of_le (by norm_num) hK
    have h7 : 0 ≤ 1 / K := by positivity
    have h8 := mul_le_mul_of_nonneg_right h6 h7
    have h9 := mul_le_mul_of_nonneg_right h5 h7
    have e1 : 3072 * (512 / K / l) = 1572864 * (1 / l * (1 / K)) := by ring
    have e2 : 589824 * (512 / K) ^ 2 = 154618822656 * (1 / K * (1 / K)) := by ring
    have e3 : 10000000 / (l * K) = 10000000 * (1 / l * (1 / K)) := by ring
    rw [e1, e2, e3]
    linarith

end Rates

section Step

variable {K θ l : ℝ} {n : ℕ}

theorem run_two_cross_le {T : ℝ} (hT : 0 ≤ T) {k : ℕ} {F : Pairs}
    (hF : ∀ t x, F t x ≤
      ENNReal.ofReal T * cr K θ l n k t x + ENNReal.ofReal T * cr K θ l n k x t)
    (κ : ℝ≥0∞) (L : ℕ) : run L κ F ≤ ENNReal.ofReal (2 * T) * run L κ (cr K θ l n k) := by
  have h1 : run L κ (fun t x => ENNReal.ofReal T * cr K θ l n k x t) =
      ENNReal.ofReal T * run L κ (cr K θ l n k) := by
    rw [← run_swap (cr K θ l n k)]
    exact run_mul _ (fun t x => cr K θ l n k x t) L
  have h2 : run L κ (fun t x => ENNReal.ofReal T * cr K θ l n k t x) =
      ENNReal.ofReal T * run L κ (cr K θ l n k) := run_mul _ (cr K θ l n k) L
  calc run L κ F
      ≤ run L κ (fun t x =>
          ENNReal.ofReal T * cr K θ l n k t x + ENNReal.ofReal T * cr K θ l n k x t) :=
        run_le (fun t x _ => hF t x) L
    _ = ENNReal.ofReal T * run L κ (cr K θ l n k) + ENNReal.ofReal T * run L κ (cr K θ l n k) := by
        rw [run_add (fun t x => ENNReal.ofReal T * cr K θ l n k t x)
          (fun t x => ENNReal.ofReal T * cr K θ l n k x t), h1, h2]
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hT hT, two_mul]

/-- The numbers in the part of the step that comes from `cross`. -/
theorem numbers_cross {p : ℝ} (hs : Small K θ l) (hp : p ≤ 100 * θ ^ 2) :
    p * (400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K))) ≤ θ / 1000 := by
  have hl := hs.params.l_pos
  have hθ := hs.θ_pos
  have hK0 : 0 < K := by linarith [hs.params.K_large]
  have h1 : θ * (1 / l) ≤ 1 / 64000000000000 := by
    rw [mul_one_div, div_le_iff₀ hl]
    linarith [hs.θ_small]
  have h2 : 1 / (l * K) ≤ 1 / 256000000000000 :=
    one_div_le_one_div_of_le (by norm_num) hs.K_big
  have h3 := mul_le_mul_of_nonneg_right hp
    (show 0 ≤ 400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K)) by positivity)
  have e : 100 * θ ^ 2 * (400000000 / l + (θ / 8)⁻¹ * (40000000 / (l * K))) =
      40000000000 * (θ * (θ * (1 / l))) + 32000000000 * (θ * (θ * θ⁻¹) * (1 / (l * K))) := by ring
  rw [e, mul_inv_cancel₀ hθ.ne', mul_one] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hθ.le
  have h5 := mul_le_mul_of_nonneg_left h2 hθ.le
  linarith

/-- **The step to the next scale.** -/
theorem energy_step (hs : Small K θ l) {k : ℕ} (hk : k < n) (L : ℕ) :
    run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n (k + 1)) ≤
      ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2) *
          run L (ENNReal.ofReal (kap K k)) (en K θ l n k) +
        ENNReal.ofReal (θ / 1000) *
          (run L (ENNReal.ofReal (kap K k)) (en K θ l n k) + loss2 K θ l n k) := by
  have hp := hs.params
  have hK := hp.K_large
  have hK0 : 0 < K := by linarith
  have hl := hp.l_pos
  have hθ := hs.θ_pos
  have hr : 0 < K ^ (k + 1) := pow_pos hK0 _
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hp.θ_le
  have hκ1 := one_le_kap hK (k + 1)
  have hκ2 := one_le_kap hK k
  -- the factor in front of `cross`
  obtain ⟨T, hT⟩ : ∃ T, θ / (nor K θ k * K ^ (k + 1)) = T := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [← hT]
    exact div_nonneg hθ.le (mul_nonneg (nor_nonneg k) hr.le)
  have hT2 : T ^ 2 * (K ^ (k + 1)) ^ 4 ≤ 100 * θ ^ 2 := by
    have hN := mul_le_mul_of_nonneg_right (level hp k).lower hr.le
    have hN0 : 0 < nor K θ k * K ^ (k + 1) := lt_of_lt_of_le (by positivity) hN
    have h1 : T * (nor K θ k * K ^ (k + 1)) = θ := by
      rw [← hT, div_mul_cancel₀ _ hN0.ne']
    have h2 := mul_le_mul_of_nonneg_left hN hT0
    rw [h1] at h2
    have h3 : T * (K ^ (k + 1)) ^ 2 ≤ 10 * θ := by
      have e : T * (1 / 10 * K ^ (k + 1) * K ^ (k + 1)) = T * (K ^ (k + 1)) ^ 2 / 10 := by ring
      rw [e] at h2
      linarith
    have h4 := pow_le_pow_left₀ (mul_nonneg hT0 (sq_nonneg _)) h3 2
    have e1 : (T * (K ^ (k + 1)) ^ 2) ^ 2 = T ^ 2 * (K ^ (k + 1)) ^ 4 := by ring
    have e2 : (10 * θ) ^ 2 = 100 * θ ^ 2 := by ring
    rwa [e1, e2] at h4
  -- the two parts of the change
  obtain ⟨W, hW⟩ : ∃ W : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, W t x =
      up (ex l K θ) n (k + 1) t * up (ex l K θ) n (k + 1) x := ⟨_, fun _ _ => rfl⟩
  have hW0 : ∀ t x, 0 ≤ W t x := fun t x => by
    rw [hW]
    exact (mul_pos (up_pos _ _) (up_pos _ _)).le
  obtain ⟨E, hE⟩ : ∃ E : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, E t x =
      exp (l * (mass K θ k t + mass K θ k x) / (K ^ (k + 1)) ^ 2 / 2) := ⟨_, fun _ _ => rfl⟩
  have hE0 : ∀ t x, 0 ≤ E t x := fun t x => by
    rw [hE]
    exact (exp_pos _).le
  have hWE : ∀ t x, W t x * E t x ^ 2 = up (ex l K θ) n k t * up (ex l K θ) n k x := by
    intro t x
    have h1 : E t x ^ 2 = exp (ex l K θ k t) * exp (ex l K θ k x) := by
      rw [hE, sq, ← exp_add, ← exp_add, ex, ex]
      congr 1
      ring
    rw [hW, h1, up_eq hk t, up_eq hk x]
    ring
  obtain ⟨a, ha⟩ : ∃ a : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, a t x =
      (1 - θ) * |psi K θ k x - psi K θ k t| * (√(W t x) * E t x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : BinaryTree Unit → BinaryTree Unit → ℝ, ∀ t x, b t x =
      T * (cross (K ^ (k + 1)) (psi K θ k) t x + cross (K ^ (k + 1)) (psi K θ k) x t) *
        √(W t x) := ⟨_, fun _ _ => rfl⟩
  have hF : ∀ t x, t.numNodes = x.numNodes →
      en K θ l n (k + 1) t x ≤ ENNReal.ofReal ((a t x + b t x) ^ 2) := by
    intro t x htx
    have h1 := abs_next_sub_le (ψ := psi K θ k) hp.θ_nonneg hp.θ_le (nor_nonneg (K := K) (θ := θ) k)
      hr htx
    change |psi K θ (k + 1) x - psi K θ (k + 1) t| ≤ |psi K θ k x - psi K θ k t| *
      (1 - θ + θ / (nor K θ k * K ^ (k + 1)) * (mass K θ k t + mass K θ k x)) +
        θ / (nor K θ k * K ^ (k + 1)) *
          (cross (K ^ (k + 1)) (psi K θ k) t x + cross (K ^ (k + 1)) (psi K θ k) x t) at h1
    have h2 := mul_le_mul_of_nonneg_left
      (factor_le hs k (add_pos (mass_pos (K := K) (θ := θ) k t) (mass_pos k x)).le)
      (abs_nonneg (psi K θ k x - psi K θ k t))
    rw [← hE] at h2
    rw [hT] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right (h1.trans (add_le_add h2 le_rfl))
      (Real.sqrt_nonneg (W t x))
    have h4 : |psi K θ (k + 1) x - psi K θ (k + 1) t| * √(W t x) ≤ a t x + b t x := by
      refine h3.trans (le_of_eq ?_)
      rw [ha, hb]
      ring
    have h5 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) h4 2
    rw [mul_pow, sq_abs, Real.sq_sqrt (hW0 t x), hW] at h5
    exact ENNReal.ofReal_le_ofReal h5
  have ha2 : ∀ t x, ENNReal.ofReal (a t x ^ 2) =
      ENNReal.ofReal ((1 - θ) ^ 2) * en K θ l n k t x := by
    intro t x
    rw [en, ← ENNReal.ofReal_mul (sq_nonneg _), ← hWE, ha]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hW0 t x)]
    ring
  have hb2 : ∀ t x, ENNReal.ofReal (b t x ^ 2) ≤
      ENNReal.ofReal (2 * T ^ 2) * cr K θ l n k t x +
        ENNReal.ofReal (2 * T ^ 2) * cr K θ l n k x t := by
    intro t x
    have hT3 : 0 ≤ 2 * T ^ 2 := by positivity
    rw [cr, cr, ← hW, ← hW, ← ENNReal.ofReal_mul hT3, ← ENNReal.ofReal_mul hT3,
      ← ENNReal.ofReal_add (mul_nonneg hT3 (mul_nonneg (sq_nonneg _) (hW0 t x)))
        (mul_nonneg hT3 (mul_nonneg (sq_nonneg _) (hW0 x t))), hb]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : W x t = W t x := by rw [hW, hW, mul_comm]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hW0 t x), e]
    generalize cross (K ^ (k + 1)) (psi K θ k) t x = X
    generalize cross (K ^ (k + 1)) (psi K θ k) x t = Y
    have h1 := mul_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg (X - Y))) (hW0 t x)
    linarith
  -- the sums
  have hκ0 : 0 < kap K k := by linarith
  have hκ3 : 0 < kap K (k + 1) ^ 2 / kap K k := div_pos (pow_pos (by linarith) 2) hκ0
  have h1 := run_sq_add (κ₁ := kap K (k + 1)) (κ₂ := kap K k)
    (κ₃ := kap K (k + 1) ^ 2 / kap K k) (η := θ / 8) (by linarith) hκ0 hκ3
    (by positivity) (mul_div_cancel₀ _ hκ0.ne').symm hF L
  have hA : ∀ κ : ℝ≥0∞, run L κ (fun t x => ENNReal.ofReal (a t x ^ 2)) =
      ENNReal.ofReal ((1 - θ) ^ 2) * run L κ (en K θ l n k) := by
    intro κ
    rw [← run_mul]
    exact congrArg (run L κ) (funext fun t => funext fun x => ha2 t x)
  have hB : ∀ κ : ℝ≥0∞, run L κ (fun t x => ENNReal.ofReal (b t x ^ 2)) ≤
      ENNReal.ofReal (2 * (2 * T ^ 2)) * run L κ (cr K θ l n k) := fun κ =>
    run_two_cross_le (by positivity) hb2 κ L
  rw [hA, hA] at h1
  have h2 : run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n k) ≤
      run L (ENNReal.ofReal (kap K k)) (en K θ l n k) :=
    run_le_run (ENNReal.ofReal_le_ofReal (kap_succ_le hK k)) L _
  have h3 := (hB _).trans (mul_le_mul' (le_refl (ENNReal.ofReal (2 * (2 * T ^ 2))))
    (cr_first hs hk L))
  have h4 := (hB _).trans (mul_le_mul' (le_refl (ENNReal.ofReal (2 * (2 * T ^ 2))))
    (cr_third hs hk L))
  refine h1.trans ?_
  generalize run L (ENNReal.ofReal (kap K k)) (en K θ l n k) = D at h2 h3 h4 ⊢
  generalize loss2 K θ l n k = M at h3 h4 ⊢
  refine add_le_add ?_ ?_
  · refine (add_le_add (mul_le_mul' le_rfl h2) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (show 0 ≤ 1 + θ / 8 by positivity),
      ENNReal.ofReal_add zero_le_one (show 0 ≤ θ / 8 by positivity), ENNReal.ofReal_one]
    ring
  · refine (add_le_add h3 (mul_le_mul' le_rfl h4)).trans ?_
    have hx : 0 ≤ 2 * (2 * T ^ 2) := by positivity
    have hη : 0 ≤ (θ / 8)⁻¹ := by positivity
    have hy : 0 ≤ 100000000 / l * (K ^ (k + 1)) ^ 4 := by positivity
    have hz : 0 ≤ 10000000 / (l * K) * (K ^ (k + 1)) ^ 4 := by positivity
    calc ENNReal.ofReal (2 * (2 * T ^ 2)) *
          (ENNReal.ofReal (100000000 / l * (K ^ (k + 1)) ^ 4) * (D + M)) +
        ENNReal.ofReal (θ / 8)⁻¹ * (ENNReal.ofReal (2 * (2 * T ^ 2)) *
          (ENNReal.ofReal (10000000 / (l * K) * (K ^ (k + 1)) ^ 4) * (D + M)))
        = ENNReal.ofReal (2 * (2 * T ^ 2) * (100000000 / l * (K ^ (k + 1)) ^ 4) +
            (θ / 8)⁻¹ * (2 * (2 * T ^ 2) * (10000000 / (l * K) * (K ^ (k + 1)) ^ 4))) *
              (D + M) := by
          rw [ENNReal.ofReal_add (mul_nonneg hx hy) (mul_nonneg hη (mul_nonneg hx hz)),
            ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hη, ENNReal.ofReal_mul hx]
          ring
      _ ≤ ENNReal.ofReal (θ / 1000) * (D + M) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          refine le_trans (le_of_eq ?_) (numbers_cross hs hT2)
          ring

/-- **The energy at all scales.** -/
theorem energy_le (hs : Small K θ l) (L : ℕ) : ∀ k, k ≤ n →
    run L (ENNReal.ofReal (kap K k)) (en K θ l n k) ≤ ENNReal.ofReal (4 * (1 - θ) ^ k) := by
  have hθ := hs.θ_pos
  have hθ1 := hs.θ_half
  have h1θ : 0 ≤ 1 - θ := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : ∀ t x, en K θ l n 0 t x = 0 := by
      intro t x
      rw [en, psi_zero, psi_zero, sub_self, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
    have h2 : run L (ENNReal.ofReal (kap K 0)) (en K θ l n 0) ≤
        run L (ENNReal.ofReal (kap K 0)) (fun t x => 0 * en K θ l n 0 t x) :=
      run_le (fun t x _ => (h1 t x).le.trans zero_le) L
    rw [run_mul 0 (en K θ l n 0) L, zero_mul] at h2
    exact h2.trans zero_le
  | succ k ih =>
    intro hk
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 := loss2_le hs k (Nat.le_of_succ_le hk)
    have hx : 0 ≤ (1 - θ) ^ k := pow_nonneg h1θ k
    have hx1 : (1 - θ) ^ k ≤ 1 := pow_le_one₀ h1θ (by linarith)
    have h3 : (1 + θ / 8) * (1 - θ) ^ 2 + θ / 1000 * 2 ≤ 1 - θ := by
      have h4 : (1 + θ / 8) * (1 - θ) ≤ 1 - 7 / 8 * θ := by linarith [sq_nonneg θ]
      have h5 := mul_le_mul_of_nonneg_right h4 h1θ
      have h6 := mul_le_mul_of_nonneg_left hθ1 hθ.le
      have e : (1 + θ / 8) * (1 - θ) ^ 2 = (1 + θ / 8) * (1 - θ) * (1 - θ) := by ring
      rw [e]
      linarith
    rw [show (1 - θ) ^ (k + 1) = (1 - θ) ^ k * (1 - θ) from pow_succ _ _]
    generalize (1 - θ) ^ k = y at hx hx1 h1 h2 ⊢
    calc run L (ENNReal.ofReal (kap K (k + 1))) (en K θ l n (k + 1))
        ≤ ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2) * ENNReal.ofReal (4 * y) +
            ENNReal.ofReal (θ / 1000) * (ENNReal.ofReal (4 * y) + ENNReal.ofReal (4 * y ^ 2)) :=
          (energy_step hs (Nat.lt_of_succ_le hk) L).trans (add_le_add (mul_le_mul' le_rfl h1)
            (mul_le_mul' le_rfl (add_le_add h1 h2)))
      _ = ENNReal.ofReal ((1 + θ / 8) * (1 - θ) ^ 2 * (4 * y) +
            θ / 1000 * (4 * y + 4 * y ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (4 * (y * (1 - θ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 := mul_le_mul_of_nonneg_left hx1 hx
          have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ θ / 1000 * 4 by positivity)
          have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * y by positivity)
          linarith

/-- **The energy of `psi` over all rotations of a random tree.** -/
theorem rotations_le (hs : Small K θ l) (n L : ℕ) :
    (meanTo L fun t => ∑ x ∈ nb t, ENNReal.ofReal ((psi K θ n x - psi K θ n t) ^ 2)) ≤
      ENNReal.ofReal ((1 - θ) ^ n) := by
  have hK := hs.params.K_large
  have h1 := energy_le (n := n) hs L n le_rfl
  have h2 : run L 1 (fun t x => ENNReal.ofReal ((psi K θ n x - psi K θ n t) ^ 2)) ≤
      run L (ENNReal.ofReal (kap K n)) (en K θ l n n) := by
    refine (run_le (fun t x _ => le_of_eq ?_) L).trans
      (run_le_run (ENNReal.one_le_ofReal.2 (one_le_kap hK n)) L _)
    rw [en, up_top, up_top, mul_one, mul_one]
  refine (meanTo_nb_le L _).trans ((mul_le_mul' le_rfl (h2.trans h1)).trans (le_of_eq ?_))
  rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- **The squared losses of `psi`.** -/
theorem losses_le (hs : Small K θ l) (n : ℕ) :
    (mean fun a => mean fun b => ENNReal.ofReal (drop (psi K θ n) a b ^ 2)) ≤
      ENNReal.ofReal (4 * ((1 - θ) ^ n) ^ 2) := by
  refine le_trans (le_of_eq ?_) (loss2_le (n := n) hs n le_rfl)
  rw [loss2]
  exact mean_congr fun a => mean_congr fun b => by rw [up_top, up_top, mul_one, mul_one]

end Step

end GroupApproximation.FlipWalk.PowerAll

end

section

/-!
# Functions of trees that change little under rotations exist

`profilesExist` proves `ProfilesExist`. The function for the number `R` is `psi K θ n`, for fixed `K`
and `θ` and the largest `n` with `38400 / l * K ^ n ≤ R`. Its mean value is 1 and its mean square is
at most `R` (`level`), and its squared changes are at most of the order `(1 - θ) ^ n`
(`rotations_le`, `losses_le`), which is a negative power of `R`.
-/

set_option autoImplicit false

namespace GroupApproximation.FlipWalk.PowerAll

open Finset Real Filter Topology
open scoped BinaryTree ENNReal

section Exchange

variable {ψ : BinaryTree Unit → ℝ}

/-- An exchange of the branches at one node only permutes the heights of the leaves. -/
theorem sum_height_swap (hψ : ∀ t t', Swap t t' → ψ t = ψ t') {t t' : BinaryTree Unit}
    (hs : Swap t t') : ∀ G : ℝ → ℝ, ∑ h ∈ range (t.numNodes + 1), G (height ψ t h) =
      ∑ h ∈ range (t'.numNodes + 1), G (height ψ t' h) := by
  have hnode : ∀ (a b : BinaryTree Unit) (G : ℝ → ℝ),
      ∑ h ∈ range ((a △ b).numNodes + 1), G (height ψ (a △ b) h) =
        ∑ h ∈ range (a.numNodes + 1), G (height ψ a h + drop ψ a b) +
          ∑ h ∈ range (b.numNodes + 1), G (height ψ b h + drop ψ a b) := by
    intro a b G
    rw [sum_leaves a b fun h => G (height ψ (a △ b) h)]
    congr 1
    · refine sum_congr rfl fun h hh => ?_
      rw [height_left ψ a b (Nat.lt_succ_iff.1 (mem_range.1 hh))]
    · exact sum_congr rfl fun h _ => by rw [height_right]
  induction hs with
  | root l r =>
    intro G
    have e : drop ψ l r = drop ψ r l := by
      rw [drop, drop, hψ _ _ (Swap.root l r), add_comm (ψ l)]
    rw [hnode l r G, hnode r l G, e, add_comm]
  | @left l l' r hs ih =>
    intro G
    have e : drop ψ l r = drop ψ l' r := by
      rw [drop, drop, hψ _ _ hs, hψ _ _ (Swap.left r hs)]
    rw [hnode l r G, hnode l' r G, e, ih fun y => G (y + drop ψ l' r)]
  | @right l r r' hs ih =>
    intro G
    have e : drop ψ l r = drop ψ l r' := by
      rw [drop, drop, hψ _ _ hs, hψ _ _ (Swap.right l hs)]
    rw [hnode l r G, hnode l r' G, e, ih fun y => G (y + drop ψ l r')]

theorem psi_swap (K θ : ℝ) : ∀ (k : ℕ) (t t' : BinaryTree Unit), Swap t t' →
    psi K θ k t = psi K θ k t'
  | 0, _, _, _ => rfl
  | k + 1, t, t', h => by
    have h1 : count (K ^ (k + 1)) (psi K θ k) t = count (K ^ (k + 1)) (psi K θ k) t' :=
      sum_height_swap (psi_swap K θ k) h fun y => kern (y / K ^ (k + 1))
    rw [psi_succ, next, next, psi_swap K θ k t t' h, h1]

end Exchange

section Sums

variable {F : BinaryTree Unit → ℝ}

theorem nonneg_level (hF : ∀ t, 0 ≤ F t) (i : ℕ) : 0 ≤ FlipWalk.level F i := by
  rw [FlipWalk.level]
  exact div_nonneg (sum_nonneg fun t _ => hF t) (by positivity)

theorem ofReal_level (hF : ∀ t, 0 ≤ F t) (i : ℕ) :
    ENNReal.ofReal (FlipWalk.level F i) =
      2⁻¹ * ∑ t ∈ trees i, wt t * ENNReal.ofReal (F t) := by
  have h1 : ∀ t ∈ trees i, wt t = ENNReal.ofReal (2⁻¹ ^ (2 * i + 1)) := by
    intro t ht
    rw [wt, BinaryTree.mem_treesOfNumNodesEq.1 ht, inv_two_eq,
      ← ENNReal.ofReal_pow (by norm_num)]
  have h2 : ∑ t ∈ trees i, wt t * ENNReal.ofReal (F t) =
      ENNReal.ofReal (2⁻¹ ^ (2 * i + 1) * ∑ t ∈ trees i, F t) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun t _ => hF t, mul_sum]
    exact sum_congr rfl fun t ht => by rw [h1 t ht]
  have e : (2 : ℝ)⁻¹ ^ (2 * i + 1) * 2⁻¹ = (4 ^ (i + 1))⁻¹ := by
    rw [← pow_succ, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, pow_mul, ← inv_pow,
      show ((2 : ℝ)⁻¹) ^ 2 = 4⁻¹ by norm_num]
  rw [h2, inv_two_eq, ← ENNReal.ofReal_mul (by norm_num), FlipWalk.level, div_eq_mul_inv, ← e]
  congr 1
  ring

theorem meanTo_eq_sum (L : ℕ) (f : BinaryTree Unit → ℝ≥0∞) :
    meanTo L f = ∑ i ∈ range (L + 1), ∑ t ∈ trees i, wt t * f t := by
  have hd : Set.PairwiseDisjoint (↑(range (L + 1)) : Set ℕ) trees := by
    intro i _ j _ hij
    change Disjoint (trees i) (trees j)
    refine Finset.disjoint_left.2 fun t h1 h2 => hij ?_
    exact (BinaryTree.mem_treesOfNumNodesEq.1 h1).symm.trans
      (BinaryTree.mem_treesOfNumNodesEq.1 h2)
  have h1 : ∀ t ∉ (range (L + 1)).biUnion trees, wt t * upTo L f t = 0 := by
    intro t ht
    have h2 : ¬t.numNodes ≤ L := fun h => ht (mem_biUnion.2
      ⟨t.numNodes, mem_range.2 (Nat.lt_succ_of_le h), BinaryTree.mem_treesOfNumNodesEq.2 rfl⟩)
    rw [upTo, if_neg h2, mul_zero]
  rw [meanTo, mean, tsum_eq_sum h1, sum_biUnion hd]
  refine sum_congr rfl fun i hi => sum_congr rfl fun t ht => ?_
  have h2 : t.numNodes ≤ L := by
    rw [BinaryTree.mem_treesOfNumNodesEq.1 ht]
    exact Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [upTo, if_pos h2]

theorem ofReal_sum_level (hF : ∀ t, 0 ≤ F t) (L : ℕ) :
    ENNReal.ofReal (∑ i ∈ range (L + 1), FlipWalk.level F i) = 2⁻¹ * avTo L F := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => nonneg_level hF i, avTo, meanTo_eq_sum, mul_sum]
  exact sum_congr rfl fun i _ => ofReal_level hF i

theorem sum_level_le (hF : ∀ t, 0 ≤ F t) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ L, avTo L F ≤ ENNReal.ofReal (2 * c)) (M : ℕ) :
    ∑ i ∈ range M, FlipWalk.level F i ≤ c := by
  cases M with
  | zero =>
    rw [range_zero, sum_empty]
    exact hc
  | succ L =>
    refine (ENNReal.ofReal_le_ofReal_iff hc).1 ?_
    rw [ofReal_sum_level hF]
    refine (mul_le_mul' le_rfl (h L)).trans (le_of_eq ?_)
    rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem tendsto_sum_level (hF : ∀ t, 0 ≤ F t) (h : av F = 1) :
    Tendsto (fun M => ∑ i ∈ range M, FlipWalk.level F i) atTop (𝓝 (1 / 2)) := by
  have hmono : Monotone fun M => ∑ i ∈ range M, FlipWalk.level F i := fun M M' hM =>
    sum_le_sum_of_subset_of_nonneg (range_mono hM) fun i _ _ => nonneg_level hF i
  refine tendsto_atTop_isLUB hmono ⟨?_, ?_⟩
  · rintro _ ⟨M, rfl⟩
    have h1 : av F = ENNReal.ofReal (2 * (1 / 2)) := by
      rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.ofReal_one]
    exact sum_level_le hF (by norm_num) (fun L => (avTo_le_av L F).trans h1.le) M
  · intro b hb
    have h1 : ∀ M, ∑ i ∈ range M, FlipWalk.level F i ≤ b := fun M => hb ⟨M, rfl⟩
    have h2 : av F ≤ ENNReal.ofReal (2 * b) := by
      refine av_le_of_avTo fun L => ?_
      have h3 := ENNReal.ofReal_le_ofReal (h1 (L + 1))
      rw [ofReal_sum_level hF] at h3
      calc avTo L F = 2 * (2⁻¹ * avTo L F) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * ENNReal.ofReal b := mul_le_mul' le_rfl h3
        _ = ENNReal.ofReal (2 * b) := by
            rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h] at h2
    have h3 := ENNReal.one_le_ofReal.1 h2
    linarith

end Sums

section Changes

variable {K θ l : ℝ}

/-- The squared changes of `psi K θ n` under all rotations and joins. -/
theorem changes_le (hs : Small K θ l) (n L : ℕ) :
    avTo L (fun t => inside (psi K θ n) t + 2 * join (psi K θ n) t) ≤
      ENNReal.ofReal (5 * (1 - θ) ^ n) := by
  have h1 : avTo L (inside (psi K θ n)) ≤ ENNReal.ofReal ((1 - θ) ^ n) := by
    refine le_trans (le_of_eq ?_) (rotations_le hs n L)
    rw [avTo]
    refine congrArg (meanTo L) (funext fun t => ?_)
    have h2 : ENNReal.ofReal (∑ x ∈ nb t, (psi K θ n t - psi K θ n x) ^ 2) =
        ∑ x ∈ nb t, ENNReal.ofReal ((psi K θ n t - psi K θ n x) ^ 2) :=
      ENNReal.ofReal_sum_of_nonneg fun x _ => sq_nonneg _
    rw [inside, h2]
    exact sum_congr rfl fun x _ => congrArg ENNReal.ofReal (by ring)
  have h2 : av (join (psi K θ n)) ≤ ENNReal.ofReal (2 * ((1 - θ) ^ n) ^ 2) := by
    have h0 : join (psi K θ n) .nil = 0 := rfl
    have h3 : (mean fun a => mean fun b => ENNReal.ofReal (join (psi K θ n) (a △ b))) ≤
        ENNReal.ofReal (4 * ((1 - θ) ^ n) ^ 2) := losses_le hs n
    rw [av, mean_eq, h0, ENNReal.ofReal_zero, mul_zero, zero_add]
    refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
    rw [inv_two_eq, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hθ1 : 0 ≤ 1 - θ := by linarith [hs.θ_half]
  have hy : 0 ≤ (1 - θ) ^ n := pow_nonneg hθ1 n
  have hy1 : (1 - θ) ^ n ≤ 1 := pow_le_one₀ hθ1 (by linarith [hs.θ_pos])
  generalize (1 - θ) ^ n = y at h1 h2 hy hy1 ⊢
  calc avTo L (fun t => inside (psi K θ n) t + 2 * join (psi K θ n) t)
      ≤ avTo L (inside (psi K θ n)) + avTo L (fun t => 2 * join (psi K θ n) t) :=
        avTo_add_le L _ _
    _ = avTo L (inside (psi K θ n)) + ENNReal.ofReal 2 * avTo L (join (psi K θ n)) := by
        rw [avTo_const_mul L (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ ENNReal.ofReal y + ENNReal.ofReal 2 * ENNReal.ofReal (2 * y ^ 2) :=
        add_le_add h1 (mul_le_mul' le_rfl ((avTo_le_av L _).trans h2))
    _ = ENNReal.ofReal (y + 2 * (2 * y ^ 2)) := by
        rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
          ← ENNReal.ofReal_add hy (by positivity)]
    _ ≤ ENNReal.ofReal (5 * y) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 := mul_le_mul_of_nonneg_left hy1 hy
        linarith

end Changes

section Constants

/-- Constants that satisfy all the conditions. -/
theorem exists_small : ∃ K θ l : ℝ, Small K θ l := by
  have h1 : (2 : ℝ) ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  have h3 : exp 3 ≤ 27 := by
    have e : exp 3 = exp 1 ^ 3 := by
      rw [← exp_nat_mul]
      norm_num
    have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 3
    rw [e]
    linarith
  have h4 : (2 : ℝ) ^ 200 ≤ exp 200 := by
    have e : exp 200 = exp 1 ^ 200 := by
      rw [← exp_nat_mul]
      norm_num
    rw [e]
    exact pow_le_pow_left₀ (by norm_num) h1 200
  have h5 : exp 200 ≤ exp (1 / 128 * (1 / 10) * 100000000000000000 / 2) :=
    exp_le_exp.2 (by norm_num)
  have h6 : (27 : ℝ) * 100000000000000000 ^ 2 ≤ 2 ^ 200 := by norm_num
  have h7 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 100000000000000000 ^ 2 by norm_num)
  exact ⟨100000000000000000, 1 / 10000000000000000, 1 / 128,
    { params :=
        { θ_nonneg := by norm_num
          θ_le := by norm_num
          l_pos := by norm_num
          l_le := by norm_num
          K_ge := by norm_num
          exp_le := h7.trans (h6.trans (h4.trans h5)) }
      θ_pos := by norm_num
      l_small := by norm_num
      θ_small := by norm_num
      K_big := by norm_num }⟩

/-- The largest scale that belongs to `R`. -/
theorem exists_scale {A K R : ℝ} (hA : 0 < A) (hK : 1 < K) :
    ∃ n : ℕ, (n = 0 ∨ A * K ^ n ≤ R) ∧ R ≤ A * K ^ (n + 1) := by
  by_cases h : A ≤ R
  · obtain ⟨n, h1, h2⟩ := exists_nat_pow_near ((one_le_div hA).2 h) hK
    refine ⟨n, Or.inr ?_, ?_⟩
    · have h3 := mul_le_mul_of_nonneg_left h1 hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at h3
    · have h3 := mul_le_mul_of_nonneg_left h2.le hA.le
      rwa [mul_div_cancel₀ _ hA.ne'] at h3
  · refine ⟨0, Or.inl rfl, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left hK.le hA.le
    rw [zero_add, pow_one]
    linarith [not_le.1 h]

/-- A power of `q < 1` in terms of the scale. -/
theorem exists_rate {A K q : ℝ} (hA : 0 < A) (hK : 1 < K) (hq : 0 < q) (hq1 : q < 1) :
    ∃ β C : ℝ, 0 < β ∧ ∀ (n : ℕ) (R : ℝ), 0 < R → R ≤ A * K ^ (n + 1) →
      q ^ n ≤ C * R ^ (-β) := by
  have hK0 : 0 < K := by linarith
  have hlog : 0 < log K := log_pos hK
  have hβ : 0 < -log q / log K := div_pos (neg_pos.2 (log_neg hq hq1)) hlog
  have hKβ : K ^ (-log q / log K) = q⁻¹ := by
    rw [rpow_def_of_pos hK0, mul_div_cancel₀ _ hlog.ne', exp_neg, exp_log hq]
  generalize -log q / log K = β at hβ hKβ
  refine ⟨β, (A * K) ^ β, hβ, fun n R hR h => ?_⟩
  have h1 := rpow_le_rpow hR.le h hβ.le
  have h2 : (K ^ n) ^ β = (q⁻¹) ^ n := by
    rw [← hKβ, ← rpow_natCast K n, ← rpow_natCast (K ^ β) n, ← rpow_mul hK0.le,
      ← rpow_mul hK0.le, mul_comm]
  have h3 : (A * K ^ (n + 1)) ^ β = (A * K) ^ β * (q⁻¹) ^ n := by
    rw [show A * K ^ (n + 1) = A * K * K ^ n by ring,
      mul_rpow (mul_pos hA hK0).le (pow_pos hK0 n).le, h2]
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 (pow_pos hq n).le
  have h5 : q ^ n * ((A * K) ^ β * (q⁻¹) ^ n) = (A * K) ^ β := by
    have e : q ^ n * (q⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq.ne', one_pow]
    rw [mul_left_comm, e, mul_one]
  rw [h5] at h4
  rw [rpow_neg hR.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hR β)]
  exact h4

end Constants

/-- **For every `R ≥ 2` there is a function with mean 1 and mean square at most `R` whose changes
are at most of the order `R ^ (-β)`.** -/
theorem profilesExist : ProfilesExist := by
  obtain ⟨K, θ, l, hs⟩ := exists_small
  have hp := hs.params
  have hK := hp.K_large
  have hl := hp.l_pos
  have hθ := hs.θ_pos
  have hθ1 := hs.θ_half
  have hA : 0 < 38400 / l := div_pos (by norm_num) hl
  obtain ⟨β, C, hβ, hC⟩ := exists_rate (A := 38400 / l) (K := K) (q := 1 - θ) hA (by linarith)
    (by linarith) (by linarith)
  refine ⟨β, 3 * C, hβ, fun R hR => ?_⟩
  obtain ⟨n, hn, hn2⟩ := exists_scale (R := R) hA (show 1 < K by linarith)
  have hq := hC n R (by linarith) hn2
  have hy : 0 ≤ (1 - θ) ^ n := pow_nonneg (by linarith) n
  have hψ : ∀ t, 0 ≤ psi K θ n t := psi_nonneg hp.θ_nonneg hp.θ_le n
  have hsq : av (fun t => psi K θ n t ^ 2) ≤ ENNReal.ofReal R := by
    rcases hn with rfl | hn
    · have h1 : av (fun t => psi K θ 0 t ^ 2) = ENNReal.ofReal 1 := by
        rw [← av_const]
        exact av_congr fun t => by rw [psi_zero, one_pow]
      rw [h1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact (level hp n).sq.trans (ENNReal.ofReal_le_ofReal hn)
  refine ⟨psi K θ n, hψ, psi_swap K θ n, tendsto_sum_level hψ (level hp n).one, fun M => ?_,
    fun M => ?_⟩
  · refine sum_level_le (fun t => sq_nonneg _) (by linarith) (fun L => ?_) M
    rw [show 2 * (R / 2) = R by ring]
    exact (avTo_le_av L _).trans hsq
  · have hj : ∀ t, 0 ≤ join (psi K θ n) t := by
      intro t
      cases t with
      | nil => exact le_rfl
      | node _ _ _ => exact sq_nonneg _
    have hi : ∀ t, 0 ≤ inside (psi K θ n) t := fun t => sum_nonneg fun x _ => sq_nonneg _
    refine sum_level_le (fun t => add_nonneg (hi t) (mul_nonneg two_pos.le (hj t))) (by linarith)
      (fun L => (changes_le hs n L).trans (ENNReal.ofReal_le_ofReal ?_)) M
    linarith

end GroupApproximation.FlipWalk.PowerAll

end
