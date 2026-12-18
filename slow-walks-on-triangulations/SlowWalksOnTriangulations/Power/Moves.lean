/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SlowWalksOnTriangulations.Power.Decay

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

@[expose] public section

set_option autoImplicit false

namespace SlowWalksOnTriangulations.Power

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

end SlowWalksOnTriangulations.Power
