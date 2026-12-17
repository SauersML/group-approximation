/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import RatioLimit.Walk
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The quadratic form of a random walk

`ip f g = ∑ x, f x * g x` for functions of finite support on a group. For a symmetric lazy walk the
return probabilities are controlled by the numbers `ip (L.T f) f`.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

variable {G : Type*}

/-- `f` vanishes outside a finite set. -/
def Fin0 (f : G → ℝ) : Prop := ∃ S : Finset G, ∀ x ∉ S, f x = 0

/-- The inner product. -/
noncomputable def ip (f g : G → ℝ) : ℝ := ∑' x, f x * g x

variable {f g k : G → ℝ}

namespace Fin0

theorem add (hf : Fin0 f) (hg : Fin0 g) : Fin0 (f + g) := by
  classical
  obtain ⟨S, hS⟩ := hf
  obtain ⟨S', hS'⟩ := hg
  refine ⟨S ∪ S', fun x hx => ?_⟩
  rw [mem_union, not_or] at hx
  simp [hS x hx.1, hS' x hx.2]

theorem smul (c : ℝ) (hf : Fin0 f) : Fin0 (c • f) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨S, fun x hx => by simp [hS x hx]⟩

theorem sub (hf : Fin0 f) (hg : Fin0 g) : Fin0 (f - g) := by
  have h : f - g = f + (-1 : ℝ) • g := by funext x; simp [sub_eq_add_neg]
  rw [h]; exact hf.add (hg.smul _)

theorem sum {κ : Type*} (S : Finset κ) {F : κ → G → ℝ} (hF : ∀ j ∈ S, Fin0 (F j)) :
    Fin0 (∑ j ∈ S, F j) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, fun x _ => by simp⟩
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a S)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem summable (hf : Fin0 f) (g : G → ℝ) : Summable fun x => f x * g x := by
  obtain ⟨S, hS⟩ := hf
  exact summable_of_ne_finset_zero (s := S) fun x hx => by rw [hS x hx, zero_mul]

theorem summable' (hf : Fin0 f) (φ : G → ℝ) : Summable fun x => φ x * f x ^ 2 := by
  obtain ⟨S, hS⟩ := hf
  exact summable_of_ne_finset_zero (s := S) fun x hx => by rw [hS x hx]; ring

end Fin0

theorem ip_comm (f g : G → ℝ) : ip f g = ip g f := tsum_congr fun _ => mul_comm _ _

theorem ip_add_left (hf : Fin0 f) (hg : Fin0 g) (k : G → ℝ) : ip (f + g) k = ip f k + ip g k := by
  unfold ip
  rw [← (hf.summable k).tsum_add (hg.summable k)]
  exact tsum_congr fun x => add_mul _ _ _

theorem ip_smul_left (c : ℝ) (f g : G → ℝ) : ip (c • f) g = c * ip f g := by
  unfold ip
  rw [← tsum_mul_left]
  exact tsum_congr fun x => mul_assoc _ _ _

theorem ip_sub_left (hf : Fin0 f) (hg : Fin0 g) (k : G → ℝ) : ip (f - g) k = ip f k - ip g k := by
  have h : f - g = f + (-1 : ℝ) • g := by funext x; simp [sub_eq_add_neg]
  rw [h, ip_add_left hf (hg.smul _), ip_smul_left]; ring

theorem ip_sum_left {κ : Type*} (S : Finset κ) {F : κ → G → ℝ} (hF : ∀ j ∈ S, Fin0 (F j))
    (k : G → ℝ) : ip (∑ j ∈ S, F j) k = ∑ j ∈ S, ip (F j) k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ip]
  | insert a S ha ih =>
    have h1 := hF a (mem_insert_self a S)
    have h2 : ∀ j ∈ S, Fin0 (F j) := fun j hj => hF j (mem_insert_of_mem hj)
    rw [sum_insert ha, sum_insert ha, ip_add_left h1 (Fin0.sum S h2), ih h2]

theorem ip_self_nonneg (f : G → ℝ) : 0 ≤ ip f f := tsum_nonneg fun _ => mul_self_nonneg _

theorem ip_self (f : G → ℝ) : ip f f = ∑' x, f x ^ 2 := tsum_congr fun _ => (sq _).symm

/-- The square of the norm of a difference. -/
theorem ip_sub_self (hf : Fin0 f) (hg : Fin0 g) :
    ip (f - g) (f - g) = ip f f - 2 * ip f g + ip g g := by
  rw [ip_sub_left hf hg, ip_comm f (f - g), ip_comm g (f - g), ip_sub_left hf hg, ip_sub_left hf hg,
    ip_comm g f]
  ring

theorem two_ip_le (hf : Fin0 f) (hg : Fin0 g) : 2 * ip f g ≤ ip f f + ip g g := by
  have h := ip_self_nonneg (f - g)
  rw [ip_sub_self hf hg] at h; linarith

theorem ip_add_self (hf : Fin0 f) (hg : Fin0 g) :
    ip (f + g) (f + g) = ip f f + 2 * ip f g + ip g g := by
  rw [ip_add_left hf hg, ip_comm f (f + g), ip_comm g (f + g), ip_add_left hf hg, ip_add_left hf hg,
    ip_comm g f]
  ring

theorem ip_add_self_le (hf : Fin0 f) (hg : Fin0 g) :
    ip (f + g) (f + g) ≤ 2 * ip f f + 2 * ip g g := by
  rw [ip_add_self hf hg]; linarith [two_ip_le hf hg]

theorem ip_neg_self (f : G → ℝ) : ip (-f) (-f) = ip f f :=
  tsum_congr fun _ => neg_mul_neg _ _

/-- Cauchy and Schwarz. -/
theorem ip_sq_le (hf : Fin0 f) (hg : Fin0 g) : ip f g ^ 2 ≤ ip f f * ip g g := by
  classical
  obtain ⟨S, hS⟩ := hf
  obtain ⟨S', hS'⟩ := hg
  have h : ∀ a b : G → ℝ, (∀ x ∉ S ∪ S', a x = 0) → ip a b = ∑ x ∈ S ∪ S', a x * b x := by
    intro a b ha
    exact tsum_eq_sum fun x hx => by rw [ha x hx, zero_mul]
  have h1 : ∀ x ∉ S ∪ S', f x = 0 := fun x hx => hS x fun h => hx (mem_union_left _ h)
  have h2 : ∀ x ∉ S ∪ S', g x = 0 := fun x hx => hS' x fun h => hx (mem_union_right _ h)
  rw [h f g h1, h f f h1, h g g h2]
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (S ∪ S') f g

/-- The square of the norm of a sum of finitely many functions. -/
theorem ip_sum_self_le {κ : Type*} (S : Finset κ) {F : κ → G → ℝ} (hF : ∀ j ∈ S, Fin0 (F j)) :
    ip (∑ j ∈ S, F j) (∑ j ∈ S, F j) ≤ #S * ∑ j ∈ S, ip (F j) (F j) := by
  have h1 : ∑ j ∈ S, ip (F j) (F j) = ∑' x, ∑ j ∈ S, F j x * F j x := by
    unfold ip
    exact (Summable.tsum_finsetSum fun j hj => (hF j hj).summable (F j)).symm
  rw [h1, ← tsum_mul_left]
  have h2 : Summable fun x => ∑ j ∈ S, F j x * F j x :=
    summable_sum fun j hj => (hF j hj).summable (F j)
  refine Summable.tsum_le_tsum (fun x => ?_) ((Fin0.sum S hF).summable _) (h2.mul_left _)
  have h3 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => F j x)
  simpa only [Finset.sum_apply, sq] using h3

variable [Group G]

/-- Translation from the left. -/
def shift (h : G) (f : G → ℝ) (x : G) : ℝ := f (h⁻¹ * x)

/-- Translation from the right. -/
def rshift (h : G) (f : G → ℝ) (x : G) : ℝ := f (x * h⁻¹)

namespace Fin0

theorem dirac : Fin0 (dirac : G → ℝ) :=
  ⟨{1}, fun _ hx => dirac_of_ne (by simpa using hx)⟩

theorem shift (h : G) (hf : Fin0 f) : Fin0 (shift h f) := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S.image fun y => h * y, fun x hx => hS _ fun hx' => hx ?_⟩
  exact mem_image.2 ⟨h⁻¹ * x, hx', mul_inv_cancel_left h x⟩

theorem rshift (h : G) (hf : Fin0 f) : Fin0 (rshift h f) := by
  classical
  obtain ⟨S, hS⟩ := hf
  refine ⟨S.image fun y => y * h, fun x hx => hS _ fun hx' => hx ?_⟩
  exact mem_image.2 ⟨x * h⁻¹, hx', inv_mul_cancel_right x h⟩

end Fin0

theorem T_eq_sum (L : Law G) (f : G → ℝ) : L.T f = ∑ s, L.w s • shift (L.g s) f := by
  funext x
  simp [Law.T, shift, Finset.sum_apply]

theorem Fin0.T {f : G → ℝ} (hf : Fin0 f) (L : Law G) : Fin0 (L.T f) := by
  rw [T_eq_sum]
  exact Fin0.sum _ fun s _ => (hf.shift _).smul _

theorem Fin0.prob (L : Law G) (n : ℕ) : Fin0 (L.prob n) := by
  induction n with
  | zero => exact Fin0.dirac
  | succ n ih => rw [L.prob_succ]; exact ih.T L

theorem ip_dirac (f : G → ℝ) : ip dirac f = f 1 := by
  unfold ip
  rw [tsum_eq_single 1 fun x hx => by rw [dirac_of_ne hx, zero_mul], dirac_one, one_mul]

theorem ip_shift_shift (h : G) (f g : G → ℝ) : ip (shift h f) (shift h g) = ip f g :=
  (Equiv.mulLeft h⁻¹).tsum_eq fun x => f x * g x

theorem ip_rshift_rshift (h : G) (f g : G → ℝ) : ip (rshift h f) (rshift h g) = ip f g :=
  (Equiv.mulRight h⁻¹).tsum_eq fun x => f x * g x

theorem shift_shift (h h' : G) (f : G → ℝ) : shift h (shift h' f) = shift (h * h') f := by
  funext x; simp [shift, mul_assoc]

theorem shift_one (f : G → ℝ) : shift 1 f = f := by funext x; simp [shift]

theorem shift_sub (h : G) (f g : G → ℝ) : shift h (f - g) = shift h f - shift h g := rfl

theorem ip_shift_left (h : G) (f g : G → ℝ) : ip (shift h f) g = ip f (shift h⁻¹ g) := by
  rw [← ip_shift_shift h⁻¹ (shift h f) g, shift_shift, inv_mul_cancel, shift_one]

namespace Law

variable (L : Law G)

theorem ip_T_left (hf : Fin0 f) (g : G → ℝ) :
    ip (L.T f) g = ∑ s, L.w s * ip (shift (L.g s) f) g := by
  rw [T_eq_sum, ip_sum_left _ fun s _ => (hf.shift _).smul _]
  exact sum_congr rfl fun s _ => ip_smul_left _ _ _

/-- The energy: a weighted sum of the squares of the displacements. -/
theorem sum_displacement (hf : Fin0 f) :
    ∑ s, L.w s * ip (shift (L.g s) f - f) (shift (L.g s) f - f) = 2 * (ip f f - ip (L.T f) f) := by
  have h : ∀ s, L.w s * ip (shift (L.g s) f - f) (shift (L.g s) f - f) =
      L.w s * (2 * ip f f) - 2 * (L.w s * ip (shift (L.g s) f) f) := by
    intro s
    rw [ip_sub_self (hf.shift _) hf, ip_shift_shift]; ring
  rw [sum_congr rfl fun s _ => h s, sum_sub_distrib, ← sum_mul, L.w_sum, ← mul_sum,
    ← L.ip_T_left hf]
  ring

theorem displacement_le (hf : Fin0 f) (s : L.ι) :
    ip (shift (L.g s) f - f) (shift (L.g s) f - f) ≤ 2 / L.w s * (ip f f - ip (L.T f) f) := by
  have h := single_le_sum (f := fun s => L.w s * ip (shift (L.g s) f - f) (shift (L.g s) f - f))
    (fun s _ => mul_nonneg (L.w_pos s).le (ip_self_nonneg _)) (mem_univ s)
  rw [L.sum_displacement hf] at h
  have hw := L.w_pos s
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  linarith

theorem ip_T_T_le (hf : Fin0 f) : ip (L.T f) (L.T f) ≤ ip f f := by
  have h : ip (L.T f) (L.T f) ≤ ∑ s, L.w s * ((ip f f + ip (L.T f) (L.T f)) / 2) := by
    conv_lhs => rw [L.ip_T_left hf]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (L.w_pos s).le
    have h1 := two_ip_le (hf.shift (L.g s)) (hf.T L)
    rw [ip_shift_shift] at h1; linarith
  rw [← sum_mul, L.w_sum] at h
  linarith

/-- For a lazy walk the operator `T` is positive and at most `1`. -/
theorem lazy_ip_T_T_le (hf : Fin0 f) : ip (L.lazy.T f) (L.lazy.T f) ≤ ip (L.lazy.T f) f := by
  have h1 := L.ip_T_T_le hf
  have h2 : Fin0 (f + L.T f) := hf.add (hf.T L)
  rw [lazy_T, ip_smul_left, ip_smul_left, ip_comm, ip_smul_left, ip_add_self hf (hf.T L),
    ip_add_left hf (hf.T L), ip_comm f (L.T f)]
  linarith

variable {L}

theorem Symm.ip_T (hL : L.Symm) (hf : Fin0 f) (hg : Fin0 g) : ip (L.T f) g = ip f (L.T g) := by
  obtain ⟨e, he⟩ := hL
  rw [L.ip_T_left hf, ip_comm f, L.ip_T_left hg]
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [(he s).1, (he s).2, ip_shift_left, ip_comm]

theorem Symm.ip_prob (hL : L.Symm) (m n : ℕ) : ip (L.prob m) (L.prob n) = L.prob (m + n) 1 := by
  induction m generalizing n with
  | zero => rw [prob_zero, ip_dirac, Nat.zero_add]
  | succ m ih =>
    rw [prob_succ, hL.ip_T (Fin0.prob L m) (Fin0.prob L n), ← prob_succ, ih]
    congr 1; omega

/-- A gap in the quadratic form makes the return probabilities small. -/
theorem Symm.prob_le (hL : L.Symm) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hT : ∀ f, Fin0 f → ip (L.T f) (L.T f) ≤ ip (L.T f) f)
    (hr : ∀ f, Fin0 f → ip (L.T f) f ≤ r * ip f f) (n : ℕ) : L.prob n 1 ≤ √r ^ n := by
  have hs : √r ^ 2 = r := Real.sq_sqrt h0
  have hle : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
  have key : ∀ m, ip (L.prob m) (L.prob m) ≤ r ^ m := by
    intro m
    induction m with
    | zero => rw [prob_zero, ip_dirac, dirac_one, pow_zero]
    | succ m ih =>
      rw [prob_succ]
      calc ip (L.T (L.prob m)) (L.T (L.prob m)) ≤ r * ip (L.prob m) (L.prob m) :=
            (hT _ (Fin0.prob L m)).trans (hr _ (Fin0.prob L m))
        _ ≤ r * r ^ m := mul_le_mul_of_nonneg_left ih h0
        _ = r ^ (m + 1) := (pow_succ' r m).symm
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [two_mul, ← hL.ip_prob, ← two_mul, pow_mul, hs]
    exact key m
  · have h2 : 2 * m + 1 = (m + 1) + m := by omega
    rw [pow_succ, pow_mul, hs, h2, ← hL.ip_prob, prob_succ]
    calc ip (L.T (L.prob m)) (L.prob m) ≤ r * ip (L.prob m) (L.prob m) := hr _ (Fin0.prob L m)
      _ ≤ r * r ^ m := mul_le_mul_of_nonneg_left (key m) h0
      _ ≤ √r * r ^ m := mul_le_mul_of_nonneg_right hle (pow_nonneg h0 m)
      _ = r ^ m * √r := mul_comm _ _

theorem T_rshift (L : Law G) (h : G) (f : G → ℝ) : L.T (rshift h f) = rshift h (L.T f) := by
  funext x; simp [T, rshift, mul_assoc]

theorem T_iter_rshift (L : Law G) (h : G) (n : ℕ) (f : G → ℝ) :
    L.T^[n] (rshift h f) = rshift h (L.T^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T_rshift, ih]; rfl

theorem T_iter_add (L : Law G) (n : ℕ) (f g : G → ℝ) :
    L.T^[n] (f + g) = L.T^[n] f + L.T^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T_add, ih]; rfl

theorem T_iter_smul (L : Law G) (n : ℕ) (c : ℝ) (f : G → ℝ) : L.T^[n] (c • f) = c • L.T^[n] f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T_smul, ih]; rfl

theorem T_iter_sum (L : Law G) (n : ℕ) {κ : Type*} (S : Finset κ) (F : κ → G → ℝ) :
    L.T^[n] (∑ j ∈ S, F j) = ∑ j ∈ S, L.T^[n] (F j) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, T_sum, ih]; rfl

theorem Fin0.T_iter {f : G → ℝ} (hf : Fin0 f) (L : Law G) (n : ℕ) : Fin0 (L.T^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.T L

/-- The norm of `T^n f` is at most a constant times the square root of `prob (n + n) 1`. -/
theorem Symm.ip_T_iter_le (hL : L.Symm) (hf : Fin0 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ip (L.T^[n] f) (L.T^[n] f) ≤ C * L.prob (n + n) 1 := by
  obtain ⟨S, hS⟩ := hf
  have h1 : f = ∑ y ∈ S, f y • rshift y dirac := by
    classical
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rshift]
    by_cases hx : x ∈ S
    · rw [sum_eq_single_of_mem x hx]
      · simp
      · intro y _ hy
        rw [dirac_of_ne, mul_zero]
        intro h; exact hy (mul_inv_eq_one.1 h).symm
    · rw [hS x hx]
      refine (sum_eq_zero fun y hy => ?_).symm
      rw [dirac_of_ne, mul_zero]
      intro h; exact hx (by rwa [mul_inv_eq_one.1 h])
  have h2 : ∀ n, L.T^[n] f = ∑ y ∈ S, f y • rshift y (L.prob n) := by
    intro n
    conv_lhs => rw [h1]
    rw [T_iter_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [T_iter_smul, T_iter_rshift]; rfl
  have h0 : 0 ≤ (#S : ℝ) * ∑ y ∈ S, f y ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun y _ => sq_nonneg _)
  refine ⟨#S * ∑ y ∈ S, f y ^ 2 + 1, add_pos_of_nonneg_of_pos h0 one_pos, fun n => ?_⟩
  rw [h2]
  have h3 := ip_sum_self_le S (F := fun y => f y • rshift y (L.prob n))
    fun y _ => ((Fin0.prob L n).rshift y).smul _
  refine h3.trans ?_
  have h4 : ∀ y ∈ S, ip (f y • rshift y (L.prob n)) (f y • rshift y (L.prob n)) =
      f y ^ 2 * L.prob (n + n) 1 := by
    intro y _
    rw [ip_smul_left, ip_comm, ip_smul_left, ip_rshift_rshift, hL.ip_prob]; ring
  rw [sum_congr rfl h4, ← sum_mul]
  have h5 := L.prob_nonneg (n + n) 1
  calc (#S : ℝ) * ((∑ y ∈ S, f y ^ 2) * L.prob (n + n) 1)
      ≤ #S * ((∑ y ∈ S, f y ^ 2) * L.prob (n + n) 1) + L.prob (n + n) 1 := le_add_of_nonneg_right h5
    _ = (#S * ∑ y ∈ S, f y ^ 2 + 1) * L.prob (n + n) 1 := by ring

/-- An almost invariant function makes the return probabilities large. -/
theorem Symm.le_prob (hL : L.Symm) {q : ℝ} (h0 : 0 ≤ q) (hf : Fin0 f) (hpos : 0 < ip f f)
    (hq : q * ip f f ≤ ip (L.T f) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, C * q ^ 2 ^ (k + 1) ≤ L.prob (2 ^ (k + 1)) 1 := by
  have hsym : ∀ n, ∀ g, Fin0 g → ip (L.T^[n] f) g = ip f (L.T^[n] g) := by
    intro n
    induction n with
    | zero => intro g _; rfl
    | succ n ih =>
      intro g hg
      rw [Function.iterate_succ_apply', hL.ip_T (Law.Fin0.T_iter hf L n) hg, ih _ (hg.T L)]
      rfl
  have hdouble : ∀ n, ip (L.T^[n + n] f) f = ip (L.T^[n] f) (L.T^[n] f) := by
    intro n
    rw [hsym n _ (Law.Fin0.T_iter hf L n), ← Function.iterate_add_apply, ip_comm]
  have hpow : ∀ k : ℕ, q ^ 2 ^ k * ip f f ≤ ip (L.T^[2 ^ k] f) f := by
    intro k
    induction k with
    | zero => simpa using hq
    | succ k ih =>
      have h1 := ip_sq_le (Law.Fin0.T_iter hf L (2 ^ k)) hf
      have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [h2, hdouble, pow_add]
      have h3 : 0 ≤ q ^ 2 ^ k * ip f f := by positivity
      have h4 : (q ^ 2 ^ k * ip f f) ^ 2 ≤ ip (L.T^[2 ^ k] f) (L.T^[2 ^ k] f) * ip f f :=
        (pow_le_pow_left₀ h3 ih 2).trans h1
      refine le_of_mul_le_mul_right ?_ hpos
      calc q ^ 2 ^ k * q ^ 2 ^ k * ip f f * ip f f = (q ^ 2 ^ k * ip f f) ^ 2 := by ring
        _ ≤ _ := h4
  obtain ⟨C, hC, hC'⟩ := hL.ip_T_iter_le hf
  refine ⟨ip f f / C, div_pos hpos hC, fun k => ?_⟩
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  have h3 := hpow (k + 1)
  rw [h2, hdouble] at h3
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, h2]
  calc ip f f * q ^ (2 ^ k + 2 ^ k) = q ^ (2 ^ k + 2 ^ k) * ip f f := mul_comm _ _
    _ ≤ C * L.prob (2 ^ k + 2 ^ k) 1 := h3.trans (hC' _)
    _ = L.prob (2 ^ k + 2 ^ k) 1 * C := mul_comm _ _

end Law

end RatioLimit
