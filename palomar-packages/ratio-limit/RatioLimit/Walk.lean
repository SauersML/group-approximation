/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Random walks with finitely many kinds of steps

A step law `L` on a group is a finite list of group elements `L.g s` with positive weights `L.w s` of
total weight one. `L.T` and `L.R` are the two convolution operators, `L.prob n` is the law of the walk
after `n` steps.
-/

@[expose] public section

set_option autoImplicit false


open Finset

namespace RatioLimit

/-- A finite list of group elements with positive weights of total weight one. -/
structure Law (G : Type*) [Group G] where
  /-- the names of the steps -/
  ι : Type
  [fin : Fintype ι]
  /-- the weights -/
  w : ι → ℝ
  /-- the steps -/
  g : ι → G
  w_pos : ∀ s, 0 < w s
  w_sum : ∑ s, w s = 1

attribute [instance] Law.fin

open Classical in
/-- The point mass at `1`. -/
noncomputable def dirac {G : Type*} [One G] (x : G) : ℝ := if x = 1 then 1 else 0

section dirac

variable {G : Type*} [One G]

@[simp] theorem dirac_one : dirac (1 : G) = 1 := by simp [dirac]

theorem dirac_of_ne {x : G} (h : x ≠ 1) : dirac x = 0 := by simp [dirac, h]

theorem dirac_nonneg (x : G) : 0 ≤ dirac x := by
  unfold dirac; split_ifs <;> norm_num

theorem dirac_le_one (x : G) : dirac x ≤ 1 := by
  unfold dirac; split_ifs <;> norm_num

theorem dirac_congr {H : Type*} [One H] {x : G} {y : H} (h : x = 1 ↔ y = 1) :
    dirac x = dirac y := by
  by_cases hx : x = 1
  · have hy := h.1 hx
    subst hx; subst hy; simp
  · rw [dirac_of_ne hx, dirac_of_ne fun hy => hx (h.2 hy)]

end dirac

namespace Law

variable {G : Type*} [Group G] (L : Law G)

/-- Convolution with the step law from the left. -/
def T (f : G → ℝ) (x : G) : ℝ := ∑ s, L.w s * f ((L.g s)⁻¹ * x)

/-- Convolution with the step law from the right. -/
def R (f : G → ℝ) (x : G) : ℝ := ∑ s, L.w s * f (x * (L.g s)⁻¹)

theorem T_add (f g : G → ℝ) : L.T (f + g) = L.T f + L.T g := by
  funext x; simp [T, mul_add, sum_add_distrib]

theorem T_sub (f g : G → ℝ) : L.T (f - g) = L.T f - L.T g := by
  funext x; simp [T, mul_sub, sum_sub_distrib]

theorem T_smul (c : ℝ) (f : G → ℝ) : L.T (c • f) = c • L.T f := by
  funext x
  simp only [T, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem T_sum {κ : Type*} (S : Finset κ) (F : κ → G → ℝ) :
    L.T (∑ j ∈ S, F j) = ∑ j ∈ S, L.T (F j) := by
  funext x
  simp only [T, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem R_add (f g : G → ℝ) : L.R (f + g) = L.R f + L.R g := by
  funext x; simp [R, mul_add, sum_add_distrib]

theorem R_smul (c : ℝ) (f : G → ℝ) : L.R (c • f) = c • L.R f := by
  funext x
  simp only [R, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem R_sum {κ : Type*} (S : Finset κ) (F : κ → G → ℝ) :
    L.R (∑ j ∈ S, F j) = ∑ j ∈ S, L.R (F j) := by
  funext x
  simp only [R, Finset.sum_apply, mul_sum]
  exact sum_comm

theorem R_iter_add (k : ℕ) (f g : G → ℝ) : L.R^[k] (f + g) = L.R^[k] f + L.R^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, R_add, ih]; rfl

theorem R_iter_smul (k : ℕ) (c : ℝ) (f : G → ℝ) : L.R^[k] (c • f) = c • L.R^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, R_smul, ih]; rfl

theorem R_iter_sum (k : ℕ) {κ : Type*} (S : Finset κ) (F : κ → G → ℝ) :
    L.R^[k] (∑ j ∈ S, F j) = ∑ j ∈ S, L.R^[k] (F j) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, R_sum, ih]; rfl

theorem T_R_comm (K : Law G) : Function.Commute L.T K.R := by
  intro f
  funext x
  simp only [T, R, mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

theorem T_dirac : L.T dirac = L.R dirac := by
  funext x
  refine sum_congr rfl fun s _ => ?_
  rw [dirac_congr (x := (L.g s)⁻¹ * x) (y := x * (L.g s)⁻¹)]
  rw [inv_mul_eq_one, mul_inv_eq_one, eq_comm]

theorem T_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ L.T f x :=
  sum_nonneg fun s _ => mul_nonneg (L.w_pos s).le (hf _)

theorem R_nonneg {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ L.R f x :=
  sum_nonneg fun s _ => mul_nonneg (L.w_pos s).le (hf _)

theorem R_iter_nonneg (k : ℕ) {f : G → ℝ} (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ L.R^[k] f x := by
  induction k generalizing f with
  | zero => exact hf x
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (L.R_nonneg hf)

/-- The law of the walk after `n` steps. -/
noncomputable def prob (n : ℕ) : G → ℝ := L.T^[n] dirac

theorem prob_zero : L.prob 0 = dirac := rfl

theorem prob_succ (n : ℕ) : L.prob (n + 1) = L.T (L.prob n) :=
  Function.iterate_succ_apply' L.T n dirac

theorem prob_eq_R (n : ℕ) : L.prob n = L.R^[n] dirac :=
  (L.T_R_comm L).iterate_eq_of_map_eq n L.T_dirac

theorem prob_succ_R (n : ℕ) : L.prob (n + 1) = L.R (L.prob n) := by
  rw [prob_eq_R, prob_eq_R, Function.iterate_succ_apply']

theorem prob_nonneg (n : ℕ) (x : G) : 0 ≤ L.prob n x := by
  induction n generalizing x with
  | zero => exact dirac_nonneg x
  | succ n ih => rw [prob_succ]; exact L.T_nonneg ih x

theorem prob_le_one (n : ℕ) (x : G) : L.prob n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact dirac_le_one x
  | succ n ih =>
    rw [prob_succ]
    calc L.T (L.prob n) x ≤ ∑ s, L.w s * 1 :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih _) (L.w_pos s).le
      _ = 1 := by simp [L.w_sum]

/-- The return probability is at least multiplied by the weight of the step `1`. -/
theorem prob_succ_ge {s : L.ι} (hs : L.g s = 1) (n : ℕ) (x : G) :
    L.w s * L.prob n x ≤ L.prob (n + 1) x := by
  rw [prob_succ]
  have h : L.w s * L.prob n ((L.g s)⁻¹ * x) ≤ L.T (L.prob n) x :=
    single_le_sum (f := fun s => L.w s * L.prob n ((L.g s)⁻¹ * x))
      (fun s _ => mul_nonneg (L.w_pos s).le (L.prob_nonneg n _)) (mem_univ s)
  rwa [hs, inv_one, one_mul] at h

theorem prob_one_pos {s : L.ι} (hs : L.g s = 1) (n : ℕ) : 0 < L.prob n 1 := by
  induction n with
  | zero => rw [prob_zero, dirac_one]; exact one_pos
  | succ n ih => exact lt_of_lt_of_le (mul_pos (L.w_pos s) ih) (L.prob_succ_ge hs n 1)

/-! ### Images -/

variable {H : Type*} [Group H]

/-- The image of a step law under a homomorphism. -/
def map (φ : G →* H) : Law H where
  ι := L.ι
  w := L.w
  g s := φ (L.g s)
  w_pos := L.w_pos
  w_sum := L.w_sum

theorem map_R_comp (φ : G →* H) (f : H → ℝ) : ((L.map φ).R f) ∘ φ = L.R (f ∘ φ) := by
  funext x
  simp [R, map]

theorem map_R_iter_comp (φ : G →* H) (k : ℕ) (f : H → ℝ) :
    ((L.map φ).R^[k] f) ∘ φ = L.R^[k] (f ∘ φ) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, map_R_comp]; rfl

/-- The expected value of the function `ψ` at the position of the walk at time `n`. -/
def ex : ℕ → (G → ℝ) → ℝ
  | 0, ψ => ψ 1
  | n + 1, ψ => ∑ s, L.w s * ex n fun y => ψ (L.g s * y)

theorem prob_map' (φ : G →* H) (n : ℕ) (x : H) :
    (L.map φ).prob n x = L.ex n fun y => dirac (x⁻¹ * φ y) := by
  induction n generalizing x with
  | zero =>
    rw [prob_zero]
    refine dirac_congr ?_
    simp
  | succ n ih =>
    rw [prob_succ]
    refine sum_congr rfl fun s _ => ?_
    rw [ih]
    simp [map, mul_assoc]

theorem prob_map (φ : G →* H) (n : ℕ) :
    (L.map φ).prob n 1 = L.ex n fun y => dirac (φ y) := by
  rw [prob_map']; simp

theorem ex_mono (n : ℕ) {ψ ψ' : G → ℝ} (h : ∀ y, ψ y ≤ ψ' y) : L.ex n ψ ≤ L.ex n ψ' := by
  induction n generalizing ψ ψ' with
  | zero => exact h 1
  | succ n ih =>
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (ih fun y => h _) (L.w_pos s).le

theorem continuous_ex (n : ℕ) : Continuous (L.ex n) := by
  induction n with
  | zero => exact continuous_apply 1
  | succ n ih =>
    refine continuous_finsetSum _ fun s _ => continuous_const.mul (ih.comp ?_)
    exact continuous_pi fun y => continuous_apply _

/-! ### Products -/

/-- The product of two step laws: one step in each group. -/
def prod (K : Law H) : Law (G × H) where
  ι := L.ι × K.ι
  w p := L.w p.1 * K.w p.2
  g p := (L.g p.1, K.g p.2)
  w_pos p := mul_pos (L.w_pos _) (K.w_pos _)
  w_sum := by
    rw [Fintype.sum_prod_type, ← sum_mul_sum, L.w_sum, K.w_sum, one_mul]

theorem prob_prod (K : Law H) (n : ℕ) (x : G) (y : H) :
    (L.prod K).prob n (x, y) = L.prob n x * K.prob n y := by
  induction n generalizing x y with
  | zero =>
    simp only [prob_zero]
    by_cases hx : x = 1
    · by_cases hy : y = 1
      · subst hx; subst hy
        have : ((1 : G), (1 : H)) = 1 := rfl
        rw [this]; simp
      · rw [dirac_of_ne hy, dirac_of_ne, mul_zero]
        intro h; exact hy (congrArg Prod.snd h)
    · rw [dirac_of_ne hx, dirac_of_ne, zero_mul]
      intro h; exact hx (congrArg Prod.fst h)
  | succ n ih =>
    simp only [prob_succ, T]
    rw [sum_mul_sum]
    refine (Fintype.sum_prod_type _).trans ?_
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    have h := ih ((L.g s)⁻¹ * x) ((K.g t)⁻¹ * y)
    change L.w s * K.w t * (L.prod K).prob n ((L.g s)⁻¹ * x, (K.g t)⁻¹ * y) = _
    rw [h]; ring

/-! ### Laziness and symmetry -/

/-- The lazy version: stay with probability one half. -/
noncomputable def lazy : Law G where
  ι := Option L.ι
  w o := o.elim (1 / 2) fun s => L.w s / 2
  g o := o.elim 1 L.g
  w_pos o := by
    cases o with
    | none => norm_num
    | some s => exact half_pos (L.w_pos s)
  w_sum := by
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← sum_div, L.w_sum]; norm_num

theorem lazy_T (f : G → ℝ) : L.lazy.T f = (1 / 2 : ℝ) • (f + L.T f) := by
  funext x
  have h : L.lazy.T f x = 1 / 2 * f ((1 : G)⁻¹ * x) + ∑ s, L.w s / 2 * f ((L.g s)⁻¹ * x) :=
    Fintype.sum_option fun o : Option L.ι => L.lazy.w o * f ((L.lazy.g o)⁻¹ * x)
  rw [h, inv_one, one_mul]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun s _ => by ring

/-- The step law is symmetric. -/
def Symm : Prop := ∃ e : Equiv.Perm L.ι, ∀ s, L.w (e s) = L.w s ∧ L.g (e s) = (L.g s)⁻¹

variable {L}

theorem Symm.map (h : L.Symm) (φ : G →* H) : (L.map φ).Symm := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun s => ⟨(he s).1, ?_⟩⟩
  show φ (L.g (e s)) = (φ (L.g s))⁻¹
  rw [(he s).2, map_inv]

theorem Symm.prod {K : Law H} (h : L.Symm) (h' : K.Symm) : (L.prod K).Symm := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨Equiv.prodCongr e e', fun p => ⟨?_, ?_⟩⟩
  · show L.w (e p.1) * K.w (e' p.2) = L.w p.1 * K.w p.2
    rw [(he p.1).1, (he' p.2).1]
  · show (L.g (e p.1), K.g (e' p.2)) = (L.g p.1, K.g p.2)⁻¹
    rw [(he p.1).2, (he' p.2).2]; rfl

theorem Symm.lazy (h : L.Symm) : L.lazy.Symm := by
  obtain ⟨e, he⟩ := h
  refine ⟨Equiv.optionCongr e, fun o => ?_⟩
  cases o with
  | none => exact ⟨rfl, inv_one.symm⟩
  | some s =>
    refine ⟨?_, (he s).2⟩
    show L.w (e s) / 2 = L.w s / 2
    rw [(he s).1]

end Law

end RatioLimit
