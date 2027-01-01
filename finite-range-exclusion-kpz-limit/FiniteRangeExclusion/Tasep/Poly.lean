/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic

/-!
# Polynomials on `ℤ` and their interpolation at the starting positions

`∇p(v) = p(v) - p(v-1)`. The polynomial `P m l` of degree `m - l` has `∇^(m-j) P (y j) = δ_{jl}`.
This is the backward heat problem of Matetski, Quastel and Remenik.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteRangeExclusion.Tasep

/-- The binomial polynomial `(x+1)(x+2)…(x+k) / k!`. -/
noncomputable def qb (k : ℕ) (x : ℤ) : ℝ := ∏ i ∈ range k, ((x : ℝ) + i + 1) / (i + 1)

def nabla (p : ℤ → ℝ) (v : ℤ) : ℝ := p v - p (v - 1)

theorem nabla_apply (p : ℤ → ℝ) (v : ℤ) : nabla p v = p v - p (v - 1) := rfl

@[simp] theorem qb_zero (x : ℤ) : qb 0 x = 1 := by simp [qb]

theorem qb_neg_one (k : ℕ) : qb (k + 1) (-1) = 0 :=
  prod_eq_zero (mem_range.2 k.succ_pos) (by simp)

theorem qb_sub (k : ℕ) (x : ℤ) : qb (k + 1) x - qb (k + 1) (x - 1) = qb k x := by
  have h1 : qb (k + 1) x = qb k x * (((x : ℝ) + k + 1) / (k + 1)) := by
    unfold qb
    rw [prod_range_succ]
  have h2 : qb (k + 1) (x - 1) = qb k x * ((x : ℝ) / (k + 1)) := by
    have e : ∏ i ∈ range (k + 1), ((((x - 1 : ℤ)) : ℝ) + i + 1)
        = (∏ i ∈ range k, ((x : ℝ) + i + 1)) * x := by
      rw [prod_range_succ']
      congr 1
      · refine prod_congr rfl fun i _ => ?_
        push_cast
        ring
      · push_cast
        ring
    unfold qb
    rw [prod_div_distrib, prod_div_distrib, e, prod_range_succ (fun i : ℕ => (i : ℝ) + 1),
      div_mul_div_comm]
  rw [h1, h2]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem nabla_qb_succ (k : ℕ) (c : ℤ) :
    nabla (fun v => qb (k + 1) (v - c)) = fun v => qb k (v - c) := by
  funext v
  rw [nabla_apply]
  simp only [sub_right_comm v 1 c]
  exact qb_sub k (v - c)

theorem abs_qb_le (k : ℕ) (x : ℤ) : |qb k x| ≤ (|(x : ℝ)| + 1) ^ k := by
  unfold qb
  rw [abs_prod]
  refine (prod_le_prod₀ (fun i _ => abs_nonneg _) (g := fun _ => |(x : ℝ)| + 1)
    fun i _ => ?_).trans_eq (by rw [prod_const, card_range])
  have hi : (0 : ℝ) < i + 1 := by positivity
  rw [abs_div, abs_of_pos hi, div_le_iff₀ hi, add_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos hi]
  nlinarith [abs_nonneg (x : ℝ), (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- The antiderivative that vanishes at `a`. -/
def anti (a : ℤ) (g : ℤ → ℝ) (v : ℤ) : ℝ :=
  if a ≤ v then ∑ u ∈ Ioc a v, g u else -∑ u ∈ Ioc v a, g u

theorem anti_self (a : ℤ) (g : ℤ → ℝ) : anti a g a = 0 := by simp [anti]

theorem nabla_anti (a : ℤ) (g : ℤ → ℝ) : nabla (anti a g) = g := by
  funext v
  have hins : ∀ b c : ℤ, b < c → ∑ u ∈ Ioc b c, g u = ∑ u ∈ Ioc b (c - 1), g u + g c := by
    intro b c h
    have e : Ioc b c = insert c (Ioc b (c - 1)) := by
      ext u
      simp only [mem_insert, mem_Ioc]
      omega
    rw [e, sum_insert (by simp), add_comm]
  have hins' : ∀ b c : ℤ, b < c → ∑ u ∈ Ioc b c, g u = g (b + 1) + ∑ u ∈ Ioc (b + 1) c, g u := by
    intro b c h
    have e : Ioc b c = insert (b + 1) (Ioc (b + 1) c) := by
      ext u
      simp only [mem_insert, mem_Ioc]
      omega
    rw [e, sum_insert (by simp)]
  rw [nabla_apply]
  unfold anti
  rcases lt_trichotomy a v with h | rfl | h
  · rw [if_pos h.le, if_pos (by omega : a ≤ v - 1), hins a v h]
    ring
  · rw [if_pos le_rfl, if_neg (by omega : ¬ a ≤ a - 1), hins' (a - 1) a (by omega),
      sub_add_cancel]
    simp
  · rw [if_neg (by omega : ¬ a ≤ v), if_neg (by omega : ¬ a ≤ v - 1),
      hins' (v - 1) a (by omega), sub_add_cancel]
    ring

theorem eq_of_nabla_eq_zero {p : ℤ → ℝ} (h : nabla p = 0) (a v : ℤ) : p v = p a := by
  have hstep : ∀ u, p u = p (u - 1) := fun u => sub_eq_zero.1 (congrFun h u)
  induction v using Int.inductionOn' (b := a) with
  | zero => rfl
  | succ k _ ih => rw [hstep (k + 1), add_sub_cancel_right, ih]
  | pred k _ ih => rw [← hstep k, ih]

/-- Polynomials of degree at most `m`. -/
def PolyDeg (m : ℕ) (p : ℤ → ℝ) : Prop := nabla^[m + 1] p = 0

theorem nabla_add (p q : ℤ → ℝ) : nabla (p + q) = nabla p + nabla q := by
  funext v
  simp only [nabla_apply, Pi.add_apply]
  ring

theorem nabla_smul (c : ℝ) (p : ℤ → ℝ) : nabla (c • p) = c • nabla p := by
  funext v
  simp only [nabla_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `∇` as a linear map. -/
def nablaL : (ℤ → ℝ) →ₗ[ℝ] (ℤ → ℝ) where
  toFun := nabla
  map_add' := nabla_add
  map_smul' := nabla_smul

theorem nabla_iterate_eq (k : ℕ) (p : ℤ → ℝ) : nabla^[k] p = (nablaL ^ k) p := by
  rw [Module.End.coe_pow]
  rfl

theorem nabla_iterate_sub (k : ℕ) (p q : ℤ → ℝ) :
    nabla^[k] (p - q) = nabla^[k] p - nabla^[k] q := by
  simp only [nabla_iterate_eq, map_sub]

theorem nabla_iterate_sum {ι : Type*} (k : ℕ) (s : Finset ι) (c : ι → ℝ) (p : ι → ℤ → ℝ) :
    nabla^[k] (∑ i ∈ s, c i • p i) = ∑ i ∈ s, c i • nabla^[k] (p i) := by
  simp only [nabla_iterate_eq, map_sum, map_smul]

theorem nabla_zero : nabla 0 = 0 := by
  funext v
  simp [nabla_apply]

theorem nabla_iterate_zero (k : ℕ) : nabla^[k] (0 : ℤ → ℝ) = 0 :=
  Function.iterate_fixed nabla_zero k

/-- `h (d+1)` is the antiderivative of `h d` that vanishes at `y (l+d+1)`. -/
def hpoly (y : ℕ → ℤ) (l : ℕ) : ℕ → ℤ → ℝ
  | 0 => fun _ => 1
  | d + 1 => anti (y (l + d + 1)) (hpoly y l d)

theorem nabla_hpoly_zero (y : ℕ → ℤ) (l : ℕ) : nabla (hpoly y l 0) = 0 := by
  funext v
  simp [nabla_apply, hpoly]

theorem nabla_iterate_hpoly (y : ℕ → ℤ) (l : ℕ) : ∀ (i d : ℕ), i ≤ d →
    nabla^[i] (hpoly y l d) = hpoly y l (d - i) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro d hd
    rw [Function.iterate_succ', Function.comp_apply, ih d (by omega)]
    have e : d - i = (d - (i + 1)) + 1 := by omega
    rw [e, hpoly, nabla_anti]

theorem polyDeg_hpoly (y : ℕ → ℤ) (l d : ℕ) : PolyDeg d (hpoly y l d) := by
  unfold PolyDeg
  rw [Function.iterate_succ', Function.comp_apply, nabla_iterate_hpoly y l d d le_rfl,
    Nat.sub_self, nabla_hpoly_zero]

theorem PolyDeg.mono {p : ℤ → ℝ} {m n : ℕ} (h : PolyDeg m p) (hmn : m ≤ n) : PolyDeg n p := by
  unfold PolyDeg at *
  have e : n + 1 = (n - m) + (m + 1) := by omega
  rw [e, Function.iterate_add_apply, h, nabla_iterate_zero]

/-- The interpolation polynomials. -/
def Ppoly (y : ℕ → ℤ) (m l : ℕ) : ℤ → ℝ := if l ≤ m then hpoly y l (m - l) else 0

theorem polyDeg_Ppoly (y : ℕ → ℤ) (m l : ℕ) : PolyDeg m (Ppoly y m l) := by
  unfold Ppoly
  split_ifs
  · exact (polyDeg_hpoly y l (m - l)).mono (Nat.sub_le _ _)
  · exact nabla_iterate_zero _

theorem nabla_Ppoly (y : ℕ → ℤ) {m l j : ℕ} (hl : l ≤ m) (hj : j ≤ m) :
    nabla^[m - j] (Ppoly y m l) (y j) = if j = l then 1 else 0 := by
  rw [Ppoly, if_pos hl]
  rcases lt_trichotomy j l with h | rfl | h
  · have e : m - j = (m - j - (m - l + 1)) + (m - l + 1) := by omega
    have := polyDeg_hpoly y l (m - l)
    unfold PolyDeg at this
    rw [if_neg h.ne, e, Function.iterate_add_apply, this, nabla_iterate_zero, Pi.zero_apply]
  · rw [if_pos rfl, nabla_iterate_hpoly y j _ _ le_rfl, Nat.sub_self]
    rfl
  · rw [if_neg h.ne', nabla_iterate_hpoly y l _ _ (by omega)]
    have e : m - l - (m - j) = (j - l - 1) + 1 := by omega
    have e' : l + (j - l - 1) + 1 = j := by omega
    rw [e, hpoly, e', anti_self]

/-- A polynomial with zero data vanishes. -/
theorem PolyDeg.eq_zero (y : ℕ → ℤ) : ∀ (m : ℕ) (p : ℤ → ℝ), PolyDeg m p →
    (∀ j ≤ m, nabla^[m - j] p (y j) = 0) → p = 0 := by
  intro m
  induction m with
  | zero =>
    intro p hp h
    funext v
    have h0 : nabla p = 0 := hp
    rw [eq_of_nabla_eq_zero h0 (y 0) v]
    exact h 0 le_rfl
  | succ m ih =>
    intro p hp h
    have h1 : nabla p = 0 := by
      refine ih (nabla p) ?_ fun j hj => ?_
      · unfold PolyDeg at *
        rwa [← Function.iterate_succ_apply]
      · have e : m + 1 - j = (m - j) + 1 := by omega
        have := h j (by omega)
        rwa [e, Function.iterate_succ_apply] at this
    funext v
    rw [eq_of_nabla_eq_zero h1 (y (m + 1)) v]
    have := h (m + 1) le_rfl
    rwa [Nat.sub_self] at this

/-- **Interpolation.** -/
theorem PolyDeg.eq_sum (y : ℕ → ℤ) {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) :
    p = ∑ l ∈ range (m + 1), nabla^[m - l] p (y l) • Ppoly y m l := by
  refine sub_eq_zero.1 (PolyDeg.eq_zero y m _ ?_ fun j hj => ?_)
  · unfold PolyDeg at *
    rw [nabla_iterate_sub, hp, nabla_iterate_sum, zero_sub, neg_eq_zero]
    refine sum_eq_zero fun l _ => ?_
    have := polyDeg_Ppoly y m l
    unfold PolyDeg at this
    rw [this, smul_zero]
  · rw [nabla_iterate_sub, nabla_iterate_sum, Pi.sub_apply, Finset.sum_apply,
      sum_eq_single j]
    · rw [Pi.smul_apply, nabla_Ppoly y hj hj, if_pos rfl, smul_eq_mul, mul_one, sub_self]
    · intro l hl hlj
      rw [Pi.smul_apply, nabla_Ppoly y (Nat.lt_succ_iff.1 (mem_range.1 hl)) hj,
        if_neg (Ne.symm hlj), smul_zero]
    · exact fun h => absurd (mem_range.2 (Nat.lt_succ_of_le hj)) h

theorem hpoly_const (c : ℤ) (l d : ℕ) :
    hpoly (fun _ => c) l d = fun v => qb d (v - (c + 1)) := by
  induction d with
  | zero => funext v; simp [hpoly]
  | succ d ih =>
    have h : nabla (anti c (hpoly (fun _ => c) l d) - fun v => qb (d + 1) (v - (c + 1))) = 0 := by
      have := nabla_iterate_sub 1 (anti c (hpoly (fun _ => c) l d))
        (fun v => qb (d + 1) (v - (c + 1)))
      simp only [Function.iterate_one] at this
      rw [this, nabla_anti, nabla_qb_succ, ih, sub_self]
    funext v
    have h1 := eq_of_nabla_eq_zero h c v
    have e : c - (c + 1) = -1 := by ring
    simp only [Pi.sub_apply, anti_self, e, qb_neg_one, sub_zero] at h1
    exact sub_eq_zero.1 h1

/-- **Newton's formula** at the point `c - 1`. -/
theorem PolyDeg.eq_newton {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) (c v : ℤ) :
    p v = ∑ l ∈ range (m + 1), nabla^[m - l] p (c - 1) * qb (m - l) (v - c) := by
  have h := congrFun (hp.eq_sum fun _ => c - 1) v
  rw [h, Finset.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  rw [Pi.smul_apply, smul_eq_mul, Ppoly, if_pos (Nat.lt_succ_iff.1 (mem_range.1 hl)),
    hpoly_const, sub_add_cancel]

/-- Polynomial growth on `ℤ`. -/
theorem PolyDeg.abs_le {m : ℕ} {p : ℤ → ℝ} (hp : PolyDeg m p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℤ, |p v| ≤ C * (|(v : ℝ)| + 1) ^ m := by
  refine ⟨∑ l ∈ range (m + 1), |nabla^[m - l] p (-1)|, sum_nonneg fun _ _ => abs_nonneg _,
    fun v => ?_⟩
  rw [hp.eq_newton 0 v, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, zero_sub, sub_zero]
  refine mul_le_mul_of_nonneg_left ((abs_qb_le _ _).trans ?_) (abs_nonneg _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_left (abs_nonneg _)) (Nat.sub_le _ _)

theorem polyDeg_qb (k : ℕ) (c : ℤ) : PolyDeg k fun v => qb k (v - c) := by
  have h := hpoly_const (c - 1) 0 k
  simp only [sub_add_cancel] at h
  rw [← h]
  exact polyDeg_hpoly _ _ _

theorem nabla_iterate_qb (c : ℤ) : ∀ (i k : ℕ), i ≤ k →
    nabla^[i] (fun v => qb k (v - c)) = fun v => qb (k - i) (v - c) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro k hk
    rw [Function.iterate_succ', Function.comp_apply, ih k (by omega)]
    have e : k - i = (k - (i + 1)) + 1 := by omega
    rw [e, nabla_qb_succ]

end FiniteRangeExclusion.Tasep
