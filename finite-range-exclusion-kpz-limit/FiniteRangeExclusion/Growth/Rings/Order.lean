/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import FiniteRangeExclusion.Growth.Rings.Semigroup

/-!
# What every ring keeps, the mean over the rings keeps

* `hasSum_weight`, `weight_nonneg`: the weights of the rings are the probabilities of a law.
* `semi_mono`: if every move keeps the order, the semigroup keeps increasing functions.
* `semi_le_semi`, `semi_mem`: inequalities between functions and bounds are kept.
* `semi_symm`: a map of the states that is compatible with the moves is compatible with the
  semigroup. -/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Nat

namespace FiniteRangeExclusion.Growth.Rings

variable {Ω I : Type*} [Fintype I] {R : Rings Ω I}

/-- The probabilities of all possible rings add up to one. -/
theorem hasSum_weight (R : Rings Ω I) (t : ℝ) : HasSum (R.weight t) 1 := by
  have hs : Summable (R.weight t) := by
    refine summable_of_sumLen (b := fun n ↦ Real.exp (-(t * R.total)) *
      ((|t| * R.absTotal) ^ n / (n ! : ℝ))) ((hasSum_exp _).summable.mul_left _) fun n ↦ ?_
    have h1 : sumLen n (fun l ↦ |R.weight t l|) =
        Real.exp (-(t * R.total)) * (|t| ^ n / (n ! : ℝ)) *
          sumLen n fun l ↦ (l.map fun i ↦ |R.rate i|).prod := by
      rw [← sumLen_mul_left]
      refine sumLen_congr fun l hl ↦ ?_
      rw [weight, hl, abs_mul, abs_mul (Real.exp _), abs_div, abs_pow, Nat.abs_cast, Real.abs_exp,
        abs_prod_map]
    rw [h1, sumLen_prod]
    refine le_of_eq ?_
    change _ * R.absTotal ^ n = _
    rw [mul_pow]
    ring
  have h1 := hasSum_sumLen hs
  have h2 : (fun n ↦ sumLen n (R.weight t)) =
      fun n : ℕ ↦ Real.exp (-(t * R.total)) * ((t * R.total) ^ n / (n ! : ℝ)) := by
    funext n
    have h3 : sumLen n (R.weight t) = Real.exp (-(t * R.total)) * (t ^ n / (n ! : ℝ)) *
        sumLen n fun l ↦ (l.map R.rate).prod := by
      rw [← sumLen_mul_left]
      refine sumLen_congr fun l hl ↦ ?_
      rw [weight, hl]
    rw [h3, sumLen_prod]
    change _ * R.total ^ n = _
    rw [mul_pow]
    ring
  rw [h2] at h1
  have h4 := h1.unique ((hasSum_exp (t * R.total)).mul_left (Real.exp (-(t * R.total))))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
  rw [← h4]
  exact hs.hasSum

theorem weight_nonneg (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) (l : List I) : 0 ≤ R.weight t l := by
  unfold weight
  refine mul_nonneg (by positivity) (List.prod_nonneg fun a ha ↦ ?_)
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
  exact hR i

/-- A constant function stays the same. -/
theorem semi_const (R : Rings Ω I) (t c : ℝ) (x : Ω) : R.semi t (fun _ ↦ c) x = c := by
  have h := (R.hasSum_weight t).mul_right c
  rw [one_mul] at h
  exact h.tsum_eq

/-- Inequalities between functions are kept.  It is enough that they hold in the states that can be
reached. -/
theorem semi_le_semi_of_run (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f g : Ω → ℝ} (hf : R.Tame f)
    (hg : R.Tame g) {x y : Ω} (h : ∀ l : List I, f (R.run x l) ≤ g (R.run y l)) :
    R.semi t f x ≤ R.semi t g y :=
  hasSum_le (fun l ↦ mul_le_mul_of_nonneg_left (h l) (weight_nonneg hR ht l))
    (hf.summable t x).hasSum (hg.summable t y).hasSum

theorem semi_le_semi (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f g : Ω → ℝ} (hf : R.Tame f)
    (hg : R.Tame g) (h : ∀ x, f x ≤ g x) (x : Ω) : R.semi t f x ≤ R.semi t g x :=
  semi_le_semi_of_run hR ht hf hg fun _ ↦ h _

omit [Fintype I] in
theorem tame_const (c : ℝ) : R.Tame fun _ ↦ c :=
  tame_of_bounded (M := |c|) fun _ ↦ le_rfl

/-- Bounds are kept. -/
theorem semi_mem (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {a b : ℝ}
    (h : ∀ x, a ≤ f x ∧ f x ≤ b) (x : Ω) : a ≤ R.semi t f x ∧ R.semi t f x ≤ b := by
  have hf : R.Tame f := tame_of_bounded (M := max |a| |b|) fun y ↦
    abs_le_max_abs_abs (h y).1 (h y).2
  constructor
  · have h1 := semi_le_semi hR ht (tame_const a) hf (fun y ↦ (h y).1) x
    rwa [semi_const] at h1
  · have h1 := semi_le_semi hR ht hf (tame_const b) (fun y ↦ (h y).2) x
    rwa [semi_const] at h1

theorem abs_semi_le (hR : R.Nonneg) {t : ℝ} (ht : 0 ≤ t) {f : Ω → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M)
    (x : Ω) : |R.semi t f x| ≤ M :=
  abs_le.2 (semi_mem hR ht (fun y ↦ abs_le.1 (h y)) x)

omit [Fintype I] in
/-- **Order.**  The same rings keep the order of any two starts. -/
theorem run_mono [Preorder Ω] (h : ∀ i, Monotone (R.move i)) (l : List I) :
    Monotone fun x ↦ R.run x l := by
  induction l with
  | nil => exact fun x y hxy ↦ hxy
  | cons i l ih => exact fun x y hxy ↦ ih (h i hxy)

/-- **Order.**  If every move keeps the order, increasing functions stay increasing. -/
theorem semi_mono [Preorder Ω] (hR : R.Nonneg) (h : ∀ i, Monotone (R.move i)) {t : ℝ} (ht : 0 ≤ t)
    {f : Ω → ℝ} (hf : R.Tame f) (hm : Monotone f) : Monotone (R.semi t f) :=
  fun _ _ hxy ↦ semi_le_semi_of_run hR ht hf hf fun l ↦ hm (run_mono h l hxy)

/-! ### Symmetries -/

omit [Fintype I] in
theorem run_symm {σ : Ω → Ω} {e : I ≃ I} (h : ∀ i x, R.move (e i) (σ x) = σ (R.move i x))
    (l : List I) : ∀ x, R.run (σ x) (l.map e) = σ (R.run x l) := by
  induction l with
  | nil => exact fun x ↦ rfl
  | cons i l ih =>
    intro x
    change R.run (R.move (e i) (σ x)) (l.map e) = σ (R.run (R.move i x) l)
    rw [h, ih]

/-- **Symmetry.**  A map `σ` of the states that turns the move of clock `i` into the move of clock
`e i`, with the same rate, is compatible with the semigroup. -/
theorem semi_symm {σ : Ω → Ω} {e : I ≃ I} (hr : ∀ i, R.rate (e i) = R.rate i)
    (h : ∀ i x, R.move (e i) (σ x) = σ (R.move i x)) (t : ℝ) (f : Ω → ℝ) (x : Ω) :
    R.semi t f (σ x) = R.semi t (fun y ↦ f (σ y)) x := by
  have h1 := (Equiv.listEquivOfEquiv e).tsum_eq fun l ↦ R.weight t l * f (R.run (σ x) l)
  unfold semi
  rw [← h1]
  refine tsum_congr fun l ↦ ?_
  change R.weight t (l.map e) * f (R.run (σ x) (l.map e)) = _
  have h2 : (l.map e).map R.rate = l.map R.rate := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ ↦ hr i
  rw [run_symm h, weight, weight, List.length_map, h2]

/-- A map of the states that commutes with every move is compatible with the semigroup. -/
theorem semi_comm {σ : Ω → Ω} (h : ∀ i x, R.move i (σ x) = σ (R.move i x)) (t : ℝ) (f : Ω → ℝ)
    (x : Ω) : R.semi t f (σ x) = R.semi t (fun y ↦ f (σ y)) x :=
  semi_symm (e := Equiv.refl I) (fun _ ↦ rfl) h t f x

end FiniteRangeExclusion.Growth.Rings
