/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Spins

/-!
# Stages of the Ising model: a process that frees more and more spins

A *stage* consists of a finite set of free sites in `ℤ^d` and of the spins at all other sites, which
are frozen.  `true` is the spin plus.  A configuration has the weight `exp (-b * n)`, where `n` is
the number of pairs of neighbours with unequal spins, at least one of them free.

* `evolve_dyn_le`: **comparison**.  The dynamics of two stages, with different free sites, respect
  the order of the configurations on all of `ℤ^d`, if the frozen spins of the lower one at the free
  sites of the upper one are minus, and those of the upper one at the free sites of the lower one
  are plus.
* `Run`: a sequence of stages, each a warm start for the next and each with a weak Poincaré
  inequality.  From one stage to the next each spin keeps its value: `move`.
* `Run.follow`: a process that goes through the stages stays close to their equilibria.
* `warm_insert`: to free one site costs a factor that depends on `b` and `d` alone.
* `tv_plus_le`: **from the stages to the start from all plus**.  Let a run begin with no free site
  and end in the stage `c`, with plus frozen everywhere.  Then the dynamics of `c`, started from all
  plus, is close to its equilibrium.  It lies above the equilibrium, because that is stationary and
  all plus is the largest start, and it lies below the process that goes through the run.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching mem_touching)

namespace ColdIsing.Stages

open Spins

noncomputable section

variable {d : ℕ}

/-! ## 1. One spin and the number of unequal pairs -/

theorem le_plus (c : Bool) : c ≤ true := by
  cases c <;> decide

theorem minus_le (c : Bool) : false ≤ c := by
  cases c <;> decide

theorem tip_ne (e : Bond d) : tip e ≠ e.1 := by
  intro h
  have h1 : tip e e.2 = e.1 e.2 + 1 := Contours.add_single_same e.1 e.2 1
  rw [h] at h1
  omega

theorem touching_mono {A A' : Finset (Site d)} (h : A ⊆ A') : touching A ⊆ touching A' :=
  fun _ he ↦ mem_touching_iff.2 ((mem_touching_iff.1 he).imp (fun h' ↦ h h') fun h' ↦ h h')

theorem ends_of_mem {v : Site d} {e : Bond d} (he : e ∈ touching {v}) : e.1 = v ∨ tip e = v :=
  (mem_touching_iff.1 he).imp (fun h ↦ mem_singleton.1 h) fun h ↦ mem_singleton.1 h

theorem ne_of_notMem {v : Site d} {e : Bond d} (he : e ∉ touching {v}) :
    e.1 ≠ v ∧ tip e ≠ v :=
  ⟨fun h ↦ he (mem_touching_iff.2 (Or.inl (mem_singleton.2 h))),
    fun h ↦ he (mem_touching_iff.2 (Or.inr (mem_singleton.2 h)))⟩

theorem card_touching_singleton (v : Site d) : (touching ({v} : Finset (Site d))).card ≤ 2 * d := by
  unfold touching
  rw [singleton_biUnion]
  refine (card_biUnion_le_card_mul _ _ 2 fun i _ ↦ card_le_two).trans ?_
  rw [card_univ, Fintype.card_fin]
  exact (mul_comm d 2).le

theorem bad_nonneg (s : Site d → Bool) (e : Bond d) : 0 ≤ bad s e := by
  unfold bad
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem bad_le_one (s : Site d → Bool) (e : Bond d) : bad s e ≤ 1 := by
  unfold bad
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem bad_congr {s s' : Site d → Bool} {e : Bond d} (h1 : s e.1 = s' e.1)
    (h2 : s (tip e) = s' (tip e)) : bad s e = bad s' e := by
  unfold bad
  rw [h1, h2]

theorem bad_update_left {v : Site d} {e : Bond d} (h : e.1 = v) (s : Site d → Bool) (c : Bool) :
    bad (Function.update s v c) e = if c = s (tip e) then 0 else 1 := by
  have h' : tip e ≠ v := fun h1 ↦ tip_ne e (h1.trans h.symm)
  unfold bad
  rw [h, Function.update_self, Function.update_of_ne h']

theorem bad_update_right {v : Site d} {e : Bond d} (h : tip e = v) (s : Site d → Bool) (c : Bool) :
    bad (Function.update s v c) e = if s e.1 = c then 0 else 1 := by
  have h' : e.1 ≠ v := fun h1 ↦ tip_ne e (h.trans h1.symm)
  unfold bad
  rw [h, Function.update_self, Function.update_of_ne h']

theorem bad_update_of_notMem {v : Site d} {e : Bond d} (he : e ∉ touching {v}) (s : Site d → Bool)
    (c : Bool) : bad (Function.update s v c) e = bad s e :=
  bad_congr (Function.update_of_ne (ne_of_notMem he).1 _ _)
    (Function.update_of_ne (ne_of_notMem he).2 _ _)

/-- How much a plus at `v` is preferred to a minus: the number of the neighbours with plus minus the
number of the neighbours with minus. -/
def bias (s : Site d → Bool) (v : Site d) : ℝ :=
  ∑ e ∈ touching {v}, (bad (Function.update s v false) e - bad (Function.update s v true) e)

theorem step_left_le {x y : Bool} (h : x ≤ y) :
    ((if false = x then (0 : ℝ) else 1) - if true = x then 0 else 1) ≤
      (if false = y then (0 : ℝ) else 1) - if true = y then 0 else 1 := by
  cases x <;> cases y
  · exact le_rfl
  · norm_num
  · exact absurd h (by decide)
  · exact le_rfl

theorem step_right_le {x y : Bool} (h : x ≤ y) :
    ((if x = false then (0 : ℝ) else 1) - if x = true then 0 else 1) ≤
      (if y = false then (0 : ℝ) else 1) - if y = true then 0 else 1 := by
  cases x <;> cases y
  · exact le_rfl
  · norm_num
  · exact absurd h (by decide)
  · exact le_rfl

theorem bias_mono {s s' : Site d → Bool} (h : s ≤ s') (v : Site d) : bias s v ≤ bias s' v := by
  unfold bias
  refine sum_le_sum fun e he ↦ ?_
  rcases ends_of_mem he with h1 | h1
  · rw [bad_update_left h1, bad_update_left h1, bad_update_left h1, bad_update_left h1]
    exact step_left_le (h (tip e))
  · rw [bad_update_right h1, bad_update_right h1, bad_update_right h1, bad_update_right h1]
    exact step_right_le (h e.1)

theorem unequal_update (s : Site d → Bool) {A : Finset (Site d)} {v : Site d} (hv : v ∈ A) :
    unequal A (Function.update s v false) - unequal A (Function.update s v true) = bias s v := by
  unfold unequal bias
  rw [← sum_sub_distrib]
  symm
  refine sum_subset (touching_mono (singleton_subset_iff.2 hv)) fun e _ he ↦ ?_
  rw [bad_update_of_notMem he, bad_update_of_notMem he, sub_self]

/-- One spin changes the number of unequal pairs by at most `2 * d`. -/
theorem unequal_le_update (A : Finset (Site d)) (s : Site d → Bool) (v : Site d) (c : Bool) :
    unequal A s ≤ unequal A (Function.update s v c) + 2 * d := by
  have h : unequal A s - unequal A (Function.update s v c) ≤ 2 * d := by
    unfold unequal
    rw [← sum_sub_distrib]
    calc ∑ e ∈ touching A, (bad s e - bad (Function.update s v c) e)
        ≤ ∑ e ∈ touching A, (if e ∈ touching {v} then (1 : ℝ) else 0) := by
          refine sum_le_sum fun e _ ↦ ?_
          by_cases he : e ∈ touching {v}
          · rw [ite_eq_left he]
            linarith [bad_le_one s e, bad_nonneg (Function.update s v c) e]
          · rw [ite_eq_right he]
            exact (sub_eq_zero.2 (bad_update_of_notMem he s c).symm).le
      _ = (((touching A).filter fun e ↦ e ∈ touching {v}).card : ℝ) := by rw [sum_boole]
      _ ≤ ((touching ({v} : Finset (Site d))).card : ℝ) :=
          Nat.cast_le.2 (card_le_card fun e he ↦ (mem_filter.1 he).2)
      _ ≤ 2 * d := by exact_mod_cast card_touching_singleton v
  linarith

/-! ## 2. Stages -/

/-- A finite set of free sites, and the frozen spins at the other sites. -/
structure Stage (d : ℕ) where
  /-- The free sites. -/
  free : Finset (Site d)
  /-- The frozen spins.  The values at the free sites have no meaning. -/
  out : Site d → Bool

/-- The configurations of the free spins. -/
abbrev Stage.Config (s : Stage d) : Type :=
  s.free → Bool

/-- The spins at all sites of `ℤ^d`, the free and the frozen ones. -/
def Stage.fill (s : Stage d) (σ : s.Config) : Site d → Bool :=
  glue s.out s.free σ

theorem fill_of_mem {s : Stage d} (σ : s.Config) {v : Site d} (h : v ∈ s.free) :
    s.fill σ v = σ ⟨v, h⟩ :=
  glue_of_mem σ h

theorem fill_of_notMem {s : Stage d} (σ : s.Config) {v : Site d} (h : v ∉ s.free) :
    s.fill σ v = s.out v :=
  glue_of_notMem σ h

theorem fill_coe {s : Stage d} (σ : s.Config) (v : s.free) : s.fill σ v = σ v :=
  glue_coe σ v

theorem fill_update (s : Stage d) (σ : s.Config) (v : s.free) (c : Bool) :
    s.fill (Function.update σ v c) = Function.update (s.fill σ) (v : Site d) c :=
  glue_update s.out s.free σ v c

theorem fill_le_fill {s : Stage d} {σ τ : s.Config} (h : ∀ v, σ v ≤ τ v) :
    s.fill σ ≤ s.fill τ := by
  intro v
  by_cases hv : v ∈ s.free
  · exact (fill_of_mem σ hv).le.trans ((h _).trans (fill_of_mem τ hv).ge)
  · exact ((fill_of_notMem σ hv).trans (fill_of_notMem τ hv).symm).le

/-- The weight of a configuration. -/
def weight (b : ℝ) (s : Stage d) (σ : s.Config) : ℝ :=
  Real.exp (-b * unequal s.free (s.fill σ))

theorem weight_pos (b : ℝ) (s : Stage d) (σ : s.Config) : 0 < weight b s σ :=
  Real.exp_pos _

/-- The partition function. -/
def part (b : ℝ) (s : Stage d) : ℝ :=
  ∑ σ, weight b s σ

theorem part_eq (b : ℝ) (s : Stage d) : part b s = ∑ σ, weight b s σ :=
  rfl

theorem part_pos (b : ℝ) (s : Stage d) : 0 < part b s :=
  sum_pos (fun σ _ ↦ weight_pos b s σ) univ_nonempty

/-- The equilibrium of a stage. -/
def law (b : ℝ) (s : Stage d) : s.Config → ℝ :=
  normalized (weight b s)

theorem law_eq (b : ℝ) (s : Stage d) (σ : s.Config) : law b s σ = weight b s σ / part b s :=
  rfl

theorem law_pos (b : ℝ) (s : Stage d) (σ : s.Config) : 0 < law b s σ :=
  div_pos (weight_pos b s σ) (part_pos b s)

theorem isProbability_law (b : ℝ) (s : Stage d) : IsProbability (law b s) :=
  isProbability_normalized (weight_pos b s)

/-- The dynamics of a stage: each free spin is drawn anew at rate one. -/
def dyn (b : ℝ) (s : Stage d) : Matrix s.Config s.Config ℝ :=
  heatBath (rule (weight b s))

theorem isGenerator_dyn (b : ℝ) (s : Stage d) : IsGenerator (dyn b s) :=
  isGenerator_heatBath fun σ v ↦ rule_mem (weight_pos b s) σ v

theorem reversible_law (b : ℝ) (s : Stage d) : Reversible (law b s) (dyn b s) := by
  intro σ τ
  have h : weight b s σ * dyn b s σ τ = weight b s τ * dyn b s τ σ :=
    reversible_heatBath (weight_pos b s) σ τ
  rw [law_eq, law_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, h]

/-- The probability of a plus depends on the neighbours alone. -/
theorem rule_eq (b : ℝ) (s : Stage d) (σ : s.Config) (v : s.free) :
    rule (weight b s) σ v = 1 / (1 + Real.exp (-b * bias (s.fill σ) v)) := by
  have h : weight b s (Function.update σ v false) =
      weight b s (Function.update σ v true) * Real.exp (-b * bias (s.fill σ) v) := by
    unfold weight
    rw [fill_update, fill_update, ← Real.exp_add, ← unequal_update (s.fill σ) v.2]
    congr 1
    ring
  have h1 := weight_pos b s (Function.update σ v true)
  have h2 := Real.exp_pos (-b * bias (s.fill σ) v)
  rw [rule, h, div_eq_div_iff (add_pos h1 (mul_pos h1 h2)).ne' (add_pos one_pos h2).ne']
  ring

theorem rule_le_of_fill_le {b : ℝ} (hb : 0 ≤ b) {s s' : Stage d} {σ : s.Config} {τ : s'.Config}
    (h : s.fill σ ≤ s'.fill τ) (v : s.free) (v' : s'.free) (e : (v : Site d) = v') :
    rule (weight b s) σ v ≤ rule (weight b s') τ v' := by
  rw [rule_eq, rule_eq, ← e]
  refine one_div_le_one_div_of_le (add_pos one_pos (Real.exp_pos _)) ?_
  have h1 := mul_le_mul_of_nonneg_left (bias_mono h v) hb
  have h2 : Real.exp (-b * bias (s'.fill τ) v) ≤ Real.exp (-b * bias (s.fill σ) v) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

/-! ## 3. Comparison of two stages -/

/-- The mean of `f` after the spin at `v` has been drawn anew.  Nothing happens if `v` is not
free. -/
def resample (b : ℝ) (s : Stage d) (v : Site d) (f : s.Config → ℝ) (σ : s.Config) : ℝ :=
  if h : v ∈ s.free then
    rule (weight b s) σ ⟨v, h⟩ * f (Function.update σ ⟨v, h⟩ true) +
      (1 - rule (weight b s) σ ⟨v, h⟩) * f (Function.update σ ⟨v, h⟩ false)
  else f σ

theorem resample_of_mem (b : ℝ) (s : Stage d) {v : Site d} (h : v ∈ s.free) (f : s.Config → ℝ)
    (σ : s.Config) : resample b s v f σ =
      rule (weight b s) σ ⟨v, h⟩ * f (Function.update σ ⟨v, h⟩ true) +
        (1 - rule (weight b s) σ ⟨v, h⟩) * f (Function.update σ ⟨v, h⟩ false) :=
  dite_eq_left h

theorem resample_of_notMem (b : ℝ) (s : Stage d) {v : Site d} (h : v ∉ s.free)
    (f : s.Config → ℝ) (σ : s.Config) : resample b s v f σ = f σ :=
  dite_eq_right h

theorem sum_dyn (b : ℝ) (s : Stage d) {C : Finset (Site d)} (hC : s.free ⊆ C) (f : s.Config → ℝ)
    (σ : s.Config) :
    (C.card : ℝ) * f σ + ∑ τ, dyn b s σ τ * f τ = ∑ v ∈ C, resample b s v f σ := by
  have h1 : ∑ τ, dyn b s σ τ * f τ = ∑ v : s.free, (resample b s v f σ - f σ) := by
    refine (sum_heatBath_mul (rule (weight b s)) σ f).trans (sum_congr rfl fun v _ ↦ ?_)
    exact congrArg (fun r ↦ r - f σ) (resample_of_mem b s v.2 f σ).symm
  have h2 : ∑ v : s.free, (resample b s v f σ - f σ) =
      ∑ v ∈ s.free, (resample b s v f σ - f σ) :=
    sum_coe_sort s.free fun v ↦ resample b s v f σ - f σ
  have h3 : ∑ v ∈ s.free, (resample b s v f σ - f σ) = ∑ v ∈ C, (resample b s v f σ - f σ) :=
    sum_subset hC fun v _ hv ↦ by rw [resample_of_notMem b s hv, sub_self]
  rw [h1, h2, h3, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem update_le_of {s s' : Site d → Bool} (h : s ≤ s') {v : Site d} (hv : s' v = true)
    (c : Bool) : Function.update s v c ≤ s' := by
  intro u
  by_cases hu : u = v
  · rw [hu, Function.update_self, hv]
    exact le_plus c
  · rw [Function.update_of_ne hu]
    exact h u

theorem le_update_of {s s' : Site d → Bool} (h : s ≤ s') {v : Site d} (hv : s v = false)
    (c : Bool) : s ≤ Function.update s' v c := by
  intro u
  by_cases hu : u = v
  · rw [hu, Function.update_self, hv]
    exact minus_le c
  · rw [Function.update_of_ne hu]
    exact h u

theorem resample_le {b : ℝ} (hb : 0 ≤ b) {s s' : Stage d}
    (h₁ : ∀ v ∈ s'.free, v ∉ s.free → s.out v = false)
    (h₂ : ∀ v ∈ s.free, v ∉ s'.free → s'.out v = true) {f : s.Config → ℝ} {g : s'.Config → ℝ}
    (hfg : ∀ σ τ, s.fill σ ≤ s'.fill τ → f σ ≤ g τ) {σ : s.Config} {τ : s'.Config}
    (h : s.fill σ ≤ s'.fill τ) (v : Site d) : resample b s v f σ ≤ resample b s' v g τ := by
  by_cases hv : v ∈ s.free
  · have hp := rule_mem (weight_pos b s) σ ⟨v, hv⟩
    by_cases hv' : v ∈ s'.free
    · have k : ∀ x y : Bool, x ≤ y →
          f (Function.update σ ⟨v, hv⟩ x) ≤ g (Function.update τ ⟨v, hv'⟩ y) := by
        intro x y hxy
        refine hfg _ _ ?_
        rw [fill_update, fill_update]
        exact update_le_update h v hxy
      have hq := rule_mem (weight_pos b s') τ ⟨v, hv'⟩
      have hpq := rule_le_of_fill_le hb h ⟨v, hv⟩ ⟨v, hv'⟩ rfl
      rw [resample_of_mem b s hv, resample_of_mem b s' hv']
      have h4 := mul_nonneg hp.1 (sub_nonneg.2 (k true true le_rfl))
      have h5 := mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 (k false true (by decide)))
      have h6 := mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 (k false false le_rfl))
      linarith
    · have k : ∀ x : Bool, f (Function.update σ ⟨v, hv⟩ x) ≤ g τ := by
        intro x
        refine hfg _ _ ?_
        rw [fill_update]
        exact update_le_of h ((fill_of_notMem τ hv').trans (h₂ v hv hv')) x
      rw [resample_of_mem b s hv, resample_of_notMem b s' hv']
      have h4 := mul_nonneg hp.1 (sub_nonneg.2 (k true))
      have h5 := mul_nonneg (sub_nonneg.2 hp.2) (sub_nonneg.2 (k false))
      linarith
  · by_cases hv' : v ∈ s'.free
    · have k : ∀ x : Bool, f σ ≤ g (Function.update τ ⟨v, hv'⟩ x) := by
        intro x
        refine hfg _ _ ?_
        rw [fill_update]
        exact le_update_of h ((fill_of_notMem σ hv).trans (h₁ v hv' hv)) x
      have hq := rule_mem (weight_pos b s') τ ⟨v, hv'⟩
      rw [resample_of_notMem b s hv, resample_of_mem b s' hv']
      have h4 := mul_nonneg hq.1 (sub_nonneg.2 (k true))
      have h5 := mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 (k false))
      linarith
    · rw [resample_of_notMem b s hv, resample_of_notMem b s' hv']
      exact hfg _ _ h

/-- **Comparison of two stages.**  Suppose that the frozen spins of `s` at free sites of `s'` are
minus, and that the frozen spins of `s'` at free sites of `s` are plus.  Then the dynamics of `s`
from a lower start stays below the dynamics of `s'`. -/
theorem evolve_dyn_le {b : ℝ} (hb : 0 ≤ b) {s s' : Stage d}
    (h₁ : ∀ v ∈ s'.free, v ∉ s.free → s.out v = false)
    (h₂ : ∀ v ∈ s.free, v ∉ s'.free → s'.out v = true) {t : ℝ} (ht : 0 ≤ t) {f : s.Config → ℝ}
    {g : s'.Config → ℝ} (hfg : ∀ σ τ, s.fill σ ≤ s'.fill τ → f σ ≤ g τ) {σ : s.Config}
    {τ : s'.Config} (h : s.fill σ ≤ s'.fill τ) :
    evolve (dyn b s) t f σ ≤ evolve (dyn b s') t g τ := by
  refine evolve_le_evolve (rel := fun σ τ ↦ s.fill σ ≤ s'.fill τ)
    (r := ((s.free ∪ s'.free).card : ℝ)) ?_ ht hfg h
  intro f g hfg σ τ h
  rw [sum_dyn b s subset_union_left f σ, sum_dyn b s' subset_union_right g τ]
  exact sum_le_sum fun v _ ↦ resample_le hb h₁ h₂ hfg h v

/-- The law `ν` on the configurations of `s` lies below the law `ν'` on those of `s'`. -/
def Below (s s' : Stage d) (ν : s.Config → ℝ) (ν' : s'.Config → ℝ) : Prop :=
  ∀ (f : s.Config → ℝ) (g : s'.Config → ℝ), (∀ σ τ, s.fill σ ≤ s'.fill τ → f σ ≤ g τ) →
    mean ν f ≤ mean ν' g

theorem Below.push {b : ℝ} (hb : 0 ≤ b) {s s' : Stage d}
    (h₁ : ∀ v ∈ s'.free, v ∉ s.free → s.out v = false)
    (h₂ : ∀ v ∈ s.free, v ∉ s'.free → s'.out v = true) {t : ℝ} (ht : 0 ≤ t) {ν : s.Config → ℝ}
    {ν' : s'.Config → ℝ} (h : Below s s' ν ν') :
    Below s s' (FiniteMarkov.push ν (semigroup (dyn b s) t))
      (FiniteMarkov.push ν' (semigroup (dyn b s') t)) := by
  intro f g hfg
  rw [mean_push, mean_push]
  exact h (evolve (dyn b s) t f) (evolve (dyn b s') t g) fun σ τ hστ ↦
    evolve_dyn_le hb h₁ h₂ ht hfg hστ

/-! ## 4. Maps between finite sets -/

section Transport

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- The law of `e x` if `x` has the law `ν`. -/
def transport (e : Ω → Ω') (ν : Ω → ℝ) (y : Ω') : ℝ :=
  ∑ x, if e x = y then ν x else 0

theorem mean_transport (e : Ω → Ω') (ν : Ω → ℝ) (f : Ω' → ℝ) :
    mean (transport e ν) f = mean ν fun x ↦ f (e x) := by
  unfold mean transport
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem isProbability_transport (e : Ω → Ω') {ν : Ω → ℝ} (hν : IsProbability ν) :
    IsProbability (transport e ν) where
  nonneg y := by
    refine sum_nonneg fun x _ ↦ ?_
    split_ifs
    · exact hν.nonneg x
    · exact le_rfl
  sum_eq_one := by
    unfold transport
    rw [sum_comm, ← hν.sum_eq_one]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem tv_transport_le (e : Ω → Ω') (μ ν : Ω → ℝ) :
    tv (transport e μ) (transport e ν) ≤ tv μ ν := by
  have h : ∑ y, |transport e μ y - transport e ν y| ≤ ∑ x, |μ x - ν x| := by
    calc ∑ y, |transport e μ y - transport e ν y|
        ≤ ∑ y, ∑ x, (if e x = y then |μ x - ν x| else 0) := by
          refine sum_le_sum fun y _ ↦ ?_
          have h1 : transport e μ y - transport e ν y =
              ∑ x, (if e x = y then μ x - ν x else 0) := by
            unfold transport
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun x _ ↦ ?_
            split_ifs
            · rfl
            · exact sub_zero 0
          rw [h1]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
          split_ifs
          · exact le_rfl
          · exact abs_zero.le
      _ = ∑ x, |μ x - ν x| := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  unfold tv
  linarith

/-- The means of a function with values in `[0, 1]` under two laws. -/
theorem mean_sub_le_tv (μ ν : Ω → ℝ) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    mean μ f - mean ν f ≤ 2 * tv μ ν := by
  have h : mean μ f - mean ν f ≤ ∑ x, |μ x - ν x| := by
    unfold mean
    rw [← sum_sub_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    rw [← sub_mul]
    calc (μ x - ν x) * f x ≤ |μ x - ν x| * f x :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hf x).1
      _ ≤ |μ x - ν x| := mul_le_of_le_one_right (abs_nonneg _) (hf x).2
  unfold tv
  linarith

omit [DecidableEq Ω'] in
theorem mean_le_mean_of_forall_le {μ : Ω → ℝ} {ν : Ω' → ℝ} (hμ : IsProbability μ)
    (hν : IsProbability ν) {f : Ω → ℝ} {g : Ω' → ℝ} (h : ∀ x y, f x ≤ g y) :
    mean μ f ≤ mean ν g := by
  have h1 : mean μ f = ∑ x, ∑ y, μ x * ν y * f x := by
    unfold mean
    refine sum_congr rfl fun x _ ↦ ?_
    calc μ x * f x = μ x * f x * ∑ y, ν y := by rw [hν.sum_eq_one, mul_one]
      _ = ∑ y, μ x * ν y * f x := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
  have h2 : mean ν g = ∑ x, ∑ y, μ x * ν y * g y := by
    unfold mean
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    calc ν y * g y = (∑ x, μ x) * (ν y * g y) := by rw [hμ.sum_eq_one, one_mul]
      _ = ∑ x, μ x * ν y * g y := by
          rw [sum_mul]
          exact sum_congr rfl fun x _ ↦ by ring
  rw [h1, h2]
  exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (hμ.nonneg x) (hν.nonneg y))

end Transport

section Push

variable {Ω : Type*} [Fintype Ω]

theorem push_push (ν : Ω → ℝ) (K K' : Matrix Ω Ω ℝ) : push (push ν K) K' = push ν (K * K') := by
  funext z
  unfold push
  simp only [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ mul_assoc _ _ _

theorem push_one [DecidableEq Ω] (ν : Ω → ℝ) : push ν (1 : Matrix Ω Ω ℝ) = ν := by
  funext y
  unfold push
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

end Push

/-! ## 5. The passage from one stage to the next -/

/-- Each site keeps its spin.  Sites that become free start with their frozen spin. -/
def move (s s' : Stage d) (σ : s.Config) : s'.Config :=
  fun v ↦ s.fill σ v

theorem fill_move_of_mem (s : Stage d) {s' : Stage d} (σ : s.Config) {v : Site d}
    (h : v ∈ s'.free) : s'.fill (move s s' σ) v = s.fill σ v :=
  fill_of_mem _ h

/-- The equilibrium of `s`, moved to `s'`, has density at most `B` with respect to the equilibrium
of `s'`. -/
def Warm (b B : ℝ) (s s' : Stage d) : Prop :=
  ∀ τ, transport (move s s') (law b s) τ ≤ B * law b s' τ

/-- The weak Poincaré inequality for a stage. -/
def Relaxes (b α δ : ℝ) (s : Stage d) : Prop :=
  WeakPoincare (law b s) (dyn b s) α δ

/-- `Run b α δ B P s n s'`: there are `n` steps from `s` to `s'`, each to a stage with the property
`P` and with a weak Poincaré inequality, for which the stage before is a warm start. -/
inductive Run (b α δ B : ℝ) (P : Stage d → Prop) (s : Stage d) : ℕ → Stage d → Prop
  | refl : Run b α δ B P s 0 s
  | step {n : ℕ} {s' s'' : Stage d} : Run b α δ B P s n s' → Warm b B s' s'' →
      Relaxes b α δ s'' → P s'' → Run b α δ B P s (n + 1) s''

/-- One stage of the process: the passage to `s'`, then the dynamics of `s'` for a time `t`. -/
def advance (b t : ℝ) (s s' : Stage d) (ν : s.Config → ℝ) : s'.Config → ℝ :=
  push (transport (move s s') ν) (semigroup (dyn b s') t)

/-- **A process that goes through the stages stays close to their equilibria.**  A relation `Dom`
between its law and the law of a fixed dynamics that is kept in each stage holds at the end. -/
theorem Run.follow {b α δ B t : ℝ} {P : Stage d → Prop} {s₀ s : Stage d} {n : ℕ}
    (hrun : Run b α δ B P s₀ n s) (hα : 0 < α) (hδ : 0 ≤ δ) (ht : 0 ≤ t) (c : Stage d)
    (Dom : (s : Stage d) → (s.Config → ℝ) → (c.Config → ℝ) → Prop)
    (hD : ∀ (s s' : Stage d) (ν : s.Config → ℝ) (ν' : c.Config → ℝ), P s' → Dom s ν ν' →
      Dom s' (advance b t s s' ν) (push ν' (semigroup (dyn b c) t))) :
    ∃ ν : s.Config → ℝ, IsProbability ν ∧
      tv ν (law b s) ≤ n * (B * (Real.exp (-(t / α)) + √δ)) ∧
        ∀ ν' : c.Config → ℝ, Dom s₀ (law b s₀) ν' →
          Dom s ν (push ν' (semigroup (dyn b c) (n * t))) := by
  induction hrun with
  | refl =>
    refine ⟨law b s₀, isProbability_law b s₀, ?_, fun ν' h ↦ ?_⟩
    · exact le_of_eq (by rw [tv_self, Nat.cast_zero, zero_mul])
    · rw [Nat.cast_zero, zero_mul, semigroup_zero, push_one]
      exact h
  | @step n s' s'' _ hw hr hp ih =>
    obtain ⟨ν, hν, h1, h2⟩ := ih
    have hK := (isGenerator_dyn b s'').isKernel_semigroup ht
    refine ⟨advance b t s' s'' ν, hK.isProbability_push (isProbability_transport _ hν), ?_,
      fun ν' h ↦ ?_⟩
    · have h3 : tv (advance b t s' s'' ν) (advance b t s' s'' (law b s')) ≤
          tv (transport (move s' s'') ν) (transport (move s' s'') (law b s')) :=
        hK.tv_push_le _ _
      have h4 := tv_transport_le (move s' s'') ν (law b s')
      have h5 : tv (advance b t s' s'' (law b s')) (law b s'') ≤
          B * (Real.exp (-(t / α)) + √δ) :=
        WeakPoincare.tv_push_le hr (isGenerator_dyn b s'') (reversible_law b s'') hα hδ
          (isProbability_law b s'') (law_pos b s'')
          (isProbability_transport _ (isProbability_law b s')) hw ht
      have h6 := tv_triangle (advance b t s' s'' ν) (advance b t s' s'' (law b s')) (law b s'')
      push_cast
      linarith
    · have e : ((n + 1 : ℕ) : ℝ) * t = n * t + t := by
        push_cast
        ring
      rw [e, semigroup_add, ← push_push]
      exact hD s' s'' ν _ hp (h2 ν' h)

/-- All free sites of `s` are free in `c`, and all frozen spins of `s` are plus. -/
def High (c s : Stage d) : Prop :=
  s.free ⊆ c.free ∧ ∀ v, s.out v = true

theorem below_next_right {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) {c : Stage d} {s s' : Stage d}
    (hs' : High c s') {ν : s.Config → ℝ} {ν' : c.Config → ℝ} (h : Below c s ν' ν) :
    Below c s' (push ν' (semigroup (dyn b c) t)) (advance b t s s' ν) := by
  refine Below.push hb (fun v hv hv' ↦ absurd (hs'.1 hv) hv') (fun v _ _ ↦ hs'.2 v) ht
    fun f g hfg ↦ ?_
  rw [mean_transport]
  refine h f (fun σ ↦ g (move s s' σ)) fun σ τ hστ ↦ hfg _ _ fun v ↦ ?_
  by_cases hv : v ∈ s'.free
  · rw [fill_move_of_mem s τ hv]
    exact hστ v
  · rw [fill_of_notMem _ hv, hs'.2 v]
    exact le_plus _

theorem below_start_right (b : ℝ) {c s : Stage d} (h₀ : s.free = ∅) (hs : High c s)
    {ν : c.Config → ℝ} (hν : IsProbability ν) : Below c s ν (law b s) := by
  intro f g hfg
  refine mean_le_mean_of_forall_le hν (isProbability_law b s) fun σ τ ↦ hfg σ τ fun v ↦ ?_
  have hv : v ∉ s.free := by
    rw [h₀]
    exact notMem_empty v
  rw [fill_of_notMem τ hv, hs.2 v]
  exact le_plus _

/-! ## 6. The density of one equilibrium with respect to the next -/

theorem fill_move {s s' : Stage d} (h : s.free ⊆ s'.free) (ho : s'.out = s.out) (σ : s.Config) :
    s'.fill (move s s' σ) = s.fill σ := by
  funext v
  by_cases hv : v ∈ s'.free
  · exact fill_move_of_mem s σ hv
  · have hv' : v ∉ s.free := fun h' ↦ hv (h h')
    rw [fill_of_notMem _ hv, fill_of_notMem σ hv', ho]

theorem move_injective {s s' : Stage d} (h : s.free ⊆ s'.free) :
    Function.Injective (move s s') := by
  intro σ τ e
  funext v
  have h1 : s.fill σ v = s.fill τ v := congrFun e ⟨v, h v.2⟩
  rwa [fill_coe, fill_coe] at h1

/-- Freeing sites changes the weights by a constant factor, as long as the new spins keep their
frozen values. -/
theorem weight_move (b : ℝ) {s s' : Stage d} (h : s.free ⊆ s'.free) (ho : s'.out = s.out) :
    ∃ k : ℝ, 0 < k ∧ ∀ σ, weight b s' (move s s' σ) = k * weight b s σ := by
  refine ⟨Real.exp (-b * ∑ e ∈ touching s'.free \ touching s.free, bad s.out e),
    Real.exp_pos _, fun σ ↦ ?_⟩
  have h1 : unequal s'.free (s.fill σ) =
      ∑ e ∈ touching s'.free \ touching s.free, bad s.out e + unequal s.free (s.fill σ) := by
    unfold unequal
    rw [← sum_sdiff (touching_mono h)]
    congr 1
    refine sum_congr rfl fun e he ↦ ?_
    have h2 := (mem_sdiff.1 he).2
    exact bad_congr (fill_of_notMem σ fun h' ↦ h2 (mem_touching_iff.2 (Or.inl h')))
      (fill_of_notMem σ fun h' ↦ h2 (mem_touching_iff.2 (Or.inr h')))
  unfold weight
  rw [fill_move h ho, h1, ← Real.exp_add]
  congr 1
  ring

/-- The probability that all sites freed between `s` and `s'` have their old spins. -/
def keepProb (b : ℝ) (s s' : Stage d) : ℝ :=
  ∑ τ : s'.Config, if ∀ v : s'.free, (v : Site d) ∉ s.free → τ v = s'.out v then law b s' τ else 0

theorem sum_law_move (b : ℝ) {s s' : Stage d} (h : s.free ⊆ s'.free) (ho : s'.out = s.out) :
    ∑ σ, law b s' (move s s' σ) = keepProb b s s' := by
  unfold keepProb
  rw [← sum_filter]
  refine sum_bij (fun σ _ ↦ move s s' σ) (fun σ _ ↦ ?_) (fun σ _ τ _ e ↦ move_injective h e)
    (fun τ hτ ↦ ?_) fun _ _ ↦ rfl
  · refine mem_filter.2 ⟨mem_univ _, fun v hv ↦ ?_⟩
    rw [ho]
    exact fill_of_notMem σ hv
  · have h1 := (mem_filter.1 hτ).2
    refine ⟨move s' s τ, mem_univ _, ?_⟩
    funext v
    change s.fill (move s' s τ) v = τ v
    by_cases hv : (v : Site d) ∈ s.free
    · rw [fill_move_of_mem s' τ hv, fill_coe]
    · rw [fill_of_notMem _ hv, h1 v hv, ho]

/-- **Freeing sites.**  The density is the inverse of the probability that the freed spins are as
before. -/
theorem warm_of_prob {b B : ℝ} {s s' : Stage d} (h : s.free ⊆ s'.free) (ho : s'.out = s.out)
    (hB : 1 ≤ B * keepProb b s s') : Warm b B s s' := by
  obtain ⟨k, hk, hw⟩ := weight_move b h ho
  have hZ := part_pos b s
  have hZ' := part_pos b s'
  have h1 : keepProb b s s' = k * part b s / part b s' := by
    rw [← sum_law_move b h ho, part_eq b s, mul_sum, sum_div]
    exact sum_congr rfl fun σ _ ↦ by rw [law_eq, hw σ]
  have h2 : 0 < keepProb b s s' := by
    rw [h1]
    exact div_pos (mul_pos hk hZ) hZ'
  have hB0 : 0 ≤ B := by
    by_contra hneg
    have h3 := mul_neg_of_neg_of_pos (not_le.1 hneg) h2
    linarith
  intro τ
  by_cases hτ : ∃ σ, move s s' σ = τ
  · obtain ⟨σ, rfl⟩ := hτ
    have h3 : transport (move s s') (law b s) (move s s' σ) = law b s σ := by
      unfold transport
      rw [sum_eq_single σ, ite_eq_left rfl]
      · intro ρ _ hρ
        exact ite_eq_right fun e ↦ hρ (move_injective h e)
      · intro hσ
        exact absurd (mem_univ σ) hσ
    have h4 : law b s' (move s s' σ) = keepProb b s s' * law b s σ := by
      have h5 : weight b s σ = law b s σ * part b s := by
        rw [law_eq, div_mul_cancel₀ _ hZ.ne']
      rw [h1, law_eq b s', hw σ, h5]
      ring
    rw [h3, h4, ← mul_assoc]
    exact le_mul_of_one_le_left (law_pos b s σ).le hB
  · have h3 : transport (move s s') (law b s) τ = 0 :=
      sum_eq_zero fun σ _ ↦ ite_eq_right fun e ↦ hτ ⟨σ, e⟩
    rw [h3]
    exact mul_nonneg hB0 (law_pos b s' τ).le

/-- One flip changes a probability by at most the factor `exp (2 * d * b)`. -/
theorem law_update_le {b : ℝ} (hb : 0 ≤ b) (s : Stage d) (σ : s.Config) (v : s.free) (c : Bool) :
    law b s (Function.update σ v c) ≤ Real.exp (2 * d * b) * law b s σ := by
  rw [law_eq, law_eq, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (part_pos b s).le
  unfold weight
  rw [fill_update, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (unequal_le_update s.free (s.fill σ) v c) hb
  linarith

/-- **Freeing one site** costs at most the factor `1 + exp (2 * d * b)`. -/
theorem warm_insert {b B : ℝ} (hb : 0 ≤ b) (hB : 1 + Real.exp (2 * d * b) ≤ B) {s s' : Stage d}
    {w : Site d} (hw : w ∉ s.free) (hs' : s'.free = insert w s.free) (ho : s'.out = s.out) :
    Warm b B s s' := by
  have hsub : s.free ⊆ s'.free := by
    rw [hs']
    exact subset_insert _ _
  have hw' : w ∈ s'.free := by
    rw [hs']
    exact mem_insert_self _ _
  refine warm_of_prob hsub ho ?_
  obtain ⟨p, hp⟩ : ∃ p : s'.Config → Prop, ∀ τ, p τ ↔ τ ⟨w, hw'⟩ = s'.out w := ⟨_, fun _ ↦ Iff.rfl⟩
  classical
  have h1 : keepProb b s s' = ∑ τ : s'.Config, if p τ then law b s' τ else 0 := by
    unfold keepProb
    refine sum_congr rfl fun τ _ ↦ if_congr ?_ rfl rfl
    rw [hp τ]
    constructor
    · exact fun h ↦ h ⟨w, hw'⟩ hw
    · intro h v hv
      have h2 : (v : Site d) = w := by
        have h3 := (Finset.ext_iff.1 hs' (v : Site d)).1 v.2
        exact (mem_insert.1 h3).resolve_right hv
      have h4 : v = ⟨w, hw'⟩ := Subtype.ext h2
      rw [h4]
      exact h
  obtain ⟨φ, hφ⟩ : ∃ φ : s'.Config → s'.Config,
      ∀ τ, φ τ = Function.update τ ⟨w, hw'⟩ (!τ ⟨w, hw'⟩) := ⟨_, fun _ ↦ rfl⟩
  have hinv : Function.Involutive φ := by
    intro τ
    rw [hφ (φ τ), hφ τ, Function.update_self, Function.update_idem, Bool.not_not,
      Function.update_eq_self]
  have h2 : ∑ τ : s'.Config, (if p τ then 0 else law b s' τ) ≤
      Real.exp (2 * d * b) * keepProb b s s' := by
    rw [h1, mul_sum, ← Equiv.sum_comp hinv.toPerm fun τ ↦ if p τ then 0 else law b s' τ]
    refine sum_le_sum fun τ _ ↦ ?_
    change (if p (φ τ) then 0 else law b s' (φ τ)) ≤ _
    have h3 : p (φ τ) ↔ ¬p τ := by
      rw [hp, hp, hφ τ, Function.update_self]
      cases τ ⟨w, hw'⟩ <;> cases s'.out w <;> decide
    by_cases hτ : p τ
    · have hτ' : ¬p (φ τ) := fun h ↦ h3.1 h hτ
      rw [ite_eq_right hτ', ite_eq_left hτ, hφ τ]
      exact law_update_le hb s' τ _ _
    · rw [ite_eq_left (h3.2 hτ), ite_eq_right hτ]
      exact (mul_zero _).ge
  have h4 : (1 : ℝ) = keepProb b s s' + ∑ τ : s'.Config, (if p τ then 0 else law b s' τ) := by
    rw [h1, ← sum_add_distrib, ← (isProbability_law b s').sum_eq_one]
    refine sum_congr rfl fun τ _ ↦ ?_
    split_ifs
    · rw [add_zero]
    · rw [zero_add]
  have h5 : 0 ≤ keepProb b s s' := by
    rw [h1]
    refine sum_nonneg fun τ _ ↦ ?_
    split_ifs
    · exact (law_pos b s' τ).le
    · exact le_rfl
  have h6 := mul_le_mul_of_nonneg_right hB h5
  linarith

/-! ## 7. The start from all plus -/

theorem spinAt_mem {V : Type*} (v : V) (σ : V → Bool) : 0 ≤ spinAt v σ ∧ spinAt v σ ≤ 1 := by
  refine ⟨spinAt_nonneg v σ, ?_⟩
  unfold spinAt
  split_ifs
  · exact le_rfl
  · exact zero_le_one

section Point

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The law of a process at time zero, if it starts in `x`. -/
def point (x y : Ω) : ℝ :=
  if y = x then 1 else 0

theorem mean_point (x : Ω) (f : Ω → ℝ) : mean (point x) f = f x := by
  unfold mean point
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

theorem isProbability_point (x : Ω) : IsProbability (point x) where
  nonneg y := by
    unfold point
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by
    unfold point
    rw [sum_ite_eq', ite_eq_left (mem_univ _)]

theorem push_point (x : Ω) (K : Matrix Ω Ω ℝ) : push (point x) K = fun y ↦ K x y := by
  funext y
  unfold push point
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]

end Point

/-- Every law lies below the start from all plus. -/
theorem below_point (c : Stage d) {ν : c.Config → ℝ} (hν : IsProbability ν) :
    Below c c ν (point (fun _ ↦ true : c.Config)) := by
  intro f g hfg
  rw [mean_point]
  have h : mean ν f ≤ ∑ σ, ν σ * g (fun _ ↦ true) :=
    sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
      (hfg σ (fun _ ↦ true) (fill_le_fill fun _ ↦ le_plus _)) (hν.nonneg σ)
  rwa [← sum_mul, hν.sum_eq_one, one_mul] at h

/-- An increasing function of the free spins, as a function of all spins. -/
theorem le_of_fill_le {s : Stage d} {f : s.Config → ℝ} (hf : Monotone f) (σ τ : s.Config)
    (h : s.fill σ ≤ s.fill τ) : f σ ≤ f τ := by
  refine hf fun v ↦ ?_
  have h1 := h (v : Site d)
  rw [fill_coe σ v, fill_coe τ v] at h1
  exact h1

/-- **From the stages to the start from all plus.**  A run begins with plus frozen everywhere and
ends in `c`.  Then the dynamics of `c`, started from all plus, is close to its equilibrium at the
time `T`. -/
theorem tv_plus_le {b α δ B T : ℝ} (hb : 0 ≤ b) (hα : 0 < α) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    {c r : Stage d} {m : ℕ} (hr : r.free = ∅) (hr' : High c r)
    (hrun : Run b α δ B (High c) r m c) (hm : 0 < m) :
    tv (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ true) τ) (law b c) ≤
      4 * c.free.card * (m * (B * (Real.exp (-(T / m / α)) + √δ))) := by
  have hK := (isGenerator_dyn b c).isKernel_semigroup hT
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have em : (m : ℝ) * (T / m) = T := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hm']
  have htm : 0 ≤ T / m := div_nonneg hT (Nat.cast_nonneg m)
  obtain ⟨μ, _, h1, h2⟩ := hrun.follow hα hδ htm c (fun s ν ν' ↦ Below c s ν' ν)
    fun s s' ν ν' hs' h ↦ below_next_right hb htm hs' h
  obtain ⟨ν, hν⟩ : ∃ ν : c.Config → ℝ,
      ν = push (point (fun _ ↦ true : c.Config)) (semigroup (dyn b c) T) := ⟨_, rfl⟩
  have hprob : IsProbability ν := by
    rw [hν]
    exact hK.isProbability_push (isProbability_point _)
  have hrow : (fun τ ↦ semigroup (dyn b c) T (fun _ ↦ true) τ) = ν := by
    rw [hν, push_point]
  have up : Below c c ν μ := by
    have h3 : Below c c (push (point (fun _ ↦ true : c.Config))
        (semigroup (dyn b c) (m * (T / m)))) μ :=
      h2 _ (below_start_right b hr hr' (isProbability_point _))
    rw [em] at h3
    rw [hν]
    exact h3
  have low : Below c c (law b c) ν := by
    have h3 : Below c c (push (law b c) (semigroup (dyn b c) T))
        (push (point (fun _ ↦ true : c.Config)) (semigroup (dyn b c) T)) :=
      Below.push hb (fun v hv hv' ↦ absurd hv hv') (fun v hv hv' ↦ absurd hv hv') hT
        (below_point c (isProbability_law b c))
    rw [(reversible_law b c).push_semigroup (isGenerator_dyn b c) T] at h3
    rw [hν]
    exact h3
  have hl : ∀ f : c.Config → ℝ, Monotone f → mean (law b c) f ≤ mean ν f :=
    fun f hf ↦ low f f (le_of_fill_le hf)
  have hu : ∀ f : c.Config → ℝ, Monotone f → mean ν f ≤ mean μ f :=
    fun f hf ↦ up f f (le_of_fill_le hf)
  have h4 : tv ν (law b c) ≤
      2 * ∑ v : c.free, (mean μ (spinAt v) - mean (law b c) (spinAt v)) :=
    tv_le_of_between hprob (isProbability_law b c) (fun f hf ↦ ⟨hl f hf, hu f hf⟩)
      fun f hf ↦ ⟨le_rfl, (hl f hf).trans (hu f hf)⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = m * (B * (Real.exp (-(T / m / α)) + √δ)) := ⟨_, rfl⟩
  rw [← hE] at h1
  have h5 : ∀ v ∈ (univ : Finset c.free),
      mean μ (spinAt v) - mean (law b c) (spinAt v) ≤ 2 * E := by
    intro v _
    have h6 := mean_sub_le_tv μ (law b c) (f := spinAt v) (spinAt_mem v)
    linarith
  have h7 := sum_le_card_nsmul _ _ _ h5
  rw [card_univ, Fintype.card_coe, nsmul_eq_mul] at h7
  rw [hrow, ← hE]
  linarith

end

end ColdIsing.Stages
