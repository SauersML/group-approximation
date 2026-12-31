/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Ising.Stages

/-!
# A chain of equilibria that stays below the true dynamics

`c` is the stage of the true dynamics: the box, with plus outside. A comparison process goes through
other stages `s`, which may be much larger than the box. It lies below the true dynamics on the box
as long as the frozen spins of `s` inside the box are minus (`Low c s`); outside the box it may be
changed at will, because the true process is plus there.

There are two kinds of steps.

* *Warm step*: the old equilibrium has a bounded density with respect to the new one, and the new
  one satisfies a weak Poincaré inequality.
* *Reset*: the spins outside the box are drawn anew from the new equilibrium, given the spins in the
  box. This costs the distance of the two equilibria on the box.

`Chain.follow`: at the end of the chain, the comparison process is close to the equilibrium of the
last stage and lies below the true dynamics.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site)
open ColdIsing.Stages

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

/-- The frozen spins of `s` at sites of `c` are minus. -/
def Low (c s : Stage d) : Prop :=
  ∀ v ∈ c.free, v ∉ s.free → s.out v = false

/-- The spins of a configuration of `s` at the free sites of `c`. -/
def trace (c s : Stage d) (σ : s.Config) : c.free → Bool :=
  fun v ↦ s.fill σ v

/-- The equilibrium of `s`, seen at the free sites of `c`. -/
def marginal (b : ℝ) (c s : Stage d) : (c.free → Bool) → ℝ :=
  transport (trace c s) (law b s)

/-- The equilibria of `s` and `s'` are within `ε` at the free sites of `c`. -/
def Near (b ε : ℝ) (c s s' : Stage d) : Prop :=
  tv (marginal b c s) (marginal b c s') ≤ ε

/-- A chain of `n` steps from the stage `s₀`. -/
inductive Chain (b α δ B ε : ℝ) (c s₀ : Stage d) : ℕ → Stage d → Prop
  | refl : Chain b α δ B ε c s₀ 0 s₀
  | warm {n : ℕ} {s s' : Stage d} : Chain b α δ B ε c s₀ n s → Warm b B s s' →
      Relaxes b α δ s' → Low c s' → Chain b α δ B ε c s₀ (n + 1) s'
  | reset {n : ℕ} {s s' : Stage d} : Chain b α δ B ε c s₀ n s → c.free ⊆ s.free →
      c.free ⊆ s'.free → Near b ε c s s' → Low c s' → Chain b α δ B ε c s₀ (n + 1) s'

theorem fill_trace {c s : Stage d} (h : c.free ⊆ s.free) (σ : s.Config) (v : Site d)
    (hv : v ∈ c.free) : s.fill σ v = σ ⟨v, h hv⟩ :=
  fill_of_mem σ (h hv)

theorem trace_surjective {c s : Stage d} (h : c.free ⊆ s.free) :
    Function.Surjective (trace c s) := by
  intro x
  refine ⟨fun u ↦ if hu : (u : Site d) ∈ c.free then x ⟨u, hu⟩ else false, funext fun v ↦ ?_⟩
  unfold trace
  rw [fill_trace h _ _ v.2]
  exact dite_eq_left v.2

theorem isProbability_marginal (b : ℝ) (c s : Stage d) : IsProbability (marginal b c s) :=
  isProbability_transport _ (isProbability_law b s)

theorem marginal_pos (b : ℝ) {c s : Stage d} (h : c.free ⊆ s.free) (x : c.free → Bool) :
    0 < marginal b c s x := by
  obtain ⟨σ, hσ⟩ := trace_surjective h x
  refine sum_pos' (fun τ _ ↦ ?_) ⟨σ, mem_univ _, ?_⟩
  · split_ifs
    · exact (law_pos b s τ).le
    · exact le_rfl
  · rw [ite_eq_left hσ]
    exact law_pos b s σ

/-- A function of the trace, averaged under the equilibrium. -/
theorem sum_law_trace (b : ℝ) (c s : Stage d) (g : (c.free → Bool) → ℝ) :
    ∑ τ, law b s τ * g (trace c s τ) = ∑ x, marginal b c s x * g x :=
  (mean_transport (trace c s) (law b s) g).symm

/-- The average of `f` over the configurations of `s` with the trace `x`. -/
def fibreMean (b : ℝ) (c s : Stage d) (f : s.Config → ℝ) (x : c.free → Bool) : ℝ :=
  (∑ τ, if trace c s τ = x then law b s τ * f τ else 0) / marginal b c s x

theorem fibreMean_le (b : ℝ) {c s : Stage d} (h : c.free ⊆ s.free) (f : s.Config → ℝ)
    (x : c.free → Bool) {r : ℝ} (hf : ∀ τ, trace c s τ = x → f τ ≤ r) :
    fibreMean b c s f x ≤ r := by
  unfold fibreMean
  rw [div_le_iff₀ (marginal_pos b h x)]
  unfold marginal transport
  rw [mul_sum]
  refine sum_le_sum fun τ _ ↦ ?_
  split_ifs with hτ
  · rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left (hf τ hτ) (law_pos b s τ).le
  · exact (mul_zero r).ge

/-- The spins outside the free sites of `c` are drawn anew from the equilibrium of `s'`. -/
def redraw (b : ℝ) (c s s' : Stage d) (ν : s.Config → ℝ) (τ : s'.Config) : ℝ :=
  transport (trace c s) ν (trace c s' τ) / marginal b c s' (trace c s' τ) * law b s' τ

theorem mean_redraw (b : ℝ) (c s s' : Stage d) (ν : s.Config → ℝ) (f : s'.Config → ℝ) :
    mean (redraw b c s s' ν) f = mean ν fun σ ↦ fibreMean b c s' f (trace c s σ) := by
  rw [← mean_transport (trace c s) ν (fibreMean b c s' f)]
  unfold mean
  have h : ∀ x : c.free → Bool, transport (trace c s) ν x * fibreMean b c s' f x =
      ∑ τ, if trace c s' τ = x then redraw b c s s' ν τ * f τ else 0 := by
    intro x
    unfold fibreMean
    rw [mul_div_assoc', mul_sum, sum_div]
    refine sum_congr rfl fun τ _ ↦ ?_
    split_ifs with hτ
    · unfold redraw
      rw [hτ]
      ring
    · rw [mul_zero, zero_div]
  rw [sum_congr rfl fun x _ ↦ h x, sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem redraw_nonneg (b : ℝ) (c s s' : Stage d) {ν : s.Config → ℝ} (hν : IsProbability ν)
    (τ : s'.Config) : 0 ≤ redraw b c s s' ν τ :=
  mul_nonneg (div_nonneg ((isProbability_transport _ hν).nonneg _)
    ((isProbability_marginal b c s').nonneg _)) (law_pos b s' τ).le

theorem isProbability_redraw (b : ℝ) {c s s' : Stage d} (h : c.free ⊆ s'.free)
    {ν : s.Config → ℝ} (hν : IsProbability ν) : IsProbability (redraw b c s s' ν) where
  nonneg := redraw_nonneg b c s s' hν
  sum_eq_one := by
    have h1 := mean_redraw b c s s' ν fun _ ↦ 1
    have h2 : ∀ x, fibreMean b c s' (fun _ ↦ (1 : ℝ)) x = 1 := by
      intro x
      unfold fibreMean
      rw [div_eq_one_iff_eq (marginal_pos b h x).ne']
      unfold marginal transport
      exact sum_congr rfl fun τ _ ↦ by rw [mul_one]
    simp only [mean, h2, mul_one] at h1
    rw [h1, hν.sum_eq_one]

/-- After the redraw, the distance from the equilibrium is the one at the free sites of `c`. -/
theorem tv_redraw (b : ℝ) {c s s' : Stage d} (h : c.free ⊆ s'.free) (ν : s.Config → ℝ) :
    tv (redraw b c s s' ν) (law b s') =
      tv (transport (trace c s) ν) (marginal b c s') := by
  have key : ∑ τ, |redraw b c s s' ν τ - law b s' τ| =
      ∑ x, |transport (trace c s) ν x - marginal b c s' x| := by
    have h1 : ∀ τ : s'.Config, |redraw b c s s' ν τ - law b s' τ| =
        law b s' τ * (fun x ↦ |transport (trace c s) ν x - marginal b c s' x| /
          marginal b c s' x) (trace c s' τ) := by
      intro τ
      have hm := marginal_pos b h (trace c s' τ)
      have e : redraw b c s s' ν τ - law b s' τ =
          law b s' τ * ((transport (trace c s) ν (trace c s' τ) -
            marginal b c s' (trace c s' τ)) / marginal b c s' (trace c s' τ)) := by
        unfold redraw
        rw [sub_div, div_self hm.ne']
        ring
      rw [e, abs_mul, abs_of_pos (law_pos b s' τ), abs_div, abs_of_pos hm]
    rw [sum_congr rfl fun τ _ ↦ h1 τ, sum_law_trace b c s' fun x ↦
      |transport (trace c s) ν x - marginal b c s' x| / marginal b c s' x]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_div_cancel₀ _ (marginal_pos b h x).ne']
  unfold tv
  rw [key]

/-! ## The comparison with the true dynamics -/

/-- A redraw keeps the process below the dynamics of `c`. -/
theorem below_redraw (b : ℝ) {c s s' : Stage d} (hc : ∀ v, c.out v = true) (hs : c.free ⊆ s.free)
    (hs' : c.free ⊆ s'.free) {ν : s.Config → ℝ} {μ : c.Config → ℝ} (h : Below s c ν μ) :
    Below s' c (redraw b c s s' ν) μ := by
  intro f g hfg
  rw [mean_redraw]
  refine h (fun σ ↦ fibreMean b c s' f (trace c s σ)) g fun σ τ hστ ↦ ?_
  refine fibreMean_le b hs' f _ fun ρ hρ ↦ hfg ρ τ fun v ↦ ?_
  by_cases hv : v ∈ c.free
  · have h1 : s'.fill ρ v = s.fill σ v := congrFun hρ ⟨v, hv⟩
    rw [h1]
    exact hστ v
  · rw [fill_of_notMem τ hv, hc v]
    exact le_plus _

/-- A passage to another stage keeps the process below the dynamics of `c`. -/
theorem below_move {c s s' : Stage d} (hc : ∀ v, c.out v = true) (hs' : Low c s')
    {ν : s.Config → ℝ} {μ : c.Config → ℝ} (h : Below s c ν μ) :
    Below s' c (transport (move s s') ν) μ := by
  intro f g hfg
  rw [mean_transport]
  refine h (fun σ ↦ f (move s s' σ)) g fun σ τ hστ ↦ hfg _ _ fun v ↦ ?_
  by_cases hv : v ∈ s'.free
  · rw [fill_move_of_mem s σ hv]
    exact hστ v
  · rw [fill_of_notMem _ hv]
    by_cases hvc : v ∈ c.free
    · rw [hs' v hvc hv]
      exact minus_le _
    · rw [fill_of_notMem τ hvc, hc v]
      exact le_plus _

theorem below_run {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) {c s : Stage d} (hc : ∀ v, c.out v = true)
    (hs : Low c s) {ν : s.Config → ℝ} {μ : c.Config → ℝ} (h : Below s c ν μ) :
    Below s c (push ν (semigroup (dyn b s) t)) (push μ (semigroup (dyn b c) t)) :=
  Below.push hb (fun v hv hv' ↦ hs v hv hv') (fun v _ _ ↦ hc v) ht h

/-- A run of the dynamics does not increase the distance from the equilibrium. -/
theorem tv_run_le {b t : ℝ} (ht : 0 ≤ t) (s : Stage d) (ν : s.Config → ℝ) :
    tv (push ν (semigroup (dyn b s) t)) (law b s) ≤ tv ν (law b s) := by
  have hK := (isGenerator_dyn b s).isKernel_semigroup ht
  have h := hK.tv_push_le ν (law b s)
  rwa [(reversible_law b s).push_semigroup (isGenerator_dyn b s) t] at h

/-- **A process that follows the chain** ends close to the last equilibrium, below the true
dynamics. -/
theorem Chain.follow {b α δ B ε t : ℝ} {c s₀ s : Stage d} {n : ℕ}
    (hch : Chain b α δ B ε c s₀ n s) (hb : 0 ≤ b) (hc : ∀ v, c.out v = true) (hα : 0 < α)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    Low c s₀ → Low c s ∧ ∃ ν : s.Config → ℝ, IsProbability ν ∧
      tv ν (law b s) ≤ n * (B * (Real.exp (-(t / α)) + √δ) + ε) ∧
        ∀ μ : c.Config → ℝ, Below s₀ c (law b s₀) μ →
          Below s c ν (push μ (semigroup (dyn b c) (n * t))) := by
  intro h₀
  have hE : 0 ≤ B * (Real.exp (-(t / α)) + √δ) :=
    mul_nonneg hB (add_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
  have hsplit : ∀ (n : ℕ) (μ : c.Config → ℝ),
      push μ (semigroup (dyn b c) (((n + 1 : ℕ) : ℝ) * t)) =
        push (push μ (semigroup (dyn b c) (n * t))) (semigroup (dyn b c) t) := by
    intro n μ
    have e : ((n + 1 : ℕ) : ℝ) * t = n * t + t := by
      push_cast
      ring
    rw [e, semigroup_add, ← push_push]
  induction hch with
  | refl =>
    refine ⟨h₀, law b s₀, isProbability_law b s₀, ?_, fun μ h ↦ ?_⟩
    · exact le_of_eq (by rw [tv_self, Nat.cast_zero, zero_mul])
    · rw [Nat.cast_zero, zero_mul, semigroup_zero, push_one]
      exact h
  | @warm n s s' _ hw hr hl ih =>
    obtain ⟨_, ν, hν, h1, h2⟩ := ih
    have hK := (isGenerator_dyn b s').isKernel_semigroup ht
    refine ⟨hl, advance b t s s' ν, hK.isProbability_push (isProbability_transport _ hν), ?_,
      fun μ h ↦ ?_⟩
    · have h3 : tv (advance b t s s' ν) (advance b t s s' (law b s)) ≤
          tv (transport (move s s') ν) (transport (move s s') (law b s)) :=
        hK.tv_push_le _ _
      have h4 := tv_transport_le (move s s') ν (law b s)
      have h5 : tv (advance b t s s' (law b s)) (law b s') ≤
          B * (Real.exp (-(t / α)) + √δ) :=
        WeakPoincare.tv_push_le hr (isGenerator_dyn b s') (reversible_law b s') hα hδ
          (isProbability_law b s') (law_pos b s')
          (isProbability_transport _ (isProbability_law b s)) hw ht
      have h6 := tv_triangle (advance b t s s' ν) (advance b t s s' (law b s)) (law b s')
      push_cast
      linarith
    · rw [hsplit]
      exact below_run hb ht hc hl (below_move hc hl (h2 μ h))
  | @reset n s s' _ hs hs' hnear hl ih =>
    obtain ⟨_, ν, hν, h1, h2⟩ := ih
    have hK := (isGenerator_dyn b s').isKernel_semigroup ht
    refine ⟨hl, push (redraw b c s s' ν) (semigroup (dyn b s') t),
      hK.isProbability_push (isProbability_redraw b hs' hν), ?_, fun μ h ↦ ?_⟩
    · have h3 := tv_run_le (b := b) ht s' (redraw b c s s' ν)
      rw [tv_redraw b hs'] at h3
      have h4 := tv_transport_le (trace c s) ν (law b s)
      have h5 := tv_triangle (transport (trace c s) ν) (marginal b c s) (marginal b c s')
      have h6 : tv (marginal b c s) (marginal b c s') ≤ ε := hnear
      have h7 : tv (transport (trace c s) ν) (marginal b c s) ≤ tv ν (law b s) := h4
      push_cast
      linarith
    · rw [hsplit]
      exact below_run hb ht hc hl (below_redraw b hc hs hs' (h2 μ h))

end

end ColdIsing.Mixing
