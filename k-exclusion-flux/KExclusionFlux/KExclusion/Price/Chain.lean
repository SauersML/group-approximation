/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import KExclusionFlux.KExclusion.Apart.Renew
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Chains of rare events

Cut the time from `t` on into slabs of the length `l`.  A chain starts at a place and makes one step
in each slab, each step of a kind `σ` from a countable set.  A step of the kind `σ` leads to a new
place and costs `c σ`.  For each slab, each place and each kind there is an event that depends on
the clocks of the slab only.

`blockLaw_chain_le`: let `S` bound the sum of `exp (-θ * c σ)` times the probability of the event,
over all kinds `σ`, for each slab and each place.  Then the probability that there is a chain of `n`
steps with all its events and with the total cost at most `T` is at most `exp (θ * T) * S ^ n`.

So if in every slab the events are rare, or expensive, then a cheap chain hardly ever has all of
them.  The slabs are independent, and nothing has to be measurable.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KExclusionFlux.KExclusion.Price

/-! ### Independence without measurability -/

/-- An event for the clocks in `W` and one for the clocks outside `W` have together at most the
product of their probabilities. -/
theorem blockLaw_inter_le_mul (W : Set (ℤ × ℕ)) {E F : Set Blocks}
    (hE : ∀ ω ω' : Blocks, (∀ e ∈ W, ω e = ω' e) → ω ∈ E → ω' ∈ E)
    (hF : ∀ ω ω' : Blocks, (∀ e ∉ W, ω e = ω' e) → ω ∈ F → ω' ∈ F) :
    blockLaw (E ∩ F) ≤ blockLaw E * blockLaw F := by
  have h := blockLaw_inter_mul_le W (E := E) (F := F) (G := univ) (F' := F) hE
    fun ω hω ω' _ ↦ hF ω _ (fun e he ↦ (renewOn_of_notMem he ω ω').symm) hω.2
  rwa [measure_univ, mul_one] at h

/-! ### Chains -/

variable {ι : Type*}

/-- The places of a chain that starts at `z` and makes the steps `s 0, s 1, ...`. -/
def chainPlace (go : ℤ → ι → ℤ) (z : ℤ) (s : ℕ → ι) : ℕ → ℤ
  | 0 => z
  | i + 1 => go (chainPlace go z s i) (s i)

theorem chainPlace_succ (go : ℤ → ι → ℤ) (z : ℤ) (s : ℕ → ι) (i : ℕ) :
    chainPlace go z s (i + 1) = chainPlace go (go z (s 0)) (fun j ↦ s (j + 1)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : chainPlace go z s (i + 1 + 1) = go (chainPlace go z s (i + 1)) (s (i + 1)) := rfl
    rw [h1, ih]
    rfl

/-- There is a chain of `n` steps from `z`, from the slab `m` on, with all its events `E` and with
the total cost at most `T`. -/
def HasChain (go : ℤ → ι → ℤ) (c : ι → ℝ) (E : ℕ → ℤ → ι → Set Blocks) (m n : ℕ) (z : ℤ) (T : ℝ)
    (ω : Blocks) : Prop :=
  ∃ s : ℕ → ι, (∀ i < n, ω ∈ E (m + i) (chainPlace go z s i) (s i)) ∧
    ∑ i ∈ Finset.range n, c (s i) ≤ T

variable {go : ℤ → ι → ℤ} {c : ι → ℝ} {E : ℕ → ℤ → ι → Set Blocks} {t l : ℕ}

/-- The first step of a chain, and the rest. -/
theorem HasChain.exists_first {m n : ℕ} {z : ℤ} {T : ℝ} {ω : Blocks}
    (h : HasChain go c E m (n + 1) z T ω) :
    ∃ σ, ω ∈ E m z σ ∧ HasChain go c E (m + 1) n (go z σ) (T - c σ) ω := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s 0, h1 0 (Nat.succ_pos n), fun j ↦ s (j + 1), fun i hi ↦ ?_, ?_⟩
  · have h3 := h1 (i + 1) (Nat.succ_lt_succ hi)
    rw [chainPlace_succ] at h3
    have h4 : m + 1 + i = m + (i + 1) := by omega
    rw [h4]
    exact h3
  · rw [Finset.sum_range_succ'] at h2
    linarith

/-- A chain depends only on the clocks of its slabs. -/
theorem HasChain.congr (hE : ∀ (i : ℕ) (z : ℤ) (σ : ι) (ω ω' : Blocks),
      (∀ e : ℤ × ℕ, t + i * l ≤ e.2 → e.2 < t + (i + 1) * l → ω e = ω' e) →
        ω ∈ E i z σ → ω' ∈ E i z σ)
    {m n : ℕ} {z : ℤ} {T : ℝ} {ω ω' : Blocks} (h : ∀ e : ℤ × ℕ, t + m * l ≤ e.2 → ω e = ω' e)
    (hω : HasChain go c E m n z T ω) : HasChain go c E m n z T ω' := by
  obtain ⟨s, h1, h2⟩ := hω
  refine ⟨s, fun i hi ↦ hE _ _ _ ω ω' (fun e he _ ↦ h e ?_) (h1 i hi), h2⟩
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right l (Nat.le_add_right m i)) t).trans he

/-- **A cheap chain of events that are rare or expensive is very rare.** -/
theorem blockLaw_chain_le [Countable ι] {θ : ℝ} (hE : ∀ (i : ℕ) (z : ℤ) (σ : ι) (ω ω' : Blocks),
      (∀ e : ℤ × ℕ, t + i * l ≤ e.2 → e.2 < t + (i + 1) * l → ω e = ω' e) →
        ω ∈ E i z σ → ω' ∈ E i z σ)
    {S : ℝ≥0∞} (hS : ∀ (i : ℕ) (z : ℤ),
      ∑' σ, ENNReal.ofReal (Real.exp (-(θ * c σ))) * blockLaw (E i z σ) ≤ S) (n : ℕ) :
    ∀ (m : ℕ) (z : ℤ) (T : ℝ), 0 ≤ θ → blockLaw {ω | HasChain go c E m n z T ω} ≤
      ENNReal.ofReal (Real.exp (θ * T)) * S ^ n := by
  induction n with
  | zero =>
    intro m z T hθ
    rw [pow_zero, mul_one]
    rcases lt_or_ge T 0 with hT | hT
    · have h1 : {ω | HasChain go c E m 0 z T ω} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
        obtain ⟨s, -, h2⟩ := hω
        rw [Finset.sum_range_zero] at h2
        linarith
      rw [h1, measure_empty]
      exact zero_le
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hθ hT))
  | succ n ih =>
    intro m z T hθ
    have h1 : {ω | HasChain go c E m (n + 1) z T ω} ⊆
        ⋃ σ, E m z σ ∩ {ω | HasChain go c E (m + 1) n (go z σ) (T - c σ) ω} := fun ω hω ↦ by
      obtain ⟨σ, h2, h3⟩ := HasChain.exists_first hω
      exact mem_iUnion.2 ⟨σ, h2, h3⟩
    have h2 : ∀ σ, blockLaw (E m z σ ∩ {ω | HasChain go c E (m + 1) n (go z σ) (T - c σ) ω}) ≤
        ENNReal.ofReal (Real.exp (-(θ * c σ))) * blockLaw (E m z σ) *
          (ENNReal.ofReal (Real.exp (θ * T)) * S ^ n) := by
      intro σ
      have h3 := blockLaw_inter_le_mul {e : ℤ × ℕ | e.2 < t + (m + 1) * l} (E := E m z σ)
        (F := {ω | HasChain go c E (m + 1) n (go z σ) (T - c σ) ω})
        (fun ω ω' h ↦ hE m z σ ω ω' fun e _ he ↦ h e he)
        (fun ω ω' h hω ↦ HasChain.congr hE (fun e he ↦ h e (not_lt.2 he)) hω)
      refine h3.trans ((mul_le_mul_right (ih (m + 1) (go z σ) (T - c σ) hθ) _).trans_eq ?_)
      have h4 : Real.exp (θ * (T - c σ)) = Real.exp (-(θ * c σ)) * Real.exp (θ * T) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h4, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    calc blockLaw {ω | HasChain go c E m (n + 1) z T ω} ≤
        ∑' σ, blockLaw (E m z σ ∩ {ω | HasChain go c E (m + 1) n (go z σ) (T - c σ) ω}) :=
          (measure_mono h1).trans (measure_iUnion_le _)
      _ ≤ ∑' σ, ENNReal.ofReal (Real.exp (-(θ * c σ))) * blockLaw (E m z σ) *
          (ENNReal.ofReal (Real.exp (θ * T)) * S ^ n) := ENNReal.tsum_le_tsum h2
      _ = (∑' σ, ENNReal.ofReal (Real.exp (-(θ * c σ))) * blockLaw (E m z σ)) *
          (ENNReal.ofReal (Real.exp (θ * T)) * S ^ n) := ENNReal.tsum_mul_right
      _ ≤ S * (ENNReal.ofReal (Real.exp (θ * T)) * S ^ n) := mul_le_mul_left (hS m z) _
      _ = ENNReal.ofReal (Real.exp (θ * T)) * S ^ (n + 1) := by
        rw [pow_succ]
        ring

end KExclusionFlux.KExclusion.Price
