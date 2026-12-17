/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.MarkovChain.Attractive
public import ColdIsingPlusStart.MarkovChain.Flux

/-!
# The Ising model in a region with plus around it

The Ising model lives on a finite graph, given by the ends `a e` and `b e` of its edges.  A set `S`
of sites is *shielded* in a configuration if all neighbours of `S` outside `S` are plus.  A union of
shielded sets is shielded.  So each configuration has a largest shielded set inside a given set
`B`, its shielded region.

The region is known from the spins outside it.  Given these spins, the law inside is the equilibrium
with plus around the region.  There a plus is at least as likely as in all of `B` with plus around
`B`, because increasing events are positively correlated.

* `shieldedRegion`: the largest shielded set inside `B`.
* `shieldedRegion_congr`: a change inside the region does not change the region.
* `mean_mul_sum_le_of_shielded`: let `F` be a set of configurations that have `v` in their shielded
  region, and let `F` be known from the spins outside the region.  Given `F`, the chance of a plus
  at `v` is at least the one in `B` with plus around it.
* `mean_mul_sum_le_add`: the same for a smaller set `G`, up to the probability of the rest of `F`.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace FiniteMarkov

/-! ## 1. Shielded sets -/

section Region

variable {V E : Type*} {a b : E → V} {σ τ : V → Bool} {S B : Finset V}

/-- All neighbours of `S` outside `S` are plus. -/
def Shielded (a b : E → V) (σ : V → Bool) (S : Finset V) : Prop :=
  ∀ e, (a e ∈ S → b e ∉ S → σ (b e) = true) ∧ (b e ∈ S → a e ∉ S → σ (a e) = true)

theorem Shielded.congr (h : Shielded a b σ S) (e : ∀ u, u ∉ S → τ u = σ u) :
    Shielded a b τ S := fun i ↦
  ⟨fun h1 h2 ↦ (e _ h2).trans ((h i).1 h1 h2), fun h1 h2 ↦ (e _ h2).trans ((h i).2 h1 h2)⟩

variable [DecidableEq V]

open scoped Classical in
/-- The largest shielded set inside `B`. -/
noncomputable def shieldedRegion (a b : E → V) (B : Finset V) (σ : V → Bool) : Finset V :=
  (B.powerset.filter fun S ↦ Shielded a b σ S).biUnion id

theorem mem_shieldedRegion {u : V} :
    u ∈ shieldedRegion a b B σ ↔ ∃ S, S ⊆ B ∧ Shielded a b σ S ∧ u ∈ S := by
  classical
  unfold shieldedRegion
  rw [mem_biUnion]
  constructor
  · rintro ⟨S, hS, hu⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    exact ⟨S, mem_powerset.1 h1, h2, hu⟩
  · rintro ⟨S, h1, h2, hu⟩
    exact ⟨S, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩, hu⟩

theorem shieldedRegion_subset (a b : E → V) (B : Finset V) (σ : V → Bool) :
    shieldedRegion a b B σ ⊆ B := by
  intro u hu
  obtain ⟨S, h1, -, h2⟩ := mem_shieldedRegion.1 hu
  exact h1 h2

theorem subset_shieldedRegion (h1 : S ⊆ B) (h2 : Shielded a b σ S) :
    S ⊆ shieldedRegion a b B σ :=
  fun _ hu ↦ mem_shieldedRegion.2 ⟨S, h1, h2, hu⟩

theorem shielded_shieldedRegion (a b : E → V) (B : Finset V) (σ : V → Bool) :
    Shielded a b σ (shieldedRegion a b B σ) := by
  intro e
  constructor
  · intro h1 h2
    obtain ⟨S, h3, h4, h5⟩ := mem_shieldedRegion.1 h1
    exact (h4 e).1 h5 fun h6 ↦ h2 (subset_shieldedRegion h3 h4 h6)
  · intro h1 h2
    obtain ⟨S, h3, h4, h5⟩ := mem_shieldedRegion.1 h1
    exact (h4 e).2 h5 fun h6 ↦ h2 (subset_shieldedRegion h3 h4 h6)

/-- A change of the spins inside the shielded region does not change the region. -/
theorem shieldedRegion_congr (h : ∀ u, u ∉ shieldedRegion a b B σ → τ u = σ u) :
    shieldedRegion a b B τ = shieldedRegion a b B σ := by
  have h1 : shieldedRegion a b B σ ⊆ shieldedRegion a b B τ :=
    subset_shieldedRegion (shieldedRegion_subset a b B σ)
      ((shielded_shieldedRegion a b B σ).congr h)
  have h2 : Shielded a b σ (shieldedRegion a b B τ) :=
    (shielded_shieldedRegion a b B τ).congr fun u hu ↦ (h u fun h3 ↦ hu (h1 h3)).symm
  exact Subset.antisymm (subset_shieldedRegion (shieldedRegion_subset a b B τ) h2) h1

/-! ## 2. Two configurations put together -/

/-- The configuration that is `σ` in `R` and `η` outside. -/
def patch (R : Finset V) (σ η : V → Bool) (u : V) : Bool :=
  if u ∈ R then σ u else η u

theorem patch_of_mem {R : Finset V} (σ η : V → Bool) {u : V} (hu : u ∈ R) :
    patch R σ η u = σ u :=
  ite_eq_left hu

theorem patch_of_notMem {R : Finset V} (σ η : V → Bool) {u : V} (hu : u ∉ R) :
    patch R σ η u = η u :=
  ite_eq_right hu

/-- If a shielded set is filled with plus, no edge gets unequal ends. -/
theorem Shielded.patch_eq (h : Shielded a b σ S) {e : E} (he : σ (a e) = σ (b e)) :
    patch S (fun _ ↦ true) σ (a e) = patch S (fun _ ↦ true) σ (b e) := by
  by_cases h1 : a e ∈ S
  · rw [patch_of_mem _ _ h1]
    by_cases h2 : b e ∈ S
    · rw [patch_of_mem _ _ h2]
    · rw [patch_of_notMem _ _ h2, (h e).1 h1 h2]
  · rw [patch_of_notMem _ _ h1]
    by_cases h2 : b e ∈ S
    · rw [patch_of_mem _ _ h2, (h e).2 h2 h1]
    · rw [patch_of_notMem _ _ h2, he]

variable [Fintype V]

/-- The configurations that are equal to `η` outside `R`. -/
def agreeing (R : Finset V) (η : V → Bool) : Finset (V → Bool) :=
  univ.filter fun σ ↦ ∀ u, u ∉ R → σ u = η u

theorem mem_agreeing {R : Finset V} {η σ : V → Bool} :
    σ ∈ agreeing R η ↔ ∀ u, u ∉ R → σ u = η u := by
  unfold agreeing
  rw [mem_filter, and_iff_right (mem_univ σ)]

end Region

/-! ## 3. A smaller region with plus around it -/

section Order

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- With plus around a smaller region an increasing function has a larger mean. -/
theorem mean_mul_sum_agreeing_plus_le {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ)
    (hlat : ∀ σ τ, w σ * w τ ≤ w (σ ⊓ τ) * w (σ ⊔ τ)) {R B : Finset V} (hRB : R ⊆ B)
    {f : (V → Bool) → ℝ} (hf : Monotone f) :
    mean (conditioned w (agreeing B fun _ ↦ true)) f * ∑ σ ∈ agreeing R (fun _ ↦ true), w σ ≤
      ∑ σ ∈ agreeing R (fun _ ↦ true), w σ * f σ := by
  have hZ : 0 < ∑ σ ∈ agreeing B (fun _ ↦ true), w σ :=
    sum_pos (fun σ _ ↦ hw σ) ⟨fun _ ↦ true, mem_agreeing.2 fun _ _ ↦ rfl⟩
  have hprob : IsProbability (conditioned w (agreeing B fun _ ↦ true)) :=
    isProbability_conditioned (fun σ ↦ (hw σ).le) hZ
  have hsub : agreeing R (fun _ ↦ true) ⊆ agreeing B (fun _ ↦ true) := fun σ hσ ↦
    mem_agreeing.2 fun u hu ↦ mem_agreeing.1 hσ u fun h ↦ hu (hRB h)
  -- the conditioned law satisfies the lattice condition
  have hlat' : ∀ σ τ, conditioned w (agreeing B fun _ ↦ true) σ *
      conditioned w (agreeing B fun _ ↦ true) τ ≤
      conditioned w (agreeing B fun _ ↦ true) (σ ⊓ τ) *
        conditioned w (agreeing B fun _ ↦ true) (σ ⊔ τ) := by
    intro σ τ
    by_cases hσ : σ ∈ agreeing B (fun _ ↦ true)
    · by_cases hτ : τ ∈ agreeing B (fun _ ↦ true)
      · have hmin : ∀ p q : Bool, p = true → q = true → (p ⊓ q) = true := by decide
        have hmax : ∀ p q : Bool, p = true → q = true → (p ⊔ q) = true := by decide
        have hinf : σ ⊓ τ ∈ agreeing B (fun _ ↦ true) := mem_agreeing.2 fun u hu ↦
          hmin (σ u) (τ u) (mem_agreeing.1 hσ u hu) (mem_agreeing.1 hτ u hu)
        have hsup : σ ⊔ τ ∈ agreeing B (fun _ ↦ true) := mem_agreeing.2 fun u hu ↦
          hmax (σ u) (τ u) (mem_agreeing.1 hσ u hu) (mem_agreeing.1 hτ u hu)
        unfold conditioned
        rw [ite_eq_left hσ, ite_eq_left hτ, ite_eq_left hinf, ite_eq_left hsup, div_mul_div_comm, div_mul_div_comm]
        exact div_le_div_of_nonneg_right (hlat σ τ) (mul_nonneg hZ.le hZ.le)
      · have h0 : conditioned w (agreeing B fun _ ↦ true) τ = 0 := ite_eq_right hτ
        rw [h0, mul_zero]
        exact mul_nonneg (hprob.nonneg _) (hprob.nonneg _)
    · have h0 : conditioned w (agreeing B fun _ ↦ true) σ = 0 := ite_eq_right hσ
      rw [h0, zero_mul]
      exact mul_nonneg (hprob.nonneg _) (hprob.nonneg _)
  -- the event that everything outside `R` is plus
  obtain ⟨g, hg⟩ : ∃ g : (V → Bool) → ℝ, ∀ σ, g σ =
      if σ ∈ agreeing R (fun _ ↦ true) then 1 else 0 := ⟨_, fun _ ↦ rfl⟩
  have hgmono : Monotone g := by
    intro σ τ hστ
    by_cases hσ : σ ∈ agreeing R (fun _ ↦ true)
    · have hup : ∀ p q : Bool, p ≤ q → p = true → q = true := by decide
      have hτ : τ ∈ agreeing R (fun _ ↦ true) := mem_agreeing.2 fun u hu ↦
        hup (σ u) (τ u) (hστ u) (mem_agreeing.1 hσ u hu)
      have h1 : g σ = 1 := (hg σ).trans (ite_eq_left hσ)
      have h2 : g τ = 1 := (hg τ).trans (ite_eq_left hτ)
      exact (h1.trans h2.symm).le
    · have h1 : g σ = 0 := (hg σ).trans (ite_eq_right hσ)
      have h2 : 0 ≤ g τ := by
        rw [hg τ]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      exact h1.le.trans h2
  have key : ∀ k : (V → Bool) → ℝ,
      ∑ σ, conditioned w (agreeing B fun _ ↦ true) σ * (k σ * g σ) =
        (∑ σ ∈ agreeing R (fun _ ↦ true), w σ * k σ) /
          ∑ σ ∈ agreeing B (fun _ ↦ true), w σ := by
    intro k
    have e : ∀ σ, conditioned w (agreeing B fun _ ↦ true) σ * (k σ * g σ) =
        if σ ∈ agreeing R (fun _ ↦ true) then
          w σ * k σ / ∑ σ ∈ agreeing B (fun _ ↦ true), w σ else 0 := by
      intro σ
      by_cases hσ : σ ∈ agreeing R (fun _ ↦ true)
      · have h1 : conditioned w (agreeing B fun _ ↦ true) σ =
            w σ / ∑ σ ∈ agreeing B (fun _ ↦ true), w σ := ite_eq_left (hsub hσ)
        rw [h1, hg σ, ite_eq_left hσ, ite_eq_left hσ]
        ring
      · rw [hg σ, ite_eq_right hσ, ite_eq_right hσ, mul_zero, mul_zero]
    rw [sum_congr rfl fun σ _ ↦ e σ, sum_ite_mem, univ_inter, sum_div]
  have h1 : mean (conditioned w (agreeing B fun _ ↦ true)) g =
      (∑ σ ∈ agreeing R (fun _ ↦ true), w σ) / ∑ σ ∈ agreeing B (fun _ ↦ true), w σ := by
    have h := key fun _ ↦ 1
    simp only [one_mul, mul_one] at h
    exact h
  have h2 : mean (conditioned w (agreeing B fun _ ↦ true)) (fun σ ↦ f σ * g σ) =
      (∑ σ ∈ agreeing R (fun _ ↦ true), w σ * f σ) /
        ∑ σ ∈ agreeing B (fun _ ↦ true), w σ := key f
  have h3 := mean_mul_mean_le hprob hlat' hf hgmono
  rw [h1, h2, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at h3
  exact h3

/-- The same with any spins outside `R`, if they act on `R` like plus: up to a factor, the weight is
the one with plus outside. -/
theorem mean_mul_sum_agreeing_le {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ)
    (hlat : ∀ σ τ, w σ * w τ ≤ w (σ ⊓ τ) * w (σ ⊔ τ)) {R B : Finset V} (hRB : R ⊆ B)
    {η : V → Bool} {c : ℝ} (hc : 0 < c)
    (hη : ∀ σ, (∀ u, u ∉ R → σ u = η u) → w σ = c * w (patch R σ fun _ ↦ true)) {v : V}
    (hv : v ∈ R) :
    mean (conditioned w (agreeing B fun _ ↦ true)) (spinAt v) * ∑ σ ∈ agreeing R η, w σ ≤
      ∑ σ ∈ agreeing R η, w σ * spinAt v σ := by
  have hsum : ∀ k : (V → Bool) → ℝ, (∀ σ, k (patch R σ fun _ ↦ true) = k σ) →
      ∑ σ ∈ agreeing R η, w σ * k σ =
        c * ∑ σ ∈ agreeing R (fun _ ↦ true), w σ * k σ := by
    intro k hk
    rw [mul_sum]
    refine sum_nbij' (fun σ ↦ patch R σ fun _ ↦ true) (fun σ ↦ patch R σ η) ?_ ?_ ?_ ?_ ?_
    · exact fun σ _ ↦ mem_agreeing.2 fun u hu ↦ patch_of_notMem σ (fun _ ↦ true) hu
    · exact fun σ _ ↦ mem_agreeing.2 fun u hu ↦ patch_of_notMem σ η hu
    · intro σ hσ
      funext u
      by_cases hu : u ∈ R
      · exact (patch_of_mem _ η hu).trans (patch_of_mem σ _ hu)
      · exact (patch_of_notMem _ η hu).trans (mem_agreeing.1 hσ u hu).symm
    · intro σ hσ
      funext u
      by_cases hu : u ∈ R
      · exact (patch_of_mem _ (fun _ ↦ true) hu).trans (patch_of_mem σ η hu)
      · exact (patch_of_notMem _ (fun _ ↦ true) hu).trans (mem_agreeing.1 hσ u hu).symm
    · intro σ hσ
      have h1 : w σ * k σ =
          c * (w (patch R σ fun _ ↦ true) * k (patch R σ fun _ ↦ true)) := by
        rw [hη σ (mem_agreeing.1 hσ), hk σ, mul_assoc]
      exact h1
  have h1 : ∑ σ ∈ agreeing R η, w σ = c * ∑ σ ∈ agreeing R (fun _ ↦ true), w σ := by
    have h := hsum (fun _ ↦ 1) fun _ ↦ rfl
    simp only [mul_one] at h
    exact h
  have h2 : ∑ σ ∈ agreeing R η, w σ * spinAt v σ =
      c * ∑ σ ∈ agreeing R (fun _ ↦ true), w σ * spinAt v σ := by
    refine hsum (spinAt v) fun σ ↦ ?_
    unfold spinAt
    rw [patch_of_mem σ _ hv]
  rw [h1, h2, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mean_mul_sum_agreeing_plus_le hw hlat hRB (spinAt_mono v)) hc.le

end Order

/-! ## 4. The Ising model -/

section Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The spins around a shielded set act on it like plus. -/
theorem exists_pairWeight_eq (a b : E → V) (J : E → ℝ) (h : V → ℝ) {R : Finset V} {η : V → Bool}
    (hη : Shielded a b η R) : ∃ c : ℝ, 0 < c ∧ ∀ σ, (∀ u, u ∉ R → σ u = η u) →
      pairWeight a b J h σ = c * pairWeight a b J h (patch R σ fun _ ↦ true) := by
  -- what the edges and the sites outside `R` contribute
  obtain ⟨X, hX⟩ : ∃ X : E → ℝ, ∀ e, X e = if a e ∉ R ∧ b e ∉ R then
      J e * ((if η (a e) = η (b e) then 1 else 0) - 1) else 0 := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : V → ℝ, ∀ v, Y v = if v ∈ R then 0 else h v * (spinAt v η - 1) :=
    ⟨_, fun _ ↦ rfl⟩
  refine ⟨Real.exp (∑ e, X e + ∑ v, Y v), Real.exp_pos _, fun σ hσ ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : V → Bool, ρ = patch R σ fun _ ↦ true := ⟨_, rfl⟩
  have hin : ∀ u, u ∈ R → ρ u = σ u := fun u hu ↦ by
    rw [hρ]
    exact patch_of_mem σ _ hu
  have hout : ∀ u, u ∉ R → ρ u = true := fun u hu ↦ by
    rw [hρ]
    exact patch_of_notMem σ _ hu
  have h1 : ∀ e, J e * (if σ (a e) = σ (b e) then 1 else 0) =
      X e + J e * (if ρ (a e) = ρ (b e) then 1 else 0) := by
    intro e
    by_cases ha : a e ∈ R
    · have h0 : X e = 0 := (hX e).trans (ite_eq_right fun h3 ↦ h3.1 ha)
      by_cases hb : b e ∈ R
      · rw [h0, zero_add, hin _ ha, hin _ hb]
      · rw [h0, zero_add, hin _ ha, hout _ hb, hσ _ hb, (hη e).1 ha hb]
    · by_cases hb : b e ∈ R
      · have h0 : X e = 0 := (hX e).trans (ite_eq_right fun h3 ↦ h3.2 hb)
        rw [h0, zero_add, hin _ hb, hout _ ha, hσ _ ha, (hη e).2 hb ha]
      · have h0 : X e = J e * ((if η (a e) = η (b e) then 1 else 0) - 1) :=
          (hX e).trans (ite_eq_left ⟨ha, hb⟩)
        have h3 : (if ρ (a e) = ρ (b e) then (1 : ℝ) else 0) = 1 :=
          ite_eq_left ((hout _ ha).trans (hout _ hb).symm)
        rw [h0, h3, hσ _ ha, hσ _ hb]
        ring
  have h2 : ∀ v, h v * spinAt v σ = Y v + h v * spinAt v ρ := by
    intro v
    by_cases hv : v ∈ R
    · have h0 : Y v = 0 := (hY v).trans (ite_eq_left hv)
      have h3 : spinAt v ρ = spinAt v σ := by
        unfold spinAt
        rw [hin v hv]
      rw [h0, h3, zero_add]
    · have h0 : Y v = h v * (spinAt v η - 1) := (hY v).trans (ite_eq_right hv)
      have h3 : spinAt v ρ = 1 := ite_eq_left (hout v hv)
      have h4 : spinAt v σ = spinAt v η := by
        unfold spinAt
        rw [hσ v hv]
      rw [h0, h3, h4]
      ring
  rw [← hρ]
  unfold pairWeight
  rw [← Real.exp_add]
  refine congrArg Real.exp ?_
  rw [sum_congr rfl fun e _ ↦ h1 e, sum_congr rfl fun v _ ↦ h2 v, sum_add_distrib, sum_add_distrib]
  ring

/-- **The chance of a plus, given events outside a shielded region.**  Let the weight `w` be the one
of the Ising model with nonnegative couplings, up to a factor.  Let each configuration of `F` have
`v` in its shielded region inside `B`, and let `F` be known from the spins outside the region.
Given `F`, the chance of a plus at `v` is at least the one with plus outside `B`. -/
theorem mean_mul_sum_le_of_shielded (a b : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (h : V → ℝ)
    {A : ℝ} (hA : 0 < A) {w : (V → Bool) → ℝ} (hw : ∀ σ, w σ = A * pairWeight a b J h σ)
    (B : Finset V) {v : V} {F : Finset (V → Bool)} (hv : ∀ σ ∈ F, v ∈ shieldedRegion a b B σ)
    (hF : ∀ σ ∈ F, ∀ τ, (∀ u, u ∉ shieldedRegion a b B σ → τ u = σ u) → τ ∈ F) :
    mean (conditioned w (agreeing B fun _ ↦ true)) (spinAt v) * ∑ σ ∈ F, w σ ≤
      ∑ σ ∈ F, w σ * spinAt v σ := by
  have hw0 : ∀ σ, 0 < w σ := fun σ ↦ by
    rw [hw σ]
    exact mul_pos hA (pairWeight_pos a b J h σ)
  have hlat : ∀ σ τ, w σ * w τ ≤ w (σ ⊓ τ) * w (σ ⊔ τ) := by
    intro σ τ
    have h1 := mul_le_mul_of_nonneg_left
      (pairWeight_lattice a b hJ (h := h) (h' := h) (fun _ ↦ le_rfl) σ τ) (mul_pos hA hA).le
    have e : ∀ x y : ℝ, A * x * (A * y) = A * A * (x * y) := fun x y ↦ by ring
    rw [hw σ, hw τ, hw (σ ⊓ τ), hw (σ ⊔ τ), e, e]
    exact h1
  -- the region filled with plus
  obtain ⟨g, hg⟩ : ∃ g : (V → Bool) → V → Bool, ∀ σ,
      g σ = patch (shieldedRegion a b B σ) (fun _ ↦ true) σ := ⟨_, fun _ ↦ rfl⟩
  have hin : ∀ σ u, u ∈ shieldedRegion a b B σ → g σ u = true := fun σ u hu ↦ by
    rw [hg σ]
    exact patch_of_mem _ σ hu
  have hout : ∀ σ u, u ∉ shieldedRegion a b B σ → g σ u = σ u := fun σ u hu ↦ by
    rw [hg σ]
    exact patch_of_notMem _ σ hu
  have hreg : ∀ σ, shieldedRegion a b B (g σ) = shieldedRegion a b B σ := fun σ ↦
    shieldedRegion_congr (hout σ)
  -- two configurations of `F` have the same image if they differ only inside the region
  have hfib : ∀ ρ ∈ F, (F.filter fun σ ↦ g σ = g ρ) = agreeing (shieldedRegion a b B ρ) ρ := by
    intro ρ hρ
    ext σ
    rw [mem_filter, mem_agreeing]
    constructor
    · rintro ⟨-, hσ⟩ u hu
      have h1 : shieldedRegion a b B σ = shieldedRegion a b B ρ :=
        (hreg σ).symm.trans ((congrArg (shieldedRegion a b B) hσ).trans (hreg ρ))
      have h2 : u ∉ shieldedRegion a b B σ := fun h3 ↦ hu (h1 ▸ h3)
      exact (hout σ u h2).symm.trans ((congrFun hσ u).trans (hout ρ u hu))
    · intro hσ
      have h1 : shieldedRegion a b B σ = shieldedRegion a b B ρ := shieldedRegion_congr hσ
      refine ⟨hF ρ hρ σ hσ, ?_⟩
      funext u
      by_cases hu : u ∈ shieldedRegion a b B ρ
      · exact (hin σ u (h1.symm ▸ hu)).trans (hin ρ u hu).symm
      · have h2 : u ∉ shieldedRegion a b B σ := fun h3 ↦ hu (h1 ▸ h3)
        exact (hout σ u h2).trans ((hσ u hu).trans (hout ρ u hu).symm)
  have hs : ∀ k : (V → Bool) → ℝ, ∑ σ ∈ F, k σ =
      ∑ η ∈ F.image g, ∑ σ ∈ F.filter (fun σ ↦ g σ = η), k σ := fun k ↦
    (sum_fiberwise_of_maps_to (fun σ hσ ↦ mem_image_of_mem g hσ) k).symm
  rw [hs w, hs fun σ ↦ w σ * spinAt v σ, mul_sum]
  refine sum_le_sum fun η hη ↦ ?_
  obtain ⟨ρ, hρ, hρη⟩ := mem_image.1 hη
  rw [← hρη, hfib ρ hρ]
  obtain ⟨c, hc, hcη⟩ := exists_pairWeight_eq a b J h (shielded_shieldedRegion a b B ρ)
  refine mean_mul_sum_agreeing_le hw0 hlat (shieldedRegion_subset a b B ρ) hc
    (fun σ hσ ↦ ?_) (hv ρ hρ)
  rw [hw σ, hw (patch _ σ _), hcη σ hσ]
  ring

/-- The same for a set `G` inside `F`, up to the weight of the rest of `F`. -/
theorem mean_mul_sum_le_add (a b : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (h : V → ℝ)
    {A : ℝ} (hA : 0 < A) {w : (V → Bool) → ℝ} (hw : ∀ σ, w σ = A * pairWeight a b J h σ)
    (B : Finset V) {v : V} {F G : Finset (V → Bool)}
    (hv : ∀ σ ∈ F, v ∈ shieldedRegion a b B σ)
    (hF : ∀ σ ∈ F, ∀ τ, (∀ u, u ∉ shieldedRegion a b B σ → τ u = σ u) → τ ∈ F) (hGF : G ⊆ F) :
    mean (conditioned w (agreeing B fun _ ↦ true)) (spinAt v) * ∑ σ ∈ G, w σ ≤
      ∑ σ ∈ G, w σ * spinAt v σ + ∑ σ ∈ F \ G, w σ := by
  have hw0 : ∀ σ, 0 ≤ w σ := fun σ ↦ by
    rw [hw σ]
    exact mul_nonneg hA.le (pairWeight_pos a b J h σ).le
  have hm : 0 ≤ mean (conditioned w (agreeing B fun _ ↦ true)) (spinAt v) := by
    rw [mean_conditioned]
    exact div_nonneg (sum_nonneg fun σ _ ↦ mul_nonneg (hw0 σ) (spinAt_nonneg v σ))
      (sum_nonneg fun σ _ ↦ hw0 σ)
  have hspin : ∀ σ, spinAt v σ ≤ 1 := by
    intro σ
    unfold spinAt
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  have h1 : ∑ σ ∈ F, w σ * spinAt v σ =
      ∑ σ ∈ F \ G, w σ * spinAt v σ + ∑ σ ∈ G, w σ * spinAt v σ := (sum_sdiff hGF).symm
  have h2 : ∑ σ ∈ F \ G, w σ * spinAt v σ ≤ ∑ σ ∈ F \ G, w σ :=
    sum_le_sum fun σ _ ↦ mul_le_of_le_one_right (hw0 σ) (hspin σ)
  have h3 : ∑ σ ∈ G, w σ ≤ ∑ σ ∈ F, w σ :=
    sum_le_sum_of_subset_of_nonneg hGF fun σ _ _ ↦ hw0 σ
  have h4 := mean_mul_sum_le_of_shielded a b hJ h hA hw B hv hF
  have h5 := mul_le_mul_of_nonneg_left h3 hm
  linarith

end Ising

end FiniteMarkov
