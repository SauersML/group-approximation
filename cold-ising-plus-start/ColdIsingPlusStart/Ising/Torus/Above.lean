/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Torus.Cube
public import ColdIsingPlusStart.MarkovChain.Shielded

/-!
# In the plus phase on the torus a plus is almost as likely as in a small box with plus outside

Let `G` be a set of configurations on the torus, and let `B` be a set of sites with the site `v`.
Suppose that in each configuration of `G` the site `v` lies in a subset of `B` all of whose outer
neighbours are plus.  Suppose further that `G` does not depend on what happens inside `B`, up to
rare configurations.  Then, given `G`, the chance of a plus at `v` is almost as large as in `B` with
plus outside.

* `mul_chance_le`: the statement above, for any set `B`.
* `plusInBox_mul_chance_le`: the same for a cube around `v`, compared with the box in `ℤ^d`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ} [NeZero n]

/-! ## 1. The weight -/

/-- The equilibrium is the weight `pairs` times a number. -/
theorem exists_gibbs_eq_mul (b : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ σ : Config d n, gibbs b σ = A * pairs b σ := by
  have hZ : 0 < ∑ σ : Config d n, pairs b σ :=
    sum_pos (fun σ _ ↦ pairs_pos b σ) ⟨fun _ ↦ true, mem_univ _⟩
  refine ⟨(∑ σ : Config d n, pairs b σ)⁻¹, inv_pos.2 hZ, fun σ ↦ ?_⟩
  rw [gibbs_eq]
  exact div_eq_inv_mul _ _

/-! ## 2. A plus at one site -/

/-- **A plus in the phase `G` is almost as likely as in `B` with plus outside.**  Hypotheses:

* `hshield`: in each configuration of `G` the site `v` lies in a subset of `B` all of whose outer
  neighbours are plus;
* `hdown`: a configuration of `G` stays in `G` if it is changed inside `B` in such a way that no new
  bond becomes unequal;
* `hup`: a configuration that is equal to one of `G` outside `B` lies in `G` or in the rare set `L`;
* `hL`: the probability of `L` is at most `δ`. -/
theorem mul_chance_le {b δ : ℝ} (hb : 0 ≤ b) {B : Finset (Site d n)} {v : Site d n}
    {G L : Finset (Config d n)}
    (hshield : ∀ σ ∈ G, ∃ S : Finset (Site d n), v ∈ S ∧ S ⊆ B ∧
      ∀ e : Bond d n, (e.1 ∈ S → tip e ∉ S → σ (tip e) = true) ∧
        (tip e ∈ S → e.1 ∉ S → σ e.1 = true))
    (hdown : ∀ σ ∈ G, ∀ τ : Config d n, (∀ u, u ∉ B → τ u = σ u) → unequal τ ⊆ unequal σ → τ ∈ G)
    (hup : ∀ τ ∈ G, ∀ σ : Config d n, (∀ u, u ∉ B → τ u = σ u) → σ ∈ G ∨ σ ∈ L)
    (hL : chance b L ≤ δ) :
    mean (conditioned (gibbs b) (agreeing B fun _ ↦ true)) (spinAt v) * chance b G ≤
      ∑ σ ∈ G, gibbs b σ * spinAt v σ + δ := by
  obtain ⟨A, hA, hw⟩ := exists_gibbs_eq_mul (d := d) (n := n) b
  -- the shielded region of a configuration, and the configuration with this region filled with plus
  obtain ⟨R, hR⟩ : ∃ R : Config d n → Finset (Site d n), ∀ σ,
      R σ = shieldedRegion Prod.fst tip B σ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Config d n → Config d n, ∀ σ, g σ = patch (R σ) (fun _ ↦ true) σ :=
    ⟨_, fun _ ↦ rfl⟩
  have hRB : ∀ σ, R σ ⊆ B := fun σ ↦ by
    rw [hR σ]
    exact shieldedRegion_subset _ _ B σ
  have hgin : ∀ σ u, u ∈ R σ → g σ u = true := fun σ u hu ↦ by
    rw [hg σ]
    exact patch_of_mem _ σ hu
  have hgout : ∀ σ u, u ∉ R σ → g σ u = σ u := fun σ u hu ↦ by
    rw [hg σ]
    exact patch_of_notMem _ σ hu
  have hgB : ∀ σ u, u ∉ B → g σ u = σ u := fun σ u hu ↦ hgout σ u fun h ↦ hu (hRB σ h)
  -- a set that contains `G` and is known from the spins outside the region
  obtain ⟨F, hF⟩ : ∃ F : Finset (Config d n), ∀ σ, σ ∈ F ↔ v ∈ R σ ∧ g σ ∈ G :=
    ⟨univ.filter fun σ ↦ v ∈ R σ ∧ g σ ∈ G, fun σ ↦ by
      rw [mem_filter, and_iff_right (mem_univ σ)]⟩
  have hGF : G ⊆ F := by
    intro σ hσ
    obtain ⟨S, hvS, hSB, hS⟩ := hshield σ hσ
    have hS' : Shielded (Prod.fst : Bond d n → Site d n) tip σ S := hS
    have h1 : v ∈ R σ := by
      rw [hR σ]
      exact subset_shieldedRegion hSB hS' hvS
    refine (hF σ).2 ⟨h1, hdown σ hσ (g σ) (hgB σ) fun e he ↦ ?_⟩
    unfold unequal at he ⊢
    refine mem_filter.2 ⟨mem_univ e, fun h2 ↦ (mem_filter.1 he).2 ?_⟩
    rw [hg σ, hR σ]
    exact (shielded_shieldedRegion Prod.fst tip B σ).patch_eq (e := e) h2
  have hFL : F \ G ⊆ L := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hσ
    exact (hup (g σ) ((hF σ).1 h1).2 σ (hgB σ)).resolve_left h2
  have hFout : ∀ σ ∈ F, ∀ τ : Config d n,
      (∀ u, u ∉ shieldedRegion Prod.fst tip B σ → τ u = σ u) → τ ∈ F := by
    intro σ hσ τ hτ
    have h1 : R τ = R σ := by
      rw [hR τ, hR σ]
      exact shieldedRegion_congr hτ
    have h2 : g τ = g σ := by
      funext u
      by_cases hu : u ∈ R σ
      · have hu' : u ∈ R τ := by
          rw [h1]
          exact hu
        exact (hgin τ u hu').trans (hgin σ u hu).symm
      · have hu' : u ∉ R τ := by
          rw [h1]
          exact hu
        have h3 : τ u = σ u := hτ u (by
          rw [← hR σ]
          exact hu)
        exact (hgout τ u hu').trans (h3.trans (hgout σ u hu).symm)
    refine (hF τ).2 ?_
    rw [h1, h2]
    exact (hF σ).1 hσ
  have hvF : ∀ σ ∈ F, v ∈ shieldedRegion Prod.fst tip B σ := by
    intro σ hσ
    rw [← hR σ]
    exact ((hF σ).1 hσ).1
  have hpos : ∀ σ : Config d n, 0 ≤ gibbs b σ := fun σ ↦ by
    rw [hw σ]
    exact mul_nonneg hA.le (pairs_pos b σ).le
  have h1 := mean_mul_sum_le_add Prod.fst tip (J := fun _ ↦ b) (fun _ ↦ hb)
    (fun _ ↦ 0) hA hw B hvF hFout hGF
  have h2 : ∑ σ ∈ F \ G, gibbs b σ ≤ δ :=
    (sum_le_sum_of_subset_of_nonneg hFL fun σ _ _ ↦ hpos σ).trans hL
  unfold chance
  linarith

/-- **The same for a cube around `v`**, compared with the box in `ℤ^d`. -/
theorem plusInBox_mul_chance_le {b δ : ℝ} (hb : 0 ≤ b) {r : ℕ} (hr : 2 * r + 3 ≤ n)
    {v : Site d n} {G L : Finset (Config d n)}
    (hshield : ∀ σ ∈ G, ∃ S : Finset (Site d n), v ∈ S ∧ S ⊆ cube v r ∧
      ∀ e : Bond d n, (e.1 ∈ S → tip e ∉ S → σ (tip e) = true) ∧
        (tip e ∈ S → e.1 ∉ S → σ e.1 = true))
    (hdown : ∀ σ ∈ G, ∀ τ : Config d n, (∀ u, u ∉ cube v r → τ u = σ u) →
      unequal τ ⊆ unequal σ → τ ∈ G)
    (hup : ∀ τ ∈ G, ∀ σ : Config d n, (∀ u, u ∉ cube v r → τ u = σ u) → σ ∈ G ∨ σ ∈ L)
    (hL : chance b L ≤ δ) :
    plusInBox d r b * chance b G ≤ ∑ σ ∈ G, gibbs b σ * spinAt v σ + δ := by
  obtain ⟨A, hA, hw⟩ := exists_gibbs_eq_mul (d := d) (n := n) b
  have h1 : conditioned (gibbs b) (agreeing (cube v r) fun _ ↦ true) =
      conditioned (pairs b) (plusOutside v r) :=
    conditioned_const_mul hA.ne' hw (plusOutside v r)
  have h2 := mul_chance_le hb hshield hdown hup hL
  rwa [h1, mean_pairs_plusOutside hr b v] at h2

end

end ColdIsing.Torus
