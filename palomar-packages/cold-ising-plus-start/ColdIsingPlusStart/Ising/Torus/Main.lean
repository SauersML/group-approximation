/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.PlusStartPower
public import ColdIsingPlusStart.Ising.Torus.Cube

/-!
# The torus, started from all plus or from all minus

`randomStart_of_hasPlusPhase`: if there is a plus phase, then the dynamics on the torus, started
from all plus or from all minus with probability `1 / 2` each, is within `ε` of its equilibrium
after a time that is a power of `n / ε`.

Let `G` be the plus phase, and let `ν` be the equilibrium conditioned on `G`.

* The dynamics started from `ν` hardly moves for a long time, because a flip leaves `G` only
  through rare configurations (`flux_plusPhase_le`).
* The dynamics from all plus lies above it, since all plus is the largest start.  At each site the
  chance of a plus is at most the one in a small box with plus outside (`Cube`), and there it is
  almost the one under `ν`.  So the law from all plus is close to `ν` (`tv_lawFromPlus_le`).
* By symmetry the law from all minus is close to the mirror image of `ν`, and the equilibrium is
  almost the mean of the two (`tv_gibbs_le`).

This gives the bound at one time.  For all later times it holds as well, because the distance to a
stationary law does not increase (`tv_lawFromBoth_anti`).
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov

namespace ColdIsing.Torus

noncomputable section

variable {d n : ℕ}

/-! ## 1. Plus and minus exchanged -/

private theorem mirror_mirror (σ : Config d n) : mirror (mirror σ) = σ :=
  funext fun v ↦ Bool.not_not (σ v)

theorem mirror_update (σ : Config d n) (v : Site d n) (c : Bool) :
    mirror (Function.update σ v c) = Function.update (mirror σ) v (!c) := by
  funext u
  by_cases hu : u = v
  · rw [hu]
    exact (congrArg Bool.not (Function.update_self v c σ)).trans
      (Function.update_self v (!c) (mirror σ)).symm
  · exact (congrArg Bool.not (Function.update_of_ne hu c σ)).trans
      (Function.update_of_ne hu (!c) (mirror σ)).symm

theorem quotient_eq_one_sub {x y : ℝ} (h : x + y ≠ 0) : y / (y + x) = 1 - x / (x + y) := by
  rw [eq_sub_iff_add_eq, add_comm y x, ← add_div, add_comm y x, div_self h]

theorem card_site (d n : ℕ) [NeZero n] : Fintype.card (Site d n) = n ^ d :=
  (Fintype.card_pi_const (ZMod n) d).trans (congrArg (fun k ↦ k ^ d) (ZMod.card n))

variable [NeZero n]

theorem sum_mirror (f : Config d n → ℝ) : ∑ σ, f (mirror σ) = ∑ σ, f σ :=
  Equiv.sum_comp (Function.Involutive.toPerm mirror mirror_mirror) f

private theorem unequal_mirror (σ : Config d n) : unequal (mirror σ) = unequal σ := by
  have h : ∀ p q : Bool, (!p) ≠ (!q) ↔ p ≠ q := by decide
  unfold unequal
  exact filter_congr fun e _ ↦ h (σ e.1) (σ (tip e))

theorem weight_mirror (b : ℝ) (σ : Config d n) : weight b (mirror σ) = weight b σ := by
  unfold weight
  rw [unequal_mirror]

theorem gibbs_mirror (b : ℝ) (σ : Config d n) : gibbs b (mirror σ) = gibbs b σ := by
  unfold gibbs normalized
  rw [weight_mirror]

theorem rule_mirror (b : ℝ) (σ : Config d n) (v : Site d n) :
    rule (weight b) (mirror σ) v = 1 - rule (weight b) σ v := by
  have h : ∀ c c' : Bool, (!c) = c' →
      weight b (Function.update (mirror σ) v c') = weight b (Function.update σ v c) := by
    intro c c' e
    rw [← e, ← mirror_update, weight_mirror]
  have h1 := weight_pos b (Function.update σ v true)
  have h2 := weight_pos b (Function.update σ v false)
  unfold rule
  rw [h false true rfl, h true false rfl]
  exact quotient_eq_one_sub (add_pos h1 h2).ne'

/-- The dynamics is the same with plus and minus exchanged. -/
theorem evolve_mirror (b t : ℝ) (f : Config d n → ℝ) (σ : Config d n) :
    evolve (glauber b) t f (mirror σ) = evolve (glauber b) t (fun τ ↦ f (mirror τ)) σ := by
  refine evolve_comp mirror (fun g ρ ↦ ?_) t f σ
  refine (sum_heatBath_mul (rule (weight b)) (mirror ρ) g).trans ?_
  refine Eq.trans ?_ (sum_heatBath_mul (rule (weight b)) ρ fun τ ↦ g (mirror τ)).symm
  refine sum_congr rfl fun v _ ↦ ?_
  have h1 : mirror (Function.update ρ v true) = Function.update (mirror ρ) v false :=
    mirror_update ρ v true
  have h2 : mirror (Function.update ρ v false) = Function.update (mirror ρ) v true :=
    mirror_update ρ v false
  simp only [rule_mirror, h1, h2]
  ring

theorem semigroup_mirror (b t : ℝ) (σ τ : Config d n) :
    semigroup (glauber b) t (mirror σ) τ = semigroup (glauber b) t σ (mirror τ) := by
  have h : ∀ ρ κ : Config d n, evolve (glauber b) t (fun u ↦ if u = κ then 1 else 0) ρ =
      semigroup (glauber b) t ρ κ := by
    intro ρ κ
    unfold evolve
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left (mem_univ κ)]
  have h1 : evolve (glauber b) t (fun u ↦ if u = τ then 1 else 0) (mirror σ) =
      evolve (glauber b) t (fun u ↦ if mirror u = τ then 1 else 0) σ :=
    evolve_mirror b t (fun u ↦ if u = τ then 1 else 0) σ
  have h2 : (fun u : Config d n ↦ if mirror u = τ then (1 : ℝ) else 0) =
      fun u ↦ if u = mirror τ then 1 else 0 := by
    funext u
    refine if_congr ⟨fun e ↦ ?_, fun e ↦ ?_⟩ rfl rfl
    · rw [← e, mirror_mirror]
    · rw [e, mirror_mirror]
  rw [h2, h, h] at h1
  exact h1

/-- The law of the dynamics at time `t`, started from all plus. -/
def lawFromPlus (b t : ℝ) (τ : Config d n) : ℝ :=
  semigroup (glauber b) t (fun _ ↦ true) τ

theorem lawFromBoth_eq (b t : ℝ) : lawFromBoth (d := d) (n := n) b t =
    fun τ ↦ (lawFromPlus b t τ + lawFromPlus b t (mirror τ)) / 2 := by
  funext τ
  have h : semigroup (glauber (d := d) (n := n) b) t (fun _ ↦ false) τ =
      lawFromPlus b t (mirror τ) := semigroup_mirror b t (fun _ ↦ true) τ
  unfold lawFromBoth
  rw [h]
  rfl

/-- Taking the mean with the mirror image does not increase the distance. -/
theorem tv_mean_mirror_le (μ ν : Config d n → ℝ) :
    tv (fun σ ↦ (μ σ + μ (mirror σ)) / 2) (fun σ ↦ (ν σ + ν (mirror σ)) / 2) ≤ tv μ ν := by
  have h1 : ∀ σ, |(μ σ + μ (mirror σ)) / 2 - (ν σ + ν (mirror σ)) / 2| ≤
      (|μ σ - ν σ| + |μ (mirror σ) - ν (mirror σ)|) / 2 := by
    intro σ
    have h2 := abs_le.1 (le_refl |μ σ - ν σ|)
    have h3 := abs_le.1 (le_refl |μ (mirror σ) - ν (mirror σ)|)
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h4 : ∑ σ, |μ (mirror σ) - ν (mirror σ)| = ∑ σ, |μ σ - ν σ| :=
    sum_mirror fun σ ↦ |μ σ - ν σ|
  have h5 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Config d n))) ↦ h1 σ
  rw [← sum_div, sum_add_distrib, h4] at h5
  unfold tv
  linarith

/-! ## 2. The plus phase and its mirror image -/

section Phase

variable {b δ : ℝ} {r : ℕ} {G : Finset (Config d n)}

theorem chance_nonneg (b : ℝ) (G : Finset (Config d n)) : 0 ≤ chance b G :=
  sum_nonneg fun σ _ ↦ (isProbability_gibbs b).nonneg σ

theorem sum_ite_eq_chance (b : ℝ) (G : Finset (Config d n)) :
    ∑ σ, (if σ ∈ G then gibbs b σ else 0) = chance b G := by
  rw [sum_ite_mem, univ_inter]
  rfl

/-- A configuration lies in the plus phase, or its mirror image does, or it is one of the rest. -/
theorem gibbs_split (h : PlusPhase b r δ G) (σ : Config d n) :
    gibbs b σ = (if σ ∈ G then gibbs b σ else 0) +
      (if mirror σ ∈ G then gibbs b (mirror σ) else 0) +
        if σ ∉ G ∧ mirror σ ∉ G then gibbs b σ else 0 := by
  by_cases h1 : σ ∈ G
  · rw [ite_eq_left h1, ite_eq_right (h.disjoint σ h1),
      ite_eq_right fun h3 : σ ∉ G ∧ mirror σ ∉ G ↦ h3.1 h1, add_zero, add_zero]
  · by_cases h2 : mirror σ ∈ G
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h3 : σ ∉ G ∧ mirror σ ∉ G ↦ h3.2 h2, zero_add,
        add_zero, gibbs_mirror]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨h1, h2⟩, zero_add, zero_add]

theorem two_mul_chance_add (h : PlusPhase b r δ G) :
    2 * chance b G + chance b (univ.filter fun σ ↦ σ ∉ G ∧ mirror σ ∉ G) = 1 := by
  have h1 : ∑ σ, (if mirror σ ∈ G then gibbs b (mirror σ) else 0) = chance b G :=
    (sum_mirror fun σ ↦ if σ ∈ G then gibbs b σ else 0).trans (sum_ite_eq_chance b G)
  have h2 : ∑ σ, (if σ ∉ G ∧ mirror σ ∉ G then gibbs b σ else 0) =
      chance b (univ.filter fun σ ↦ σ ∉ G ∧ mirror σ ∉ G) := (sum_filter _ _).symm
  have h3 := (isProbability_gibbs (d := d) (n := n) b).sum_eq_one
  rw [sum_congr rfl fun σ _ ↦ gibbs_split h σ, sum_add_distrib, sum_add_distrib,
    sum_ite_eq_chance, h1, h2] at h3
  linarith

theorem error_nonneg (h : PlusPhase b r δ G) : 0 ≤ δ :=
  (chance_nonneg b _).trans h.rest

theorem quarter_le_chance (h : PlusPhase b r δ G) (hδ : δ ≤ 1 / 2) : 1 / 4 ≤ chance b G := by
  have h1 := two_mul_chance_add h
  have h2 := h.rest
  linarith

/-- **The equilibrium is almost the mean of the plus phase and its mirror image.** -/
theorem tv_gibbs_le (h : PlusPhase b r δ G) (hG : 0 < chance b G) :
    tv (fun σ ↦ (conditioned (gibbs b) G σ + conditioned (gibbs b) G (mirror σ)) / 2)
      (gibbs b) ≤ δ := by
  have hsum := two_mul_chance_add h
  have hrest := h.rest
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = chance b (univ.filter fun σ ↦ σ ∉ G ∧ mirror σ ∉ G) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact chance_nonneg b _
  obtain ⟨p, hp⟩ : ∃ p, p = chance b G := ⟨_, rfl⟩
  rw [← hρ, ← hp] at hsum
  rw [← hρ] at hrest
  rw [← hp] at hG
  -- `2 * (1 + s)` is the density of the conditioned law on `G`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (1 + s) * 2 * p = 1 := by
    refine ⟨1 / (2 * p) - 1, ?_⟩
    have h1 := div_mul_cancel₀ (1 : ℝ) (mul_pos two_pos hG).ne'
    linear_combination h1
  have hs1 : 2 * p * s = ρ := by linear_combination hs - hsum
  have hs0 : 0 ≤ s := by
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hG)
    rw [mul_zero, hs1]
    exact hρ0
  obtain ⟨g, hg⟩ : ∃ g : Config d n → ℝ, ∀ σ, g σ = if σ ∈ G then gibbs b σ else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Config d n → ℝ, ∀ σ,
      e σ = if σ ∉ G ∧ mirror σ ∉ G then gibbs b σ else 0 := ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ σ, 0 ≤ g σ := by
    intro σ
    rw [hg]
    split_ifs
    · exact (isProbability_gibbs b).nonneg σ
    · exact le_rfl
  have he0 : ∀ σ, 0 ≤ e σ := by
    intro σ
    rw [he]
    split_ifs
    · exact (isProbability_gibbs b).nonneg σ
    · exact le_rfl
  have hc : ∀ σ, conditioned (gibbs b) G σ = (1 + s) * 2 * g σ := by
    intro σ
    have h1 : ∑ z ∈ G, gibbs b z = p := hp.symm
    unfold conditioned
    rw [hg, h1]
    split_ifs
    · rw [div_eq_iff hG.ne']
      linear_combination (-gibbs b σ) * hs
    · rw [mul_zero]
  have h1 : ∀ σ, |(conditioned (gibbs b) G σ + conditioned (gibbs b) G (mirror σ)) / 2 -
      gibbs b σ| ≤ s * (g σ + g (mirror σ)) + e σ := by
    intro σ
    have h2 := gibbs_split h σ
    rw [← hg σ, ← hg (mirror σ), ← he σ] at h2
    have h3 : 0 ≤ s * (g σ + g (mirror σ)) :=
      mul_nonneg hs0 (add_nonneg (hg0 σ) (hg0 (mirror σ)))
    have h4 := he0 σ
    have h5 : ((1 + s) * 2 * g σ + (1 + s) * 2 * g (mirror σ)) / 2 -
        (g σ + g (mirror σ) + e σ) = s * (g σ + g (mirror σ)) - e σ := by ring
    rw [hc, hc, h2, h5, abs_le]
    constructor <;> linarith
  have h6 : ∑ σ, g σ = p := by
    rw [hp, ← sum_ite_eq_chance]
    exact sum_congr rfl fun σ _ ↦ hg σ
  have h7 : ∑ σ, e σ = ρ := by
    rw [hρ]
    exact (sum_congr rfl fun σ _ ↦ he σ).trans (sum_filter _ _).symm
  have h8 := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Config d n))) ↦ h1 σ
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_mirror g, h6, h7] at h8
  unfold tv
  linarith

/-- **The plus phase is hard to leave.** -/
theorem flux_plusPhase_le (h : PlusPhase b r δ G) :
    flux (gibbs b) (glauber b) G ≤ Fintype.card (Site d n) * δ := by
  have h1 : ∀ σ ∈ G, ∀ τ ∉ G, glauber b σ τ ≠ 0 →
      τ ∈ univ.filter fun σ ↦ σ ∉ G ∧ mirror σ ∉ G := by
    intro σ hσ τ hτ hne
    have h2 : ∃ v, Function.update σ v (!σ v) = τ := by
      by_contra h3
      refine hne ?_
      have h4 : glauber b σ τ =
          ∑ v, (if σ v then 1 - rule (weight b) σ v else rule (weight b) σ v) *
            ((if Function.update σ v (!σ v) = τ then (1 : ℝ) else 0) -
              if σ = τ then 1 else 0) := rfl
      have h5 : ¬σ = τ := fun e ↦ hτ (e ▸ hσ)
      rw [h4]
      refine sum_eq_zero fun v _ ↦ ?_
      have h6 : ¬Function.update σ v (!σ v) = τ := fun e ↦ h3 ⟨v, e⟩
      rw [ite_eq_right h6, ite_eq_right h5, sub_zero, mul_zero]
    obtain ⟨v, rfl⟩ := h2
    exact mem_filter.2 ⟨mem_univ _, hτ, h.apart σ hσ v⟩
  have h2 : ∀ σ : Config d n, -glauber b σ σ ≤ Fintype.card (Site d n) := fun σ ↦
    neg_heatBath_apply_self_le (fun σ v ↦ rule_mem (weight_pos b) σ v) σ
  exact (flux_le (isProbability_gibbs b) (isGenerator_glauber b) (reversible_gibbs b) h2 h1).trans
    (mul_le_mul_of_nonneg_left h.rest (Nat.cast_nonneg _))

/-! ## 3. From all plus -/

theorem tv_comm (μ ν : Config d n → ℝ) : tv μ ν = tv ν μ := by
  unfold tv
  rw [sum_congr rfl fun σ _ ↦ abs_sub_comm (μ σ) (ν σ)]

/-- Started from the plus phase, the dynamics stays there for a long time. -/
theorem tv_push_plusPhase_le (h : PlusPhase b r δ G) (hδ : δ ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    tv (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) (conditioned (gibbs b) G) ≤
      4 * (t * (Fintype.card (Site d n) * δ)) := by
  have hp := quarter_le_chance h hδ
  have hG : 0 < chance b G := by linarith
  have h1 := tv_push_conditioned_le (isProbability_gibbs b) (isGenerator_glauber b)
    (reversible_gibbs b) hG ht
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = t * (Fintype.card (Site d n) * δ) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact mul_nonneg ht (mul_nonneg (Nat.cast_nonneg _) (error_nonneg h))
  have h2 : t * flux (gibbs b) (glauber b) G ≤ w := by
    rw [hw]
    exact mul_le_mul_of_nonneg_left (flux_plusPhase_le h) ht
  have h3 : t * flux (gibbs b) (glauber b) G / ∑ z ∈ G, gibbs b z ≤ 4 * w := by
    have h4 : (∑ z ∈ G, gibbs b z) = chance b G := rfl
    rw [h4, div_le_iff₀ hG]
    have h5 := mul_le_mul_of_nonneg_left hp hw0
    linarith
  rw [← hw]
  exact h1.trans h3

/-- The dynamics from any start lies below the dynamics from all plus. -/
theorem mean_push_le (hb : 0 ≤ b) {ν : Config d n → ℝ} (hν : IsProbability ν) {t : ℝ}
    (ht : 0 ≤ t) {f : Config d n → ℝ} (hf : Monotone f) :
    mean (push ν (semigroup (glauber b) t)) f ≤ mean (lawFromPlus b t) f := by
  have h1 : ∀ σ : Config d n, evolve (glauber b) t f σ ≤ evolve (glauber b) t f fun _ ↦ true :=
    fun σ ↦ evolve_heatBath_le (fun σ v ↦ (rule_mem (weight_pos b) σ v).1)
      (fun σ v ↦ (rule_mem (weight_pos b) σ v).2) (fun _ _ h v ↦ rule_weight_le hb h v) ht
      (fun _ _ h ↦ hf h) fun v ↦ Stages.le_plus (σ v)
  rw [mean_push]
  calc ∑ σ, ν σ * ∑ τ, semigroup (glauber b) t σ τ * f τ
      ≤ ∑ σ, ν σ * evolve (glauber b) t f fun _ ↦ true :=
        sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (h1 σ) (hν.nonneg σ)
    _ = mean (lawFromPlus b t) f := by
        rw [← sum_mul, hν.sum_eq_one, one_mul]
        rfl

/-- **From all plus the dynamics comes close to the plus phase.** -/
theorem tv_lawFromPlus_le (hd : 2 ≤ d) (hb : Bubbles.coldFrom d ≤ b) (hr : 2 * r + 3 ≤ n)
    (h : PlusPhase b r δ G) (hδ : δ ≤ 1 / 2) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tv (lawFromPlus b t) (conditioned (gibbs b) G) ≤
      2 * (Fintype.card (Site d n) * (2 * boxError d b (box d r).card t k + 4 * δ +
        8 * (t * (Fintype.card (Site d n) * δ)))) + 4 * (t * (Fintype.card (Site d n) * δ)) := by
  have hb0 : 0 ≤ b := (Bubbles.coldFrom_nonneg (one_le_two.trans hd)).trans hb
  have hp := quarter_le_chance h hδ
  have hG : 0 < chance b G := by linarith
  have hδ0 := error_nonneg h
  have hK := (isGenerator_glauber (d := d) (n := n) b).isKernel_semigroup ht
  have hν : IsProbability (conditioned (gibbs b) G) :=
    isProbability_conditioned (isProbability_gibbs b).nonneg hG
  have hρ : IsProbability (lawFromPlus (d := d) (n := n) b t) :=
    ⟨hK.nonneg fun _ ↦ true, hK.sum_eq_one fun _ ↦ true⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = t * (Fintype.card (Site d n) * δ) := ⟨_, rfl⟩
  have h1 := tv_push_plusPhase_le h hδ ht
  rw [← hw] at h1 ⊢
  -- the law from all plus is above the law from the plus phase
  have h2 : tv (lawFromPlus b t) (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) ≤
      2 * ∑ v, (mean (lawFromPlus b t) (spinAt v) -
        mean (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) (spinAt v)) :=
    tv_le_of_between hρ (hK.isProbability_push hν)
      (fun f hf ↦ ⟨mean_push_le hb0 hν ht hf, le_rfl⟩)
      fun f hf ↦ ⟨le_rfl, mean_push_le hb0 hν ht hf⟩
  -- at each site the two are close
  have h3 : ∀ v : Site d n, mean (lawFromPlus b t) (spinAt v) -
      mean (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) (spinAt v) ≤
        2 * boxError d b (box d r).card t k + 4 * δ + 8 * w := by
    intro v
    have h4 : mean (lawFromPlus b t) (spinAt v) ≤
        plusInBox d r b + 2 * boxError d b (box d r).card t k :=
      evolve_spinAt_le_add hd hb hr v k ht
    have h5 := Stages.mean_sub_le_tv (conditioned (gibbs b) G)
      (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) fun σ ↦ Stages.spinAt_mem v σ
    rw [tv_comm] at h5
    have h6 : plusInBox d r b - 4 * δ ≤ mean (conditioned (gibbs b) G) (spinAt v) := by
      have h7 : (∑ z ∈ G, gibbs b z) = chance b G := rfl
      rw [mean_conditioned, h7, le_div_iff₀ hG]
      have h8 := h.above v
      have h9 := mul_le_mul_of_nonneg_left hp hδ0
      linarith
    linarith
  have h4 := sum_le_card_nsmul univ _ _ fun v (_ : v ∈ (univ : Finset (Site d n))) ↦ h3 v
  rw [card_univ, nsmul_eq_mul] at h4
  have h5 := tv_triangle (lawFromPlus b t)
    (push (conditioned (gibbs b) G) (semigroup (glauber b) t)) (conditioned (gibbs b) G)
  linarith

/-! ## 4. From all plus or all minus -/

/-- **The distance to the equilibrium at the time `t`.** -/
theorem tv_lawFromBoth_le (hd : 2 ≤ d) (hb : Bubbles.coldFrom d ≤ b) (hr : 2 * r + 3 ≤ n)
    (h : PlusPhase b r δ G) (hδ : δ ≤ 1 / 2) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    tv (lawFromBoth b t) (gibbs (d := d) (n := n) b) ≤
      2 * (Fintype.card (Site d n) * (2 * boxError d b (box d r).card t k + 4 * δ +
        8 * (t * (Fintype.card (Site d n) * δ)))) +
          4 * (t * (Fintype.card (Site d n) * δ)) + δ := by
  have hp := quarter_le_chance h hδ
  have h1 := tv_lawFromPlus_le hd hb hr h hδ k ht
  have h2 := tv_gibbs_le h (by linarith)
  have h3 := tv_mean_mirror_le (lawFromPlus b t) (conditioned (gibbs b) G)
  rw [← lawFromBoth_eq] at h3
  have h4 := tv_triangle (lawFromBoth b t)
    (fun σ ↦ (conditioned (gibbs b) G σ + conditioned (gibbs b) G (mirror σ)) / 2) (gibbs b)
  linarith

end Phase

/-- The distance to the equilibrium does not increase. -/
theorem tv_lawFromBoth_anti (b : ℝ) {s t : ℝ} (hst : s ≤ t) :
    tv (lawFromBoth b t) (gibbs (d := d) (n := n) b) ≤
      tv (lawFromBoth b s) (gibbs (d := d) (n := n) b) := by
  have hQ := isGenerator_glauber (d := d) (n := n) b
  have hK := hQ.isKernel_semigroup (sub_nonneg.2 hst)
  have h1 : ∀ σ τ : Config d n, semigroup (glauber b) t σ τ =
      ∑ ρ, semigroup (glauber b) s σ ρ * semigroup (glauber b) (t - s) ρ τ := by
    intro σ τ
    have e : s + (t - s) = t := by ring
    rw [← Matrix.mul_apply, ← semigroup_add, e]
  have h2 : lawFromBoth (d := d) (n := n) b t =
      push (lawFromBoth (d := d) (n := n) b s) (semigroup (glauber b) (t - s)) := by
    funext τ
    have h3 : lawFromBoth b t τ = (semigroup (glauber b) t (fun _ ↦ true) τ +
        semigroup (glauber b) t (fun _ ↦ false) τ) / 2 := rfl
    have h4 : push (lawFromBoth b s) (semigroup (glauber b) (t - s)) τ =
        ∑ ρ : Config d n, (semigroup (glauber b) s (fun _ ↦ true) ρ +
          semigroup (glauber b) s (fun _ ↦ false) ρ) / 2 * semigroup (glauber b) (t - s) ρ τ := rfl
    rw [h3, h4, h1, h1, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun ρ _ ↦ by ring
  have h3 := (reversible_gibbs (d := d) (n := n) b).push_semigroup hQ (t - s)
  have h4 := hK.tv_push_le (lawFromBoth b s) (gibbs b)
  rw [← h2, h3] at h4
  exact h4

/-! ## 5. The constants -/

/-- The error in the box grows with the number of its sites. -/
theorem boxError_mono (d : ℕ) (b : ℝ) {V V' t : ℝ} (hV : 0 < V) (h : V ≤ V') (ht : 0 ≤ t)
    (k : ℕ) :
    boxError d b V t k ≤ boxError d b V' t k := by
  have hV' : 0 ≤ V' := hV.le.trans h
  have he := Real.exp_pos (3 * b * k)
  have hB : 0 ≤ 1 + Real.exp (2 * d * b) := (add_pos one_pos (Real.exp_pos _)).le
  have h1 : t / V' / (V' ^ 2 * Real.exp (3 * b * k)) ≤ t / V / (V ^ 2 * Real.exp (3 * b * k)) := by
    rw [div_div, div_div]
    exact div_le_div_of_nonneg_left ht (mul_pos hV (mul_pos (pow_pos hV 2) he))
      (mul_le_mul h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hV.le h 2) he.le)
        (mul_nonneg (sq_nonneg _) he.le) hV')
  have h2 : √(V * Real.exp (-(b - Bubbles.coldFrom d) * k)) ≤
      √(V' * Real.exp (-(b - Bubbles.coldFrom d) * k)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  have h3 := add_le_add (Real.exp_le_exp.2 (neg_le_neg h1)) h2
  have h4 : 0 ≤ Real.exp (-(t / V / (V ^ 2 * Real.exp (3 * b * k)))) +
      √(V * Real.exp (-(b - Bubbles.coldFrom d) * k)) :=
    add_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 hB
  have h6 := mul_nonneg hB h4
  unfold boxError
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) (mul_le_mul h h5 h6 hV')
    (mul_nonneg hV.le h6) (mul_nonneg (by norm_num) hV')

/-- The errors together.  Here `exp x` is `n / ε`, and `N` is the number of the sites. -/
theorem error_le {x D c N E δ t : ℝ} (hx : 33 ≤ Real.exp x) (hx0 : 0 ≤ x) (hD : 0 ≤ D)
    (hc : 0 ≤ c) (hN0 : 0 ≤ N) (hN : N ≤ Real.exp (D * x)) (hE : E ≤ Real.exp (-((D + 2) * x)))
    (hδ : δ = Real.exp (-((c + 2 * D + 2) * x))) (ht : t = Real.exp (c * x)) :
    2 * (N * (2 * E + 4 * δ + 8 * (t * (N * δ)))) + 4 * (t * (N * δ)) + δ ≤ Real.exp (-x) := by
  have hDx := mul_nonneg hD hx0
  have hcx := mul_nonneg hc hx0
  obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (-(2 * x)) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact (Real.exp_pos _).le
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact (Real.exp_pos _).le
  have h1 : N * E ≤ z := by
    calc N * E ≤ N * Real.exp (-((D + 2) * x)) := mul_le_mul_of_nonneg_left hE hN0
      _ ≤ Real.exp (D * x) * Real.exp (-((D + 2) * x)) :=
          mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
      _ = z := by
          rw [hz, ← Real.exp_add]
          congr 1
          ring
  have h2 : N * δ ≤ Real.exp (-((c + D + 2) * x)) := by
    calc N * δ ≤ Real.exp (D * x) * δ := mul_le_mul_of_nonneg_right hN hδ0
      _ = Real.exp (-((c + D + 2) * x)) := by
          rw [hδ, ← Real.exp_add]
          congr 1
          ring
  have h3 : t * (N * δ) ≤ Real.exp (-((D + 2) * x)) := by
    calc t * (N * δ) ≤ t * Real.exp (-((c + D + 2) * x)) := mul_le_mul_of_nonneg_left h2 ht0
      _ = Real.exp (-((D + 2) * x)) := by
          rw [ht, ← Real.exp_add]
          congr 1
          ring
  have h4 : N * (t * (N * δ)) ≤ z := by
    calc N * (t * (N * δ)) ≤ N * Real.exp (-((D + 2) * x)) := mul_le_mul_of_nonneg_left h3 hN0
      _ ≤ Real.exp (D * x) * Real.exp (-((D + 2) * x)) :=
          mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
      _ = z := by
          rw [hz, ← Real.exp_add]
          congr 1
          ring
  have h5 : N * δ ≤ z := by
    refine h2.trans ?_
    rw [hz, Real.exp_le_exp]
    linarith
  have h6 : t * (N * δ) ≤ z := by
    refine h3.trans ?_
    rw [hz, Real.exp_le_exp]
    linarith
  have h7 : δ ≤ z := by
    rw [hδ, hz, Real.exp_le_exp]
    linarith
  have h8 : 33 * z ≤ Real.exp (-x) := by
    have e : Real.exp (-x) = Real.exp x * z := by
      rw [hz, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_right hx ?_
    rw [hz]
    exact (Real.exp_pos _).le
  have h9 : 2 * (N * (2 * E + 4 * δ + 8 * (t * (N * δ)))) + 4 * (t * (N * δ)) + δ =
      4 * (N * E) + 8 * (N * δ) + 16 * (N * (t * (N * δ))) + 4 * (t * (N * δ)) + δ := by ring
  linarith

theorem exists_log_le {s : ℝ} (hs : 0 < s) : ∃ n₁ : ℕ, ∀ m : ℕ, n₁ ≤ m → Real.log m ≤ s * m := by
  refine ⟨⌈2 / s ^ 2⌉₊ + 1, fun m hm ↦ ?_⟩
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 ((Nat.succ_pos _).trans_le hm)
  have h1 : 2 / s ^ 2 ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 ((Nat.le_succ _).trans hm))
  rw [div_le_iff₀ (pow_pos hs 2)] at h1
  have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hs.le hm0.le)
  have h3 := mul_le_mul_of_nonneg_left h1 hm0.le
  have h4 : (s * m) ^ 2 / 2 = m * (m * s ^ 2) / 2 := by ring
  have h5 := mul_nonneg hs.le hm0.le
  exact (Real.log_le_iff_le_exp hm0).2 (by linarith)

theorem exists_small {a q : ℝ} (ha : 0 < a) (hq : 1 ≤ q) (C : ℝ) :
    ∃ s : ℝ, 0 < s ∧ 2 * q * s ≤ a ∧ 8 * (|C| * (1 + q)) * s ≤ 1 := by
  have h1 : 0 < 2 * q / a := div_pos (by linarith) ha
  have h2 : 0 ≤ 8 * (|C| * (1 + q)) :=
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg C) (by linarith))
  have h3 : 0 < 2 * q / a + 8 * (|C| * (1 + q)) := add_pos_of_pos_of_nonneg h1 h2
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s * (2 * q / a + 8 * (|C| * (1 + q))) = 1 :=
    ⟨1 / (2 * q / a + 8 * (|C| * (1 + q))), one_div_pos.2 h3, div_mul_cancel₀ _ h3.ne'⟩
  rw [mul_add] at hs
  have h4 := mul_nonneg hs0.le h1.le
  have h5 := mul_nonneg hs0.le h2
  refine ⟨s, hs0, ?_, by linarith⟩
  have h6 : 2 * q * s = s * (2 * q / a) * a := by
    rw [mul_assoc s, div_mul_cancel₀ _ ha.ne', mul_comm]
  have h7 : s * (2 * q / a) * a ≤ 1 * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
  linarith

/-! ## 6. The theorem -/

/-- **From the plus phase to the theorem on the torus.** -/
theorem randomStart_of_hasPlusPhase (hd : 2 ≤ d) (h : HasPlusPhase d) : RandomStart d := by
  obtain ⟨b₁, C, h⟩ := h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hcold : 0 < Bubbles.coldFrom d := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (one_le_two.trans hd))
    exact Real.log_pos (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 33 * (d : ℝ) + 12 * ((d : ℝ) + 2) + 14 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = c + 2 * (d : ℝ) + 2 := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by
    rw [hq]
    linarith
  refine ⟨max b₁ (2 * Bubbles.coldFrom d), c, fun b hb ↦ ?_⟩
  obtain ⟨a, ha, n₀, h⟩ := h b ((le_max_left _ _).trans hb)
  have hb2 : 2 * Bubbles.coldFrom d ≤ b := (le_max_right _ _).trans hb
  have hb3 : Bubbles.coldFrom d ≤ b := by linarith
  obtain ⟨s, hs, hs1, hs2⟩ := exists_small ha hq1 C
  obtain ⟨n₁, hn₁⟩ := exists_log_le hs
  have hB := Real.exp_pos (2 * d * b)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((d : ℝ) + 2) + 5 / 2 * (d : ℝ) + 1 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    linarith
  have hκ1 := Real.exp_pos (3 * b + κ)
  refine ⟨s, hs, max (max n₀ n₁)
    ⌈33 + 8 * (1 + Real.exp (2 * d * b)) + Real.exp (3 * b + κ)⌉₊, ?_⟩
  intro n hne hn ε hε hε1 t ht
  have hnn₀ : n₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hnn₁ : n₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn1 : 33 + 8 * (1 + Real.exp (2 * d * b)) + Real.exp (3 * b + κ) ≤ n :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  have hn33 : (33 : ℝ) ≤ n := by linarith
  have hnB : 8 * (1 + Real.exp (2 * d * b)) ≤ n := by linarith
  have hnκ : Real.exp (3 * b + κ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hε0 : 0 < ε := (Real.exp_pos _).trans_le hε
  -- the logarithm of `n / ε`
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (n / ε) := ⟨_, rfl⟩
  have hex : Real.exp x = n / ε := by
    rw [hx]
    exact Real.exp_log (div_pos hn0 hε0)
  have hnx : (n : ℝ) ≤ Real.exp x := by
    rw [hex]
    exact le_div_self hn0.le hε0 hε1
  have hlog : Real.log n ≤ x := (Real.log_le_iff_le_exp hn0).2 hnx
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ x := hlog0.trans hlog
  have hx2 : x ≤ 2 * s * n := by
    have h1 : -(s * n) ≤ Real.log ε := (Real.le_log_iff_exp_le hε0).2 hε
    have h2 := hn₁ n hnn₁
    rw [hx, Real.log_div hn0.ne' hε0.ne']
    linarith
  -- the error of the plus phase
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp (-(q * x)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact Real.exp_pos _
  have hδa : Real.exp (-(a * n)) ≤ δ := by
    have h1 := mul_le_mul_of_nonneg_left hx2 (zero_le_one.trans hq1)
    have h2 := mul_le_mul_of_nonneg_right hs1 hn0.le
    rw [hδ, Real.exp_le_exp]
    linarith
  have hδ2 : δ ≤ 1 / 2 := by
    have h1 : δ ≤ Real.exp (-x) := by
      rw [hδ, Real.exp_le_exp]
      exact neg_le_neg (le_mul_of_one_le_left hx0 hq1)
    have h2 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_left (hn33.trans hnx) (Real.exp_pos (-x)).le
    linarith
  obtain ⟨r, G, hr, hG⟩ := h n hnn₀ δ hδa (by linarith)
  -- the box is small
  have hlogδ : Real.log (n / δ) = Real.log n + q * x := by
    rw [Real.log_div hn0.ne' hδ0.ne', hδ, Real.log_exp, sub_neg_eq_add]
  have hqx : 0 ≤ q * x := mul_nonneg (zero_le_one.trans hq1) hx0
  have hr4 : (r : ℝ) ≤ n / 4 := by
    have h1 : C * Real.log (n / δ) ≤ |C| * Real.log (n / δ) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by
        rw [hlogδ]
        exact add_nonneg hlog0 hqx)
    have h2 : |C| * Real.log (n / δ) ≤ |C| * ((1 + q) * (2 * s * n)) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
      have h3 : (1 + q) * x ≤ (1 + q) * (2 * s * n) :=
        mul_le_mul_of_nonneg_left hx2 (by linarith)
      rw [hlogδ]
      linarith
    have h3 := mul_le_mul_of_nonneg_right hs2 hn0.le
    have h4 : |C| * ((1 + q) * (2 * s * n)) = 8 * (|C| * (1 + q)) * s * n / 4 := by ring
    linarith
  have hr3 : 2 * r + 3 ≤ n := by
    have h1 : (2 : ℝ) * r + 3 ≤ n := by linarith
    exact_mod_cast h1
  have hV : ((box d r).card : ℝ) ≤ Real.exp (d * x) := by
    have h1 : 2 * r + 1 ≤ n := by omega
    rw [card_box, Nat.cast_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 h1).trans hnx) d
  have hV0 : (0 : ℝ) < (box d r).card := Nat.cast_pos.2 (card_pos.2 (box_nonempty d r))
  have hN : (Fintype.card (Site d n) : ℝ) ≤ Real.exp (d * x) := by
    rw [card_site, Nat.cast_pow, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hn0.le hnx d
  -- the time
  obtain ⟨T, hT⟩ : ∃ T, T = Real.exp (c * x) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact (Real.exp_pos _).le
  have hTt : T ≤ t := by
    have h1 : ((n : ℝ) / ε) ^ c = T := by
      rw [hT, ← hex, ← Real.exp_mul, mul_comm]
    rw [← h1]
    exact ht
  obtain ⟨k, hk, hk'⟩ := PlusStart.exists_count hcold hb2 hx0 hκ0
  have hE : boxError d b (box d r).card T k ≤ Real.exp (-(((d : ℝ) + 2) * x)) := by
    refine (boxError_mono d b hV0 hV hT0 k).trans ?_
    have h1 : 3 * b + κ ≤ x := Real.exp_le_exp.1 (hnκ.trans hnx)
    have h2 : Real.exp (x * (33 * (d : ℝ) + 12 * ((d : ℝ) + 2) + 14)) ≤ T := by
      have h3 : x * (33 * (d : ℝ) + 12 * ((d : ℝ) + 2) + 14) = c * x := by
        rw [hc]
        ring
      exact ((congrArg Real.exp h3).trans hT.symm).le
    have h4 := PlusStart.power_bound (V := Real.exp (d * x)) hx0 hd0
      (add_nonneg hd0 zero_le_two) hκ (add_pos one_pos hB).le rfl (hnB.trans hnx) h1 hk hk' h2
    have h5 : x * -((d : ℝ) + 2) = -(((d : ℝ) + 2) * x) := by ring
    rw [h5] at h4
    exact h4
  -- all together
  have h1 := tv_lawFromBoth_le hd hb3 hr3 hG hδ2 k hT0
  have hδ' : δ = Real.exp (-((c + 2 * (d : ℝ) + 2) * x)) := by rw [hδ, hq]
  have h2 := error_le (hn33.trans hnx) hx0 hd0 hc0 (Nat.cast_nonneg (Fintype.card (Site d n))) hN
    hE hδ' hT
  have h3 := tv_lawFromBoth_anti (d := d) (n := n) b hTt
  have h4 : Real.exp (-x) ≤ ε := by
    rw [Real.exp_neg, hex, inv_div]
    exact div_le_self hε0.le (by linarith)
  exact h3.trans (h1.trans (h2.trans h4))

end

end ColdIsing.Torus
