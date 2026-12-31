/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.MarkovChain.Attractive
public import ColdIsingBox.Ising.Stages

/-!
# A barrier between a site and the boundary

The frozen spins outside a finite set `A` of sites are given by `η`.

* `law_mono`: the equilibrium increases with `η`.
* `cond_le`: freezing more sites to minus lowers the equilibrium.
* `barrier`: the chance of a plus at `v` is at most the chance with minus everywhere outside, plus
  the chance that a path of plus spins leads from a plus outside `A` to `v`.
* `law_flip`: exchanging plus and minus.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching)
open ColdIsing.Stages ColdIsing.Spins

namespace ColdIsing.Mixing

noncomputable section

variable {d : ℕ}

/-! ## 1. Monotonicity -/

theorem bool_bonds (a b c d' : Bool) :
    ((if (a ⊓ c) = (b ⊓ d') then (0 : ℝ) else 1) + if (a ⊔ c) = (b ⊔ d') then (0 : ℝ) else 1) ≤
      (if a = b then (0 : ℝ) else 1) + if c = d' then (0 : ℝ) else 1 := by
  cases a <;> cases b <;> cases c <;> cases d' <;> norm_num

theorem glue_inf {η η' : Site d → Bool} (h : η ≤ η') (A : Finset (Site d)) (σ τ : A → Bool) :
    glue η A (σ ⊓ τ) = glue η A σ ⊓ glue η' A τ := by
  funext x
  rw [Pi.inf_apply]
  by_cases hx : x ∈ A
  · rw [glue_of_mem _ hx, glue_of_mem _ hx, glue_of_mem _ hx]
    rfl
  · rw [glue_of_notMem _ hx, glue_of_notMem _ hx, glue_of_notMem _ hx]
    exact (inf_eq_left.2 (h x)).symm

theorem glue_sup {η η' : Site d → Bool} (h : η ≤ η') (A : Finset (Site d)) (σ τ : A → Bool) :
    glue η' A (σ ⊔ τ) = glue η A σ ⊔ glue η' A τ := by
  funext x
  rw [Pi.sup_apply]
  by_cases hx : x ∈ A
  · rw [glue_of_mem _ hx, glue_of_mem _ hx, glue_of_mem _ hx]
    rfl
  · rw [glue_of_notMem _ hx, glue_of_notMem _ hx, glue_of_notMem _ hx]
    exact (sup_eq_right.2 (h x)).symm

theorem weight_lattice {b : ℝ} (hb : 0 ≤ b) {η η' : Site d → Bool} (h : η ≤ η')
    (A : Finset (Site d)) (σ τ : A → Bool) :
    weight b ⟨A, η⟩ σ * weight b ⟨A, η'⟩ τ ≤
      weight b ⟨A, η⟩ (σ ⊓ τ) * weight b ⟨A, η'⟩ (σ ⊔ τ) := by
  have key : unequal A (glue η A (σ ⊓ τ)) + unequal A (glue η' A (σ ⊔ τ)) ≤
      unequal A (glue η A σ) + unequal A (glue η' A τ) := by
    unfold unequal
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    rw [glue_inf h, glue_sup h]
    exact bool_bonds _ _ _ _
  change Real.exp (-b * unequal A (glue η A σ)) * Real.exp (-b * unequal A (glue η' A τ)) ≤
    Real.exp (-b * unequal A (glue η A (σ ⊓ τ))) *
      Real.exp (-b * unequal A (glue η' A (σ ⊔ τ)))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left key hb
  linarith

/-- **The equilibrium increases with the frozen spins.** -/
theorem law_mono {b : ℝ} (hb : 0 ≤ b) {η η' : Site d → Bool} (h : η ≤ η') (A : Finset (Site d))
    {f : (A → Bool) → ℝ} (hf : Monotone f) :
    mean (law b ⟨A, η⟩) f ≤ mean (law b ⟨A, η'⟩) f :=
  mean_le_mean_of_lattice (isProbability_law b ⟨A, η⟩) (isProbability_law b ⟨A, η'⟩)
    (normalized_lattice (weight_pos b ⟨A, η⟩) (weight_pos b ⟨A, η'⟩) (weight_lattice hb h A)) hf

/-! ## 2. Freezing a part of the sites -/

/-- The configuration of `A` that is `τ` in `U` and `π` elsewhere. -/
def extend (A U : Finset (Site d)) (π : Site d → Bool) (τ : U → Bool) : A → Bool :=
  fun a ↦ glue π U τ a

/-- The configurations of `A` that agree with `π` off `U` are the configurations of `U`; if all
frozen spins next to `U` are minus, their weights are proportional. -/
theorem sum_fibre {b : ℝ} {A U : Finset (Site d)} (hUA : U ⊆ A) {η π : Site d → Bool}
    (hbd : ∀ u ∈ U, ∀ j : Fin d, ∀ w : Site d,
      w = u + (Pi.single j 1 : Site d) ∨ u = w + (Pi.single j 1 : Site d) → w ∉ U →
        (w ∈ A → π w = false) ∧ (w ∉ A → η w = false)) :
    ∃ k : ℝ, 0 < k ∧ ∀ g : (A → Bool) → ℝ,
      ∑ σ ∈ univ.filter (fun σ : A → Bool ↦ ∀ a : A, (a : Site d) ∉ U → σ a = π a),
          weight b ⟨A, η⟩ σ * g σ =
        k * ∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ * g (extend A U π τ) := by
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : U → Bool, τ₀ = fun _ ↦ false := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ e ∈ touching A \ touching U,
      bad (glue η A (extend A U π τ₀)) e := ⟨_, rfl⟩
  have hw : ∀ τ : U → Bool, weight b ⟨A, η⟩ (extend A U π τ) =
      Real.exp (-b * K) * weight b ⟨U, fun _ ↦ false⟩ τ := by
    intro τ
    have h1 : unequal A (glue η A (extend A U π τ)) =
        K + unequal U (glue (fun _ ↦ false) U τ) := by
      unfold unequal
      rw [← sum_sdiff (touching_mono hUA), hK]
      congr 1
      · refine sum_congr rfl fun e he ↦ ?_
        have h2 := (mem_sdiff.1 he).2
        have h3 : ∀ x, x ∉ U → glue η A (extend A U π τ) x =
            glue η A (extend A U π τ₀) x := by
          intro x hx
          by_cases hxA : x ∈ A
          · rw [glue_of_mem _ hxA, glue_of_mem _ hxA]
            exact (glue_of_notMem τ hx).trans (glue_of_notMem τ₀ hx).symm
          · rw [glue_of_notMem _ hxA, glue_of_notMem _ hxA]
        exact bad_congr (h3 _ fun h ↦ h2 (mem_touching_iff.2 (Or.inl h)))
          (h3 _ fun h ↦ h2 (mem_touching_iff.2 (Or.inr h)))
      · refine sum_congr rfl fun e he ↦ ?_
        have ht : tip e = e.1 + (Pi.single e.2 1 : Site d) := rfl
        have hin : ∀ x ∈ U, glue η A (extend A U π τ) x = glue (fun _ ↦ false) U τ x := by
          intro x hx
          rw [glue_of_mem _ (hUA hx), glue_of_mem _ hx]
          exact glue_of_mem τ hx
        have hout : ∀ u ∈ U, ∀ w, w = u + (Pi.single e.2 1 : Site d) ∨
            u = w + (Pi.single e.2 1 : Site d) → w ∉ U →
              glue η A (extend A U π τ) w = glue (fun _ ↦ false) U τ w := by
          intro u hu w hadj hwU
          have h4 := hbd u hu e.2 w hadj hwU
          rw [glue_of_notMem τ hwU]
          by_cases hwA : w ∈ A
          · rw [glue_of_mem _ hwA]
            exact (glue_of_notMem τ hwU).trans (h4.1 hwA)
          · rw [glue_of_notMem _ hwA]
            exact h4.2 hwA
        refine bad_congr ?_ ?_
        · by_cases h5 : e.1 ∈ U
          · exact hin _ h5
          · have h6 : tip e ∈ U := (mem_touching_iff.1 he).resolve_left h5
            exact hout _ h6 _ (Or.inr ht) h5
        · by_cases h5 : tip e ∈ U
          · exact hin _ h5
          · have h6 : e.1 ∈ U := (mem_touching_iff.1 he).resolve_right h5
            exact hout _ h6 _ (Or.inl ht) h5
    change Real.exp (-b * unequal A (glue η A (extend A U π τ))) =
      Real.exp (-b * K) * Real.exp (-b * unequal U (glue (fun _ ↦ false) U τ))
    rw [h1, ← Real.exp_add, mul_add]
  refine ⟨Real.exp (-b * K), Real.exp_pos _, fun g ↦ ?_⟩
  rw [mul_sum]
  symm
  refine sum_bij (fun τ _ ↦ extend A U π τ) (fun τ _ ↦ ?_) (fun τ _ τ' _ e ↦ ?_)
    (fun σ hσ ↦ ?_) fun τ _ ↦ ?_
  · exact mem_filter.2 ⟨mem_univ _, fun a ha ↦ glue_of_notMem τ ha⟩
  · funext u
    have h := congrFun e ⟨u, hUA u.2⟩
    change glue π U τ u = glue π U τ' u at h
    rwa [glue_coe, glue_coe] at h
  · refine ⟨fun u ↦ σ ⟨u, hUA u.2⟩, mem_univ _, funext fun a ↦ ?_⟩
    change glue π U _ a = σ a
    by_cases ha : (a : Site d) ∈ U
    · rw [glue_of_mem _ ha]
    · rw [glue_of_notMem _ ha, (mem_filter.1 hσ).2 a ha]
  · rw [hw τ, mul_assoc]

/-- The equilibrium of `U` with minus around, seen at the sites of `A`. -/
def inner (b : ℝ) (A U : Finset (Site d)) (v : A) : ℝ :=
  mean (law b ⟨U, fun _ ↦ false⟩) fun τ ↦ spinAt v (extend A U (fun _ ↦ false) τ)

/-- **Freezing sites to minus lowers the equilibrium.** -/
theorem cond_le {b : ℝ} (hb : 0 ≤ b) {A U : Finset (Site d)} (hUA : U ⊆ A) (v : A) :
    inner b A U v ≤ mean (law b ⟨A, fun _ ↦ false⟩) (spinAt v) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : (A → Bool) → Prop, ∀ σ, F σ ↔ ∀ a : A, (a : Site d) ∉ U → σ a = false :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (A → Bool) → ℝ, ∀ σ, g σ = if F σ then 0 else 1 :=
    ⟨_, fun _ ↦ rfl⟩
  have hgm : Monotone g := by
    intro σ τ h
    rw [hg, hg]
    by_cases h1 : F τ
    · have h2 : F σ := by
        rw [hF] at h1 ⊢
        intro a ha
        have h3 : σ a ≤ τ a := h a
        rw [h1 a ha] at h3
        exact le_antisymm h3 (minus_le _)
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  have hfkg := mean_mul_mean_le (isProbability_law b (⟨A, fun _ ↦ false⟩ : Stage d))
    (normalized_lattice (weight_pos b ⟨A, fun _ ↦ false⟩) (weight_pos b ⟨A, fun _ ↦ false⟩)
      (weight_lattice hb le_rfl A)) (spinAt_mono v) hgm
  obtain ⟨k, hk, hfib⟩ := sum_fibre (b := b) hUA (η := fun _ ↦ false) (π := fun _ ↦ false)
    fun _ _ _ _ _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hZ := part_pos b (⟨A, fun _ ↦ false⟩ : Stage d)
  have hZ' := part_pos b (⟨U, fun _ ↦ false⟩ : Stage d)
  have hsum : ∀ h : (A → Bool) → ℝ,
      (mean (law b ⟨A, fun _ ↦ false⟩) fun σ ↦ if F σ then h σ else 0) =
        k * (∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ *
          h (extend A U (fun _ ↦ false) τ)) / part b ⟨A, fun _ ↦ false⟩ := by
    intro h
    rw [← hfib h, sum_filter, sum_div]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [law_eq]
    beta_reduce
    by_cases h1 : F σ
    · rw [ite_eq_left h1, ite_eq_left ((hF σ).1 h1), div_mul_eq_mul_div]
    · rw [ite_eq_right h1, ite_eq_right (mt (hF σ).2 h1), mul_zero, zero_div]
  have h1 := hsum (spinAt v)
  have h2 := hsum fun _ ↦ 1
  have hsplit : ∀ h : (A → Bool) → ℝ,
      (mean (law b ⟨A, fun _ ↦ false⟩) fun σ ↦ h σ * g σ) =
        mean (law b ⟨A, fun _ ↦ false⟩) h -
          mean (law b ⟨A, fun _ ↦ false⟩) fun σ ↦ if F σ then h σ else 0 := by
    intro h
    unfold mean
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    beta_reduce
    rw [hg]
    split_ifs <;> ring
  have h3 := hsplit (spinAt v)
  have h4 := hsplit fun _ ↦ 1
  have h5 : (mean (law b (⟨A, fun _ ↦ false⟩ : Stage d)) fun _ ↦ (1 : ℝ)) = 1 := by
    unfold mean
    simp only [mul_one]
    exact (isProbability_law b _).sum_eq_one
  have h6 : (mean (law b (⟨A, fun _ ↦ false⟩ : Stage d)) g) =
      mean (law b ⟨A, fun _ ↦ false⟩) fun σ ↦ 1 * g σ := by
    simp only [one_mul]
  rw [h3, h6, h4, h5, h2, h1] at hfkg
  have hpart : (∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ * 1) =
      part b ⟨U, fun _ ↦ false⟩ := by
    simp only [mul_one]
    rfl
  rw [hpart] at hfkg
  have hin : inner b A U v = (∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ *
      spinAt v (extend A U (fun _ ↦ false) τ)) / part b ⟨U, fun _ ↦ false⟩ := by
    unfold inner mean
    rw [sum_div]
    exact sum_congr rfl fun τ _ ↦ by rw [law_eq, div_mul_eq_mul_div]
  obtain ⟨m, hm⟩ : ∃ m, m = mean (law b (⟨A, fun _ ↦ false⟩ : Stage d)) (spinAt v) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ *
      spinAt v (extend A U (fun _ ↦ false) τ) := ⟨_, rfl⟩
  rw [← hm, ← hS] at hfkg
  rw [← hm, hin, ← hS, div_le_iff₀ hZ']
  have h7 : k * S / part b ⟨A, fun _ ↦ false⟩ ≤
      m * (k * part b ⟨U, fun _ ↦ false⟩ / part b ⟨A, fun _ ↦ false⟩) := by
    linarith
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ] at h7
  refine le_of_mul_le_mul_left ?_ hk
  linarith

/-! ## 3. The barrier -/

/-- Two neighbouring sites. -/
def Adj (x y : Site d) : Prop :=
  ∃ j : Fin d, y = x + (Pi.single j 1 : Site d) ∨ x = y + (Pi.single j 1 : Site d)

/-- There is a path of sites with the spin `val` from outside `A` to the site. -/
inductive Reach (f : Site d → Bool) (A : Finset (Site d)) (val : Bool) : Site d → Prop
  | base {x : Site d} : x ∉ A → f x = val → Reach f A val x
  | step {x y : Site d} : Reach f A val x → Adj x y → f y = val → Reach f A val y

theorem Reach.spin_eq {f : Site d → Bool} {A : Finset (Site d)} {val : Bool} {x : Site d}
    (h : Reach f A val x) : f x = val := by
  cases h <;> assumption

set_option maxHeartbeats 1000000 in
/-- **The barrier.**  If no path of plus spins leads to `v`, there is a surface of minus spins
around `v`. -/
theorem barrier {b : ℝ} (hb : 0 ≤ b) {A : Finset (Site d)} (η : Site d → Bool) (v : A) :
    mean (law b ⟨A, η⟩) (spinAt v) ≤ mean (law b ⟨A, fun _ ↦ false⟩) (spinAt v) +
      mean (law b ⟨A, η⟩) (fun σ ↦ by
        classical
        exact if Reach (glue η A σ) A true v then 1 else 0) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = mean (law b (⟨A, fun _ ↦ false⟩ : Stage d)) (spinAt v) := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    exact sum_nonneg fun σ _ ↦ mul_nonneg ((isProbability_law b _).nonneg σ) (spinAt_nonneg _ _)
  obtain ⟨C, hC⟩ : ∃ C : (A → Bool) → Finset (Site d),
      ∀ σ, C σ = A.filter fun x ↦ Reach (glue η A σ) A true x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (A → Bool) → ℝ,
      ∀ σ, c σ = if Reach (glue η A σ) A true v then 0 else 1 := ⟨_, fun _ ↦ rfl⟩
  -- one value of the set of reached sites
  have hfibre : ∀ S ∈ univ.image C,
      ∑ σ ∈ univ.filter (fun σ ↦ C σ = S), weight b ⟨A, η⟩ σ * (spinAt v σ * c σ) ≤
        p * ∑ σ ∈ univ.filter (fun σ ↦ C σ = S), weight b ⟨A, η⟩ σ := by
    intro S hS
    obtain ⟨σ₀, _, hσ₀⟩ := mem_image.1 hS
    have hRHS : 0 ≤ p * ∑ σ ∈ univ.filter (fun σ ↦ C σ = S), weight b ⟨A, η⟩ σ :=
      mul_nonneg hp0 (sum_nonneg fun σ _ ↦ (weight_pos b (⟨A, η⟩ : Stage d) σ).le)
    by_cases hvS : (v : Site d) ∈ S
    · refine le_trans (le_of_eq (sum_eq_zero fun σ hσ ↦ ?_)) hRHS
      have h1 : (v : Site d) ∈ C σ := (mem_filter.1 hσ).2.symm ▸ hvS
      rw [hC] at h1
      rw [hc, ite_eq_left (mem_filter.1 h1).2, mul_zero, mul_zero]
    obtain ⟨dS, hdS⟩ : ∃ dS : Finset (Site d), dS = A.filter fun u ↦ u ∉ S ∧
        ∃ w, Adj w u ∧ (w ∈ S ∨ (w ∉ A ∧ η w = true)) := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (Site d), U = A \ (S ∪ dS) := ⟨_, rfl⟩
    obtain ⟨π, hπ⟩ : ∃ π : Site d → Bool, ∀ x, π x = decide (x ∈ S) := ⟨_, fun _ ↦ rfl⟩
    have hUA : U ⊆ A := by
      rw [hU]
      exact sdiff_subset
    have hSmem : ∀ u, u ∈ S ↔ u ∈ A ∧ Reach (glue η A σ₀) A true u := by
      intro u
      rw [← hσ₀, hC, mem_filter]
    have hfib : ∀ σ, C σ = S ↔ ∀ a : A, (a : Site d) ∉ U → σ a = π a := by
      intro σ
      have hglue : ∀ a : A, glue η A σ a = σ a := fun a ↦ glue_coe σ a
      constructor
      · intro h a ha
        rw [hπ]
        have ha' : (a : Site d) ∈ S ∨ (a : Site d) ∈ dS := by
          rw [hU, mem_sdiff, not_and, not_not, mem_union] at ha
          exact ha a.2
        by_cases haS : (a : Site d) ∈ S
        · rw [decide_eq_true haS, ← hglue]
          rw [← h, hC, mem_filter] at haS
          exact haS.2.spin_eq
        · rw [decide_eq_false haS]
          have hadS := ha'.resolve_left haS
          rw [hdS, mem_filter] at hadS
          obtain ⟨_, _, w, hw, hwS⟩ := hadS
          have hwr : Reach (glue η A σ) A true w := by
            rcases hwS with hwS | ⟨hwA, hwη⟩
            · rw [← h, hC, mem_filter] at hwS
              exact hwS.2
            · exact Reach.base hwA (by rw [glue_of_notMem _ hwA, hwη])
          by_contra hne
          refine haS ?_
          rw [← h, hC, mem_filter]
          refine ⟨a.2, Reach.step hwr hw ?_⟩
          rw [hglue]
          exact Bool.eq_true_of_not_eq_false hne
      · intro h
        have hval : ∀ u ∈ S, glue η A σ u = true := by
          intro u hu
          have huA := ((hSmem u).1 hu).1
          have huU : u ∉ U := by
            rw [hU, mem_sdiff, mem_union]
            exact fun h' ↦ h'.2 (Or.inl hu)
          rw [glue_of_mem _ huA, h ⟨u, huA⟩ huU, hπ, decide_eq_true hu]
        have h1 : ∀ x, Reach (glue η A σ₀) A true x → Reach (glue η A σ) A true x := by
          intro x hx
          induction hx with
          | base hxA hxv =>
            refine Reach.base hxA ?_
            rw [glue_of_notMem _ hxA] at hxv ⊢
            exact hxv
          | @step x y hx hxy hyv ih =>
            by_cases hyA : y ∈ A
            · exact Reach.step ih hxy
                (hval y ((hSmem y).2 ⟨hyA, Reach.step hx hxy hyv⟩))
            · refine Reach.step ih hxy ?_
              rw [glue_of_notMem _ hyA] at hyv ⊢
              exact hyv
        have h2 : ∀ x, Reach (glue η A σ) A true x →
            (x ∈ A → x ∈ S) ∧ (x ∉ A → η x = true) := by
          intro x hx
          induction hx with
          | base hxA hxv =>
            rw [glue_of_notMem _ hxA] at hxv
            exact ⟨fun h' ↦ absurd h' hxA, fun _ ↦ hxv⟩
          | @step x y _ hxy hyv ih =>
            refine ⟨fun hyA ↦ ?_, fun hyA ↦ ?_⟩
            · by_contra hyS
              have hw : x ∈ S ∨ (x ∉ A ∧ η x = true) := by
                by_cases hxA : x ∈ A
                · exact Or.inl (ih.1 hxA)
                · exact Or.inr ⟨hxA, ih.2 hxA⟩
              have hydS : y ∈ dS := by
                rw [hdS, mem_filter]
                exact ⟨hyA, hyS, x, hxy, hw⟩
              have hyU : y ∉ U := by
                rw [hU, mem_sdiff, mem_union]
                exact fun h' ↦ h'.2 (Or.inr hydS)
              rw [glue_of_mem _ hyA, h ⟨y, hyA⟩ hyU, hπ, decide_eq_false hyS] at hyv
              exact Bool.noConfusion hyv
            · rwa [glue_of_notMem _ hyA] at hyv
        rw [hC]
        ext u
        rw [mem_filter]
        constructor
        · rintro ⟨huA, hu⟩
          exact (h2 u hu).1 huA
        · intro hu
          exact ⟨((hSmem u).1 hu).1, h1 u ((hSmem u).1 hu).2⟩
    have hset : univ.filter (fun σ ↦ C σ = S) =
        univ.filter (fun σ : A → Bool ↦ ∀ a : A, (a : Site d) ∉ U → σ a = π a) :=
      filter_congr fun σ _ ↦ hfib σ
    by_cases hvU : (v : Site d) ∈ U
    swap
    · refine le_trans (le_of_eq (sum_eq_zero fun σ hσ ↦ ?_)) hRHS
      have h1 := (hfib σ).1 (mem_filter.1 hσ).2 v hvU
      rw [hπ, decide_eq_false hvS] at h1
      have h2 : spinAt v σ = 0 := by
        unfold spinAt
        rw [h1]
        rfl
      rw [h2, zero_mul, mul_zero]
    have hbd : ∀ u ∈ U, ∀ j : Fin d, ∀ w : Site d,
        w = u + (Pi.single j 1 : Site d) ∨ u = w + (Pi.single j 1 : Site d) → w ∉ U →
          (w ∈ A → π w = false) ∧ (w ∉ A → η w = false) := by
      intro u hu j w hadj hwU
      rw [hU, mem_sdiff, mem_union, not_or] at hu
      have hwu : Adj w u := ⟨j, hadj.symm⟩
      have key : (w ∈ S ∨ (w ∉ A ∧ η w = true)) → False := by
        intro h
        refine hu.2.2 ?_
        rw [hdS, mem_filter]
        exact ⟨hu.1, hu.2.1, w, hwu, h⟩
      constructor
      · intro _
        rw [hπ]
        exact decide_eq_false fun h ↦ key (Or.inl h)
      · intro hwA
        exact Bool.eq_false_of_not_eq_true fun h ↦ key (Or.inr ⟨hwA, h⟩)
    obtain ⟨k, hk, hsum⟩ := sum_fibre (b := b) hUA hbd
    have h1 := hsum (spinAt v)
    have h2 := hsum fun _ ↦ 1
    simp only [mul_one] at h2
    have hext : ∀ τ : U → Bool, spinAt v (extend A U π τ) =
        spinAt v (extend A U (fun _ ↦ false) τ) := by
      intro τ
      unfold spinAt extend
      rw [glue_of_mem _ hvU, glue_of_mem _ hvU]
    have h3 := cond_le hb hUA v
    rw [← hp] at h3
    have hZ := part_pos b (⟨U, fun _ ↦ false⟩ : Stage d)
    have h4 : ∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ * spinAt v (extend A U π τ) ≤
        p * part b ⟨U, fun _ ↦ false⟩ := by
      have e : inner b A U v = (∑ τ : U → Bool, weight b ⟨U, fun _ ↦ false⟩ τ *
          spinAt v (extend A U π τ)) / part b ⟨U, fun _ ↦ false⟩ := by
        unfold inner mean
        rw [sum_div]
        exact sum_congr rfl fun τ _ ↦ by rw [law_eq, hext, div_mul_eq_mul_div]
      rw [e, div_le_iff₀ hZ] at h3
      exact h3
    rw [hset]
    refine le_trans (sum_le_sum (g := fun σ ↦ weight b ⟨A, η⟩ σ * spinAt v σ) fun σ _ ↦
      mul_le_mul_of_nonneg_left ?_ (weight_pos b (⟨A, η⟩ : Stage d) σ).le) ?_
    · show spinAt v σ * c σ ≤ spinAt v σ
      refine mul_le_of_le_one_right (spinAt_nonneg _ _) ?_
      rw [hc]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h4 hk.le
  -- all values together
  have htotal : ∑ σ, weight b ⟨A, η⟩ σ * (spinAt v σ * c σ) ≤ p * part b ⟨A, η⟩ := by
    have hmaps : ∀ σ ∈ (univ : Finset (A → Bool)), C σ ∈ univ.image C :=
      fun σ _ ↦ mem_image_of_mem C (mem_univ σ)
    rw [part_eq, ← sum_fiberwise_of_maps_to hmaps, ← sum_fiberwise_of_maps_to hmaps, mul_sum]
    exact sum_le_sum hfibre
  have hZ := part_pos b (⟨A, η⟩ : Stage d)
  have h1 : mean (law b ⟨A, η⟩) (fun σ ↦ spinAt v σ * c σ) ≤ p := by
    have e : mean (law b ⟨A, η⟩) (fun σ ↦ spinAt v σ * c σ) =
        (∑ σ, weight b ⟨A, η⟩ σ * (spinAt v σ * c σ)) / part b ⟨A, η⟩ := by
      unfold mean
      rw [sum_div]
      exact sum_congr rfl fun σ _ ↦ by rw [law_eq, div_mul_eq_mul_div]
    rw [e, div_le_iff₀ hZ]
    exact htotal
  rw [← hp]
  refine le_trans ?_ (add_le_add h1 le_rfl)
  unfold mean
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ ↦ ?_
  beta_reduce
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ((isProbability_law b _).nonneg σ)
  rw [hc]
  by_cases h : Reach (glue η A σ) A true v
  · rw [ite_eq_left h, ite_eq_left h, mul_zero, zero_add]
    unfold spinAt
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · rw [ite_eq_right h, ite_eq_right h, mul_one, add_zero]

/-! ## 4. Plus and minus exchanged -/

theorem glue_not (η : Site d → Bool) (A : Finset (Site d)) (σ : A → Bool) :
    glue (fun x ↦ !η x) A (fun a ↦ !σ a) = fun x ↦ !glue η A σ x := by
  funext x
  by_cases hx : x ∈ A
  · rw [glue_of_mem _ hx, glue_of_mem _ hx]
  · rw [glue_of_notMem _ hx, glue_of_notMem _ hx]

theorem weight_not (b : ℝ) (η : Site d → Bool) (A : Finset (Site d)) (σ : A → Bool) :
    weight b ⟨A, fun x ↦ !η x⟩ (fun a ↦ !σ a) = weight b ⟨A, η⟩ σ := by
  have h : unequal A (glue (fun x ↦ !η x) A (fun a ↦ !σ a)) = unequal A (glue η A σ) := by
    unfold unequal
    refine sum_congr rfl fun e _ ↦ ?_
    rw [glue_not]
    unfold bad
    beta_reduce
    cases glue η A σ e.1 <;> cases glue η A σ (tip e) <;> rfl
  change Real.exp (-b * unequal A (glue (fun x ↦ !η x) A (fun a ↦ !σ a))) =
    Real.exp (-b * unequal A (glue η A σ))
  rw [h]

/-- Exchanging plus and minus. -/
theorem mean_law_not (b : ℝ) (η : Site d → Bool) (A : Finset (Site d)) (f : (A → Bool) → ℝ) :
    mean (law b ⟨A, fun x ↦ !η x⟩) f = mean (law b ⟨A, η⟩) fun σ ↦ f fun a ↦ !σ a := by
  have hinv : Function.Involutive fun σ : A → Bool ↦ fun a ↦ !σ a :=
    fun σ ↦ funext fun a ↦ Bool.not_not _
  have hpart : part b ⟨A, fun x ↦ !η x⟩ = part b ⟨A, η⟩ := by
    rw [part_eq, part_eq, ← Equiv.sum_comp hinv.toPerm]
    exact sum_congr rfl fun σ _ ↦ weight_not b η A σ
  unfold mean
  rw [← Equiv.sum_comp hinv.toPerm]
  refine sum_congr rfl fun σ _ ↦ ?_
  change law b ⟨A, fun x ↦ !η x⟩ (fun a ↦ !σ a) * f (fun a ↦ !σ a) =
    law b ⟨A, η⟩ σ * f fun a ↦ !σ a
  rw [law_eq, law_eq, hpart, weight_not]

theorem reach_not {f : Site d → Bool} {A : Finset (Site d)} {x : Site d}
    (h : Reach (fun x ↦ !f x) A true x) : Reach f A false x := by
  have key : ∀ b : Bool, (!b) = true → b = false := by decide
  induction h with
  | base hx hv => exact Reach.base hx (key _ hv)
  | step _ hxy hv ih => exact Reach.step ih hxy (key _ hv)

end

end ColdIsing.Mixing
