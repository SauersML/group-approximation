/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingPlusStart.Ising.Frame.Laws

/-!
# Two descriptions of the Ising model in a finite set of sites

The Ising model in a finite set `Λ` of sites in `ℤ^d`, with fixed spins `η` outside, is described in
two ways.

* The spins are `true` (plus) and `false` (minus), and a configuration is a function on `Λ`.  The
  weights are those of `FiniteMarkov.pairWeight`, which counts the equal pairs and has a field.
  This is the language of the theorems (`Frame.gibbs`, `Frame.glauber`).
* The spins are `0` (plus) and `1` (minus) in `ZMod 2`, and a configuration is the set `W ⊆ Λ` of
  the sites at which it differs from `η`.  The weight is `exp (-β * n)`, where `n` is the number of
  plaquettes.  This is the language of contours (`Bubbles.prob`, `Bubbles.flipEnergy`).

The file proves that both are the same.

* `spinWeight_eq`: the first weight is a constant times `exp (-b * n)`, where `n` is the number of
  pairs of neighbours with unequal spins and at least one site in `Λ`.
* `gibbs_eq`, `glauber_eq`: so the equilibrium and the dynamics are those of the weight
  `exp (-b * n)`.
* `weightAgrees`: the same with the number of plaquettes.
* `prob_flipped`, `vari_eq`, `flipEnergy_eq`: probabilities, variances and energies agree.
* `spinsAgree`: a weak Poincaré inequality in the language of contours is one for `Frame.gibbs` and
  `Frame.glauber`.
-/

@[expose] public section

set_option autoImplicit false

open Finset FiniteMarkov
open Contours (Site Bond touching mem_touching)
open ColdIsing.Frame (pull outerField spinWeight gibbs glauber)

namespace ColdIsing.Spins

noncomputable section

variable {d : ℕ}

/-! ## 1. Sums over the bonds that touch a set -/

/-- The second site of a bond; the first one is `e.1`. -/
def tip (e : Bond d) : Site d :=
  e.1 + (Pi.single e.2 1 : Site d)

theorem mem_touching_iff {A : Finset (Site d)} {e : Bond d} :
    e ∈ touching A ↔ e.1 ∈ A ∨ tip e ∈ A :=
  mem_touching

theorem sum_touching_left {A : Finset (Site d)} {g : Site d → Fin d → ℝ}
    (hg : ∀ v ∉ A, ∀ i, g v i = 0) :
    ∑ e ∈ touching A, g e.1 e.2 = ∑ v ∈ A, ∑ i, g v i := by
  have h : ∑ e ∈ A ×ˢ (univ : Finset (Fin d)), g e.1 e.2 = ∑ v ∈ A, ∑ i, g v i :=
    sum_product A univ fun e ↦ g e.1 e.2
  rw [← h]
  symm
  refine sum_subset (fun e he ↦ mem_touching_iff.2 (Or.inl (mem_product.1 he).1)) fun e _ he ↦ ?_
  exact hg e.1 (fun h' ↦ he (mem_product.2 ⟨h', mem_univ _⟩)) e.2

theorem sum_touching_right {A : Finset (Site d)} {g : Site d → Fin d → ℝ}
    (hg : ∀ v ∉ A, ∀ i, g v i = 0) :
    ∑ e ∈ touching A, g (tip e) e.2 = ∑ v ∈ A, ∑ i, g v i := by
  have h : ∑ e ∈ A ×ˢ (univ : Finset (Fin d)), g e.1 e.2 = ∑ v ∈ A, ∑ i, g v i :=
    sum_product A univ fun e ↦ g e.1 e.2
  have h' : ∑ e ∈ (touching A).filter (fun e ↦ tip e ∈ A), g (tip e) e.2 =
      ∑ e ∈ touching A, g (tip e) e.2 :=
    sum_filter_of_ne fun e _ he ↦ by
      by_contra h''
      exact he (hg (tip e) h'' e.2)
  rw [← h, ← h']
  refine sum_nbij' (fun e ↦ (tip e, e.2)) (fun e ↦ (e.1 - (Pi.single e.2 1 : Site d), e.2))
    (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e _ ↦ ?_) (fun e _ ↦ ?_) fun _ _ ↦ rfl
  · exact mem_product.2 ⟨(mem_filter.1 he).2, mem_univ _⟩
  · have h1 : tip (e.1 - (Pi.single e.2 1 : Site d), e.2) = e.1 := sub_add_cancel _ _
    have h2 : tip (e.1 - (Pi.single e.2 1 : Site d), e.2) ∈ A := by
      rw [h1]
      exact (mem_product.1 he).1
    exact mem_filter.2 ⟨mem_touching_iff.2 (Or.inr h2), h2⟩
  · exact Prod.ext (add_sub_cancel_right _ _) rfl
  · exact Prod.ext (sub_add_cancel _ _) rfl

theorem single_injective {u : Site d} {i j : Fin d}
    (h : u + (Pi.single i 1 : Site d) = u + (Pi.single j 1 : Site d)) : i = j := by
  by_contra hij
  have h1 := congrFun (add_left_cancel h) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
  exact one_ne_zero h1

/-- A sum over the pairs of sites is a sum over the sites and the directions. -/
theorem sum_pairs (b : ℝ) (Λ : Finset (Site d)) (H : Site d → Site d → ℝ) :
    ∑ p : Λ × Λ, (if ∃ i, (p.2 : Site d) = (p.1 : Site d) + (Pi.single i 1 : Site d) then b
        else 0) * H p.1 p.2 =
      ∑ u ∈ Λ, ∑ i, if u + (Pi.single i 1 : Site d) ∈ Λ then
        b * H u (u + (Pi.single i 1 : Site d)) else 0 := by
  have key : ∀ u : Site d,
      ∑ v ∈ Λ, (if ∃ i, v = u + (Pi.single i 1 : Site d) then b else 0) * H u v =
        ∑ i, if u + (Pi.single i 1 : Site d) ∈ Λ then
          b * H u (u + (Pi.single i 1 : Site d)) else 0 := by
    intro u
    have h1 : ∀ i : Fin d, (if u + (Pi.single i 1 : Site d) ∈ Λ then
        b * H u (u + (Pi.single i 1 : Site d)) else 0) =
          ∑ v ∈ Λ, if v = u + (Pi.single i 1 : Site d) then b * H u v else 0 := fun i ↦
      (sum_ite_eq' Λ (u + (Pi.single i 1 : Site d)) fun v ↦ b * H u v).symm
    rw [sum_congr rfl fun i _ ↦ h1 i, sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases h : ∃ i, v = u + (Pi.single i 1 : Site d)
    · obtain ⟨i, hi⟩ := h
      have h2 : ∑ j : Fin d, (if v = u + (Pi.single j 1 : Site d) then b * H u v else 0) =
          b * H u v := by
        rw [sum_eq_single i, ite_eq_left hi]
        · intro j _ hj
          exact ite_eq_right fun e ↦ hj (single_injective (e.symm.trans hi))
        · intro hni
          exact absurd (mem_univ i) hni
      rw [h2, ite_eq_left ⟨i, hi⟩]
    · rw [ite_eq_right h, zero_mul]
      exact (sum_eq_zero fun i _ ↦ ite_eq_right fun e ↦ h ⟨i, e⟩).symm
  calc ∑ p : Λ × Λ, (if ∃ i, (p.2 : Site d) = (p.1 : Site d) + (Pi.single i 1 : Site d) then b
        else 0) * H p.1 p.2
      = ∑ u : Λ, ∑ v : Λ, (if ∃ i, (v : Site d) = (u : Site d) + (Pi.single i 1 : Site d) then b
          else 0) * H u v := Fintype.sum_prod_type _
    _ = ∑ u : Λ, ∑ i, (if (u : Site d) + (Pi.single i 1 : Site d) ∈ Λ then
          b * H u ((u : Site d) + (Pi.single i 1 : Site d)) else 0) :=
        sum_congr rfl fun u _ ↦ (sum_coe_sort Λ fun v ↦
          (if ∃ i, v = (u : Site d) + (Pi.single i 1 : Site d) then b else 0) * H u v).trans (key u)
    _ = ∑ u ∈ Λ, ∑ i, (if u + (Pi.single i 1 : Site d) ∈ Λ then
          b * H u (u + (Pi.single i 1 : Site d)) else 0) :=
        sum_coe_sort Λ fun u ↦ ∑ i, if u + (Pi.single i 1 : Site d) ∈ Λ then
          b * H u (u + (Pi.single i 1 : Site d)) else 0

/-! ## 2. The spins at all sites, and the number of unequal pairs -/

/-- The spins `σ` in `Λ` and `η` outside. -/
def glue (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (v : Site d) : Bool :=
  if h : v ∈ Λ then σ ⟨v, h⟩ else η v

theorem glue_of_mem {η : Site d → Bool} {Λ : Finset (Site d)} (σ : Λ → Bool) {v : Site d}
    (h : v ∈ Λ) : glue η Λ σ v = σ ⟨v, h⟩ :=
  dite_eq_left h

theorem glue_of_notMem {η : Site d → Bool} {Λ : Finset (Site d)} (σ : Λ → Bool) {v : Site d}
    (h : v ∉ Λ) : glue η Λ σ v = η v :=
  dite_eq_right h

theorem glue_coe {η : Site d → Bool} {Λ : Finset (Site d)} (σ : Λ → Bool) (v : Λ) :
    glue η Λ σ v = σ v :=
  dite_eq_left v.2

theorem glue_update (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) (v : Λ) (c : Bool) :
    glue η Λ (Function.update σ v c) = Function.update (glue η Λ σ) (v : Site d) c := by
  funext u
  by_cases hu : u = v
  · rw [hu, Function.update_self, glue_coe, Function.update_self]
  · rw [Function.update_of_ne hu]
    by_cases h : u ∈ Λ
    · rw [glue_of_mem _ h, glue_of_mem _ h, Function.update_of_ne]
      intro e
      exact hu (congrArg Subtype.val e)
    · rw [glue_of_notMem _ h, glue_of_notMem _ h]

/-- `1` if the spins at the two sites of the bond are unequal, and `0` otherwise. -/
def bad (s : Site d → Bool) (e : Bond d) : ℝ :=
  if s e.1 = s (tip e) then 0 else 1

/-- The number of the bonds touching `A` with unequal spins. -/
def unequal (A : Finset (Site d)) (s : Site d → Bool) : ℝ :=
  ∑ e ∈ touching A, bad s e

/-- The weight of a configuration: `exp (-b * n)`, where `n` is the number of unequal pairs. -/
def coldWeight (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) : ℝ :=
  Real.exp (-b * unequal Λ (glue η Λ σ))

theorem coldWeight_pos (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    0 < coldWeight b η Λ σ :=
  Real.exp_pos _

/-! ## 3. The two weights are proportional -/

/-- The spin at `v` as a number if `v` lies in `Λ`, and `0` otherwise. -/
def plus (Λ : Finset (Site d)) (s : Site d → Bool) (v : Site d) : ℝ :=
  if v ∈ Λ then (if s v then 1 else 0) else 0

/-- A number for each bond that does not depend on the spins in `Λ`. -/
def ground (η : Site d → Bool) (Λ : Finset (Site d)) (e : Bond d) : ℝ :=
  if e.1 ∈ Λ then (if tip e ∈ Λ then 1 else if η (tip e) then 1 else 0)
  else if η e.1 then 1 else 0

/-- An unequal pair, in terms of equal pairs in `Λ` and of the influence from outside. -/
theorem neg_bad_eq {η : Site d → Bool} {Λ : Finset (Site d)} {s : Site d → Bool}
    (hs : ∀ v ∉ Λ, s v = η v) {e : Bond d} (he : e ∈ touching Λ) :
    -bad s e = (if e.1 ∈ Λ ∧ tip e ∈ Λ then (if s e.1 = s (tip e) then 1 else 0) else 0) +
      pull η Λ (tip e) * plus Λ s e.1 + pull η Λ e.1 * plus Λ s (tip e) - ground η Λ e := by
  unfold bad plus pull ground
  by_cases h1 : e.1 ∈ Λ
  · by_cases h2 : tip e ∈ Λ
    · simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left (And.intro h1 h2)]
      cases s e.1 <;> cases s (tip e) <;> norm_num
    · have h3 : ¬(e.1 ∈ Λ ∧ tip e ∈ Λ) := fun h ↦ h2 h.2
      rw [hs _ h2]
      simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]
      cases s e.1 <;> cases η (tip e) <;> norm_num
  · have h2 : tip e ∈ Λ := (mem_touching_iff.1 he).resolve_left h1
    have h3 : ¬(e.1 ∈ Λ ∧ tip e ∈ Λ) := fun h ↦ h1 h.1
    rw [hs _ h1]
    simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]
    cases η e.1 <;> cases s (tip e) <;> norm_num

/-- The equal pairs in `Λ`, as a sum over bonds. -/
theorem sum_equal (b : ℝ) {η : Site d → Bool} {Λ : Finset (Site d)} (σ : Λ → Bool) :
    ∑ p : Λ × Λ, (if ∃ i, (p.2 : Site d) = (p.1 : Site d) + (Pi.single i 1 : Site d) then b
        else 0) * (if σ p.1 = σ p.2 then (1 : ℝ) else 0) =
      ∑ e ∈ touching Λ, b * (if e.1 ∈ Λ ∧ tip e ∈ Λ then
        (if glue η Λ σ e.1 = glue η Λ σ (tip e) then 1 else 0) else 0) := by
  obtain ⟨s, hs⟩ : ∃ s, s = glue η Λ σ := ⟨_, rfl⟩
  have hin : ∀ v : Λ, s v = σ v := by
    intro v
    rw [hs]
    exact glue_coe σ v
  rw [← hs]
  have h2 : ∑ p : Λ × Λ, (if ∃ i, (p.2 : Site d) = (p.1 : Site d) + (Pi.single i 1 : Site d) then b
        else 0) * (if s p.1 = s p.2 then (1 : ℝ) else 0) =
      ∑ u ∈ Λ, ∑ i, if u + (Pi.single i 1 : Site d) ∈ Λ then
        b * (if s u = s (u + (Pi.single i 1 : Site d)) then (1 : ℝ) else 0) else 0 :=
    sum_pairs b Λ fun u v ↦ if s u = s v then (1 : ℝ) else 0
  have hz : ∀ u ∉ Λ, ∀ i : Fin d, b * (if u ∈ Λ ∧ u + (Pi.single i 1 : Site d) ∈ Λ then
      (if s u = s (u + (Pi.single i 1 : Site d)) then (1 : ℝ) else 0) else 0) = 0 := by
    intro u hu i
    rw [ite_eq_right fun h ↦ hu h.1, mul_zero]
  have h3 : ∑ e ∈ touching Λ, b * (if e.1 ∈ Λ ∧ tip e ∈ Λ then
        (if s e.1 = s (tip e) then (1 : ℝ) else 0) else 0) =
      ∑ u ∈ Λ, ∑ i : Fin d, b * (if u ∈ Λ ∧ u + (Pi.single i 1 : Site d) ∈ Λ then
        (if s u = s (u + (Pi.single i 1 : Site d)) then (1 : ℝ) else 0) else 0) :=
    sum_touching_left (g := fun u i ↦ b * (if u ∈ Λ ∧ u + (Pi.single i 1 : Site d) ∈ Λ then
      (if s u = s (u + (Pi.single i 1 : Site d)) then (1 : ℝ) else 0) else 0)) hz
  rw [h3]
  refine Eq.trans ?_ (h2.trans ?_)
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [hin p.1, hin p.2]
  · refine sum_congr rfl fun u hu ↦ sum_congr rfl fun i _ ↦ ?_
    by_cases h : u + (Pi.single i 1 : Site d) ∈ Λ
    · rw [ite_eq_left h, ite_eq_left (And.intro hu h)]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.2, mul_zero]

/-- The field, as a sum over bonds. -/
theorem sum_field (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    ∑ v : Λ, b * outerField η Λ v * spinAt v σ =
      ∑ e ∈ touching Λ, (b * (pull η Λ (tip e) * plus Λ (glue η Λ σ) e.1) +
        b * (pull η Λ e.1 * plus Λ (glue η Λ σ) (tip e))) := by
  obtain ⟨S, hS⟩ : ∃ S, S = plus Λ (glue η Λ σ) := ⟨_, rfl⟩
  have hS0 : ∀ v ∉ Λ, S v = 0 := by
    intro v hv
    rw [hS]
    exact ite_eq_right hv
  have hS1 : ∀ v : Λ, S v = spinAt v σ := by
    intro v
    rw [hS]
    unfold plus spinAt
    rw [ite_eq_left v.2, glue_coe]
  rw [← hS]
  have h5 : ∑ v : Λ, b * outerField η Λ v * spinAt v σ = ∑ v ∈ Λ, b * outerField η Λ v * S v := by
    refine Eq.trans ?_ (sum_coe_sort Λ fun v ↦ b * outerField η Λ v * S v)
    refine sum_congr rfl fun v _ ↦ ?_
    rw [hS1 v]
  have hz6 : ∀ v ∉ Λ, ∀ i : Fin d, b * (pull η Λ (v + (Pi.single i 1 : Site d)) * S v) = 0 := by
    intro v hv i
    rw [hS0 v hv, mul_zero, mul_zero]
  have h6 : ∑ e ∈ touching Λ, b * (pull η Λ (tip e) * S e.1) =
      ∑ v ∈ Λ, ∑ i : Fin d, b * (pull η Λ (v + (Pi.single i 1 : Site d)) * S v) :=
    sum_touching_left (g := fun v i ↦ b * (pull η Λ (v + (Pi.single i 1 : Site d)) * S v)) hz6
  have hz7 : ∀ v ∉ Λ, ∀ i : Fin d, b * (pull η Λ (v - (Pi.single i 1 : Site d)) * S v) = 0 := by
    intro v hv i
    rw [hS0 v hv, mul_zero, mul_zero]
  have h7 : ∑ e ∈ touching Λ, b * (pull η Λ e.1 * S (tip e)) =
      ∑ v ∈ Λ, ∑ i : Fin d, b * (pull η Λ (v - (Pi.single i 1 : Site d)) * S v) := by
    refine Eq.trans ?_ (sum_touching_right
      (g := fun v i ↦ b * (pull η Λ (v - (Pi.single i 1 : Site d)) * S v)) hz7)
    refine sum_congr rfl fun e _ ↦ ?_
    have h8 : tip e - (Pi.single e.2 1 : Site d) = e.1 := add_sub_cancel_right _ _
    change _ = b * (pull η Λ (tip e - (Pi.single e.2 1 : Site d)) * S (tip e))
    rw [h8]
  rw [h5, sum_add_distrib, h6, h7, ← sum_add_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← sum_add_distrib]
  unfold outerField
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun i _ ↦ by ring

/-- **The weight with equal pairs and a field is a constant times `exp (-b * n)`**, where `n` is the
number of unequal pairs. -/
theorem spinWeight_eq (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) :
    spinWeight b η Λ σ =
      Real.exp (b * ∑ e ∈ touching Λ, ground η Λ e) * coldWeight b η Λ σ := by
  have h : spinWeight b η Λ σ = Real.exp
      (∑ p : Λ × Λ, (if ∃ i, (p.2 : Site d) = (p.1 : Site d) + (Pi.single i 1 : Site d) then b
        else 0) * (if σ p.1 = σ p.2 then (1 : ℝ) else 0) +
        ∑ v : Λ, b * outerField η Λ v * spinAt v σ) := rfl
  rw [h, sum_equal b (η := η) σ, sum_field b η Λ σ]
  unfold coldWeight unequal
  rw [← Real.exp_add]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he ↦ ?_
  have h1 := neg_bad_eq (s := glue η Λ σ) (fun v hv ↦ glue_of_notMem σ hv) he
  linear_combination (-b) * h1

theorem normalized_const_mul {Ω : Type*} [Fintype Ω] {w w' : Ω → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ x, w' x = k * w x) : normalized w' = normalized w := by
  funext x
  unfold normalized
  rw [h x, sum_congr rfl fun y _ ↦ h y, ← mul_sum, mul_div_mul_left _ _ hk.ne']

theorem rule_const_mul {V : Type*} [DecidableEq V] {w w' : (V → Bool) → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ σ, w' σ = k * w σ) : rule w' = rule w := by
  funext σ v
  unfold rule
  rw [h, h, ← mul_add, mul_div_mul_left _ _ hk.ne']

/-- The equilibrium is the law with the weight `exp (-b * n)`. -/
theorem gibbs_eq (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    gibbs b η Λ = normalized (coldWeight b η Λ) :=
  normalized_const_mul (Real.exp_pos _) (spinWeight_eq b η Λ)

/-- The dynamics is the heat bath dynamics for the weight `exp (-b * n)`. -/
theorem glauber_eq (b : ℝ) (η : Site d → Bool) (Λ : Finset (Site d)) :
    glauber b η Λ = heatBath (rule (coldWeight b η Λ)) :=
  congrArg heatBath (rule_const_mul (Real.exp_pos _) (spinWeight_eq b η Λ))

/-! ## 4. Configurations as sets of sites -/

/-- Plus is `0` and minus is `1`. -/
def signs (η : Site d → Bool) (x : Site d) : ZMod 2 :=
  if η x then 0 else 1

/-- The sites in `Λ` at which `σ` differs from `η`. -/
def flipped (η : Site d → Bool) (Λ : Finset (Site d)) (σ : Λ → Bool) : Finset (Site d) :=
  Λ.filter fun x ↦ glue η Λ σ x ≠ η x

/-- The configuration that differs from `η` at the sites of `W`. -/
def config (η : Site d → Bool) (Λ W : Finset (Site d)) : Λ → Bool :=
  fun v ↦ if (v : Site d) ∈ W then !η v else η v

variable {η : Site d → Bool} {Λ : Finset (Site d)}

theorem mem_flipped {σ : Λ → Bool} {x : Site d} :
    x ∈ flipped η Λ σ ↔ x ∈ Λ ∧ glue η Λ σ x ≠ η x :=
  mem_filter

theorem flipped_subset (σ : Λ → Bool) : flipped η Λ σ ⊆ Λ :=
  fun _ h ↦ (mem_flipped.1 h).1

theorem config_flipped (σ : Λ → Bool) : config η Λ (flipped η Λ σ) = σ := by
  funext v
  have hv : glue η Λ σ v = σ v := glue_coe σ v
  change (if (v : Site d) ∈ flipped η Λ σ then !η v else η v) = σ v
  by_cases h : (v : Site d) ∈ flipped η Λ σ
  · have h1 := (mem_flipped.1 h).2
    rw [hv] at h1
    rw [ite_eq_left h]
    revert h1
    cases σ v <;> cases η (v : Site d) <;> decide
  · have h1 : ¬σ v ≠ η v := by
      intro h'
      refine h (mem_flipped.2 ⟨v.2, ?_⟩)
      rw [hv]
      exact h'
    rw [ite_eq_right h]
    exact (not_not.1 h1).symm

theorem flipped_config {W : Finset (Site d)} (hW : W ⊆ Λ) :
    flipped η Λ (config η Λ W) = W := by
  ext x
  rw [mem_flipped]
  constructor
  · rintro ⟨hx, h⟩
    by_contra hxW
    refine h ?_
    rw [glue_of_mem _ hx]
    exact ite_eq_right hxW
  · intro hx
    refine ⟨hW hx, ?_⟩
    have h1 : config η Λ W ⟨x, hW hx⟩ = !η x := ite_eq_left hx
    rw [glue_of_mem _ (hW hx), h1]
    cases η x <;> decide

/-- A sum over the sets of sites is a sum over the configurations. -/
theorem sum_subsets (η : Site d → Bool) (Λ : Finset (Site d)) (G : Finset (Site d) → ℝ) :
    ∑ W ∈ Λ.powerset, G W = ∑ σ : Λ → Bool, G (flipped η Λ σ) := by
  symm
  exact sum_nbij' (fun σ ↦ flipped η Λ σ) (fun W ↦ config η Λ W)
    (fun σ _ ↦ mem_powerset.2 (flipped_subset σ)) (fun _ _ ↦ mem_univ _)
    (fun σ _ ↦ config_flipped σ) (fun _ hW ↦ flipped_config (mem_powerset.1 hW)) fun _ _ ↦ rfl

/-- A flip of the spin at `v` adds `v` to the set or removes it. -/
theorem flipped_update (σ : Λ → Bool) (v : Λ) :
    flipped η Λ (Function.update σ v (!σ v)) = symmDiff (flipped η Λ σ) {(v : Site d)} := by
  ext x
  rw [mem_symmDiff, mem_singleton, mem_flipped, mem_flipped, glue_update]
  by_cases hx : x = v
  · rw [hx, Function.update_self, glue_coe]
    constructor
    · rintro ⟨_, h2⟩
      refine Or.inr ⟨rfl, fun h3 ↦ ?_⟩
      have h4 := h3.2
      revert h2 h4
      cases σ v <;> cases η (v : Site d) <;> decide
    · rintro (h1 | h1)
      · exact absurd rfl h1.2
      · refine ⟨v.2, fun h2 ↦ h1.2 ⟨v.2, fun h3 ↦ ?_⟩⟩
        revert h2 h3
        cases σ v <;> cases η (v : Site d) <;> decide
  · rw [Function.update_of_ne hx]
    constructor
    · exact fun h ↦ Or.inl ⟨h, hx⟩
    · rintro (h | h)
      · exact h.1
      · exact absurd h.1 hx

theorem spins_flipped (σ : Λ → Bool) (x : Site d) :
    Contours.spins (signs η) (flipped η Λ σ) x = if glue η Λ σ x then 0 else 1 := by
  change (if η x then (0 : ZMod 2) else 1) + Contours.ind (flipped η Λ σ) x =
    if glue η Λ σ x then 0 else 1
  by_cases hx : x ∈ flipped η Λ σ
  · have h := (mem_flipped.1 hx).2
    rw [Contours.ind_of_mem hx]
    revert h
    cases glue η Λ σ x <;> cases η x <;> decide
  · have h : glue η Λ σ x = η x := by
      by_contra h
      by_cases hΛ : x ∈ Λ
      · exact hx (mem_flipped.2 ⟨hΛ, h⟩)
      · exact h (glue_of_notMem σ hΛ)
    rw [Contours.ind_of_notMem hx, add_zero, h]

/-- The plaquettes are the unequal pairs. -/
theorem bd_ne_zero_iff (σ : Λ → Bool) (e : Bond d) :
    Contours.bd (Contours.spins (signs η) (flipped η Λ σ)) e ≠ 0 ↔
      glue η Λ σ e.1 ≠ glue η Λ σ (tip e) := by
  change Contours.spins (signs η) (flipped η Λ σ) e.1 +
    Contours.spins (signs η) (flipped η Λ σ) (tip e) ≠ 0 ↔ _
  rw [spins_flipped, spins_flipped]
  cases glue η Λ σ e.1 <;> cases glue η Λ σ (tip e) <;> decide

theorem cost_flipped (σ : Λ → Bool) :
    (Contours.cost (signs η) Λ (flipped η Λ σ) : ℝ) = unequal Λ (glue η Λ σ) := by
  unfold Contours.cost unequal
  rw [← sum_boole]
  refine sum_congr rfl fun e _ ↦ ?_
  unfold bad
  by_cases h : glue η Λ σ e.1 = glue η Λ σ (tip e)
  · rw [ite_eq_left h, ite_eq_right fun h' ↦ (bd_ne_zero_iff σ e).1 h' h]
  · rw [ite_eq_right h, ite_eq_left ((bd_ne_zero_iff σ e).2 h)]

theorem image_eq_flipped (σ : Λ → Bool) :
    (univ.filter fun x : Λ ↦ σ x ≠ η x).image Subtype.val = flipped η Λ σ := by
  ext x
  rw [mem_image, mem_flipped]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v.2, ?_⟩
    rw [glue_coe]
    exact (mem_filter.1 hv).2
  · rintro ⟨hx, h⟩
    rw [glue_of_mem _ hx] at h
    exact ⟨⟨x, hx⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩

/-- **The two weights agree**, up to a constant factor. -/
theorem weightAgrees (d : ℕ) : Frame.WeightAgrees d := by
  intro b η Λ
  refine ⟨Real.exp (b * ∑ e ∈ touching Λ, ground η Λ e), Real.exp_pos _, fun σ ↦ ?_⟩
  have h : coldWeight b η Λ σ =
      Real.exp (-b * (Contours.cost (signs η) Λ (flipped η Λ σ) : ℝ)) := by
    rw [cost_flipped]
    rfl
  rw [spinWeight_eq, image_eq_flipped]
  exact congrArg (fun r ↦ Real.exp (b * ∑ e ∈ touching Λ, ground η Λ e) * r) h

/-! ## 5. Probabilities, variances and energies agree -/

theorem gibbs_apply (b : ℝ) (σ : Λ → Bool) :
    gibbs b η Λ σ = coldWeight b η Λ σ / ∑ τ, coldWeight b η Λ τ := by
  rw [gibbs_eq]
  rfl

/-- **The probabilities agree.** -/
theorem prob_flipped (b : ℝ) (σ : Λ → Bool) :
    Bubbles.prob b (signs η) Λ (flipped η Λ σ) = gibbs b η Λ σ := by
  have h : ∀ τ : Λ → Bool, Real.exp (-b * (Contours.cost (signs η) Λ (flipped η Λ τ) : ℝ)) =
      coldWeight b η Λ τ := by
    intro τ
    rw [cost_flipped]
    rfl
  have h' : ∑ W ∈ Λ.powerset, Real.exp (-b * (Contours.cost (signs η) Λ W : ℝ)) =
      ∑ τ, coldWeight b η Λ τ :=
    (sum_subsets η Λ fun W ↦ Real.exp (-b * (Contours.cost (signs η) Λ W : ℝ))).trans
      (sum_congr rfl fun τ _ ↦ h τ)
  unfold Bubbles.prob
  rw [h σ, h', gibbs_apply]

/-- The means agree. -/
theorem avg_eq (b : ℝ) (g : (Λ → Bool) → ℝ) :
    Frame.avg Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ g (config η Λ W)) =
      mean (gibbs b η Λ) g := by
  unfold Frame.avg
  rw [Bubbles.sum_prob, div_one]
  refine (sum_subsets η Λ fun W ↦
    Bubbles.prob b (signs η) Λ W * g (config η Λ W)).trans (sum_congr rfl fun σ _ ↦ ?_)
  rw [prob_flipped, config_flipped]

/-- **The variances agree.** -/
theorem vari_eq (b : ℝ) (f : (Λ → Bool) → ℝ) :
    Frame.vari Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ f (config η Λ W)) =
      variance (gibbs b η Λ) f := by
  have h : Frame.vari Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ f (config η Λ W)) =
      Frame.avg Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ (f (config η Λ W) -
        Frame.avg Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ f (config η Λ W))) ^ 2) := rfl
  rw [h, avg_eq b f]
  exact avg_eq b fun σ ↦ (f σ - mean (gibbs b η Λ) f) ^ 2

/-- The rate at which the spin at `v` flips. -/
theorem rate_eq {V : Type*} [DecidableEq V] {w : (V → Bool) → ℝ} (hw : ∀ σ, 0 < w σ)
    (σ : V → Bool) (v : V) : (if σ v then 1 - rule w σ v else rule w σ v) =
      w (Function.update σ v (!σ v)) / (w σ + w (Function.update σ v (!σ v))) := by
  have h : Function.update σ v (σ v) = σ := Function.update_eq_self v σ
  cases hσ : σ v
  · rw [hσ] at h
    rw [ite_eq_right Bool.false_ne_true]
    change rule w σ v = w (Function.update σ v true) / (w σ + w (Function.update σ v true))
    unfold rule
    rw [h, add_comm (w σ)]
  · rw [hσ] at h
    rw [ite_eq_left rfl]
    change 1 - rule w σ v = w (Function.update σ v false) / (w σ + w (Function.update σ v false))
    have h1 : w σ + w (Function.update σ v false) ≠ 0 := (add_pos (hw _) (hw _)).ne'
    unfold rule
    rw [h, eq_div_iff h1, sub_mul, one_mul, div_mul_cancel₀ _ h1, add_sub_cancel_left]

theorem mix_eq {x y Z : ℝ} (hZ : 0 < Z) :
    x / Z * (y / Z) / (x / Z + y / Z) = x / Z * (y / (x + y)) := by
  rw [← add_div, mul_div_assoc, div_div_div_cancel_right₀ hZ.ne']

/-- **The energies agree.** -/
theorem flipEnergy_eq (b : ℝ) (f : (Λ → Bool) → ℝ) :
    Bubbles.flipEnergy b (signs η) Λ (fun W ↦ f (config η Λ W)) =
      energy (gibbs b η Λ) (glauber b η Λ) f := by
  have hw := coldWeight_pos b η Λ
  have hZ : 0 < ∑ τ, coldWeight b η Λ τ := sum_pos (fun τ _ ↦ hw τ) univ_nonempty
  have hE : energy (gibbs b η Λ) (heatBath (rule (coldWeight b η Λ))) f =
      (∑ σ, ∑ v : Λ, gibbs b η Λ σ * (if σ v then 1 - rule (coldWeight b η Λ) σ v else
        rule (coldWeight b η Λ) σ v) * (f σ - f (Function.update σ v (!σ v))) ^ 2) / 2 :=
    energy_ofMoves _ _ _ f
  rw [glauber_eq, hE]
  unfold Bubbles.flipEnergy
  congr 1
  refine (sum_subsets η Λ fun W ↦ ∑ v ∈ Λ,
    Bubbles.flipTerm b (signs η) Λ (fun W ↦ f (config η Λ W)) W v).trans
      (sum_congr rfl fun σ _ ↦ ?_)
  refine (sum_coe_sort Λ fun v ↦ Bubbles.flipTerm b (signs η) Λ (fun W ↦ f (config η Λ W))
    (flipped η Λ σ) v).symm.trans (sum_congr rfl fun v _ ↦ ?_)
  change Bubbles.prob b (signs η) Λ (flipped η Λ σ) *
      Bubbles.prob b (signs η) Λ (symmDiff (flipped η Λ σ) {(v : Site d)}) /
        (Bubbles.prob b (signs η) Λ (flipped η Λ σ) +
          Bubbles.prob b (signs η) Λ (symmDiff (flipped η Λ σ) {(v : Site d)})) *
      (f (config η Λ (flipped η Λ σ)) -
        f (config η Λ (symmDiff (flipped η Λ σ) {(v : Site d)}))) ^ 2 = _
  rw [← flipped_update, prob_flipped, prob_flipped, config_flipped, config_flipped, rate_eq hw,
    gibbs_apply, gibbs_apply, mix_eq hZ]

/-- **The two languages agree.**  A weak Poincaré inequality for contours is one for the spins
`true` and `false`. -/
theorem spinsAgree (d : ℕ) : Frame.SpinsAgree d := by
  intro b η Λ α δ h f x y hf
  have h1 : Frame.vari Λ.powerset (Bubbles.prob b (signs η) Λ) (fun W ↦ f (config η Λ W)) ≤
      α * Bubbles.flipEnergy b (signs η) Λ (fun W ↦ f (config η Λ W)) + δ * (y - x) ^ 2 :=
    h (fun W ↦ f (config η Λ W)) x y fun W ↦ hf (config η Λ W)
  rw [vari_eq, flipEnergy_eq] at h1
  exact h1

end

end ColdIsing.Spins
