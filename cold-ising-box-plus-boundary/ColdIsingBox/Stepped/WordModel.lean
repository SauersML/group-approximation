/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import ColdIsingBox.Words.TrueStep
public import ColdIsingBox.Stepped.Given
public import ColdIsingBox.Stepped.WordStep

/-!
# P7: a boundary condition with a step, given a word model of the special group

`WordModel` names what is still to be proved about the special group: a map from the words of a
finite set of kinds of defects onto the classes (base and special group), and a density `rho`, such
that the mass of a class is bounded by the weight of the words over it.  Everything else of P7 is
here: `mass_mul_vari_le_of_model` joins the variance given the special group
(`exists_given_vari_le`, through `mass_mul_vari_biUnion`) with the variance over the words
(`Kinds.variance_regular_le`).
-/

@[expose] public section

set_option autoImplicit false

open scoped Classical

namespace ColdIsing.Stepped

open Finset FiniteMarkov
open ColdIsing.Frame (vari)
open ColdIsing.Words
open ColdIsing.Columns (ground)
open ColdIsing.Frame (cylinder Sizes AtScales)
open Contours (Site)
open Walls Walls.Compose
open Bubbles (massOf meanOf flipEnergy coldFrom)

variable {A : Type*} [Fintype A] [DecidableEq A] {ι : Type*}

/-- **The word model of the special group.** -/
structure WordModel (W : Kinds A) (keys : Finset ι) (mass : ι → ℝ) where
  /-- the class of a word -/
  key : List (Bool ⊕ A) → ι
  /-- the density of the words -/
  rho : List (Bool ⊕ A) → ℝ
  /-- the constant of the comparison -/
  b : ℝ
  b_nonneg : 0 ≤ b
  key_mem : ∀ w ∈ W.full, key w ∈ keys
  rho_nonneg : ∀ w ∈ W.full, 0 ≤ rho w
  mass_le : ∀ κ ∈ keys, mass κ ≤
    b * ∑ x : ↥W.full, (if key x.1 = κ then W.wwt x.1 * rho x.1 else 0)

/-- The total weight of the words. -/
noncomputable def WordModel.total {W : Kinds A} {keys : Finset ι} {mass : ι → ℝ}
    (M : WordModel W keys mass) : ℝ :=
  ∑ x : ↥W.full, W.wwt x.1 * M.rho x.1

/-- **From the classes to the words under the true law.** -/
theorem WordModel.mass_mul_vari_le {W : Kinds A} {keys : Finset ι} {mass : ι → ℝ}
    (M : WordModel W keys mass) (good : W.Good) (mass_nonneg : ∀ κ ∈ keys, 0 ≤ mass κ)
    (g : ι → ℝ) (G : List (Bool ⊕ A) → ℝ) (hG : ∀ w ∈ W.full, G w = g (M.key w)) :
    (∑ κ ∈ keys, mass κ) * vari keys mass g ≤
      M.b * (M.total * variance (W.trueLaw M.rho) (fun x ↦ G x.1)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = mean (W.trueLaw M.rho) (fun x ↦ G x.1) := ⟨_, rfl⟩
  have nu0 : ∀ x : ↥W.full, 0 ≤ W.wwt x.1 * M.rho x.1 := fun x ↦
    mul_nonneg (Kinds.wwt_nonneg good x.1) (M.rho_nonneg x.1 x.2)
  have law : ∀ x : ↥W.full, M.total * W.trueLaw M.rho x = W.wwt x.1 * M.rho x.1 := by
    intro x
    have e : W.trueLaw M.rho x = W.wwt x.1 * M.rho x.1 / M.total := rfl
    rw [e]
    by_cases h : M.total = 0
    · have h' := (sum_eq_zero_iff_of_nonneg fun x _ ↦ nu0 x).1 h x (mem_univ _)
      rw [h, zero_mul, h']
    · exact mul_div_cancel₀ _ h
  have words : M.total * variance (W.trueLaw M.rho) (fun x ↦ G x.1) =
      ∑ x : ↥W.full, W.wwt x.1 * M.rho x.1 * (G x.1 - m) ^ 2 := by
    unfold variance
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [← hm, ← mul_assoc, law]
  refine (mass_mul_vari_le_sum keys mass g mass_nonneg m).trans ?_
  rw [words]
  have fib : ∑ x : ↥W.full, W.wwt x.1 * M.rho x.1 * (G x.1 - m) ^ 2 =
      ∑ κ ∈ keys, ∑ x : ↥W.full,
        (if M.key x.1 = κ then W.wwt x.1 * M.rho x.1 else 0) * (g κ - m) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (M.key_mem x.1 x.2), hG x.1 x.2]
  rw [fib, mul_sum]
  refine sum_le_sum fun κ hκ ↦ ?_
  rw [← sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (M.mass_le κ hκ) (sq_nonneg _)

/-- A weighted mean of values in `[lo, hi]` over a nonempty set lies in `[lo, hi]`. -/
theorem avg_between {Ω : Type*} {S : Finset Ω} {μ f : Ω → ℝ} {lo hi : ℝ} (hS : S.Nonempty)
    (hμ : ∀ x, 0 < μ x) (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi) :
    lo ≤ Frame.avg S μ f ∧ Frame.avg S μ f ≤ hi := by
  have h : 0 < ∑ x ∈ S, μ x := sum_pos (fun x _ ↦ hμ x) hS
  unfold Frame.avg
  rw [le_div_iff₀ h, div_le_iff₀ h, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun x _ ↦ ?_
    rw [mul_comm lo]
    exact mul_le_mul_of_nonneg_left (hf x).1 (hμ x).le
  · refine sum_le_sum fun x _ ↦ ?_
    rw [mul_comm hi]
    exact mul_le_mul_of_nonneg_left (hf x).2 (hμ x).le

/-- The mean of `f` in the class of a word, cut to `[lo, hi]`. -/
noncomputable def classMean {Ω : Type*} (S : ι → Finset Ω) (μ f : Ω → ℝ) (lo hi : ℝ)
    (key : List (Bool ⊕ A) → ι) (w : List (Bool ⊕ A)) : ℝ :=
  max lo (min hi (Frame.avg (S (key w)) μ f))

/-- **The two parts of the variance**, with the second one read on the words. -/
theorem mass_mul_vari_le_of_model {Ω : Type*} {W : Kinds A} (good : W.Good) (keys : Finset ι)
    (S : ι → Finset Ω) (μ f : Ω → ℝ) (hdis : Set.PairwiseDisjoint (↑keys) S)
    (hμ : ∀ x, 0 < μ x) (hne : ∀ κ ∈ keys, (S κ).Nonempty)
    (M : WordModel W keys (fun κ ↦ ∑ x ∈ S κ, μ x)) {lo hi E₁ E₂ : ℝ} (hlh : lo ≤ hi)
    (hf : ∀ x, lo ≤ f x ∧ f x ≤ hi)
    (given : ∑ κ ∈ keys, (∑ x ∈ S κ, μ x) * vari (S κ) μ f ≤ E₁)
    (word : variance (W.trueLaw M.rho) (fun x ↦ classMean S μ f lo hi M.key x.1) ≤ E₂) :
    (∑ x ∈ keys.biUnion S, μ x) * vari (keys.biUnion S) μ f ≤ E₁ + M.b * (M.total * E₂) := by
  rw [mass_mul_vari_biUnion keys S μ f hdis hμ]
  refine add_le_add given ?_
  have total0 : 0 ≤ M.total := sum_nonneg fun x _ ↦
    mul_nonneg (Kinds.wwt_nonneg good x.1) (M.rho_nonneg x.1 x.2)
  refine (M.mass_mul_vari_le good (fun κ _ ↦ sum_nonneg fun x _ ↦ (hμ x).le)
    (fun κ ↦ Frame.avg (S κ) μ f) (classMean S μ f lo hi M.key) fun w hw ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left word total0) M.b_nonneg)
  obtain ⟨h₁, h₂⟩ := avg_between (hne _ (M.key_mem w hw)) hμ hf
  unfold classMean
  rw [min_eq_right h₂, max_eq_right h₁]

/-- The bound of `Kinds.variance_regular_le`. -/
noncomputable def wordBound (K : Kinds A) (κ : ℕ) (ρ : List (Bool ⊕ A) → ℝ) (C0 ε : ℝ)
    (g : List (Bool ⊕ A) → ℝ) (lo hi : ℝ) : ℝ :=
  2 * (∑ x : ↥K.full, ∑ y : ↥K.full, K.trueLaw ρ x *
          (if x.1 ∈ K.full.filter K.Regular then K.ker x.1 y.1
            else condLaw (K.trueLaw ρ) K.quietSet y) * (g x.1 - g y.1) ^ 2)
      + 6 * (K.B10 * Real.exp (2 * (C0 + 30 * ε * K.l₁)))
        * (2 * Real.exp (4 * (C0 + 30 * ε * K.l₁)) *
            (2000 * (K.T : ℝ) ^ 8 * 200 ^ K.l *
                K.wordEnergy (fun w ↦ if w ∈ K.full.filter K.Regular then g w else lo)
              + (4 * Real.exp (1 - K.T / 250)
                  + 2 * ((K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000))) * (hi - lo) ^ 2)
          + 2 * (K.B10 * Real.exp (2 * (C0 + 30 * ε * K.l₁)))
            * (36000 * (K.T + 1) *
                Real.exp (C0 + (C0 + 30 * ε * K.l₁) - 3 * K.l₁ / 100)) * (hi - lo) ^ 2)

/-- **The variance over the words**, in the form used by `mass_mul_vari_le_of_model`. -/
theorem variance_le_wordBound {K : Kinds A} (h : K.Good) (sym : K.Symm) (κ : ℕ) {ε C0 : ℝ}
    (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 10000) (εκ : ε * (κ + 66) ≤ 1 / 8) (C00 : 0 ≤ C0)
    (hκ : κ * (K.l + 1) ≤ K.l₁) (hl : 100 * (K.l + 1) ≤ K.l₁) (hT : 8 * K.l₁ ≤ K.T)
    {ρ : List (Bool ⊕ A) → ℝ} (ρ0 : ∀ x ∈ K.full, 0 ≤ ρ x)
    (hup : ∀ u v, u ++ v ∈ K.full → K.Win u → ρ (u ++ v) ≤ Real.exp (C0 + ε * K.cost2 κ u v))
    (hlow : ∀ u v, u ++ v ∈ K.full → K.Win u →
      (K.Regular (u ++ v) ∨ ∃ x ∈ K.full, K.Regular x ∧ K.ker x (u ++ v) ≠ 0) →
      Real.exp (-(C0 + ε * K.cost2 κ u v)) ≤ ρ (u ++ v))
    (h1 : Real.exp (1 - K.T / 250) ≤ 1 / 2)
    (h2 : (K.T + 1) ^ 2 * Real.exp (2 - 5 * K.T / 1000) ≤ 1 / 2)
    (h3 : 100000 * (K.T + 1) * Real.exp (3 * C0 + 90 * ε * K.l₁ - 3 * K.l₁ / 100) ≤ 1)
    (g : List (Bool ⊕ A) → ℝ) (lo hi : ℝ) (hg : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    variance (K.trueLaw ρ) (fun x ↦ g x.1) ≤ wordBound K κ ρ C0 ε g lo hi :=
  Kinds.variance_regular_le h sym κ ε0 ε1 εκ C00 hκ hl hT ρ0 hup hlow h1 h2 h3 g lo hi hg

/-- The bound of `exists_given_vari_le`: the variance given the special group. -/
noncomputable def givenBound (c c' β : ℝ) (L n : ℕ) (N energy range : ℝ) : ℝ :=
  2 * Real.exp 2 * (6 * ((L : ℝ) ^ (c * β)) ^ 5 *
      (6 * N ^ 3 * Real.exp (3 * β * n) * energy +
        2 * N ^ 2 * Real.exp (-(β - coldFrom 3) * n) * range ^ 2)) +
    (L : ℝ) ^ (c' - β / c') * range ^ 2

/-- **P7 given a word model of the special group** (dimension three): the variance under the true
law over the interfaces of the classes is bounded by the flip energy, a small error, and the bound
on the variance over the words. -/
theorem exists_step_vari_le : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ AtScales fun _ β L ↦
    ∀ (g : Cell 2 → ℤ) (Q : Finset (Site 2)) (H : ℕ),
      StepData g Q H → Sizes 2 L H L Q → 32768 * L ^ 3 ≤ H → H ≤ L ^ 6 →
      ∀ keys : Finset ((Cell 2 → Col) × Finset (Cell 2 → Col)),
        (∀ κ ∈ keys, Low g (H / 4) (compose κ.1 κ.2)) →
        (∀ κ ∈ keys, (stepClass g Q H L κ.1 κ.2).Nonempty) →
        ∀ (F : Finset (Site (2 + 1)) → ℝ) (lo hi : ℝ), (∀ W, lo ≤ F W ∧ F W ≤ hi) →
          ∀ n : ℕ, 6 ≤ n →
          ∀ (A : Type) [Fintype A] [DecidableEq A] (W : Kinds A), W.Good →
          ∀ M : WordModel W keys (fun κ ↦ ∑ U ∈ stepClass g Q H L κ.1 κ.2,
              massOf β (ground g) (cylinder Q H H) U),
          ∀ E₂ : ℝ, variance (W.trueLaw M.rho) (fun x ↦
              classMean (fun κ ↦ stepClass g Q H L κ.1 κ.2) (massOf β (ground g) (cylinder Q H H))
                (meanOf β (ground g) (cylinder Q H H) F) lo hi M.key x.1) ≤ E₂ →
          (∑ U ∈ keys.biUnion (fun κ ↦ stepClass g Q H L κ.1 κ.2),
                massOf β (ground g) (cylinder Q H H) U) *
              vari (keys.biUnion fun κ ↦ stepClass g Q H L κ.1 κ.2)
                (massOf β (ground g) (cylinder Q H H))
                (meanOf β (ground g) (cylinder Q H H) F) ≤
            givenBound c c' β L n ((cylinder Q H H).card : ℝ)
                (flipEnergy β (ground g) (cylinder Q H H) F) (hi - lo) +
              M.b * (M.total * E₂) := by
  obtain ⟨c, c', hc, hc', h⟩ := exists_given_vari_le
  refine ⟨c, c', hc, hc', h.mono fun C β L h' g Q H hD hS h₁ h₂ keys hlow hne F lo hi hF n hn
    A _ _ W good M E₂ hword ↦ ?_⟩
  have hdis : Set.PairwiseDisjoint (↑keys)
      (fun κ : (Cell 2 → Col) × Finset (Cell 2 → Col) ↦ stepClass g Q H L κ.1 κ.2) := by
    intro κ _ κ' _ hne'
    refine Finset.disjoint_left.2 fun U hU hU' ↦ hne' ?_
    obtain ⟨-, a₁, a₂, -⟩ := mem_stepClass.1 hU
    obtain ⟨-, b₁, b₂, -⟩ := mem_stepClass.1 hU'
    exact Prod.ext (a₁.symm.trans b₁) (a₂.symm.trans b₂)
  have hlh : lo ≤ hi := (hF ∅).1.trans (hF ∅).2
  unfold givenBound
  convert mass_mul_vari_le_of_model good keys _ _ _ hdis (fun U ↦ Bubbles.massOf_pos U) hne M hlh
    (meanOf_between hF) (h' g Q H hD hS h₁ h₂ keys hlow F lo hi hF n hn) hword

end ColdIsing.Stepped
