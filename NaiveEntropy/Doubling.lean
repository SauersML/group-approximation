/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `GroupApproximation/NaiveEntropy/Doubling.lean` in the repository
SauersML/group-approximation (commit 59ef215f2).
-/
module

public import NaiveEntropy.FixedPart
public import NaiveEntropy.Translate
import Mathlib.Tactic.Linarith

/-!
# One doubling is enough

`exists_ent_lt`: if almost all stabilizers are infinite, then for every labelling `P` with finitely many labels and
every `h > 0` some nonempty finite set `E` has entropy less than `h |E|`.

Suppose not.  Consider the finite sets `E` that have entropy at most `(h / 4) |E|` on `finPart Γ X`
(`exists_ent_finPart_le`: there are such sets).  Among them take a large one whose quotient entropy by size is
almost as small as possible, and move it by a right translation so that `E` and `E g` are disjoint for finitely
many elements `g` with infinitely many conjugates.  Where `g` fixes every point, `E g` tells nothing new.  So if
`E` had much entropy there, `E ∪ E g` would have a smaller quotient than possible.  Hence `E` has little entropy
on the fixed points of each of these `g`, and little on the rest, which is a contradiction.
-/

@[expose] public section

set_option autoImplicit false

namespace NaiveEntropy

open MeasureTheory Filter Topology

variable {Γ X α : Type*} [Group Γ] [Countable Γ] [DecidableEq Γ] [MulAction Γ X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq Γ] in
/-- Finitely many elements with infinitely many conjugates fix almost all points outside `finPart Γ X`. -/
theorem exists_cover {η : ℝ} (hη : 0 < η) :
    ∃ G₀ : Finset Γ, (∀ g ∈ G₀, ¬(conjugatesOf g).Finite) ∧
      ∃ R : Set X, MeasurableSet R ∧ μ.real R < η ∧
        ∀ x, x ∈ finPart Γ X ∨ x ∈ R ∨ ∃ g ∈ G₀, g • x = x := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset Γ → Set X,
      A = fun K => ⋂ g ∈ K, {x : X | g • x = x → (conjugatesOf g).Finite} := ⟨_, rfl⟩
  have hmem : ∀ K x, x ∈ A K ↔ ∀ g ∈ K, g • x = x → (conjugatesOf g).Finite := fun K x => by
    rw [hA]
    exact Set.mem_iInter₂
  have hAm : ∀ K, MeasurableSet (A K) := fun K => by
    rw [hA]
    exact Finset.measurableSet_biInter K fun g _ => measurableSet_fix_imp g _
  obtain ⟨K, hK⟩ := exists_measureReal_lt μ (A := fun K => A K \ finPart Γ X)
    (fun K => (hAm K).diff measurableSet_finPart)
    (fun K K' hK x hx => ⟨(hmem K x).2 fun g hg => (hmem K' x).1 hx.1 g ((show K ⊆ K' from hK) hg), hx.2⟩)
    (by
      have h : (⋂ K : Finset Γ, A K \ finPart Γ X) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
        have h1 : ∀ K : Finset Γ, x ∈ A K \ finPart Γ X := fun K => Set.mem_iInter.1 hx K
        exact (h1 ∅).2 fun g hg => (hmem {g} x).1 (h1 {g}).1 g (Finset.mem_singleton_self g) hg
      show μ (⋂ K : Finset Γ, A K \ finPart Γ X) = 0
      rw [h, measure_empty]) hη
  refine ⟨K.filter fun g => ¬(conjugatesOf g).Finite, fun g hg => (Finset.mem_filter.1 hg).2, A K \ finPart Γ X,
    (hAm K).diff measurableSet_finPart, hK, fun x => ?_⟩
  by_cases h1 : x ∈ finPart Γ X
  · exact Or.inl h1
  · by_cases h2 : x ∈ A K
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · refine Or.inr (Or.inr ?_)
      by_contra h3
      refine h2 ((hmem K x).2 fun g hg hgx => ?_)
      by_contra h4
      exact h3 ⟨g, Finset.mem_filter.2 ⟨hg, h4⟩, hgx⟩

omit [Countable Γ] [StandardBorelSpace X] in
/-- A right translate has at most the same entropy, on `finPart Γ X` and on the whole space. -/
theorem ent_translate_le [SMulInvariantMeasure Γ X μ] {P : X → α} (hP : Measurable P) (E : Finset Γ) (s : Γ) :
    ent μ (finPart Γ X) (code P (E.image fun e => e * s)) ≤ ent μ (finPart Γ X) (code P E) ∧
      ent μ Set.univ (code P (E.image fun e => e * s)) ≤ ent μ Set.univ (code P E) :=
  ⟨ent_code_translate μ hP E s (smul_mem_finPart_iff s),
    ent_code_translate μ hP E s fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩

omit [Countable Γ] [StandardBorelSpace X] in
/-- Disjoint translates: a set can be made as large as we like without increasing its entropy per element. -/
theorem exists_large [SMulInvariantMeasure Γ X μ] [Infinite Γ] {P : X → α} (hP : Measurable P) {a b : ℝ}
    {E₀ : Finset Γ} (hE₀ : E₀.Nonempty) (ha : ent μ (finPart Γ X) (code P E₀) ≤ a * (E₀.card : ℝ))
    (hb : ent μ Set.univ (code P E₀) ≤ b * (E₀.card : ℝ)) (N : ℕ) :
    ∃ E : Finset Γ, E.Nonempty ∧ N ≤ E.card ∧ ent μ (finPart Γ X) (code P E) ≤ a * (E.card : ℝ) ∧
      ent μ Set.univ (code P E) ≤ b * (E.card : ℝ) := by
  induction N with
  | zero => exact ⟨E₀, hE₀, Nat.zero_le _, ha, hb⟩
  | succ N ih =>
    obtain ⟨E, hE, hN, h1, h2⟩ := ih
    obtain ⟨t, ht⟩ := exists_translate_disjoint E E
    have hc : (E ∪ E.image fun e => e * t).card = E.card + E.card := by
      rw [Finset.card_union_eq_card_add_card.2 ht, Finset.card_image_of_injective _ (mul_left_injective t)]
    have hpos := Finset.card_pos.2 hE
    have h3 := ent_translate_le μ hP E t
    have h4 := ent_code_union μ hP E (E.image fun e => e * t) (finPart Γ X)
    have h5 := ent_code_union μ hP E (E.image fun e => e * t) Set.univ
    refine ⟨E ∪ E.image fun e => e * t, hE.mono Finset.subset_union_left, by omega, ?_, ?_⟩
    · rw [hc]
      push_cast
      linarith [h3.1]
    · rw [hc]
      push_cast
      linarith [h3.2]

omit [Countable Γ] [StandardBorelSpace X] in
/-- **One doubling.** On the set `B` of the points that `g` fixes, the entropy of `E` is at most twice the entropy
of `E` minus the entropy of `E ∪ E g`, up to one bit. -/
theorem ent_fix_le [SMulInvariantMeasure Γ X μ] {P : X → α} (hP : Measurable P) (E : Finset Γ) (g : Γ)
    (hB : MeasurableSet {x : X | g • x = x}) :
    ent μ {x : X | g • x = x} (code P E) + ent μ Set.univ (code P (E ∪ E.image fun e => e * g))
      ≤ 2 * ent μ Set.univ (code P E) + Real.log 2 := by
  obtain ⟨B, hBdef⟩ : ∃ B : Set X, B = {x : X | g • x = x} := ⟨_, rfl⟩
  rw [← hBdef] at hB ⊢
  have hfix : ∀ x ∈ B, g • x = x := fun x hx => by
    rw [hBdef] at hx
    exact hx
  have hU : B ∪ Bᶜ = Set.univ := Set.union_compl_self B
  have hd : Disjoint B Bᶜ := disjoint_compl_right
  have h1 := ent_union_le μ hd hB.compl (measurable_code hP (E ∪ E.image fun e => e * g))
  have h2 := ent_union_ge μ hd hB.compl (code P E)
  have h3 := ent_union_ge μ hd hB.compl (code P (E.image fun e => e * g))
  rw [hU] at h1 h2 h3
  have h4 := ent_code_union_translate μ hP E g hfix
  have h5 := ent_code_le_translate μ hP E g hfix
  have h6 := ent_code_union μ hP E (E.image fun e => e * g) Bᶜ
  have h7 := (ent_translate_le μ hP E g).2
  linarith

/-- The arithmetic at the end: `n` is large and `τ` is small. -/
theorem doubling_arith {h n k τ b : ℝ} (hh : 0 < h) (hτ0 : 0 < τ) (hτ : τ * (16 * (k + 1)) = h)
    (hn : 8 * (k + 1) * b ≤ n * h)
    (hsum : h * n ≤ h / 4 * n + h / 4 * n + k * (2 * τ * n + b) + (k + 2) * b) (hn0 : 0 < n) : False := by
  have h3 : τ * (16 * (k + 1)) * n = h * n := by rw [hτ]
  have h4 : 0 < τ * n := mul_pos hτ0 hn0
  have h5 : 0 < h * n := mul_pos hh hn0
  linarith

/-- **Finitely many labels.** If almost all stabilizers are infinite, some nonempty finite set has as little entropy
per element as we like. -/
theorem exists_ent_lt [SMulInvariantMeasure Γ X μ] {P : X → α} (hP : Measurable P)
    (hinf : ∀ᵐ x ∂μ, ¬(MulAction.stabilizer Γ x : Set Γ).Finite) {h : ℝ} (hh : 0 < h) :
    ∃ E : Finset Γ, E.Nonempty ∧ ent μ Set.univ (code P E) < h * (E.card : ℝ) := by
  classical
  by_contra hcon
  have hlow : ∀ E : Finset Γ, E.Nonempty → h * (E.card : ℝ) ≤ ent μ Set.univ (code P E) := fun E hE =>
    not_lt.1 fun h1 => hcon ⟨E, hE, h1⟩
  have : Infinite Γ := by
    obtain ⟨x, hx⟩ := hinf.exists
    exact Set.infinite_univ_iff.1 (Set.Infinite.mono (Set.subset_univ _) hx)
  obtain ⟨lp, hlp⟩ : ∃ lp, lp = Real.log (Fintype.card α : ℝ) := ⟨_, rfl⟩
  have hlp0 : 0 ≤ lp := by
    rw [hlp]
    exact Real.log_natCast_nonneg _
  obtain ⟨η, hη⟩ : ∃ η, η = h / (4 * (lp + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos hh (by linarith)
  have hηlp : η * lp ≤ h / 4 := by
    have h1 : η * (4 * (lp + 1)) = h := by
      rw [hη]
      exact div_mul_cancel₀ h (by linarith : (0 : ℝ) < 4 * (lp + 1)).ne'
    linarith
  obtain ⟨G₀, hG₀, R, hRm, hR, hcov⟩ := exists_cover (Γ := Γ) μ hη0
  -- the number of elements in `G₀` does not depend on the sets below
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (G₀.card : ℝ) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by
    rw [hk]
    exact Nat.cast_nonneg _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = h / (16 * (k + 1)) := ⟨_, rfl⟩
  have hk1 : (0 : ℝ) < 16 * (k + 1) := by linarith
  have hτ1 : τ * (16 * (k + 1)) = h := by
    rw [hτ]
    exact div_mul_cancel₀ h hk1.ne'
  have hτ0 : 0 < τ := by
    rw [hτ]
    exact div_pos hh hk1
  -- the sets with little entropy on `finPart Γ X`, and the best quotient among them
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {r | ∃ E : Finset Γ, E.Nonempty ∧
      ent μ (finPart Γ X) (code P E) ≤ h / 4 * (E.card : ℝ) ∧
      ent μ Set.univ (code P E) = r * (E.card : ℝ)} := ⟨_, rfl⟩
  have hmem : ∀ E : Finset Γ, E.Nonempty → ent μ (finPart Γ X) (code P E) ≤ h / 4 * (E.card : ℝ) →
      ent μ Set.univ (code P E) / (E.card : ℝ) ∈ S := fun E hE h1 => by
    have h2 : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hE
    rw [hS]
    exact ⟨E, hE, h1, (div_mul_cancel₀ _ h2.ne').symm⟩
  obtain ⟨F, hF, hFY⟩ := exists_ent_finPart_le μ hP hinf (by linarith : (0 : ℝ) < h / 4)
  have hbdd : BddBelow S := ⟨0, fun r hr => by
    rw [hS] at hr
    obtain ⟨E, hE, _, h1⟩ := hr
    have h2 : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hE
    by_contra h3
    have h4 := mul_neg_of_neg_of_pos (not_le.1 h3) h2
    have h5 := ent_nonneg μ Set.univ (code P E)
    linarith⟩
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt ⟨_, hmem F hF hFY⟩ (by linarith : sInf S < sInf S + τ)
  rw [hS] at hr
  obtain ⟨E₀, hE₀, hE₀Y, hE₀r⟩ := hr
  -- a large set with an almost optimal quotient, moved away from its translates
  obtain ⟨N, hN⟩ := exists_nat_ge (8 * (k + 1) * Real.log 2 / h)
  rw [div_le_iff₀ hh] at hN
  obtain ⟨E₁, hE₁, hNE, hE₁Y, hE₁r⟩ := exists_large μ hP hE₀ hE₀Y hE₀r.le N
  obtain ⟨s, hs⟩ := exists_translate_apart E₁ G₀ hG₀
  obtain ⟨E, hEdef⟩ : ∃ E, E = E₁.image fun e => e * s := ⟨_, rfl⟩
  have hcard : E.card = E₁.card := by
    rw [hEdef]
    exact Finset.card_image_of_injective _ (mul_left_injective s)
  have hmove := ent_translate_le μ hP E₁ s
  rw [← hEdef] at hs hmove
  rw [← hcard] at hE₁Y hE₁r hNE
  have hE : E.Nonempty := by
    rw [hEdef]
    exact hE₁.image _
  have hEY := hmove.1.trans hE₁Y
  have hEr := hmove.2.trans hE₁r
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (E.card : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact_mod_cast Finset.card_pos.2 hE
  have hNn : (N : ℝ) ≤ n := by
    rw [hn]
    exact_mod_cast hNE
  have hlowE := hlow E hE
  rw [← hn] at hEY hEr hlowE
  have hrn : r * n < (sInf S + τ) * n := mul_lt_mul_of_pos_right hrlt hn0
  -- little entropy on the fixed points of each `g` in `G₀`
  have hfix : ∀ g ∈ G₀, ent μ {x : X | g • x = x} (code P E) ≤ 2 * τ * n + Real.log 2 := by
    intro g hg
    have h1 := ent_fix_le μ hP E g (measurableSet_fix g)
    have hc : ((E ∪ E.image fun e => e * g).card : ℝ) = n + n := by
      rw [Finset.card_union_eq_card_add_card.2 (hs g hg),
        Finset.card_image_of_injective _ (mul_left_injective g), hn]
      exact Nat.cast_add _ _
    have hne : (E ∪ E.image fun e => e * g).Nonempty := hE.mono Finset.subset_union_left
    have h2 := ent_code_union μ hP E (E.image fun e => e * g) (finPart Γ X)
    have h3 := (ent_translate_le μ hP E g).1
    have h4 := csInf_le hbdd (hmem _ hne (by
      rw [hc]
      linarith))
    rw [hc, le_div_iff₀ (by linarith : (0 : ℝ) < n + n)] at h4
    linarith
  -- the whole space
  have hU : (Set.univ : Set X) ⊆ (finPart Γ X ∪ R) ∪ ⋃ g ∈ G₀, {x : X | g • x = x} := fun x _ => by
    rcases hcov x with h1 | h1 | ⟨g, hg, h1⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨g, hg, h1⟩)
  have hEm := measurable_code hP E
  have hYm : MeasurableSet (finPart Γ X) := measurableSet_finPart
  have h1 := ent_mono μ hU MeasurableSet.univ (code P E)
  have h2 := ent_union_le' μ (hYm.union hRm)
    (Finset.measurableSet_biUnion G₀ fun g _ => measurableSet_fix (X := X) g) hEm
  have h3 := ent_union_le' μ hYm hRm hEm
  have h4 := ent_biUnion_le μ G₀ (fun g => measurableSet_fix (X := X) g) hEm
  have h5 := Finset.sum_le_sum hfix
  rw [Finset.sum_const, nsmul_eq_mul, ← hk] at h5
  rw [← hk] at h4
  have h6 : ent μ R (code P E) ≤ h / 4 * n := by
    have h7 := ent_code_le μ hP E R
    rw [← hlp, ← hn] at h7
    have h8 := mul_le_mul_of_nonneg_right hR.le (mul_nonneg hn0.le hlp0)
    have h9 := mul_le_mul_of_nonneg_right hηlp hn0.le
    linarith
  refine doubling_arith hh hτ0 hτ1 (hN.trans (mul_le_mul_of_nonneg_right hNn hh.le)) ?_ hn0
  linarith

end NaiveEntropy
