/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HyperbolicLatticeCouplings.Kazhdan.KazhdanFiniteGeneration
public import HyperbolicLatticeCouplings.Taut.Integrable.Decay
public import HyperbolicLatticeCouplings.Taut.Integrable.Gap
public import Mathlib.GroupTheory.Finiteness

/-!
# Cocycles of groups with property (T) into hyperbolic groups are integrable

`integrability_of_nearlyFixed` proves `IntegrabilityStatement` from `NearlyFixedStatement`: every
measurable cocycle of a group with property (T), over an ergodic probability measure preserving
action and with values in a hyperbolic group, is cohomologous to one whose word length is in
`L ^ p`, for an exponent `p > 1` that depends on the group with property (T) only.

First the equation of the cocycle is made to hold everywhere (`exists_strict`). Then
`exists_section` gives a section with a displacement in `L ^ p`, and this bounds the cocycle in the
new coordinates on the generators, hence everywhere.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open HyperbolicLatticeCouplings.Lib.WordMetric HyperbolicLatticeCouplings.Lib.Hyperbolic

namespace HyperbolicLatticeCouplings.Lib.Taut.Integrable

universe u v w

theorem exists_generatingSet {G : Type*} [Group G] (hG : Group.FG G) :
    ∃ S : Finset G, IsSymmetricGeneratingSet (S : Set G) := by
  classical
  obtain ⟨A, hA, hfin⟩ := Group.fg_iff.1 hG
  refine ⟨hfin.toFinset ∪ hfin.toFinset.image fun g => g⁻¹, fun g hg => ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hg ⊢
    rcases hg with h | ⟨k, h, rfl⟩
    · exact Or.inr ⟨g, h, rfl⟩
    · rw [inv_inv]
      exact Or.inl h
  · rw [← top_le_iff, ← hA]
    refine Subgroup.closure_mono fun g hg => ?_
    rw [Finset.mem_coe, Finset.mem_union]
    exact Or.inl (hfin.mem_toFinset.2 hg)

section Strict

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]

/-- The points over whose orbits the equation of the cocycle holds. -/
def goodSet (c : G → X → H) : Set X :=
  {x | ∀ h g k : G, c (g * k) (h • x) = c g (k • h • x) * c k (h • x)}

omit [MeasurableSpace X] in
theorem smul_mem_goodSet {c : G → X → H} {x : X} (hx : x ∈ goodSet c) (g : G) :
    g • x ∈ goodSet c := fun h a b => by
  have h1 := hx (h * g) a b
  rw [mul_smul] at h1
  exact h1

omit [MeasurableSpace X] in
theorem smul_mem_goodSet_iff {c : G → X → H} {x : X} (g : G) :
    g • x ∈ goodSet c ↔ x ∈ goodSet c := by
  refine ⟨fun h => ?_, fun h => smul_mem_goodSet h g⟩
  have h1 := smul_mem_goodSet h g⁻¹
  rwa [inv_smul_smul] at h1

variable [MeasurableConstSMul G X] [Countable G] [Countable H] {μ : Measure X}
  [SMulInvariantMeasure G X μ]

omit [SMulInvariantMeasure G X μ] in
theorem measurableSet_goodSet {c : G → X → H} (hc : IsCocycle μ c) :
    MeasurableSet (goodSet c) := by
  have hl : ∀ g, HasLevels (c g) := hc.measurableSet_eq
  have h1 : goodSet c = ⋂ h : G, ⋂ g : G, ⋂ k : G, {x | c (g * k) (h • x) =
      c g (k • h • x) * c k (h • x)} := by
    ext x
    simp only [goodSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h1]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun g =>
    MeasurableSet.iInter fun k => ?_
  have hh : Measurable fun x : X => h • x := measurable_const_smul h
  have hk : Measurable fun x : X => k • h • x := (measurable_const_smul k).comp hh
  have h2 : HasLevels fun x => c g (k • h • x) * c k (h • x) :=
    ((hl g).comp hk).map₂ ((hl k).comp hh) fun a b => a * b
  exact (((hl (g * k)).comp hh).prodMk h2).preimage {p | p.1 = p.2}

omit [Countable H] in
theorem ae_mem_goodSet {c : G → X → H} (hc : IsCocycle μ c) : ∀ᵐ x ∂μ, x ∈ goodSet c := by
  refine ae_all_iff.2 fun h => ae_all_iff.2 fun g => ae_all_iff.2 fun k => ?_
  exact (measurePreserving_smul h μ).quasiMeasurePreserving.ae (hc.map_mul g k)

/-- A cocycle agrees almost everywhere with one whose equation holds everywhere. -/
theorem exists_strict {c : G → X → H} (hc : IsCocycle μ c) :
    ∃ c' : G → X → H, IsStrict c' ∧ (∀ g, HasLevels (c' g)) ∧ ∀ᵐ x ∂μ, ∀ g, c' g x = c g x := by
  classical
  refine ⟨fun g x => if x ∈ goodSet c then c g x else 1, fun g k x => ?_, fun g => ?_, ?_⟩
  · by_cases hx : x ∈ goodSet c
    · have h1 := hx 1 g k
      rw [one_smul] at h1
      simp only [ite_eq_left hx, ite_eq_left (smul_mem_goodSet hx k)]
      exact h1
    · have h1 : k • x ∉ goodSet c := fun h => hx ((smul_mem_goodSet_iff k).1 h)
      simp only [ite_eq_right hx, ite_eq_right h1, mul_one]
  · have h1 : HasLevels fun _ : X => (1 : H) := fun h => MeasurableSet.const _
    exact HasLevels.ite (hc.measurableSet_eq g) h1 (measurableSet_goodSet hc)
  · filter_upwards [ae_mem_goodSet hc] with x hx g
    exact ite_eq_left hx

end Strict

theorem add_rpow_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hap := Real.rpow_nonneg ha p
  have hbp := Real.rpow_nonneg hb p
  have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * b ^ p := Real.mul_rpow (by norm_num) hb
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp
      _ = 2 ^ p * a ^ p := Real.mul_rpow (by norm_num) ha
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h2

section Generators

variable {G X H : Type*} [Group G] [MulAction G X] [Group H] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable H] {μ : Measure X} [IsProbabilityMeasure μ]
  [SMulInvariantMeasure G X μ] {S : Finset G} {T : Set H} {c : G → X → H} {z : X → H} {p : ℝ}

omit [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] in
theorem measurable_change (hsys : IsSystem S T c) (hz : HasLevels z) (p : ℝ) (g : G) :
    Measurable fun x => (wordDist T (z (g • x)) (c g x * z x) : ℝ) ^ p := by
  have h1 : HasLevels fun x => c g x * z x := (hsys.levels g).map₂ hz fun a b => a * b
  exact (hz.comp (measurable_const_smul g)).measurable₂ h1 fun a b => (wordDist T a b : ℝ) ^ p

omit [IsProbabilityMeasure μ] in
/-- If the displacement is in `L ^ p`, then every element of the group changes the section by a
function in `L ^ p`. -/
theorem integrable_change (hsys : IsSystem S T c) (hz : HasLevels z) (hp : 0 < p)
    (hi : Integrable (fun x => (disp S T c z x : ℝ) ^ p) μ) (g : G) :
    Integrable (fun x => (wordDist T (z (g • x)) (c g x * z x) : ℝ) ^ p) μ := by
  have hT := hsys.gen'
  have key : ∀ l : List G, (∀ s ∈ l, s ∈ (S : Set G)) →
      Integrable (fun x => (wordDist T (z (l.prod • x)) (c l.prod x * z x) : ℝ) ^ p) μ := by
    intro l
    induction l with
    | nil =>
      intro _
      have h1 : (fun x => (wordDist T (z ((List.nil : List G).prod • x))
          (c (List.nil : List G).prod x * z x) : ℝ) ^ p) = fun _ => 0 := by
        funext x
        rw [List.prod_nil, one_smul, hsys.strict.one, one_mul, wordDist_self, Nat.cast_zero,
          Real.zero_rpow hp.ne']
      rw [h1]
      exact integrable_zero X ℝ μ
    | cons s l ih =>
      intro hl
      have hs : s ∈ S := Finset.mem_coe.1 (hl s List.mem_cons_self)
      have h1 := ih fun k hk => hl k (List.mem_cons_of_mem s hk)
      have h2 : Integrable (fun x => (disp S T c z (l.prod • x) : ℝ) ^ p) μ :=
        (measurePreserving_smul l.prod μ).integrable_comp_of_integrable hi
      refine ((h2.add h1).const_mul (2 ^ p)).mono'
        (measurable_change hsys hz p _).aestronglyMeasurable (ae_of_all μ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) p)]
      have h3 : wordDist T (z ((s :: l).prod • x)) (c (s :: l).prod x * z x) ≤
          disp S T c z (l.prod • x) + wordDist T (z (l.prod • x)) (c l.prod x * z x) := by
        rw [List.prod_cons, mul_smul, hsys.strict, mul_assoc]
        refine (wordDist_triangle hT _ (c s (l.prod • x) * z (l.prod • x)) _).trans ?_
        rw [wordDist_left_invariant]
        exact add_le_add (le_disp z hs _) le_rfl
      have h4 : (wordDist T (z ((s :: l).prod • x)) (c (s :: l).prod x * z x) : ℝ) ≤
          disp S T c z (l.prod • x) + wordDist T (z (l.prod • x)) (c l.prod x * z x) := by
        exact_mod_cast h3
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h4 hp.le).trans
        (add_rpow_le_two_rpow_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp.le)
  obtain ⟨l, hl⟩ := exists_isWord hsys.gen g
  have h1 := key l hl.letters
  rw [hl.prod_eq] at h1
  exact h1

end Generators

/-- **Integrability.** -/
theorem integrability_of_nearlyFixed (hnear : NearlyFixedStatement.{u, v, w}) :
    IntegrabilityStatement.{u, v, w} := by
  intro G _ hG
  obtain ⟨S, hS⟩ := exists_generatingSet (KazhdanFiniteGeneration.fg_of_hasKazhdanPropertyT G hG)
  obtain ⟨r, hr, hr'⟩ := hnear G S hS hG
  obtain ⟨K, hK, hgap⟩ := exists_gap.{u, w} hG hS
  refine ⟨1 + (r - 1) / 3, by linarith, ?_⟩
  intro H _ T δ hT hδ X _ _ _ μ _ _ c hc
  have : Countable G := countable_of_generatingSet hS
  have : Countable H := countable_of_generatingSet hT
  obtain ⟨c', hc1, hc2, hc3⟩ := exists_strict hc
  have hsys : IsSystem S (T : Set H) c' := ⟨hc1, hc2, hS, hT⟩
  have hn : IsNearlyFixed μ S (T : Set H) c' r := hr' H T δ hT hδ X μ c' hc2 hc1
  obtain ⟨z, hz, hzi⟩ := exists_section hsys hδ hK (hgap X μ) hn (p := 1 + (r - 1) / 3)
    (p' := 1 + 2 * (r - 1) / 3) (by linarith) (by linarith) (by linarith)
  refine ⟨fun x => (z x)⁻¹, hz.map fun a => a⁻¹, fun g => ?_⟩
  refine (integrable_change hsys hz (by linarith) hzi g).congr ?_
  filter_upwards [hc3] with x hx
  rw [hx g, wordDist, inv_inv, mul_assoc]

end HyperbolicLatticeCouplings.Lib.Taut.Integrable
