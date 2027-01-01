/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuaternionicCayleyMERigidity.Taut.Boundary.Atoms
public import QuaternionicCayleyMERigidity.Taut.Boundary.Ergodic
public import QuaternionicCayleyMERigidity.Taut.Boundary.Pairs
public import QuaternionicCayleyMERigidity.Taut.Boundary.Statement

/-!
# The boundary map, for one group

One countable group `Λ` acts on `(Ω, m)`, on the probability space `(B, ν)` and on `C`, it is
ergodic on `Ω × B × B`, and there is no equivariant family of probability measures on `C` indexed
by `Ω`.  Let `p` be an equivariant family indexed by `Ω × B`.

* `false_of_light`: not almost all `p x` have all atoms of mass less than `1/2`.  Otherwise the
  centre of `p (ω, b)` is a point of a metric space on which `Λ` acts by isometries, so it depends
  only on `ω`.
* `false_of_two`: there is no equivariant family of two-point sets.  The cross-ratio of the sets at
  `(ω, b)` and `(ω, b')` is less than every `ε`, so the two sets meet.  So they are equal, or one
  point is common to almost all of them; in both cases something depends only on `ω`.
* `exists_boundaryMap_oneGroup`: so `p x` has exactly one atom of mass at least `1/2`, and this
  atom is the map.  Its fibres are null, as otherwise it would depend only on `ω`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

variable {Λ Ω B C : Type*} [Group Λ] [MeasurableSpace C] [MulAction Λ C]

section Singletons

variable [TopologicalSpace C] [PolishSpace C] [BorelSpace C] [MeasurableConstSMul Λ C]

theorem map_smul_singleton (l : Λ) (μ : Measure C) (c : C) :
    μ.map (l • ·) {c} = μ {l⁻¹ • c} := by
  rw [Measure.map_apply (measurable_const_smul l) (measurableSet_singleton c)]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact smul_eq_iff_eq_inv_smul l

theorem map_smul_mem_lightAtoms (l : Λ) {μ : Measure C} (h : μ ∈ LightAtoms C) :
    μ.map (l • ·) ∈ LightAtoms C := by
  haveI := h.1
  refine ⟨inferInstance, fun c => ?_⟩
  rw [map_smul_singleton]
  exact h.2 _

theorem map_smul_mem_lightAtoms_iff (l : Λ) {μ : Measure C} :
    μ.map (l • ·) ∈ LightAtoms C ↔ μ ∈ LightAtoms C := by
  refine ⟨fun h => ?_, map_smul_mem_lightAtoms l⟩
  have h1 := map_smul_mem_lightAtoms l⁻¹ h
  rw [Measure.map_map (measurable_const_smul l⁻¹) (measurable_const_smul l)] at h1
  have h2 : ((fun c : C => l⁻¹ • c) ∘ fun c : C => l • c) = id := by
    funext c
    exact inv_smul_smul l c
  rwa [h2, Measure.map_id] at h1

end Singletons

variable [Countable Λ] [MeasurableSpace Ω] [MeasurableSpace B] [MulAction Λ Ω] [MulAction Λ B]
  [MeasurableConstSMul Λ Ω] [MeasurableConstSMul Λ B]
  {m : Measure Ω} [SFinite m] {ν : Measure B} [IsProbabilityMeasure ν]
  (hmq : ∀ l : Λ, QuasiMeasurePreserving (fun ω : Ω => l • ω) m m)
  (hνq : ∀ l : Λ, QuasiMeasurePreserving (fun b : B => l • b) ν ν)
  (herg : PairErgodic Λ m ν) (hm : m ≠ 0) (hno : NoFamily Λ C m)

include hmq hνq herg hm hno in
/-- An equivariant map to a metric space with an isometric action and equivariant measures on `C`
does not exist. -/
theorem false_of_metric {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction Λ H] [IsIsometricSMul Λ H]
    (vis : Kernel H C) [IsMarkovKernel vis]
    (hvis : ∀ (l : Λ) (z : H), vis (l • z) = (vis z).map (l • ·))
    {f : Ω × B → H} (hf : Measurable f)
    (hfeq : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, f (l • x.1, l • x.2) = l • f x) : False := by
  have hnear : ∀ n : ℕ, ∀ᵐ x ∂m.prod (ν.prod ν),
      dist (f (x.1, x.2.1)) (f (x.1, x.2.2)) < 1 / (n + 1 : ℝ) := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    refine near_diagonal hmq hνq herg hm hf
      (W := {z : H × H | dist z.1 z.2 < 1 / (n + 1 : ℝ)})
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const)
      (ae_of_all _ fun x => ?_) fun l => ?_
    · simpa only [Set.mem_ofPred_eq, dist_self] using hn
    · filter_upwards [ae_left (hfeq l), ae_right (hfeq l)] with x h1 h2
      simp only [h1, h2, dist_smul]
  refine false_of_constant hmq hνq hno (vis.comap f hf) (fun l => ?_) ?_
  · filter_upwards [hfeq l] with x hx
    rw [Kernel.comap_apply, Kernel.comap_apply, hx, hvis]
  · filter_upwards [ae_all_iff.2 hnear] with x hx
    have h0 : dist (f (x.1, x.2.1)) (f (x.1, x.2.2)) = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
      exact absurd (hx n) (not_lt.2 hn.le)
    rw [Kernel.comap_apply, Kernel.comap_apply, dist_eq_zero.1 h0]

include hmq hνq herg hm hno in
/-- The measures of an equivariant family have an atom of mass at least `1/2`. -/
theorem false_of_light {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction Λ H] [IsIsometricSMul Λ H]
    (hcen : HasCentre Λ C H) (p : Kernel (Ω × B) C)
    (hp : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, p (l • x.1, l • x.2) = (p x).map (l • ·))
    (hmeas : MeasurableSet {x | p x ∈ LightAtoms C})
    (hlight : ∀ᵐ x ∂m.prod ν, p x ∈ LightAtoms C) : False := by
  classical
  obtain ⟨cen, vis, hvm, hcm, hceq, hvis⟩ := hcen
  haveI := hvm
  haveI : (ae m).NeBot := ae_neBot.2 hm
  obtain ⟨ω, hω⟩ := (Measure.ae_ae_of_ae_prod hlight).exists
  obtain ⟨b, -⟩ := hω.exists
  let z₀ : H := cen (p (ω, b))
  have hf : Measurable fun x => if p x ∈ LightAtoms C then cen (p x) else z₀ := by
    refine measurable_of_restrict_of_restrict_compl hmeas ?_ ?_
    · have h1 : Measurable fun x : {x | p x ∈ LightAtoms C} =>
          (⟨p x, x.2⟩ : LightAtoms C) :=
        (p.measurable.comp measurable_subtypeVal).subtype_mk
      have h2 : ({x | p x ∈ LightAtoms C}.domRestrict
          fun x => if p x ∈ LightAtoms C then cen (p x) else z₀) =
          (fun μ : LightAtoms C => cen μ) ∘
            fun x : {x | p x ∈ LightAtoms C} => (⟨p x, x.2⟩ : LightAtoms C) := by
        funext x
        exact ite_eq_left x.2
      rw [h2]
      exact hcm.comp h1
    · have h2 : ({x | p x ∈ LightAtoms C}ᶜ.domRestrict
          fun x => if p x ∈ LightAtoms C then cen (p x) else z₀) = fun _ => z₀ := by
        funext x
        exact ite_eq_right x.2
      rw [h2]
      exact measurable_const
  refine false_of_metric hmq hνq herg hm hno vis hvis hf fun l => ?_
  filter_upwards [hp l, hlight, ae_smul_single hmq hνq l hlight] with x h1 h2 h3
  rw [ite_eq_left h3, ite_eq_left h2, h1]
  exact hceq l _ h2

variable [TopologicalSpace C] [PolishSpace C] [BorelSpace C] [MeasurableConstSMul Λ C]

include hmq hνq herg hm hno in
/-- There is no equivariant family of sets of two points. -/
theorem false_of_two (hκ : HasGauge Λ C) {w : Ω × B → C × C} (hw : Measurable w)
    (hne : ∀ᵐ x ∂m.prod ν, (w x).1 ≠ (w x).2)
    (hweq : ∀ l : Λ, ∀ᵐ x ∂m.prod ν,
      SamePair (w (l • x.1, l • x.2)) (l • (w x).1, l • (w x).2)) : False := by
  classical
  obtain ⟨κ, hκc, hκ0, hκd, hκl⟩ := hκ
  haveI : Nonempty C := by
    haveI : (ae m).NeBot := ae_neBot.2 hm
    obtain ⟨ω, hω⟩ := (Measure.ae_ae_of_ae_prod hne).exists
    obtain ⟨b, -⟩ := hω.exists
    exact ⟨(w (ω, b)).1⟩
  -- the cross-ratio is less than every positive number
  have hnear : ∀ n : ℕ, ∀ᵐ x ∂m.prod (ν.prod ν),
      crossNum κ (w (x.1, x.2.1)) (w (x.1, x.2.2)) <
        1 / (n + 1 : ℝ) * (crossDen κ (w (x.1, x.2.1)) * crossDen κ (w (x.1, x.2.2))) := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hc : ∀ {a b : (C × C) × (C × C) → C}, Continuous a → Continuous b →
        Continuous fun z => κ (a z) (b z) := fun ha hb => hκc.comp (ha.prodMk hb)
    have h11 : Continuous fun z : (C × C) × (C × C) => z.1.1 := continuous_fst.comp continuous_fst
    have h12 : Continuous fun z : (C × C) × (C × C) => z.1.2 := continuous_snd.comp continuous_fst
    have h21 : Continuous fun z : (C × C) × (C × C) => z.2.1 := continuous_fst.comp continuous_snd
    have h22 : Continuous fun z : (C × C) × (C × C) => z.2.2 := continuous_snd.comp continuous_snd
    refine near_diagonal hmq hνq herg hm hw
      (W := {z : (C × C) × (C × C) | crossNum κ z.1 z.2 <
        1 / (n + 1 : ℝ) * (crossDen κ z.1 * crossDen κ z.2)})
      (isOpen_lt (((hc h11 h21).mul (hc h11 h22)).mul ((hc h12 h21).mul (hc h12 h22)))
        (continuous_const.mul (((hc h11 h12).mul (hc h12 h11)).mul
          ((hc h21 h22).mul (hc h22 h21))))) ?_ fun l => ?_
    · filter_upwards [hne] with x hx
      have h1 : 0 < κ (w x).1 (w x).2 :=
        lt_of_le_of_ne (hκ0 _ _) fun h => hx ((hκd _ _).1 h.symm)
      have h2 : 0 < κ (w x).2 (w x).1 :=
        lt_of_le_of_ne (hκ0 _ _) fun h => hx ((hκd _ _).1 h.symm).symm
      have h3 : κ (w x).1 (w x).1 = 0 := (hκd _ _).2 rfl
      simp only [crossNum, crossDen, h3, zero_mul]
      positivity
    · obtain ⟨j, hj, hjκ⟩ := hκl l
      filter_upwards [ae_left (hweq l), ae_right (hweq l)] with x h1 h2
      exact cross_lt_iff l hj hjκ _ h1 h2
  have hmeet : ∀ᵐ x ∂m.prod (ν.prod ν), Meet (w (x.1, x.2.1)) (w (x.1, x.2.2)) := by
    filter_upwards [ae_all_iff.2 hnear] with x hx
    exact meet_of_cross_lt hκ0 hκd hx
  -- the two pairs are equal almost always or almost never
  have hw1 : Measurable fun x : Ω × B × B => w (x.1, x.2.1) :=
    hw.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hw2 : Measurable fun x : Ω × B × B => w (x.1, x.2.2) :=
    hw.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hms : MeasurableSet {x : Ω × B × B | SamePair (w (x.1, x.2.1)) (w (x.1, x.2.2))} :=
    ((measurableSet_eq_fun hw1.fst hw2.fst).inter (measurableSet_eq_fun hw1.snd hw2.snd)).union
      ((measurableSet_eq_fun hw1.fst hw2.snd).inter (measurableSet_eq_fun hw1.snd hw2.fst))
  rcases ae_or_ae_not_pair hmq hνq herg
    (p := fun x => SamePair (w (x.1, x.2.1)) (w (x.1, x.2.2))) hms (fun l => by
      filter_upwards [ae_left (hweq l), ae_right (hweq l)] with x h1 h2
      exact (samePair_congr h1 h2).trans (samePair_smul l _ _)) with h | h
  · -- the pair depends only on `ω`
    refine false_of_constant hmq hνq hno (pairKernel w hw) (fun l => ?_) ?_
    · filter_upwards [hweq l] with x hx
      exact pairKernel_map hw (measurable_const_smul l) hx
    · exact h.mono fun x hx => pairKernel_congr hw hx
  -- one point is common to almost all pairs over `ω`
  have hboth := Measure.ae_ae_of_ae_prod (hmeet.and h)
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_candidates (fibreMean ν (pairKernel w hw))
  have hU : MeasurableSet {ω | ν (Prod.mk ω ⁻¹'
      {x : Ω × B | ¬ (u x.1 = (w x).1 ∨ u x.1 = (w x).2)}) = 0} := by
    refine measurable_measure_prodMk_left (ν := ν) ?_ (measurableSet_singleton 0)
    exact ((measurableSet_eq_fun (hu.comp measurable_fst) hw.fst).union
      (measurableSet_eq_fun (hu.comp measurable_fst) hw.snd)).compl
  let z : Ω → C := fun ω => if ν (Prod.mk ω ⁻¹'
      {x : Ω × B | ¬ (u x.1 = (w x).1 ∨ u x.1 = (w x).2)}) = 0 then u ω else v ω
  have hz : Measurable z := Measurable.ite hU hu hv
  have hzmem : ∀ᵐ ω ∂m, ∀ᵐ b ∂ν, z ω = (w (ω, b)).1 ∨ z ω = (w (ω, b)).2 := by
    filter_upwards [hboth] with ω hω
    by_cases hc : ν (Prod.mk ω ⁻¹'
        {x : Ω × B | ¬ (u x.1 = (w x).1 ∨ u x.1 = (w x).2)}) = 0
    · have h1 : z ω = u ω := ite_eq_left hc
      rw [h1]
      exact ae_iff.2 hc
    · have h1 : z ω = v ω := ite_eq_right hc
      rw [h1]
      obtain ⟨c, hcw⟩ := exists_common_point (w := fun b => w (ω, b)) hω
      have h2 : 2⁻¹ ≤ fibreMean ν (pairKernel w hw) ω {c} := by
        rw [fibreMean_apply _ _ (measurableSet_singleton c)]
        calc (2⁻¹ : ℝ≥0∞) = ∫⁻ _, 2⁻¹ ∂ν := by simp
          _ ≤ ∫⁻ b, pairKernel w hw (ω, b) {c} ∂ν :=
            lintegral_mono_ae (hcw.mono fun b hb => half_le_pairKernel w hw hb)
      rcases huv ω c h2 with h3 | h3
      · exfalso
        rw [h3] at hcw
        exact hc (ae_iff.1 hcw)
      · rw [← h3]
        exact hcw
  refine hno (Kernel.deterministic z hz) inferInstance fun l => ?_
  filter_upwards [hboth, hzmem, (hmq l).ae hzmem, Measure.ae_ae_of_ae_prod (hweq l)]
    with ω h1 h2 h3 h4
  have h5 : l⁻¹ • z (l • ω) = z ω := by
    refine common_point_unique (w := fun b => w (ω, b)) (h1.mono fun x hx => hx.2) ?_ h2
    filter_upwards [(hνq l).ae h3, h4] with b h6 h7
    have h8 := (h7.mem_iff _).1 h6
    simpa only [eq_inv_smul_iff, inv_smul_eq_iff] using h8
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
    Measure.map_dirac' (measurable_const_smul l), ← h5, smul_inv_smul]

include hmq hνq herg hm hno in
/-- **The boundary map, for one group.** -/
theorem exists_boundaryMap_oneGroup {H : Type*} [MetricSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] [MulAction Λ H] [IsIsometricSMul Λ H]
    (p : Kernel (Ω × B) C) [IsMarkovKernel p]
    (hp : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, p (l • x.1, l • x.2) = (p x).map (l • ·))
    (hcen : HasCentre Λ C H) (hκ : HasGauge Λ C) :
    ∃ Φ : Ω × B → C, Measurable Φ ∧
      (∀ l : Λ, ∀ᵐ x ∂m.prod ν, Φ (l • x.1, l • x.2) = l • Φ x) ∧
      ∀ᵐ ω ∂m, ∀ c, ν {b | Φ (ω, b) = c} = 0 := by
  classical
  haveI : (ae m).NeBot := ae_neBot.2 hm
  haveI : Nonempty Ω := by
    obtain ⟨ω, -⟩ := (ae_of_all m fun _ : Ω => trivial).exists
    exact ⟨ω⟩
  haveI : Nonempty B := nonempty_of_isProbabilityMeasure ν
  haveI : Nonempty C :=
    nonempty_of_isProbabilityMeasure (p (Classical.arbitrary Ω, Classical.arbitrary B))
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_candidates p
  -- the large atoms move with the group
  have hatom : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, ∀ c,
      (2⁻¹ ≤ p (l • x.1, l • x.2) {l • c} ↔ 2⁻¹ ≤ p x {c}) := by
    intro l
    filter_upwards [hp l] with x hx c
    rw [hx, map_smul_singleton, inv_smul_smul]
  have hPu : MeasurableSet {x | 2⁻¹ ≤ p x {u x}} :=
    measurableSet_le measurable_const (measurable_mass p hu)
  have hPv : MeasurableSet {x | 2⁻¹ ≤ p x {v x}} :=
    measurableSet_le measurable_const (measurable_mass p hv)
  have hlight : ∀ x, p x ∈ LightAtoms C ↔ ¬ (2⁻¹ ≤ p x {u x} ∨ 2⁻¹ ≤ p x {v x}) := by
    intro x
    constructor
    · rintro h (h1 | h1)
      · exact absurd (h.2 _) (not_lt.2 h1)
      · exact absurd (h.2 _) (not_lt.2 h1)
    · refine fun h => ⟨inferInstance, fun c => not_le.1 fun hc => h ?_⟩
      rcases huv x c hc with h1 | h1
      · exact Or.inl (h1 ▸ hc)
      · exact Or.inr (h1 ▸ hc)
  have hLm : MeasurableSet {x | p x ∈ LightAtoms C} := by
    simp only [hlight]
    exact (hPu.union hPv).compl
  -- step 1: there are large atoms
  have hheavy : ∀ᵐ x ∂m.prod ν, 2⁻¹ ≤ p x {u x} ∨ 2⁻¹ ≤ p x {v x} := by
    rcases ae_or_ae_not_single hmq hνq herg (p := fun x => p x ∈ LightAtoms C) hLm
      (fun l => (hp l).mono fun x hx => by rw [hx, map_smul_mem_lightAtoms_iff]) with h | h
    · exact (false_of_light hmq hνq herg hm hno hcen p hp hLm h).elim
    · exact h.mono fun x hx => not_not.1 fun h1 => hx ((hlight x).2 h1)
  -- step 2: there is only one
  have hTm : MeasurableSet {x | (2⁻¹ ≤ p x {u x} ∧ 2⁻¹ ≤ p x {v x}) ∧ ¬ u x = v x} :=
    (hPu.inter hPv).inter (measurableSet_eq_fun hu hv).compl
  have htwo : ∀ x, ((2⁻¹ ≤ p x {u x} ∧ 2⁻¹ ≤ p x {v x}) ∧ ¬ u x = v x) ↔
      ∃ c c', c ≠ c' ∧ 2⁻¹ ≤ p x {c} ∧ 2⁻¹ ≤ p x {c'} := by
    intro x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨u x, v x, h3, h1, h2⟩
    · rintro ⟨c, c', hcc, h1, h2⟩
      rcases huv x c h1 with h3 | h3 <;> rcases huv x c' h2 with h4 | h4
      · exact absurd (h3.trans h4.symm) hcc
      · exact ⟨⟨h3 ▸ h1, h4 ▸ h2⟩, fun h => hcc (h3.trans (h.trans h4.symm))⟩
      · exact ⟨⟨h4 ▸ h2, h3 ▸ h1⟩, fun h => hcc (h3.trans (h.symm.trans h4.symm))⟩
      · exact absurd (h3.trans h4.symm) hcc
  have hone : ∀ᵐ x ∂m.prod ν, ∀ c c', 2⁻¹ ≤ p x {c} → 2⁻¹ ≤ p x {c'} → c = c' := by
    rcases ae_or_ae_not_single hmq hνq herg
      (p := fun x => (2⁻¹ ≤ p x {u x} ∧ 2⁻¹ ≤ p x {v x}) ∧ ¬ u x = v x) hTm (fun l => by
        filter_upwards [hatom l] with x hx
        rw [htwo, htwo]
        constructor
        · rintro ⟨c, c', hcc, h1, h2⟩
          refine ⟨l⁻¹ • c, l⁻¹ • c', fun h => hcc (smul_left_cancel _ h), ?_, ?_⟩
          · rw [← hx, smul_inv_smul]
            exact h1
          · rw [← hx, smul_inv_smul]
            exact h2
        · rintro ⟨c, c', hcc, h1, h2⟩
          exact ⟨l • c, l • c', fun h => hcc (smul_left_cancel _ h), (hx c).2 h1, (hx c').2 h2⟩)
      with h | h
    · refine (false_of_two hmq hνq herg hm hno hκ (w := fun x => (u x, v x)) (hu.prodMk hv)
        (h.mono fun x hx => hx.2) fun l => ?_).elim
      filter_upwards [hatom l, h, ae_smul_single hmq hνq l h] with x h1 h2 h3
      have h4 := huv _ _ ((h1 (u x)).2 h2.1.1)
      have h5 := huv _ _ ((h1 (v x)).2 h2.1.2)
      have h6 : l • u x ≠ l • v x := fun h => h2.2 (smul_left_cancel _ h)
      simp only [SamePair]
      grind
    · filter_upwards [h] with x hx c c' h1 h2
      by_contra hcc
      exact hx ((htwo x).2 ⟨c, c', hcc, h1, h2⟩)
  -- the map
  let Φ : Ω × B → C := fun x => if 2⁻¹ ≤ p x {u x} then u x else v x
  have hΦ : Measurable Φ := Measurable.ite hPu hu hv
  have hΦa : ∀ᵐ x ∂m.prod ν, 2⁻¹ ≤ p x {Φ x} := by
    filter_upwards [hheavy] with x hx
    by_cases h : 2⁻¹ ≤ p x {u x}
    · have h1 : Φ x = u x := ite_eq_left h
      rw [h1]
      exact h
    · have h1 : Φ x = v x := ite_eq_right h
      rw [h1]
      exact hx.resolve_left h
  have hΦeq : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, Φ (l • x.1, l • x.2) = l • Φ x := by
    intro l
    filter_upwards [hatom l, hΦa, ae_smul_single hmq hνq l hΦa, ae_smul_single hmq hνq l hone]
      with x h1 h2 h3 h4
    exact h4 _ _ h3 ((h1 _).2 h2)
  refine ⟨Φ, hΦ, hΦeq, ?_⟩
  -- step 3: the fibres are null
  have hΦ1 : Measurable fun x : Ω × B × B => Φ (x.1, x.2.1) :=
    hΦ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hΦ2 : Measurable fun x : Ω × B × B => Φ (x.1, x.2.2) :=
    hΦ.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  rcases ae_or_ae_not_pair hmq hνq herg (p := fun x => Φ (x.1, x.2.1) = Φ (x.1, x.2.2))
    (measurableSet_eq_fun hΦ1 hΦ2) (fun l => by
      filter_upwards [ae_left (hΦeq l), ae_right (hΦeq l)] with x h1 h2
      rw [h1, h2, smul_left_cancel_iff]) with h | h
  · refine (false_of_constant hmq hνq hno (Kernel.deterministic Φ hΦ) (fun l => ?_) ?_).elim
    · filter_upwards [hΦeq l] with x hx
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
        Measure.map_dirac' (measurable_const_smul l), hx]
    · filter_upwards [h] with x hx
      rw [Kernel.deterministic_apply, Kernel.deterministic_apply, hx]
  · filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω c
    have h4 : (ν.prod ν) ({b | Φ (ω, b) = c} ×ˢ {b | Φ (ω, b) = c}) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hω)
      rintro ⟨b, b'⟩ ⟨hb, hb'⟩
      have h5 : Φ (ω, b) = c := hb
      have h6 : Φ (ω, b') = c := hb'
      exact not_not.2 (h5.trans h6.symm)
    rwa [Measure.prod_prod, mul_self_eq_zero] at h4

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
