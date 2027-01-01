/-
Copyright (c) 2026 Sauers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic

/-!
# Three consequences of ergodicity on pairs

A countable group `Λ` acts on `(Ω, m)` and on a probability space `(B, ν)`, preserving the null
sets, and the action on `Ω × B × B` is ergodic.

* `ae_or_ae_not_pair`, `ae_or_ae_not_single`: a measurable property of points of `Ω × B × B`, or of
  `Ω × B`, that is invariant almost everywhere holds almost everywhere or almost nowhere.
* `near_diagonal`: let `f : Ω × B → Z` be measurable, with values in a space with countable base,
  and let `W` be an open neighbourhood of the diagonal such that `(f (ω, b), f (ω, b')) ∈ W` is an
  invariant property.  Then it holds almost everywhere.  For an invariant metric on `Z` this shows
  that an equivariant `f` depends only on `ω`.
* `false_of_constant`: if there is no equivariant family of probability measures on `C` indexed by
  `Ω`, then an equivariant family indexed by `Ω × B` cannot be independent of the point of `B`.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace QuaternionicCayleyMERigidity.Lib.Taut.Boundary

section General

variable {Λ α : Type*} [Group Λ] [Countable Λ] [MeasurableSpace α] [MulAction Λ α] {P : Measure α}

/-- The zero-one law for properties that are only invariant almost everywhere. -/
theorem ae_or_ae_not (hmeas : ∀ l : Λ, Measurable fun x : α => l • x)
    (herg : ∀ s : Set α, MeasurableSet s → (∀ (l : Λ) (x : α), l • x ∈ s ↔ x ∈ s) →
      P s = 0 ∨ P sᶜ = 0)
    {p : α → Prop} (hp : MeasurableSet {x | p x})
    (hinv : ∀ l : Λ, ∀ᵐ x ∂P, (p (l • x) ↔ p x)) :
    (∀ᵐ x ∂P, p x) ∨ ∀ᵐ x ∂P, ¬ p x := by
  have hall : ∀ᵐ x ∂P, ∀ l : Λ, (p (l • x) ↔ p x) := ae_all_iff.2 hinv
  have hms : MeasurableSet {x : α | ∀ l : Λ, p (l • x)} := by
    have h : {x : α | ∀ l : Λ, p (l • x)} = ⋂ l : Λ, (fun x : α => l • x) ⁻¹' {x | p x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [h]
    exact MeasurableSet.iInter fun l => hmeas l hp
  have hin : ∀ (l : Λ) (x : α),
      l • x ∈ {x : α | ∀ l : Λ, p (l • x)} ↔ x ∈ {x : α | ∀ l : Λ, p (l • x)} := by
    intro l x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h k
      have h1 := h (k * l⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at h1
    · intro h k
      rw [smul_smul]
      exact h (k * l)
  rcases herg _ hms hin with h | h
  · right
    have h' : ∀ᵐ x ∂P, x ∉ {x : α | ∀ l : Λ, p (l • x)} := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [hall, h'] with x hx hx' hpx
    exact hx' fun l => (hx l).2 hpx
  · left
    have h' : ∀ᵐ x ∂P, x ∈ {x : α | ∀ l : Λ, p (l • x)} := mem_ae_iff.2 h
    filter_upwards [h'] with x hx
    have h1 := hx 1
    rwa [one_smul] at h1

end General

variable {Λ Ω B C : Type*} [Group Λ] [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
  [MulAction Λ Ω] [MulAction Λ B]

/-- `Λ` is ergodic on `Ω × B × B` for the diagonal action. -/
def PairErgodic (Λ : Type*) [Group Λ] [MulAction Λ Ω] [MulAction Λ B] (m : Measure Ω)
    (ν : Measure B) : Prop :=
  ∀ s : Set (Ω × B × B), MeasurableSet s →
    (∀ (l : Λ) (ω : Ω) (b b' : B), (l • ω, l • b, l • b') ∈ s ↔ (ω, b, b') ∈ s) →
    m.prod (ν.prod ν) s = 0 ∨ m.prod (ν.prod ν) sᶜ = 0

variable {m : Measure Ω} {ν : Measure B}

section Pairs

variable [Countable Λ] [MeasurableConstSMul Λ Ω] [MeasurableConstSMul Λ B]
  (hmq : ∀ l : Λ, QuasiMeasurePreserving (fun ω : Ω => l • ω) m m)
  (hνq : ∀ l : Λ, QuasiMeasurePreserving (fun b : B => l • b) ν ν)
  (herg : PairErgodic Λ m ν)

include hmq hνq herg in
theorem ae_or_ae_not_pair {p : Ω × B × B → Prop} (hp : MeasurableSet {x | p x})
    (hinv : ∀ l : Λ, ∀ᵐ x ∂m.prod (ν.prod ν), (p (l • x.1, l • x.2.1, l • x.2.2) ↔ p x)) :
    (∀ᵐ x ∂m.prod (ν.prod ν), p x) ∨ ∀ᵐ x ∂m.prod (ν.prod ν), ¬ p x := by
  refine ae_or_ae_not (Λ := Λ) (fun l => ?_) (fun s hs hsinv => ?_) hp hinv
  · have h1 : Measurable fun ω : Ω => l • ω := measurable_const_smul l
    have h2 : Measurable fun b : B => l • b := measurable_const_smul l
    exact (h1.comp measurable_fst).prodMk
      ((h2.comp (measurable_fst.comp measurable_snd)).prodMk
        (h2.comp (measurable_snd.comp measurable_snd)))
  · exact herg s hs fun l ω b b' => hsinv l (ω, b, b')

include hmq hνq herg in
/-- An invariant open condition on pairs of values that holds on the diagonal holds almost
everywhere. -/
theorem near_diagonal {Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [IsProbabilityMeasure ν] (hm : m ≠ 0)
    {f : Ω × B → Z} (hf : Measurable f)
    {W : Set (Z × Z)} (hW : IsOpen W) (hdiag : ∀ᵐ x ∂m.prod ν, (f x, f x) ∈ W)
    (hinv : ∀ l : Λ, ∀ᵐ x ∂m.prod (ν.prod ν),
      ((f (l • x.1, l • x.2.1), f (l • x.1, l • x.2.2)) ∈ W ↔
        (f (x.1, x.2.1), f (x.1, x.2.2)) ∈ W)) :
    ∀ᵐ x ∂m.prod (ν.prod ν), (f (x.1, x.2.1), f (x.1, x.2.2)) ∈ W := by
  have hF : Measurable fun x : Ω × B × B => (f (x.1, x.2.1), f (x.1, x.2.2)) :=
    (hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  rcases ae_or_ae_not_pair hmq hνq herg
    (p := fun x => (f (x.1, x.2.1), f (x.1, x.2.2)) ∈ W) (hF hW.measurableSet) hinv with h | h
  · exact h
  exfalso
  have h1 := Measure.ae_ae_of_ae_prod h
  have h2 := Measure.ae_ae_of_ae_prod hdiag
  haveI : (ae m).NeBot := ae_neBot.2 hm
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  have hfω : Measurable fun b => f (ω, b) := hf.comp measurable_prodMk_left
  have hsm : MeasurableSet {z : Z | (z, z) ∈ W} :=
    (hW.preimage (continuous_id.prodMk continuous_id)).measurableSet
  have hs : ν.map (fun b => f (ω, b)) {z : Z | (z, z) ∈ W} ≠ 0 := by
    intro h0
    rw [Measure.map_apply hfω hsm] at h0
    have h3 : ∀ᵐ b ∂ν, b ∉ (fun b => f (ω, b)) ⁻¹' {z : Z | (z, z) ∈ W} :=
      measure_eq_zero_iff_ae_notMem.1 h0
    obtain ⟨b, hb, hb'⟩ := (hω2.and h3).exists
    exact hb' hb
  obtain ⟨z, hz, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hs
  obtain ⟨U, V, hU, hzU, hV, hzV, hUV⟩ := mem_nhds_prod_iff'.1 (hW.mem_nhds hz)
  have hO : IsOpen (U ∩ V) := hU.inter hV
  have hposU := hpos (U ∩ V) (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨hzU, hzV⟩))
  rw [Measure.map_apply hfω hO.measurableSet] at hposU
  have hnull : (ν.prod ν) (((fun b => f (ω, b)) ⁻¹' (U ∩ V)) ×ˢ
      ((fun b => f (ω, b)) ⁻¹' (U ∩ V))) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hω1)
    rintro ⟨b, b'⟩ ⟨hb, hb'⟩
    exact not_not.2 (hUV ⟨hb.1, hb'.2⟩)
  rw [Measure.prod_prod, mul_self_eq_zero] at hnull
  exact hposU.ne' hnull

end Pairs

variable [IsProbabilityMeasure ν]

section Single

variable [SFinite m]

theorem ae_left {q : Ω × B → Prop} (h : ∀ᵐ x ∂m.prod ν, q x) :
    ∀ᵐ x ∂m.prod (ν.prod ν), q (x.1, x.2.1) :=
  (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id m)
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))).ae h

theorem ae_right {q : Ω × B → Prop} (h : ∀ᵐ x ∂m.prod ν, q x) :
    ∀ᵐ x ∂m.prod (ν.prod ν), q (x.1, x.2.2) :=
  (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id m)
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))).ae h

theorem ae_of_ae_left {q : Ω × B → Prop} (hq : MeasurableSet {x | q x})
    (h : ∀ᵐ x ∂m.prod (ν.prod ν), q (x.1, x.2.1)) : ∀ᵐ x ∂m.prod ν, q x := by
  have hmp : MeasurePreserving (Prod.map (id : Ω → Ω) (Prod.fst : B × B → B))
      (m.prod (ν.prod ν)) (m.prod ν) :=
    (MeasurePreserving.id m).prod measurePreserving_fst
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hq]
  exact h

variable
  (hmq : ∀ l : Λ, QuasiMeasurePreserving (fun ω : Ω => l • ω) m m)
  (hνq : ∀ l : Λ, QuasiMeasurePreserving (fun b : B => l • b) ν ν)

include hmq hνq in
/-- `Λ` preserves the null sets of `Ω × B`. -/
theorem ae_smul_single (l : Λ) {q : Ω × B → Prop} (h : ∀ᵐ x ∂m.prod ν, q x) :
    ∀ᵐ x ∂m.prod ν, q (l • x.1, l • x.2) :=
  (QuasiMeasurePreserving.prodMap (hmq l) (hνq l)).ae h

include hmq hνq in
theorem ae_or_ae_not_single [Countable Λ] [MeasurableConstSMul Λ Ω]
    [MeasurableConstSMul Λ B] (herg : PairErgodic Λ m ν)
    {p : Ω × B → Prop} (hp : MeasurableSet {x | p x})
    (hinv : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, (p (l • x.1, l • x.2) ↔ p x)) :
    (∀ᵐ x ∂m.prod ν, p x) ∨ ∀ᵐ x ∂m.prod ν, ¬ p x := by
  have hF : Measurable fun x : Ω × B × B => (x.1, x.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h := ae_or_ae_not_pair hmq hνq herg (p := fun x => p (x.1, x.2.1)) (hF hp)
    fun l => ae_left (hinv l)
  rcases h with h | h
  · exact Or.inl (ae_of_ae_left hp h)
  · exact Or.inr (ae_of_ae_left (q := fun x => ¬ p x) hp.compl h)

end Single

/-- The mean over `ν` of a family of measures indexed by `Ω × B`. -/
noncomputable def fibreMean (ν : Measure B) [IsProbabilityMeasure ν] (q : Kernel (Ω × B) C) :
    Kernel Ω C where
  toFun ω := ν.bind fun b => q (ω, b)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : (fun ω => (ν.bind fun b => q (ω, b)) s) = fun ω => ∫⁻ b, q (ω, b) s ∂ν := by
      funext ω
      exact Measure.bind_apply hs (q.measurable.comp measurable_prodMk_left).aemeasurable
    rw [h]
    exact (q.measurable_coe hs).lintegral_prod_right'

theorem fibreMean_apply (q : Kernel (Ω × B) C) (ω : Ω) {s : Set C} (hs : MeasurableSet s) :
    fibreMean ν q ω s = ∫⁻ b, q (ω, b) s ∂ν :=
  Measure.bind_apply hs (q.measurable.comp measurable_prodMk_left).aemeasurable

instance (q : Kernel (Ω × B) C) [IsMarkovKernel q] : IsMarkovKernel (fibreMean ν q) :=
  ⟨fun ω => ⟨by rw [fibreMean_apply q ω MeasurableSet.univ]; simp⟩⟩

theorem fibreMean_eq {q : Kernel (Ω × B) C} {ω : Ω} {μ : Measure C}
    (h : ∀ᵐ b ∂ν, q (ω, b) = μ) : fibreMean ν q ω = μ := by
  refine Measure.ext fun s hs => ?_
  rw [fibreMean_apply q ω hs,
    lintegral_congr_ae (g := fun _ => μ s) (h.mono fun b hb => by simp only [hb])]
  simp

variable [MulAction Λ C]

/-- There is no family of probability measures on `C` indexed by `Ω` that is equivariant almost
everywhere. -/
def NoFamily (Λ C : Type*) [Group Λ] [MulAction Λ Ω] [MeasurableSpace C] [MulAction Λ C]
    (m : Measure Ω) : Prop :=
  ∀ τ : Kernel Ω C, IsMarkovKernel τ → ¬ ∀ l : Λ, ∀ᵐ ω ∂m, τ (l • ω) = (τ ω).map (l • ·)

/-- An equivariant family indexed by `Ω × B` depends on the point of `B`. -/
theorem false_of_constant
    (hmq : ∀ l : Λ, QuasiMeasurePreserving (fun ω : Ω => l • ω) m m)
    (hνq : ∀ l : Λ, QuasiMeasurePreserving (fun b : B => l • b) ν ν)
    (hno : NoFamily Λ C m) (q : Kernel (Ω × B) C) [IsMarkovKernel q]
    (heq : ∀ l : Λ, ∀ᵐ x ∂m.prod ν, q (l • x.1, l • x.2) = (q x).map (l • ·))
    (hconst : ∀ᵐ x ∂m.prod (ν.prod ν), q (x.1, x.2.1) = q (x.1, x.2.2)) : False := by
  have hgood : ∀ᵐ ω ∂m, ∃ μ : Measure C, ∀ᵐ b ∂ν, q (ω, b) = μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hconst] with ω hω
    obtain ⟨b, hb⟩ := (Measure.ae_ae_of_ae_prod hω).exists
    exact ⟨q (ω, b), hb.mono fun b' hb' => hb'.symm⟩
  refine hno (fibreMean ν q) inferInstance fun l => ?_
  filter_upwards [hgood, (hmq l).ae hgood, Measure.ae_ae_of_ae_prod (heq l)] with ω h4 h5 h6
  obtain ⟨μ, hμ⟩ := h4
  obtain ⟨μ', hμ'⟩ := h5
  rw [fibreMean_eq hμ, fibreMean_eq hμ']
  obtain ⟨b, hb1, hb2, hb3⟩ := (hμ.and (((hνq l).ae hμ').and h6)).exists
  exact hb2.symm.trans (hb3.trans (by rw [hb1]))

end QuaternionicCayleyMERigidity.Lib.Taut.Boundary
