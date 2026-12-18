/-
The last theorem follows the end of a file of OpenAI.
Source: OpenAI, https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676,
file OrbitCancellation.lean in lean/OAI/Dynamics/MultipleMixing, written for Lean and
Mathlib 4.34.1. Apache License 2.0, see the file LICENSE.
Changed here: time is a family of maps indexed by a group; the block is at rest for an open
subgroup of times, and no entropy is used.
-/
module

public import MixingOfAllOrders.Continuity
public import MixingOfAllOrders.MultipleMixing.OrbitCancellation
public import MixingOfAllOrders.MixingFunctions

/-!
# A small time does not move a block; a block at rest has no correlation

Over almost every point of the parameter space there are countably many orthogonal lines, each
spanned by a function of modulus 1, sorted into finite blocks. Time permutes the blocks.

*A small time does not move a block.* Take one line of the block over each point, as one function
`χ`. If the time `g` moves the block, then `χ ∘ g` is made of lines of another block, so it is
orthogonal to `χ`, and `∫ ‖χ ∘ g - χ‖ ≥ ∫ ‖χ‖²`. For small `g` this contradicts continuity.

*A block at rest has no correlation.* The times that leave the block where it is form an open
subgroup, and it contains times far away. Along these the correlation of the block with the system
tends to zero by mixing, and it doesn't change, because time preserves the measure.
-/

@[expose] public section

namespace OAI.Rokhlin

noncomputable section

namespace HilbertCode

open MeasureTheory ProbabilityTheory
attribute [local instance] instMeasurableSpaceCircle_circleLp instBorelSpaceCircle_circleLp

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]

lemma measurable_circleRep_coe :
    Measurable (fun p : HilbertCode κ × Y => (circleRep p.1 p.2 : ℂ)) :=
  measurable_subtypeVal.comp measurable_circleRep

lemma measurable_circleRep_line (q : HilbertCode κ) :
    Measurable (fun y : Y => (circleRep q y : ℂ)) :=
  measurable_subtypeVal.comp (measurable_circleRep_fixed q)

/-- The transported line, seen from the old point, is the old line up to a factor. -/
lemma circleRep_transport (F : U → U) (E : Y ≃ᵐ Y) (q : HilbertCode κ) (hq : q.IsUnimodular)
    (hE : MeasurePreserving E (κ q.base) (κ (F q.base))) :
    ∃ c : ℂ, ∀ᵐ y ∂κ q.base,
      (circleRep (transport F E q) (E y) : ℂ) = c * (circleRep q y : ℂ) := by
  obtain ⟨c, _, hr⟩ := transport_representative F E q hq hE
  refine ⟨c, ?_⟩
  have ht := circleRep_ae (transport F E q) (transport_unimodular F E q)
  rw [transport_base] at ht
  filter_upwards [hE.quasiMeasurePreserving.ae ht, hE.quasiMeasurePreserving.ae hr,
    circleRep_ae q hq] with y h1 h2 h3
  simp only [MeasurableEquiv.symm_apply_apply] at h2
  exact h1.trans (h2.trans (congrArg (fun z => c * z) h3.symm))

end HilbertCode

section Coefficient

open MeasureTheory ProbabilityTheory Filter MixingOfAllOrders
open scoped ComplexConjugate Topology

variable {U Y : Type*} [MeasurableSpace U] [MeasurableSpace Y]
  [MeasurableSpace.CountablyGenerated Y] {κ : Kernel U Y} [IsMarkovKernel κ]

/-- Along mixing times the coefficient on one fixed line tends to zero. This is 5.3 on the fibre,
with `χ` the conjugate of the line. -/
lemma tendsto_absoluteCoefficient {a : U} (q : HilbertCode κ) {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ] {x : Y → Z} (hx : MeasurePreserving x (κ a) μ)
    {t : ℕ → Z → Z} (ht : ∀ n, MeasurePreserving (t n) μ μ) (hmix : MixingAlong t μ atTop)
    {φ : Z → ℂ} (hφ : Measurable φ) (hφb : ∀ z, ‖φ z‖ ≤ 1) (hcenter : ∫ z, φ z ∂μ = 0)
    {h : ℕ → Y → ℂ} (hh : ∀ n y, h n y = φ (t n (x y))) :
    Tendsto (fun n => absoluteCoefficient κ (h n) (a, q)) atTop (𝓝 0) := by
  have hχ : Measurable fun y : Y => conj (HilbertCode.circleRep q y : ℂ) :=
    Complex.continuous_conj.measurable.comp (HilbertCode.measurable_circleRep_line q)
  have hχb : ∀ y : Y, ‖conj (HilbertCode.circleRep q y : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_conj, Circle.norm_coe]
  have h1 := (tendsto_integral_comp_mul hx ht hmix hφ hφb hcenter hχ hχb).norm
  rw [norm_zero] at h1
  simp only [absoluteCoefficient, hh]
  exact h1

end Coefficient

namespace ArrayObjects.Object.Rolled

open MeasureTheory ProbabilityTheory Filter MixingOfAllOrders
open scoped ComplexConjugate Topology
universe u v

variable {I : Type u} [Fintype I] [DecidableEq I]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Countable Γ]
  {X : StandardSpace.{u}} {T : Γ → X ≃ᵐ X} {base : InitialLaws I X T} (M : Object I base)

section Fibres

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
/-- Integration over level 0, first over the fibre. -/
lemma integral_fibre {G : Arr I M.U 0 × Arr I M.Y 0 → ℂ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) :
    ∫ y, G (amap M.par 0 y, y) ∂M.law 0 =
      ∫ a, ∫ y, G (a, y) ∂M.ownKernel 0 a ∂M.parameterLaw 0 := by
  have h : HasLaw (fun y => (amap M.par 0 y, y))
      (Measure.compProd (M.parameterLaw 0) (M.ownKernel 0)) (M.law 0) :=
    M.ownKernel_conditional 0
  rw [← Measure.integral_compProd (integrable_of_norm_le hG hC), ← h.map_eq]
  exact (integral_map h.aemeasurable hG.aestronglyMeasurable).symm

variable {S : Set (RawLabel M)} (L : BorelFibreEnumeration S) (n : ℕ)

/-- The line number `n` over each parameter where it exists, as one function. -/
def lineFunction (z : Arr I M.U 0 × Arr I M.Y 0) : ℂ :=
  (Prod.fst ⁻¹' L.domain n).indicator
    (fun z => (HilbertCode.circleRep (L.section_ n z.1) z.2 : ℂ)) z

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
lemma lineFunction_of_mem {a : Arr I M.U 0} (ha : a ∈ L.domain n) (y : Arr I M.Y 0) :
    lineFunction M L n (a, y) = (HilbertCode.circleRep (L.section_ n a) y : ℂ) := by
  have h : (a, y) ∈ Prod.fst ⁻¹' L.domain n := ha
  exact Set.indicator_of_mem h _

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
lemma lineFunction_of_notMem {a : Arr I M.U 0} (ha : a ∉ L.domain n) (y : Arr I M.Y 0) :
    lineFunction M L n (a, y) = 0 := by
  have h : (a, y) ∉ Prod.fst ⁻¹' L.domain n := ha
  exact Set.indicator_of_notMem h _

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
lemma measurable_lineFunction : Measurable (lineFunction M L n) :=
  (HilbertCode.measurable_circleRep_coe.comp
    (((L.measurable_section n).comp measurable_fst).prodMk measurable_snd)).indicator
    (measurable_fst (L.measurable_domain n))

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
lemma norm_lineFunction_le (z : Arr I M.U 0 × Arr I M.Y 0) : ‖lineFunction M L n z‖ ≤ 1 := by
  obtain ⟨a, y⟩ := z
  by_cases ha : a ∈ L.domain n
  · rw [lineFunction_of_mem M L n ha, Circle.norm_coe]
  · rw [lineFunction_of_notMem M L n ha, norm_zero]
    exact zero_le_one

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
/-- If a sum over the lines has a positive integral, then some line exists on a set of positive
measure. -/
lemma exists_domain_ne_zero {F : RawLabel M → ℝ}
    (hF : 0 < ∫ a, L.fibreSum F a ∂M.parameterLaw 0) :
    ∃ n, M.parameterLaw 0 (L.domain n) ≠ 0 := by
  by_contra h
  have h0 : ∀ n, M.parameterLaw 0 (L.domain n) = 0 := fun n =>
    by_contra fun hn => h ⟨n, hn⟩
  have h1 : ∀ᵐ a ∂M.parameterLaw 0, ∀ n, a ∉ L.domain n :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (h0 n)
  have h2 : ∀ᵐ a ∂M.parameterLaw 0, L.fibreSum F a = 0 := by
    filter_upwards [h1] with a ha
    rw [BorelFibreEnumeration.fibreSum]
    exact (tsum_congr fun n => ite_eq_right (ha n)).trans tsum_zero
  rw [integral_congr_ae h2, integral_zero] at hF
  exact lt_irrefl 0 hF

end Fibres

section Lines

variable (Λ : Kernel (Arr I M.U 1) (I → Arr I M.Y 0)) [IsMarkovKernel Λ]
  (hk : 3 ≤ Fintype.card I)
  (hL : Λ =ᵐ[M.parameterLaw 1] rawTupleKernel M)
  (hm : ∀ p j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
    (M.ownKernel 0 (tupleParameter M p j)))
  (hind : ∀ p j, iIndepFun (fun t : (Finset.univ.erase j : Finset I) =>
    fun y : I → Arr I M.Y 0 => y t) (Λ p))
  (S : Set (RawLabel M))
  (hS : ∀ᵐ p ∂M.parameterLaw 1, ∀ i, {q | (p, q) ∈ rawLineGraph M Λ i} =
    {q | (tupleParameter M p i, q) ∈ S})

omit [IsTopologicalGroup Γ] [Countable Γ] in
include hk hm hind in
/-- Two lines that belong to exact tuples over the same point are equal or orthogonal. -/
lemma rawLineGraph_orthogonal (p : Arr I M.U 1) (i : I) (q r : HilbertCode (M.ownKernel 0))
    (hq : (p, q) ∈ rawLineGraph M Λ i) (hr : (p, r) ∈ rawLineGraph M Λ i) (hne : q ≠ r) :
    ∫ y, (HilbertCode.circleRep q y : ℂ) * conj (HilbertCode.circleRep r y : ℂ)
      ∂M.ownKernel 0 (tupleParameter M p i) = 0 := by
  obtain ⟨a, ⟨ha1, ha2, ha3⟩, hai⟩ := hq
  obtain ⟨b, ⟨hb1, hb2, hb3⟩, hbi⟩ := hr
  have hai' : a i = q := hai
  have hbi' : b i = r := hbi
  subst hai' hbi'
  have hbase : ∀ j, (a j).base = (b j).base := fun j => (ha1 j).trans (hb1 j).symm
  have hma : ∀ j, MeasurePreserving (fun y : I → Arr I M.Y 0 => y j) (Λ p)
      (M.ownKernel 0 (a j).base) := by
    intro j
    rw [ha1 j]
    exact hm p j
  have hrep : ∀ c : HilbertCode (M.ownKernel 0),
      Measurable fun y : Arr I M.Y 0 => HilbertCode.representative (c, y) := fun c =>
    HilbertCode.measurable_representative.comp measurable_prodMk_left
  rcases HilbertCode.code_tuple_quotient (κ := M.ownKernel 0) hk (Λ p) a b hbase
    (fun j => (ha2 j).2) (fun j => (hb2 j).2) hma (hind p) ha3 hb3 with h | h
  · have hF : Measurable fun y : Arr I M.Y 0 =>
        HilbertCode.representative (a i, y) * conj (HilbertCode.representative (b i, y)) :=
      (hrep (a i)).mul (Complex.continuous_conj.measurable.comp (hrep (b i)))
    have h1 : ∫ y, HilbertCode.representative (a i, y) *
        conj (HilbertCode.representative (b i, y)) ∂M.ownKernel 0 (tupleParameter M p i) = 0 := by
      rw [← (hm p i).map_eq]
      exact (integral_map (hm p i).measurable.aemeasurable hF.aestronglyMeasurable).trans (h i)
    have hu := HilbertCode.circleRep_ae (a i) (ha2 i).2
    have hv := HilbertCode.circleRep_ae (b i) (hb2 i).2
    rw [ha1 i] at hu
    rw [hb1 i] at hv
    refine (integral_congr_ae ?_).trans h1
    filter_upwards [hu, hv] with y h2 h3
    exact congrArg₂ (fun z w : ℂ => z * conj w) h2 h3
  · obtain ⟨c, hc, hv⟩ := h i
    refine absurd (HilbertCode.eq_of_decode_smul (hbase i) (ha2 i).1 (hb2 i).1 hc ?_) hne
    rw [← (hma i).map_eq]
    exact (ae_map_iff (hma i).measurable.aemeasurable
      (measurableSet_eq_fun (hrep (a i)) (measurable_const.mul (hrep (b i))))).mpr hv

omit [IsTopologicalGroup Γ] [Countable Γ] in
include hk hm hind hS in
/-- 5.1 Different lines over the same point are orthogonal.
From `code_tuple_quotient` (HilbertCodes), as in `exact_codes_dichotomy`. -/
theorem lines_orthogonal (i : I) :
    ∀ᵐ a ∂M.parameterLaw 0, ∀ q r, (a, q) ∈ S → (a, r) ∈ S → q ≠ r →
      ∫ y, (HilbertCode.circleRep q y : ℂ) * conj (HilbertCode.circleRep r y : ℂ)
        ∂M.ownKernel 0 a = 0 := by
  have hp : ∀ᵐ p ∂M.parameterLaw 1, ∀ q r, (tupleParameter M p i, q) ∈ S →
      (tupleParameter M p i, r) ∈ S → q ≠ r →
      ∫ y, (HilbertCode.circleRep q y : ℂ) * conj (HilbertCode.circleRep r y : ℂ)
        ∂M.ownKernel 0 (tupleParameter M p i) = 0 := by
    filter_upwards [hS] with p hp q r hq hr hne
    exact rawLineGraph_orthogonal M Λ hk hm hind p i q r
      ((Set.ext_iff.mp (hp i) q).mpr hq) ((Set.ext_iff.mp (hp i) r).mpr hr) hne
  have hd := ae_map_descent (P := fun a => ∀ q r, (a, q) ∈ S → (a, r) ∈ S → q ≠ r →
      ∫ y, (HilbertCode.circleRep q y : ℂ) * conj (HilbertCode.circleRep r y : ℂ)
        ∂M.ownKernel 0 a = 0) (M.parameterLaw 1) (measurable_plane 0 0 i) hp
  rwa [M.parameterLaw_consistent 0 0 i] at hd

omit [IsTopologicalGroup Γ] in
include hk hL hm hind hS in
/-- One line of a block, compared on the fibre with its image under a time that moves the block. -/
lemma integral_line_moved (i : I) (E : BorelFibreEnumeration S) {f : Arr I M.Y 0 → ℂ}
    (P : PositiveRawBlock M S E f) (n : ℕ) (g : Γ) (hg : labelShift g P.b ≠ P.b) :
    ∀ᵐ a ∂M.parameterLaw 0,
      ∫ y, (lineFunction M (E.restrictLevel P.ψ P.measurable_ψ P.b) n (a, y) -
          lineFunction M (E.restrictLevel P.ψ P.measurable_ψ P.b) n
            (amap (M.timeU g) 0 a, amap (M.timeY g) 0 y)) *
        conj (lineFunction M (E.restrictLevel P.ψ P.measurable_ψ P.b) n (a, y))
        ∂M.ownKernel 0 a =
      ((E.restrictLevel P.ψ P.measurable_ψ P.b).domain n).indicator (fun _ => (1 : ℂ)) a := by
  filter_upwards [localGraph_time_equiv M Λ hL hm S hS i g,
    localGraph_code_properties M Λ i S hS, M.ownKernel_time_preserving g 0,
    lines_orthogonal M Λ hk hm hind S hS i, P.time_labels g] with a he hc ht ho hl
  generalize E.restrictLevel P.ψ P.measurable_ψ P.b = L
  have hmeas := measurable_lineFunction M L n
  have hle := norm_lineFunction_le M L n
  by_cases ha : a ∈ L.domain n
  · have hq : (a, L.section_ n a) ∈ S ∧ P.ψ (a, L.section_ n a) = P.b := L.mem n a ha
    have hself : ∀ y, lineFunction M L n (a, y) * conj (lineFunction M L n (a, y)) = 1 := by
      intro y
      rw [lineFunction_of_mem M L n ha, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Circle.norm_coe, one_pow, Complex.ofReal_one]
    have hcross : ∫ y, lineFunction M L n (amap (M.timeU g) 0 a, amap (M.timeY g) 0 y) *
        conj (lineFunction M L n (a, y)) ∂M.ownKernel 0 a = 0 := by
      by_cases hb : amap (M.timeU g) 0 a ∈ L.domain n
      · have hr' : (amap (M.timeU g) 0 a, L.section_ n (amap (M.timeU g) 0 a)) ∈ S ∧
            P.ψ (amap (M.timeU g) 0 a, L.section_ n (amap (M.timeU g) 0 a)) = P.b :=
          L.mem n _ hb
        obtain ⟨e, he⟩ := he
        -- the line `r` over `a` that time carries to the chosen line over `g a`
        obtain ⟨r, hr⟩ : ∃ r : {q // (a, q) ∈ S},
            HilbertCode.transport (amap (M.timeU g) 0) (amapEquiv (M.timeY g) 0) r.val =
              L.section_ n (amap (M.timeU g) 0 a) := by
          refine ⟨e.symm ⟨_, hr'.1⟩, ?_⟩
          rw [← he, e.apply_symm_apply]
        have hrq : r.val ≠ L.section_ n a := by
          intro h
          have h3 := hl r.val r.property
          have h4 : rawLabelTime M g (a, r.val) =
              (amap (M.timeU g) 0 a, L.section_ n (amap (M.timeU g) 0 a)) := Prod.ext rfl hr
          rw [h4, hr'.2, h, hq.2] at h3
          exact hg h3.symm
        obtain ⟨hrb, _, hru⟩ := hc r.val r.property
        obtain ⟨c, hrep⟩ := HilbertCode.circleRep_transport (amap (M.timeU g) 0)
          (amapEquiv (M.timeY g) 0) r.val hru (by rw [hrb]; exact ht)
        rw [hrb, hr] at hrep
        have h5 : ∀ᵐ y ∂M.ownKernel 0 a,
            lineFunction M L n (amap (M.timeU g) 0 a, amap (M.timeY g) 0 y) *
              conj (lineFunction M L n (a, y)) =
            c * ((HilbertCode.circleRep r.val y : ℂ) *
              conj (HilbertCode.circleRep (L.section_ n a) y : ℂ)) := by
          filter_upwards [hrep] with y hy
          have h6 : (HilbertCode.circleRep (L.section_ n (amap (M.timeU g) 0 a))
              (amap (M.timeY g) 0 y) : ℂ) = c * (HilbertCode.circleRep r.val y : ℂ) := hy
          rw [lineFunction_of_mem M L n ha, lineFunction_of_mem M L n hb, h6, mul_assoc]
        rw [integral_congr_ae h5, integral_const_mul, ho _ _ r.property hq.1 hrq, mul_zero]
      · simp only [lineFunction_of_notMem M L n hb, zero_mul, integral_zero]
    have hm1 : Measurable fun y : Arr I M.Y 0 => lineFunction M L n (a, y) :=
      hmeas.comp measurable_prodMk_left
    have hm2 : Measurable fun y : Arr I M.Y 0 =>
        lineFunction M L n (amap (M.timeU g) 0 a, amap (M.timeY g) 0 y) :=
      hmeas.comp (measurable_const.prodMk (measurable_amap (M.timeY g).measurable 0))
    have hi : Integrable (fun y => lineFunction M L n (amap (M.timeU g) 0 a,
        amap (M.timeY g) 0 y) * conj (lineFunction M L n (a, y))) (M.ownKernel 0 a) := by
      refine integrable_of_norm_le (C := 1)
        (hm2.mul (Complex.continuous_conj.measurable.comp hm1)) fun y => ?_
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hle _)).trans (hle _)
    simp only [sub_mul, hself]
    rw [integral_sub (integrable_const _) hi, hcross, integral_const, probReal_univ, one_smul,
      sub_zero, Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha]
    simp only [lineFunction_of_notMem M L n ha, map_zero, mul_zero, integral_zero]

include hk hL hm hind hS in
/-- 5.2 The times that leave the block where it is form an open subgroup.
One line is enough: `χ y = circleRep (section_ n (par y)) y` where `par y ∈ domain n` and the label
is `b`, and 0 elsewhere. `P.positive` gives an `n` with `m = ∫ ‖χ‖² > 0`. If `g` moves `b`, then
`χ ∘ g` is, up to factors of modulus 1, made of lines with another label, so
`∫ (χ - χ ∘ g) * conj χ = m` by 5.1, and `∫ ‖χ ∘ g - χ‖ ≥ m`. For small `g` this contradicts
4.1. -/
theorem isOpen_blockStabilizer (i : I) (E : BorelFibreEnumeration S) {f : Arr I M.Y 0 → ℂ}
    (P : PositiveRawBlock M S E f) :
    ∃ H : Subgroup Γ, IsOpen (H : Set Γ) ∧ ∀ g ∈ H, labelShift g P.b = P.b := by
  obtain ⟨n, hn⟩ := exists_domain_ne_zero M (E.restrictLevel P.ψ P.measurable_ψ P.b) P.positive
  have hmoved := integral_line_moved M Λ hk hL hm hind S hS i E P n
  generalize E.restrictLevel P.ψ P.measurable_ψ P.b = L at hn hmoved
  have hmeas := measurable_lineFunction M L n
  have hle := norm_lineFunction_le M L n
  have hpos : 0 < (M.parameterLaw 0).real (L.domain n) :=
    ENNReal.toReal_pos hn (measure_ne_top _ _)
  -- the line as a function on the space itself
  obtain ⟨χ, hχ⟩ : ∃ χ : M.Y → ℂ, ∀ z, χ z = lineFunction M L n
      (amap M.par 0 ((zeroEquiv I M.Y).symm z), (zeroEquiv I M.Y).symm z) :=
    ⟨fun z => _, fun _ => rfl⟩
  have hχm : Measurable χ := by
    have h : χ = fun z => lineFunction M L n
      (amap M.par 0 ((zeroEquiv I M.Y).symm z), (zeroEquiv I M.Y).symm z) := funext hχ
    rw [h]
    exact hmeas.comp (((measurable_amap M.measurable_par 0).comp
      (zeroEquiv I M.Y).symm.measurable).prodMk (zeroEquiv I M.Y).symm.measurable)
  have hχb : ∀ z, ‖χ z‖ ≤ 1 := fun z => by
    rw [hχ]
    exact hle _
  have hbig : ∀ g, labelShift g P.b ≠ P.b →
      (M.parameterLaw 0).real (L.domain n) ≤
        ∫ z, ‖χ (M.timeY g z) - χ z‖ ∂(M.law 0).map (zeroEquiv I M.Y) := by
    intro g hg
    have hpar : ∀ y : Arr I M.Y 0, amap M.par 0 (amap (M.timeY g) 0 y) =
        amap (M.timeU g) 0 (amap M.par 0 y) := fun y =>
      funext fun v => congrFun (M.time_par g) (y v)
    have hG : Measurable fun z : Arr I M.U 0 × Arr I M.Y 0 =>
        (lineFunction M L n z - lineFunction M L n
          (amap (M.timeU g) 0 z.1, amap (M.timeY g) 0 z.2)) * conj (lineFunction M L n z) :=
      (hmeas.sub (hmeas.comp
        (((measurable_amap (M.timeU g).measurable 0).comp measurable_fst).prodMk
          ((measurable_amap (M.timeY g).measurable 0).comp measurable_snd)))).mul
        (Complex.continuous_conj.measurable.comp hmeas)
    have hGle : ∀ z w : Arr I M.U 0 × Arr I M.Y 0,
        ‖(lineFunction M L n z - lineFunction M L n w) * conj (lineFunction M L n z)‖ ≤
          ‖lineFunction M L n w - lineFunction M L n z‖ := by
      intro z w
      rw [norm_mul, Complex.norm_conj, norm_sub_rev]
      exact mul_le_of_le_one_right (norm_nonneg _) (hle z)
    have hG2 : ∀ z w : Arr I M.U 0 × Arr I M.Y 0,
        ‖lineFunction M L n w - lineFunction M L n z‖ ≤ 2 := by
      intro z w
      have h1 := norm_sub_le (lineFunction M L n w) (lineFunction M L n z)
      have h2 := hle z
      have h3 := hle w
      linarith
    have h1 := integral_fibre M hG (fun z => (hGle z _).trans (hG2 z _))
    rw [integral_congr_ae (hmoved g hg), integral_indicator_const _ (L.measurable_domain n),
      Complex.real_smul, mul_one] at h1
    have hd : Measurable fun y : Arr I M.Y 0 =>
        lineFunction M L n (amap (M.timeU g) 0 (amap M.par 0 y), amap (M.timeY g) 0 y) -
          lineFunction M L n (amap M.par 0 y, y) :=
      (hmeas.comp (((measurable_amap (M.timeU g).measurable 0).comp
        (measurable_amap M.measurable_par 0)).prodMk
          (measurable_amap (M.timeY g).measurable 0))).sub
        (hmeas.comp ((measurable_amap M.measurable_par 0).prodMk measurable_id))
    have h2 : ‖(((M.parameterLaw 0).real (L.domain n) : ℝ) : ℂ)‖ ≤ ∫ y,
        ‖lineFunction M L n (amap (M.timeU g) 0 (amap M.par 0 y), amap (M.timeY g) 0 y) -
          lineFunction M L n (amap M.par 0 y, y)‖ ∂M.law 0 := by
      rw [← h1]
      refine norm_integral_le_of_norm_le
        (integrable_of_norm_le (C := 2) hd.norm fun y => ?_)
        (Eventually.of_forall fun y => hGle _ _)
      rw [norm_norm]
      exact hG2 _ _
    have hdz : Measurable fun z : M.Y => ‖χ (M.timeY g z) - χ z‖ :=
      ((hχm.comp (M.timeY g).measurable).sub hχm).norm
    have h3 : ∫ z, ‖χ (M.timeY g z) - χ z‖ ∂(M.law 0).map (zeroEquiv I M.Y) = ∫ y,
        ‖lineFunction M L n (amap (M.timeU g) 0 (amap M.par 0 y), amap (M.timeY g) 0 y) -
          lineFunction M L n (amap M.par 0 y, y)‖ ∂M.law 0 := by
      refine (integral_map (μ := M.law 0) (zeroEquiv I M.Y).measurable.aemeasurable
        hdz.aestronglyMeasurable).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
      have e1 : (zeroEquiv I M.Y).symm (zeroEquiv I M.Y y) = y :=
        (zeroEquiv I M.Y).symm_apply_apply y
      have e2 : (zeroEquiv I M.Y).symm (M.timeY g (zeroEquiv I M.Y y)) =
          amap (M.timeY g) 0 y := by
        funext v
        have hv : (Fin.elim0 : Index I 0) = v := Subsingleton.elim _ _
        exact congrArg (fun w => M.timeY g (y w)) hv
      simp only [hχ, e1, e2, hpar]
    rw [h3]
    rwa [Complex.norm_real, Real.norm_of_nonneg hpos.le] at h2
  have : IsProbabilityMeasure ((M.law 0).map (zeroEquiv I M.Y)) :=
    (Measure.isProbabilityMeasure_map_iff (zeroEquiv I M.Y).measurable.aemeasurable).mpr
      inferInstance
  have hsmall := M.continuous_time.tendsto_integral_norm_sub
    (fun g => measurePreserving_zero (M.timeY g).measurable (M.invariant g 0)) hχm hχb
  have hnhds : ∀ᶠ g in 𝓝 (1 : Γ), labelShift g P.b = P.b := by
    filter_upwards [hsmall.eventually (Iio_mem_nhds hpos)] with g hg
    by_contra hne
    exact not_lt.mpr (hbig g hne) hg
  have hone : labelShift (1 : Γ) P.b = P.b :=
    funext fun p => congrArg (fun k => P.b (p.1, k)) (mul_one p.2)
  let H : Subgroup Γ :=
    { carrier := {g | labelShift g P.b = P.b}
      mul_mem' := fun {g h} hg hh => by
        have h1 : labelShift g P.b = P.b := hg
        have h2 : labelShift h P.b = P.b := hh
        have h3 : labelShift (g * h) P.b = P.b := by
          rw [congrFun (labelShift_mul g h) P.b, Function.comp_apply, h2, h1]
        exact h3
      one_mem' := hone
      inv_mem' := fun {g} hg => by
        have h1 : labelShift g P.b = P.b := hg
        have h2 := congrFun (labelShift_mul g⁻¹ g) P.b
        rw [inv_mul_cancel, hone, Function.comp_apply, h1] at h2
        have h3 : labelShift g⁻¹ P.b = P.b := h2.symm
        exact h3 }
  exact ⟨H, H.isOpen_of_mem_nhds (g := 1) hnhds, fun g hg => hg⟩

/-- The sum over the lines of the block of their correlations with a function `h`. -/
def blockSum {S : Set (RawLabel M)} {E : BorelFibreEnumeration S} {f : Arr I M.Y 0 → ℂ}
    (P : PositiveRawBlock M S E f) (h : Arr I M.Y 0 → ℂ) : Arr I M.U 0 → ℝ :=
  (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum (absoluteCoefficient (M.ownKernel 0) h)

omit [DecidableEq I] [IsTopologicalGroup Γ] in
lemma measurable_blockSum {S : Set (RawLabel M)} {E : BorelFibreEnumeration S}
    {f : Arr I M.Y 0 → ℂ} (P : PositiveRawBlock M S E f) {h : Arr I M.Y 0 → ℂ}
    (hh : Measurable h) : Measurable (blockSum M P h) :=
  (E.restrictLevel P.ψ P.measurable_ψ P.b).measurable_fibreSum _
    (measurable_absoluteCoefficient (M.ownKernel 0) h hh)

omit [DecidableEq I] [IsTopologicalGroup Γ] in
lemma norm_blockSum_le {S : Set (RawLabel M)} {E : BorelFibreEnumeration S}
    {f : Arr I M.Y 0 → ℂ} (P : PositiveRawBlock M S E f) {h : Arr I M.Y 0 → ℂ}
    (hh : ∀ y, ‖h y‖ ≤ 1) : ∀ᵐ a ∂M.parameterLaw 0, ‖blockSum M P h a‖ ≤ P.bound := by
  filter_upwards [P.finite_block] with a ha
  obtain ⟨hfin, hcard⟩ := ha
  have h0 : 0 ≤ blockSum M P h a :=
    (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_nonneg _
      (absoluteCoefficient_nonneg (M.ownKernel 0) h) a
  have h1 := (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_le_card_mul
    (absoluteCoefficient (M.ownKernel 0) h) 1 a hfin
    (fun q _ => absoluteCoefficient_le (M.ownKernel 0) h 1 (a, q) (Eventually.of_forall hh))
  rw [mul_one] at h1
  rw [Real.norm_of_nonneg h0]
  exact h1.trans (Nat.cast_le.mpr hcard)

omit [DecidableEq I] [IsTopologicalGroup Γ] in
include hL hm hS in
/-- A time that leaves the block where it is can be moved from the point to the function. -/
lemma blockSum_time (i : I) (E : BorelFibreEnumeration S) {f : Arr I M.Y 0 → ℂ}
    (P : PositiveRawBlock M S E f) (h : Arr I M.Y 0 → ℂ) (g : Γ) (hg : labelShift g P.b = P.b) :
    ∀ᵐ a ∂M.parameterLaw 0,
      blockSum M P (h ∘ amap (M.timeY g) 0) a = blockSum M P h (amap (M.timeU g) 0 a) := by
  filter_upwards [localGraph_time_equiv M Λ hL hm S hS i g,
    localGraph_code_properties M Λ i S hS, M.ownKernel_time_preserving g 0,
    P.time_labels g] with a he hc ht hl
  obtain ⟨e, he⟩ := he
  have hD : (labelShift g).toEquiv.symm P.b = P.b := (Equiv.symm_apply_eq _).mpr hg.symm
  have h1 := fibreLevelSum_transport E P.ψ P.measurable_ψ a (amap (M.timeU g) 0 a) e
    (labelShift g).toEquiv (fun z => by rw [he]; exact hl z.val z.property) P.b
    (absoluteCoefficient (M.ownKernel 0) (h ∘ amap (M.timeY g) 0))
    (absoluteCoefficient (M.ownKernel 0) h) (fun z => by
      obtain ⟨hb, _, hu⟩ := hc z.val z.property
      have h2 := absoluteCoefficient_transport (M.ownKernel 0) (amap (M.timeU g) 0)
        (amapEquiv (M.timeY g) 0) h z.val hu (by rw [hb]; exact ht)
      rw [hb] at h2
      rw [he]
      exact h2.symm)
  rw [hD] at h1
  exact h1

omit [DecidableEq I] [IsTopologicalGroup Γ] in
include hL hm hS in
/-- Such a time doesn't change the integral of the correlations. -/
lemma integral_blockSum_time (i : I) (E : BorelFibreEnumeration S) {f : Arr I M.Y 0 → ℂ}
    (P : PositiveRawBlock M S E f) {h : Arr I M.Y 0 → ℂ} (hh : Measurable h) (g : Γ)
    (hg : labelShift g P.b = P.b) :
    ∫ a, blockSum M P (h ∘ amap (M.timeY g) 0) a ∂M.parameterLaw 0 =
      ∫ a, blockSum M P h a ∂M.parameterLaw 0 := by
  have hinv := M.parameterLaw_invariant g 0
  rw [integral_congr_ae (blockSum_time M Λ hL hm S hS i E P h g hg)]
  have h1 := integral_map (μ := M.parameterLaw 0) hinv.measurable.aemeasurable
    (measurable_blockSum M P hh).aestronglyMeasurable
  rw [hinv.map_eq] at h1
  exact h1.symm

end Lines

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
/-- Time on the extension lies over time on the base, on level 0. -/
lemma x_zeroEquiv_time (g : Γ) (y : Arr I M.Y 0) :
    M.x (zeroEquiv I M.Y (amap (M.timeY g) 0 y)) = T g (M.x (zeroEquiv I M.Y y)) :=
  congrFun (M.time_x g) (zeroEquiv I M.Y y)

omit [DecidableEq I] [IsTopologicalGroup Γ] [Countable Γ] in
/-- Almost every fibre lies over the base with its own measure. -/
lemma measurePreserving_fibre {μ : Measure X} (hμ : M.localLaw.map M.x = μ) :
    ∀ᵐ a ∂M.parameterLaw 0,
      MeasurePreserving (fun y => M.x (zeroEquiv I M.Y y)) (M.ownKernel 0 a) μ := by
  filter_upwards [M.ownKernel_zero_image] with a ha
  exact ⟨M.measurable_x.comp (zeroEquiv I M.Y).measurable, ha.trans hμ⟩

omit [DecidableEq I] [IsTopologicalGroup Γ] in
/-- Over a point with finitely many lines in the block, the block sum is a finite sum. -/
lemma blockSum_eq_sum {S : Set (RawLabel M)} {E : BorelFibreEnumeration S}
    {f : Arr I M.Y 0 → ℂ} (P : PositiveRawBlock M S E f) (h : Arr I M.Y 0 → ℂ)
    {a : Arr I M.U 0} (hfin : {q | (a, q) ∈ S ∧ P.ψ (a, q) = P.b}.Finite) :
    blockSum M P h a =
      ∑ q ∈ hfin.toFinset, absoluteCoefficient (M.ownKernel 0) h (a, q) :=
  (E.restrictLevel P.ψ P.measurable_ψ P.b).fibreSum_eq_finite_sum _ a hfin

omit [DecidableEq I] [IsTopologicalGroup Γ] in
/-- Along times that go far away, the correlation of a block with the system tends to zero over
almost every point. -/
lemma tendsto_blockSum {S : Set (RawLabel M)} {E : BorelFibreEnumeration S}
    {f₀ : Arr I M.Y 0 → ℂ} (P : PositiveRawBlock M S E f₀)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : M.localLaw.map M.x = μ)
    (hT : ∀ g, MeasurePreserving (T g) μ μ) {t : ℕ → Γ}
    (hmix : MixingAlong (fun n => ⇑(T (t n))) μ atTop)
    {φ : X → ℂ} (hφ : Measurable φ) (hφb : ∀ z, ‖φ z‖ ≤ 1) (hcenter : ∫ z, φ z ∂μ = 0)
    {f : Arr I M.Y 0 → ℂ} (hf : ∀ y, f y = φ (M.x (zeroEquiv I M.Y y))) :
    ∀ᵐ a ∂M.parameterLaw 0,
      Tendsto (fun n => blockSum M P (f ∘ amap (M.timeY (t n)) 0) a) atTop (𝓝 0) := by
  have hh : ∀ (n : ℕ) (y : Arr I M.Y 0), (f ∘ amap (M.timeY (t n)) 0) y =
      φ (T (t n) (M.x (zeroEquiv I M.Y y))) := fun n y =>
    (hf (amap (M.timeY (t n)) 0 y)).trans (congrArg φ (x_zeroEquiv_time M (t n) y))
  filter_upwards [P.finite_block, measurePreserving_fibre M hμ] with a ha hx
  obtain ⟨hfin, _⟩ := ha
  have hone : ∀ q : HilbertCode (M.ownKernel 0), Tendsto (fun n =>
      absoluteCoefficient (M.ownKernel 0) (f ∘ amap (M.timeY (t n)) 0) (a, q)) atTop (𝓝 0) :=
    fun q => tendsto_absoluteCoefficient (κ := M.ownKernel 0) (a := a) q hx
      (t := fun n => ⇑(T (t n))) (fun n => hT (t n)) hmix hφ hφb hcenter
      (h := fun n => f ∘ amap (M.timeY (t n)) 0) hh
  have h1 : Tendsto (fun n => ∑ q ∈ hfin.toFinset,
      absoluteCoefficient (M.ownKernel 0) (f ∘ amap (M.timeY (t n)) 0) (a, q)) atTop
      (𝓝 (∑ _q ∈ hfin.toFinset, (0 : ℝ))) :=
    tendsto_finsetSum hfin.toFinset fun q _ => hone q
  rw [Finset.sum_const_zero] at h1
  exact h1.congr fun n => (blockSum_eq_sum M P (f ∘ amap (M.timeY (t n)) 0) hfin).symm

/-- 5.4 The end of the piece. The preconditions of the blocks are put together as in OpenAI's
`saturated_correlation_zero` (OrbitCancellation, end of the file). Let `t n` go far away in the
stabiliser. By `localGraph_time_equiv` and `absoluteCoefficient_transport` the block sum of `f` at
`t n • a` is that of `f ∘ t n` at `a`, over the same finitely many lines `q` over `a`. So 5.3
applies on the fibre over `a`, with `χ` the conjugate of `circleRep q`, which doesn't depend on
`n`; the image of the fibre measure is `μ` by `ownKernel_zero_image`. Then dominated convergence
and the invariance of `parameterLaw 0`. No product of the system with itself is needed. -/
theorem saturated_correlation_zero (hM : M.IsSaturated) (hk : 3 ≤ Fintype.card I)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : M.localLaw.map M.x = μ)
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    {F : Filter Γ} (hmix : MixingAlong (fun g => ⇑(T g)) μ F) (hreach : OpenSubgroupsReach F)
    (φ : X → ℂ) (hφ : Measurable φ) (hφb : ∀ z, ‖φ z‖ ≤ 1)
    (hcenter : ∫ z, φ z ∂μ = 0) (i : I) (f : I → Arr I M.Y 0 → ℂ)
    (hf : ∀ j, Measurable (f j)) (hb : ∀ j y, ‖f j y‖ ≤ 1)
    (hi : ∀ y, f i y = φ (M.x (zeroEquiv I M.Y y))) :
    (∫ y, ∏ j, f j (plane 0 0 j y) ∂M.law 1) = 0 := by
  obtain ⟨Λ, hΛ, hL, hm, hind⟩ := raw_good_tuple_kernel M (by omega)
  let := hΛ
  obtain ⟨S, hSm, hSb, hSs, hS⟩ := exists_commonLocalLineGraph M hM hk Λ hL hm hind
  obtain ⟨E⟩ := separated_family_enumeration (M.ownKernel 0) S hSm
    (fun u q hq => (hSb u q hq).1) hSs
  obtain ⟨Eπ⟩ := exactCode_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (measurable_tupleParameter M) hk hm hind
  obtain ⟨Eσ⟩ := exactSquare_enumeration (M.ownKernel 0) Λ (tupleParameter M)
    (fun e a => plane 1 0 a e) (fun e s => plane 1 (Fin.last 1) s e)
    (measurable_tupleParameter M) (Measurable.of_eval fun _ => measurable_plane _ _ _)
    (Measurable.of_eval fun _ => measurable_plane _ _ _) hk hm hind
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, hs⟩ := exists_ne i
  by_contra hne
  obtain ⟨P⟩ := exists_positive_raw_block M Λ hM hk hL hm hind S hS E Eπ Eσ i s hs.symm i f hf hb
    hne
  -- times far away that leave the block where it is
  obtain ⟨H, hHo, hHb⟩ := isOpen_blockStabilizer M Λ hk hL hm hind S hS i E P
  obtain ⟨t, htH, htF⟩ := hreach H hHo
  have hmix' : MixingAlong (fun n => ⇑(T (t n))) μ atTop := fun A B hA hB =>
    (hmix A B hA hB).comp htF
  have hlim := tendsto_integral_of_dominated_convergence (μ := M.parameterLaw 0)
    (F := fun n a => blockSum M P (f i ∘ amap (M.timeY (t n)) 0) a) (f := fun _ => (0 : ℝ))
    (fun _ => (P.bound : ℝ))
    (fun n => (measurable_blockSum M P
      ((hf i).comp (measurable_amap (M.timeY (t n)).measurable 0))).aestronglyMeasurable)
    (integrable_const _) (fun n => norm_blockSum_le M P fun y => hb i _)
    (tendsto_blockSum M P hμ hT hmix' hφ hφb hcenter hi)
  have hconst : ∀ n, ∫ a, blockSum M P (f i ∘ amap (M.timeY (t n)) 0) a ∂M.parameterLaw 0 =
      ∫ a, blockSum M P (f i) a ∂M.parameterLaw 0 := fun n =>
    integral_blockSum_time M Λ hL hm S hS i E P (hf i) (t n) (hHb _ (htH n))
  simp only [hconst, integral_zero] at hlim
  exact P.positive.ne' (tendsto_nhds_unique tendsto_const_nhds hlim)

end ArrayObjects.Object.Rolled

end

end OAI.Rokhlin
